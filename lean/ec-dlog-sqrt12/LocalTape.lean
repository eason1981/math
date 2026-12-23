import Mathlib.Computability.TuringMachine.PostTuringMachine

/-!
# Local computations on a Mathlib TM0 tape

The initial head is at absolute address 0. A computation of length `n` executes
`n` successful transitions. It reads the addresses at times `0, ..., n-1`.
The address at time `n` matters as well if we test whether the machine halts.

`run` uses `TM0.step` directly. The address `position` is mathematical bookkeeping
and adds no symbols, states, or transitions to the machine. The window `W` can
be any predicate on absolute addresses, including a finite interval or a half-line.
All locality results are conditional on a bound on the addresses of the original
computation. They do not establish that bound for any specific algorithm.
-/

namespace LocalTape

open Turing

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

/-- Exactly `n` steps, with `none` absorbing if the machine has already halted. -/
def run (M : TM0.Machine Γ Λ) (a : TM0.Cfg Γ Λ) (n : ℕ) : Option (TM0.Cfg Γ Λ) :=
  (fun c : Option (TM0.Cfg Γ Λ) => c.bind (TM0.step M))^[n] (some a)

theorem run_succ (M : TM0.Machine Γ Λ) (a : TM0.Cfg Γ Λ) (n : ℕ) :
    run M a (n + 1) = (run M a n).bind (TM0.step M) :=
  Function.iterate_succ_apply' _ _ _

/-- The head address after one instruction. -/
def advance (p : ℤ) : TM0.Stmt Γ → ℤ
  | .move .left => p - 1
  | .move .right => p + 1
  | .write _ => p

/-- After a halt, keep the address constant. -/
def next (M : TM0.Machine Γ Λ) (a : TM0.Cfg Γ Λ) (p : ℤ) : ℤ :=
  match M a.q a.Tape.head with
  | none => p
  | some (_, s) => advance p s

/-- Address relative to the initial head, computed from the actual TM0 trace. -/
def position (M : TM0.Machine Γ Λ) (a : TM0.Cfg Γ Λ) : ℕ → ℤ
  | 0 => 0
  | i + 1 =>
    match run M a i with
    | none => position M a i
    | some c => next M c (position M a i)

/-- The hypothesis concerns only the source configurations of the `n` steps. -/
def Reads (M : TM0.Machine Γ Λ) (a : TM0.Cfg Γ Λ) (n : ℕ) (W : ℤ → Prop) : Prop :=
  ∀ i < n, W (position M a i)

/-- The first and second computations start at `a` and `b`. Their current
configurations `c` and `d` have a common head address `p`. They have equal
states, agree inside the window, and each keeps its own initial contents
at every address outside the window. -/
structure Frame (W : ℤ → Prop) (a b : TM0.Cfg Γ Λ) (p : ℤ) (c d : TM0.Cfg Γ Λ) : Prop where
  state : d.q = c.q
  inside : ∀ x, W x → d.Tape.nth (x - p) = c.Tape.nth (x - p)
  outside : ∀ x, ¬W x →
    c.Tape.nth (x - p) = a.Tape.nth x ∧ d.Tape.nth (x - p) = b.Tape.nth x

private def act (T : Tape Γ) : TM0.Stmt Γ → Tape Γ
  | .move dir => T.move dir
  | .write u => T.write u

private def symbol (p x : ℤ) (v : Γ) : TM0.Stmt Γ → Γ
  | .move _ => v
  | .write u => if x = p then u else v

private theorem act_nth (T : Tape Γ) (p x : ℤ) (s : TM0.Stmt Γ) :
    (act T s).nth (x - advance p s) = symbol p x (T.nth (x - p)) s := by
  match s with
  | .move .left =>
    simp only [act, advance, symbol, Tape.move_left_nth]
    congr 1
    omega
  | .move .right =>
    simp only [act, advance, symbol, Tape.move_right_nth]
    congr 1
    omega
  | .write u => simp only [act, advance, symbol, Tape.write_nth, sub_eq_zero]

variable {M : TM0.Machine Γ Λ} {a b c d e : TM0.Cfg Γ Λ} {p : ℤ}
  {W : ℤ → Prop} {n : ℕ}

/-- The next instruction, including the possibility of halting, agrees if
the common head is in the window. -/
theorem Frame.command (F : Frame W a b p c d) (hp : W p) (M : TM0.Machine Γ Λ) :
    M d.q d.Tape.head = M c.q c.Tape.head := by
  have hx := F.inside p hp
  rw [Int.sub_self, Tape.nth_zero, Tape.nth_zero] at hx
  rw [F.state, hx]

theorem Frame.halt_iff (F : Frame W a b p c d) (hp : W p) (M : TM0.Machine Γ Λ) :
    TM0.step M d = none ↔ TM0.step M c = none := by
  simp only [TM0.step, F.command hp M, Option.map_eq_none_iff]

omit [Inhabited Λ] in
private theorem Frame.action (F : Frame W a b p c d) (hp : W p) (q : Λ) (s : TM0.Stmt Γ) :
    Frame W a b (advance p s) ⟨q, act c.Tape s⟩ ⟨q, act d.Tape s⟩ := by
  refine ⟨rfl, ?_, ?_⟩
  · intro x hx
    simp only [act_nth, F.inside x hx]
  · intro x hx
    have hne : x ≠ p := fun h => hx (h.symm ▸ hp)
    simp only [act_nth]
    cases s <;> simpa only [symbol, if_neg hne] using F.outside x hx

private theorem Frame.step (F : Frame W a b p c d) (hp : W p)
    (he : TM0.step M c = some e) :
    ∃ f, TM0.step M d = some f ∧ next M d p = next M c p ∧
      Frame W a b (next M c p) e f := by
  unfold TM0.step at he
  obtain ⟨⟨q, s⟩, hs, rfl⟩ := Option.map_eq_some_iff.mp he
  refine ⟨⟨q, act d.Tape s⟩, ?_, ?_, ?_⟩
  · rw [TM0.step, F.command hp M, hs]
    cases s <;> rfl
  · rw [next, next, F.command hp M]
  · rw [next, hs]
    cases s <;> exact F.action hp q _

private theorem predecessor (he : run M a (n + 1) = some e) :
    ∃ c, run M a n = some c ∧ TM0.step M c = some e := by
  rw [run_succ] at he
  cases hc : run M a n with
  | none => simp only [hc, Option.bind_none, reduceCtorEq] at he
  | some c =>
    rw [hc] at he
    exact ⟨c, rfl, he⟩

/-- Replacing every initial cell outside the read window preserves a computation
of exactly the same length, its final head address and its final state. The
last head address may lie outside the window. -/
theorem local_run (he : run M a n = some e) (hw : Reads M a n W)
    (hq : b.q = a.q) (hin : ∀ x, W x → b.Tape.nth x = a.Tape.nth x) :
    ∃ f, run M b n = some f ∧ position M b n = position M a n ∧
      Frame W a b (position M a n) e f := by
  induction n generalizing e with
  | zero =>
    change some a = some e at he
    obtain rfl := Option.some.inj he
    refine ⟨b, rfl, rfl, hq, ?_, ?_⟩
    · simpa only [position, Int.sub_zero] using hin
    · intro x _
      simp only [position, Int.sub_zero, and_self]
  | succ n ih =>
    obtain ⟨c, hc, hce⟩ := predecessor he
    obtain ⟨d, hd, hpos, F⟩ := ih hc (fun i hi => hw i (by omega))
    obtain ⟨f, hf, hnext, F'⟩ := F.step (hw n (by omega)) hce
    refine ⟨f, ?_, ?_, ?_⟩
    · rw [run_succ, hd]
      exact hf
    · simpa only [position, hd, hc, hpos] using hnext
    · simpa only [position, hc] using F'

theorem run_prefix {i : ℕ} (he : run M a n = some e) (hi : i ≤ n) :
    ∃ c, run M a i = some c := by
  induction n generalizing e with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact ⟨a, rfl⟩
  | succ n ih =>
    by_cases h : i = n + 1
    · exact ⟨e, h.symm ▸ he⟩
    obtain ⟨c, hc, _⟩ := predecessor he
    exact ih hc (by omega)

/-- Reaching time `n` excludes a halt at every earlier time. -/
theorem no_earlier_halt {i : ℕ} (he : run M a n = some e) (hi : i < n)
    (hc : run M a i = some c) : TM0.step M c ≠ none := by
  obtain ⟨d, hd⟩ := run_prefix he (i := i + 1) hi
  rw [run_succ, hc] at hd
  change TM0.step M c = some d at hd
  rw [hd]
  exact Option.some_ne_none _

/-- Every prefix has the same state and position. At each executed step
the machines choose the same instruction. -/
theorem local_prefix (he : run M a n = some e) (hw : Reads M a n W)
    (hq : b.q = a.q) (hin : ∀ x, W x → b.Tape.nth x = a.Tape.nth x)
    (i : ℕ) (hi : i ≤ n) :
    ∃ c d, run M a i = some c ∧ run M b i = some d ∧
      position M b i = position M a i ∧ Frame W a b (position M a i) c d ∧
      (i < n → M d.q d.Tape.head = M c.q c.Tape.head) := by
  obtain ⟨c, hc⟩ := run_prefix he hi
  have hw' : Reads M a i W := fun j hj => hw j (by omega)
  obtain ⟨d, hd, hp, F⟩ := local_run hc hw' hq hin
  exact ⟨c, d, hc, hd, hp, F, fun h => F.command (hw i h) M⟩

/-- The extra final address ensures that the halt test is also local. -/
theorem local_halt (he : run M a n = some e) (hstop : TM0.step M e = none)
    (hw : ∀ i ≤ n, W (position M a i))
    (hq : b.q = a.q) (hin : ∀ x, W x → b.Tape.nth x = a.Tape.nth x) :
    ∃ f, run M b n = some f ∧ position M b n = position M a n ∧
      Frame W a b (position M a n) e f ∧ TM0.step M f = none ∧
      ∀ i < n, ∀ d, run M b i = some d → TM0.step M d ≠ none := by
  have hr : Reads M a n W := fun i hi => hw i (Nat.le_of_lt hi)
  obtain ⟨f, hf, hp, F⟩ := local_run he hr hq hin
  exact ⟨f, hf, hp, F, (F.halt_iff (hw n (le_refl n)) M).mpr hstop,
    fun _ hi _ hd => no_earlier_halt hf hi hd⟩

omit [Inhabited Λ] in
private theorem cfg_eq (hq : d.q = c.q)
    (h : ∀ x, d.Tape.nth (x - p) = c.Tape.nth (x - p)) : d = c := by
  have h' (i : ℤ) : d.Tape.nth i = c.Tape.nth i := by
    simpa only [add_sub_cancel_right] using h (i + p)
  obtain ⟨_, ⟨_, _, _⟩⟩ := c
  obtain ⟨_, ⟨_, _, _⟩⟩ := d
  rw [TM0.Cfg.mk.injEq, Tape.mk.injEq]
  exact ⟨hq, h' 0, ListBlank.ext (fun i => h' (.negSucc i)),
    ListBlank.ext (fun i => h' (.ofNat (i + 1)))⟩

/-- A prescribed replacement configuration `f` is the exact result provided
it has the new initial context outside the window and the old result inside.
This also applies when the final head is outside the window. -/
theorem replay {f : TM0.Cfg Γ Λ} (he : run M a n = some e) (hw : Reads M a n W)
    (hq : b.q = a.q) (hin : ∀ x, W x → b.Tape.nth x = a.Tape.nth x)
    (hq' : f.q = e.q)
    (hin' : ∀ x, W x →
      f.Tape.nth (x - position M a n) = e.Tape.nth (x - position M a n))
    (hout : ∀ x, ¬W x → f.Tape.nth (x - position M a n) = b.Tape.nth x) :
    run M b n = some f ∧ position M b n = position M a n ∧
      Frame W a b (position M a n) e f := by
  obtain ⟨d, hd, hp, F⟩ := local_run he hw hq hin
  have heq : d = f := by
    apply cfg_eq (p := position M a n) (F.state.trans hq'.symm)
    intro x
    by_cases hx : W x
    · exact (F.inside x hx).trans (hin' x hx).symm
    · exact (F.outside x hx).2.trans (hout x hx).symm
  exact heq ▸ And.intro hd (And.intro hp F)

/-- A computation returning to its starting address. In particular one
can take `W x := -(w : ℤ) ≤ x ∧ x ≤ 0`, including both endpoints. -/
theorem return_home {f : TM0.Cfg Γ Λ} (he : run M a n = some e)
    (hw : Reads M a n W) (h0 : W 0) (home : position M a n = 0)
    (hq : b.q = a.q) (hin : ∀ x, W x → b.Tape.nth x = a.Tape.nth x)
    (hq' : f.q = e.q) (hin' : ∀ x, W x → f.Tape.nth x = e.Tape.nth x)
    (hout : ∀ x, ¬W x → f.Tape.nth x = b.Tape.nth x) :
    run M b n = some f ∧ position M b n = 0 ∧
      (∀ i ≤ n, position M b i = position M a i) ∧
      (∀ x, ¬W x → e.Tape.nth x = a.Tape.nth x) ∧
      (TM0.step M f = none ↔ TM0.step M e = none) := by
  obtain ⟨hf, hp, F⟩ := replay he hw hq hin hq'
    (by simpa only [home, Int.sub_zero] using hin')
    (by simpa only [home, Int.sub_zero] using hout)
  rw [home] at F
  refine ⟨hf, hp.trans home, ?_, ?_, F.halt_iff h0 M⟩
  · intro i hi
    obtain ⟨_, _, _, _, hi', _⟩ := local_prefix he hw hq hin i hi
    exact hi'
  · intro x hx
    simpa only [Int.sub_zero] using (F.outside x hx).1

/-- Replace the strict right half while retaining cell 0 and the entire left half. -/
def withRight (c : TM0.Cfg Γ Λ) (r : ListBlank Γ) : TM0.Cfg Γ Λ :=
  { c with Tape := { c.Tape with right := r } }

omit [Inhabited Λ] in
private theorem withRight_left (c : TM0.Cfg Γ Λ) (r : ListBlank Γ) (x : ℤ) (hx : x ≤ 0) :
    (withRight c r).Tape.nth x = c.Tape.nth x := by
  match x with
  | .ofNat 0 => rfl
  | .ofNat (i + 1) =>
    change ((i + 1 : ℕ) : ℤ) ≤ 0 at hx
    omega
  | .negSucc _ => rfl

/-- The boundary cell 0 belongs to the work area. Starting and ending on
it, one can substitute an arbitrary right half-tape. The original and the
substituted right halves each survive unchanged. -/
theorem left_return (he : run M a n = some e)
    (hw : ∀ i < n, position M a i ≤ 0) (home : position M a n = 0)
    (r : ListBlank Γ) :
    e.Tape.right = a.Tape.right ∧
      run M (withRight a r) n = some (withRight e r) ∧
      position M (withRight a r) n = 0 ∧
      (∀ i ≤ n, position M (withRight a r) i = position M a i) ∧
      (TM0.step M (withRight e r) = none ↔ TM0.step M e = none) := by
  have hout (x : ℤ) (hx : ¬x ≤ 0) :
      (withRight e r).Tape.nth x = (withRight a r).Tape.nth x := by
    match x with
    | .ofNat 0 => exact False.elim (hx (le_refl 0))
    | .ofNat (_ + 1) => rfl
    | .negSucc _ => omega
  obtain ⟨hr, hp, hs, hfix, hh⟩ := return_home (b := withRight a r) (f := withRight e r) (W := fun x => x ≤ 0)
    he hw (le_refl 0) home rfl (withRight_left a r) rfl (withRight_left e r) hout
  exact ⟨ListBlank.ext (fun i => hfix ((i + 1 : ℕ) : ℤ) (by omega)), hr, hp, hs, hh⟩

/-- A buffer of width `l.length + 1`. The head is on its rightmost cell
`u`. The list `l` holds cells -1, -2, ... in that order. `L` and `R` are
the two exterior half-tapes, each nearest cell first. -/
def buffer (q : Λ) (u : Γ) (l : List Γ) (L R : ListBlank Γ) : TM0.Cfg Γ Λ :=
  ⟨q, ⟨u, ListBlank.append l L, R⟩⟩

private theorem append_inside (l : List Γ) (L U : ListBlank Γ)
    (i : ℕ) (hi : i < l.length) :
    (ListBlank.append l L).nth i = (ListBlank.append l U).nth i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons v l ih =>
    cases i with
    | zero => simp
    | succ i =>
      simpa only [ListBlank.append, ListBlank.nth_succ, ListBlank.tail_cons]
        using ih i (Nat.lt_of_succ_lt_succ hi)

private theorem append_outside (l : List Γ) (L : ListBlank Γ)
    (i : ℕ) (hi : l.length ≤ i) :
    (ListBlank.append l L).nth i = L.nth (i - l.length) := by
  induction l generalizing i with
  | nil => simp
  | cons v l ih =>
    cases i with
    | zero => simp at hi
    | succ i =>
      simpa only [ListBlank.append, ListBlank.nth_succ, ListBlank.tail_cons,
        List.length_cons, Nat.succ_sub_succ_eq_sub] using ih i (Nat.le_of_succ_le_succ hi)

omit [Inhabited Λ] in
private theorem buffer_inside (q : Λ) (u : Γ) (l : List Γ) (L R U V : ListBlank Γ)
    (x : ℤ) (hx : -(l.length : ℤ) ≤ x ∧ x ≤ 0) :
    (buffer q u l L R).Tape.nth x = (buffer q u l U V).Tape.nth x := by
  match x with
  | .ofNat 0 => rfl
  | .ofNat (i + 1) =>
    have hh : ((i + 1 : ℕ) : ℤ) ≤ 0 := hx.2
    omega
  | .negSucc i => exact append_inside l L U i (by omega)

omit [Inhabited Λ] in
private theorem buffer_outside (q s : Λ) (u v : Γ) (l k : List Γ)
    (L R : ListBlank Γ) (hlen : k.length = l.length)
    (x : ℤ) (hx : ¬ (-(l.length : ℤ) ≤ x ∧ x ≤ 0)) :
    (buffer s v k L R).Tape.nth x = (buffer q u l L R).Tape.nth x := by
  match x with
  | .ofNat 0 =>
    change ¬ (-(l.length : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 0) at hx
    omega
  | .ofNat (_ + 1) => rfl
  | .negSucc i =>
    change (ListBlank.append k L).nth i = (ListBlank.append l L).nth i
    rw [append_outside k L i (by omega), append_outside l L i (by omega), hlen]

/-- A closed finite window with the head returning to its right endpoint.
The buffer may change its contents. Both exterior half-tapes are preserved
and can independently be replaced. The list lengths may both be zero. -/
theorem buffer_return {q s : Λ} {u v : Γ} {l k : List Γ} {L R U V : ListBlank Γ}
    (he : run M (buffer q u l L R) n = some (buffer s v k U V))
    (hlen : k.length = l.length)
    (hw : ∀ i < n, -(l.length : ℤ) ≤ position M (buffer q u l L R) i ∧
      position M (buffer q u l L R) i ≤ 0)
    (home : position M (buffer q u l L R) n = 0) (L' R' : ListBlank Γ) :
    U = L ∧ V = R ∧
      run M (buffer q u l L' R') n = some (buffer s v k L' R') ∧
      position M (buffer q u l L' R') n = 0 ∧
      (∀ i ≤ n, position M (buffer q u l L' R') i = position M (buffer q u l L R) i) ∧
      (TM0.step M (buffer s v k L' R') = none ↔ TM0.step M (buffer s v k U V) = none) := by
  obtain ⟨hr, hp, hs, hfix, hh⟩ := return_home (b := buffer q u l L' R')
    (f := buffer s v k L' R') (W := fun x => -(l.length : ℤ) ≤ x ∧ x ≤ 0)
    he hw (by omega) home rfl (buffer_inside q u l L' R' L R) rfl
    (by simpa only [hlen] using buffer_inside s v k L' R' U V)
    (buffer_outside q s u v l k L' R' hlen)
  refine ⟨ListBlank.ext ?_, ListBlank.ext ?_, hr, hp, hs, hh⟩
  · intro i
    have h := hfix (.negSucc (i + l.length)) (by omega)
    change (ListBlank.append k U).nth (i + l.length) =
      (ListBlank.append l L).nth (i + l.length) at h
    rwa [append_outside k U _ (by omega), append_outside l L _ (by omega),
      hlen, Nat.add_sub_cancel] at h
  · intro i
    exact hfix ((i + 1 : ℕ) : ℤ) (by omega)

end LocalTape

#print axioms LocalTape.local_run
#print axioms LocalTape.local_prefix
#print axioms LocalTape.local_halt
#print axioms LocalTape.replay
#print axioms LocalTape.return_home
#print axioms LocalTape.left_return
#print axioms LocalTape.buffer_return
