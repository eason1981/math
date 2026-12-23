import LocalTape
import RateSqrtTwelve
import AgainstV1
import ECSolve.TraceCRTTape
import ECSolve.TraceCRTRelabel
import ECSolve.Specification

/-!
# Two-Zone Single-Tape Turing Machine Compiler (Section 10.4, Lemma 10.4)

This module formalizes a concrete, reusable **Two-Zone Single-Tape TM0 Compiler**
bridging `StackVM` computations with local subroutine calls to Mathlib `TM0.Machine`
and the `√12` rate specification in `ECSolve.Specification` and `RateSqrtTwelve`.

## Structure
- **Section 1 (LocalTape helpers, offset tracking, mirroring, and sub-machine lifting):**
  Compositional run/position lemmas (`position_add`, `OffsetRun`, `right_return`),
  left-right tape mirroring (`mirrorMachine`, `mirrorTape`), and sub-machine lifting
  (`embedRun`).
- **Part A (Space-bounded `SingleTape` and Zero-Drift `InPlace` simulation):**
  - `SpaceExecutes` / `SpaceRuns` tracking explicit width `W` at every intermediate store.
  - Direct upgrade of `BinaryPT.SingleTape.simulate_executes`: `SingleTape.machine m`
    simulates `SpaceRuns m s t n W` in `≤ n * (6 + 3 * W)` TM0 steps.
  - Zero-drift `InPlace.machine m`: extends `Column` with a single temporary marker
    symbol (`Sym.mark`) and shifts the output left by 2 during rewind, simulating
    `SpaceRuns m s t n W` in `≤ n * (8 + 4 * W)` TM0 steps while keeping the head
    position strictly in `[0, W + 2]` and returning to position `0` after every step
    (never touching `x < 0`).
- **Part B (Mirrored Left-Zone `SingleTape` Machine):**
  `LeftZone.machine inner := mirrorMachine (InPlace.machine inner)` runs strictly on
  addresses `-(S₀ + 2) ≤ x ≤ 0` and uses `LocalTape.left_return` to preserve an
  arbitrary right half-tape `R` completely untouched in `≤ L₀ * (8 + 4 * S₀)` steps.
- **Part C (Two-Zone `StackVM` with Local Calls → Numbered `TM0.Machine`):**
  `TwoZone.System` pairs an outer machine on the right half-tape (`x ≥ 0`, width `≤ S`)
  with a fixed `inner : StackVM.Machine` on the left half-tape (`x ≤ -1`, width `≤ S₀`).
  `TwoZone.compile` produces one fixed `M : TM0.Machine (Fin (a+3)) (Fin (s+1))`
  satisfying `ECSolve.Specification.halts M w v (24 * ((G + N₀ + 1) * (1 + S + S₀) + N₀ * (L₀ + 1) * (1 + S₀)))`.
- **Part D (Bridge to `SqrtTwelveRate.Schedule` and `ECSolve.Specification.rate`):**
  Combines `TwoZone.compile` with `SqrtTwelveRate.exact_clock` and `SqrtTwelveInterface.rate_at_v1`
  to yield `ECSolve.Specification.rate`, `SearchAt √12`, and `OrderAndSearchAt √12`.
-/

namespace Sqrt12.TwoZoneTape

open Turing ECSolve.TraceCRT.BinaryPT ECSolve.TraceCRT.BinaryPT.StackVM
open ECSolve.TraceCRT.BinaryPT.SingleTape

/-! ## Section 1: Generic `LocalTape` Helpers, Mirroring, and Sub-Machine Lifting -/

section LocalHelpers

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

theorem run_zero (M : TM0.Machine Γ Λ) (a : TM0.Cfg Γ Λ) :
    LocalTape.run M a 0 = some a := rfl

theorem run_one (M : TM0.Machine Γ Λ) (a : TM0.Cfg Γ Λ) :
    LocalTape.run M a 1 = TM0.step M a := rfl

theorem run_add (M : TM0.Machine Γ Λ) (a : TM0.Cfg Γ Λ) (i j : ℕ) :
    LocalTape.run M a (i + j) = (LocalTape.run M a i).bind (fun c => LocalTape.run M c j) := by
  unfold LocalTape.run
  rw [Nat.add_comm, Function.iterate_add_apply]
  cases ((fun c : Option (TM0.Cfg Γ Λ) => c.bind (TM0.step M))^[i] (some a)) with
  | none =>
    simp only [Option.bind_none]
    exact Function.iterate_fixed (by rfl) j
  | some c =>
    rfl

theorem run_trans {M : TM0.Machine Γ Λ} {a b c : TM0.Cfg Γ Λ} {i j : ℕ}
    (hi : LocalTape.run M a i = some b) (hj : LocalTape.run M b j = some c) :
    LocalTape.run M a (i + j) = some c := by
  rw [run_add, hi, Option.bind_some, hj]

omit [Inhabited Γ] in
private theorem advance_add (p q : ℤ) (s : TM0.Stmt Γ) :
    LocalTape.advance (p + q) s = p + LocalTape.advance q s := by
  cases s with
  | move d => cases d <;> simp only [LocalTape.advance] <;> omega
  | write _ => simp only [LocalTape.advance]

private theorem next_add (M : TM0.Machine Γ Λ) (c : TM0.Cfg Γ Λ) (p q : ℤ) :
    LocalTape.next M c (p + q) = p + LocalTape.next M c q := by
  unfold LocalTape.next
  cases M c.q c.Tape.head with
  | none => rfl
  | some v => exact advance_add p q v.2

theorem position_add {M : TM0.Machine Γ Λ} {a b : TM0.Cfg Γ Λ} {i : ℕ}
    (hi : LocalTape.run M a i = some b) (k : ℕ) :
    LocalTape.position M a (i + k) = LocalTape.position M a i + LocalTape.position M b k := by
  induction k with
  | zero => simp [LocalTape.position]
  | succ k ih =>
    rw [← Nat.add_assoc, LocalTape.position, LocalTape.position, run_add, hi, Option.bind_some]
    cases hc : LocalTape.run M b k with
    | none => exact ih
    | some c => dsimp only; rw [ih, next_add]

/-- A computation of exact length `n` from `a` to `b` whose net head displacement
is `Δ` and whose head stays within `[lo, hi]` at all times `0, ..., n`. -/
structure OffsetRun (M : TM0.Machine Γ Λ) (a b : TM0.Cfg Γ Λ) (n : ℕ) (Δ lo hi : ℤ) : Prop where
  run : LocalTape.run M a n = some b
  pos_end : LocalTape.position M a n = Δ
  bounds : ∀ i ≤ n, lo ≤ LocalTape.position M a i ∧ LocalTape.position M a i ≤ hi

namespace OffsetRun

variable {M : TM0.Machine Γ Λ} {a b c : TM0.Cfg Γ Λ}

theorem refl (a : TM0.Cfg Γ Λ) : OffsetRun M a a 0 0 0 0 :=
  ⟨rfl, rfl, fun i hi => by
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact ⟨le_rfl, le_rfl⟩⟩

theorem weaken {n : ℕ} {Δ lo hi lo' hi' : ℤ}
    (h : OffsetRun M a b n Δ lo hi) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    OffsetRun M a b n Δ lo' hi' :=
  ⟨h.run, h.pos_end, fun i hi_le => ⟨hlo.trans (h.bounds i hi_le).1, (h.bounds i hi_le).2.trans hhi⟩⟩

theorem trans {m n : ℕ} {Δ₁ Δ₂ lo₁ hi₁ lo₂ hi₂ : ℤ}
    (h₁ : OffsetRun M a b m Δ₁ lo₁ hi₁) (h₂ : OffsetRun M b c n Δ₂ lo₂ hi₂) :
    OffsetRun M a c (m + n) (Δ₁ + Δ₂) (min lo₁ (Δ₁ + lo₂)) (max hi₁ (Δ₁ + hi₂)) := by
  refine ⟨run_trans h₁.run h₂.run, ?_, ?_⟩
  · rw [position_add h₁.run, h₁.pos_end, h₂.pos_end]
  · intro i hi
    by_cases him : i ≤ m
    · obtain ⟨hl, hr⟩ := h₁.bounds i him
      exact ⟨(min_le_left _ _).trans hl, hr.trans (le_max_left _ _)⟩
    · have hm : m ≤ i := by omega
      have hsub : i = m + (i - m) := by omega
      rw [hsub, position_add h₁.run, h₁.pos_end]
      obtain ⟨hl, hr⟩ := h₂.bounds (i - m) (by omega)
      exact ⟨(min_le_right _ _).trans (by omega), (by omega : Δ₁ + LocalTape.position M b (i - m) ≤ Δ₁ + hi₂).trans (le_max_right _ _)⟩

theorem trans_zero {m n : ℕ} {lo hi : ℤ}
    (h₁ : OffsetRun M a b m 0 lo hi) (h₂ : OffsetRun M b c n 0 lo hi) :
    OffsetRun M a c (m + n) 0 lo hi := by
  have h := h₁.trans h₂
  simpa only [Int.zero_add, min_self, max_self, show (1:ℕ)+1 = 2 from rfl, show max (0:ℤ) 1 = 1 from by norm_num] using h

private def actTape (T : Tape Γ) : TM0.Stmt Γ → Tape Γ
  | .move dir => T.move dir
  | .write u => T.write u

theorem single_stmt {q : Λ} {s : TM0.Stmt Γ}
    (h : M a.q a.Tape.head = some (q, s)) :
    let d := LocalTape.advance 0 s
    OffsetRun M a ⟨q, actTape a.Tape s⟩ 1 d (min 0 d) (max 0 d) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [run_one, TM0.step, h]
    cases s <;> rfl
  · simp only [LocalTape.position, run_zero, LocalTape.next, h]
  · intro i hi
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
    · simp only [LocalTape.position]
      exact ⟨min_le_left _ _, le_max_left _ _⟩
    · simp only [LocalTape.position, run_zero, LocalTape.next, h]
      exact ⟨min_le_right _ _, le_max_right _ _⟩

theorem single_write {q : Λ} {u : Γ}
    (h : M a.q a.Tape.head = some (q, .write u)) :
    OffsetRun M a ⟨q, a.Tape.write u⟩ 1 0 0 0 := by
  simpa only [actTape, LocalTape.advance, min_self, max_self] using single_stmt h

theorem single_right {q : Λ}
    (h : M a.q a.Tape.head = some (q, .move .right)) :
    OffsetRun M a ⟨q, a.Tape.move .right⟩ 1 1 0 1 := by
  have hs := single_stmt h
  simpa only [actTape, LocalTape.advance, show (0:ℤ)+1 = 1 from by norm_num, show min (0:ℤ) 1 = 0 from by norm_num, show max (0:ℤ) 1 = 1 from by norm_num] using hs

theorem single_left {q : Λ}
    (h : M a.q a.Tape.head = some (q, .move .left)) :
    OffsetRun M a ⟨q, a.Tape.move .left⟩ 1 (-1) (-1) 0 := by
  have hs := single_stmt h
  simpa only [actTape, LocalTape.advance, show (0:ℤ)-1 = -1 from by norm_num, show min (0:ℤ) (-1) = -1 from by norm_num, show max (0:ℤ) (-1) = 0 from by norm_num] using hs

end OffsetRun

/-- Replace the strict left half while retaining cell 0 and the entire right half. -/
def withLeft (c : TM0.Cfg Γ Λ) (l : ListBlank Γ) : TM0.Cfg Γ Λ :=
  { c with Tape := { c.Tape with left := l } }

omit [Inhabited Λ] in
private theorem withLeft_right (c : TM0.Cfg Γ Λ) (l : ListBlank Γ) (x : ℤ) (hx : 0 ≤ x) :
    (withLeft c l).Tape.nth x = c.Tape.nth x := by
  match x with
  | .ofNat 0 => rfl
  | .ofNat (_ + 1) => rfl
  | .negSucc _ => omega

/-- Right-half mirror of `LocalTape.left_return`: a computation staying on `x ≥ 0`
and returning to `0` preserves an arbitrary strict left half-tape `l` untouched. -/
theorem right_return {M : TM0.Machine Γ Λ} {a e : TM0.Cfg Γ Λ} {n : ℕ}
    (he : LocalTape.run M a n = some e)
    (hw : ∀ i < n, 0 ≤ LocalTape.position M a i)
    (home : LocalTape.position M a n = 0)
    (l : ListBlank Γ) :
    e.Tape.left = a.Tape.left ∧
      LocalTape.run M (withLeft a l) n = some (withLeft e l) ∧
      LocalTape.position M (withLeft a l) n = 0 ∧
      (∀ i ≤ n, LocalTape.position M (withLeft a l) i = LocalTape.position M a i) ∧
      (TM0.step M (withLeft e l) = none ↔ TM0.step M e = none) := by
  have hout (x : ℤ) (hx : ¬ 0 ≤ x) :
      (withLeft e l).Tape.nth x = (withLeft a l).Tape.nth x := by
    match x with
    | .ofNat n => exact False.elim (hx (Int.natCast_nonneg n))
    | .negSucc _ => rfl
  obtain ⟨hr, hp, hs, hfix, hh⟩ := LocalTape.return_home
    (b := withLeft a l) (f := withLeft e l) (W := fun x => 0 ≤ x)
    he hw (le_refl 0) home rfl (withLeft_right a l) rfl (withLeft_right e l) hout
  exact ⟨ListBlank.ext (fun i => hfix (.negSucc i) (by omega)), hr, hp, hs, hh⟩

/-! ### Left-Right Mirroring -/

/-- Swap left and right moves in a TM0 statement. -/
def mirrorStmt : TM0.Stmt Γ → TM0.Stmt Γ
  | .move .left  => .move .right
  | .move .right => .move .left
  | .write u     => .write u

/-- Swap left and right moves in every transition of a TM0 machine. -/
def mirrorMachine (M : TM0.Machine Γ Λ) : TM0.Machine Γ Λ :=
  fun q u => (M q u).map fun p => (p.1, mirrorStmt p.2)

/-- Reflect a tape across cell 0. -/
def mirrorTape (T : Tape Γ) : Tape Γ :=
  ⟨T.head, T.right, T.left⟩

/-- Reflect a configuration across cell 0. -/
def mirrorCfg (c : TM0.Cfg Γ Λ) : TM0.Cfg Γ Λ :=
  ⟨c.q, mirrorTape c.Tape⟩

omit [Inhabited Λ] in
private theorem mirrorTape_move_left (T : Tape Γ) :
    mirrorTape (T.move .left) = (mirrorTape T).move .right := by
  cases T; rfl

omit [Inhabited Λ] in
private theorem mirrorTape_move_right (T : Tape Γ) :
    mirrorTape (T.move .right) = (mirrorTape T).move .left := by
  cases T; rfl

omit [Inhabited Λ] in
private theorem mirrorTape_write (T : Tape Γ) (u : Γ) :
    mirrorTape (T.write u) = (mirrorTape T).write u := by
  cases T; rfl

theorem step_mirror (M : TM0.Machine Γ Λ) (c : TM0.Cfg Γ Λ) :
    TM0.step (mirrorMachine M) (mirrorCfg c) = (TM0.step M c).map mirrorCfg := by
  rcases c with ⟨q0, T⟩
  unfold TM0.step mirrorMachine mirrorCfg
  dsimp only
  change Option.map _ ((M q0 T.head).map _) = Option.map _ (Option.map _ (M q0 T.head))
  cases h : M q0 T.head with
  | none => rfl
  | some p =>
    rcases p with ⟨q, s⟩
    cases s with
    | move d =>
      cases d
      · simp [mirrorStmt, mirrorTape_move_left]
      · simp [mirrorStmt, mirrorTape_move_right]
    | write u =>
      simp [mirrorStmt, mirrorTape_write]

theorem run_mirror (M : TM0.Machine Γ Λ) (a : TM0.Cfg Γ Λ) (n : ℕ) :
    LocalTape.run (mirrorMachine M) (mirrorCfg a) n = (LocalTape.run M a n).map mirrorCfg := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [LocalTape.run_succ, LocalTape.run_succ, ih]
    cases LocalTape.run M a n with
    | none => rfl
    | some c => exact step_mirror M c

omit [Inhabited Γ] in
private theorem advance_mirror (p : ℤ) (s : TM0.Stmt Γ) :
    LocalTape.advance (-p) (mirrorStmt s) = -LocalTape.advance p s := by
  cases s with
  | move d => cases d <;> simp only [mirrorStmt, LocalTape.advance] <;> omega
  | write _ => simp only [mirrorStmt, LocalTape.advance]

private theorem next_mirror (M : TM0.Machine Γ Λ) (c : TM0.Cfg Γ Λ) (p : ℤ) :
    LocalTape.next (mirrorMachine M) (mirrorCfg c) (-p) = -LocalTape.next M c p := by
  rcases c with ⟨q0, T⟩
  unfold LocalTape.next mirrorMachine mirrorCfg
  dsimp only
  change (match (M q0 T.head).map (fun p => (p.1, mirrorStmt p.2)) with
    | none => -p | some (_, s) => LocalTape.advance (-p) s) = _
  cases h : M q0 T.head with
  | none => rfl
  | some v => exact advance_mirror p v.2

theorem position_mirror (M : TM0.Machine Γ Λ) (a : TM0.Cfg Γ Λ) (i : ℕ) :
    LocalTape.position (mirrorMachine M) (mirrorCfg a) i = -LocalTape.position M a i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [LocalTape.position, LocalTape.position, run_mirror, ih]
    cases LocalTape.run M a i with
    | none => rfl
    | some c => exact next_mirror M c _

theorem OffsetRun.mirror {M : TM0.Machine Γ Λ} {a b : TM0.Cfg Γ Λ} {n : ℕ} {Δ lo hi : ℤ}
    (h : OffsetRun M a b n Δ lo hi) :
    OffsetRun (mirrorMachine M) (mirrorCfg a) (mirrorCfg b) n (-Δ) (-hi) (-lo) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [run_mirror, h.run, Option.map_some]
  · rw [position_mirror, h.pos_end]
  · intro i hi_le
    rw [position_mirror]
    obtain ⟨hl, hr⟩ := h.bounds i hi_le
    omega

/-! ### Sub-Machine Lifting -/

theorem embed_run {Λ₁ Λ₂ : Type*} [Inhabited Λ₁] [Inhabited Λ₂]
    {M₁ : TM0.Machine Γ Λ₁} {M₂ : TM0.Machine Γ Λ₂}
    (lift : Λ₁ → Λ₂)
    (hsim : ∀ q u q' s, M₁ q u = some (q', s) → M₂ (lift q) u = some (lift q', s))
    {a b : TM0.Cfg Γ Λ₁} {n : ℕ}
    (h : LocalTape.run M₁ a n = some b) :
    LocalTape.run M₂ ⟨lift a.q, a.Tape⟩ n = some ⟨lift b.q, b.Tape⟩ ∧
      ∀ i ≤ n, LocalTape.position M₂ ⟨lift a.q, a.Tape⟩ i = LocalTape.position M₁ a i := by
  induction n generalizing b with
  | zero =>
    obtain rfl := Option.some.inj h
    exact ⟨rfl, fun i hi => by obtain rfl := Nat.eq_zero_of_le_zero hi; rfl⟩
  | succ n ih =>
    rw [LocalTape.run_succ] at h
    cases hc : LocalTape.run M₁ a n with
    | none => simp [hc] at h
    | some c =>
      rw [hc, Option.bind_some] at h
      obtain ⟨hrun, hpos⟩ := ih hc
      unfold TM0.step at h
      obtain ⟨⟨q', s⟩, hstep, rfl⟩ := Option.map_eq_some_iff.mp h
      have hstep₂ := hsim c.q c.Tape.head q' s hstep
      refine ⟨?_, ?_⟩
      · rw [LocalTape.run_succ, hrun, Option.bind_some, TM0.step, hstep₂]
        cases s <;> rfl
      · intro i hi
        by_cases hin : i ≤ n
        · exact hpos i hin
        · have hi' : i = n + 1 := by omega
          subst hi'
          simp only [LocalTape.position, hrun, hc, hpos n le_rfl, LocalTape.next, hstep, hstep₂]

end LocalHelpers

/-! ## Part A: Space-Bounded `StackVM` Execution & Zero-Drift `InPlace` Simulation -/

/-- Space-bounded execution of a `StackVM.Machine`: every intermediate store
(including the initial and final store) has `width ≤ W`. -/
inductive SpaceExecutes (m : StackVM.Machine) (W : ℕ) :
    m.State → Store → ℕ → Prop where
  | done (s : Store) (n : ℕ) (hw : width s ≤ W) :
      SpaceExecutes m W (none, s) s n
  | next {q : m.Q} {s t : Store} {n : ℕ}
      (hw : width s ≤ W)
      (h : SpaceExecutes m W (m.step (some q, s)) t n) :
      SpaceExecutes m W (some q, s) t (n + 1)

/-- Space-bounded full run from initial store `s` to final store `t` in `≤ n` steps
and space `≤ W`. -/
def SpaceRuns (m : StackVM.Machine) (s t : Store) (n W : ℕ) : Prop :=
  SpaceExecutes m W (some m.start, s) t n

theorem SpaceExecutes.width_start {m : StackVM.Machine} {W n : ℕ} {c : m.State} {t : Store}
    (h : SpaceExecutes m W c t n) : width c.2 ≤ W := by
  cases h with
  | done _ _ hw => exact hw
  | next hw _ => exact hw

theorem SpaceExecutes.toExecutes {m : StackVM.Machine} {W n : ℕ} {c : m.State} {t : Store}
    (h : SpaceExecutes m W c t n) : m.Executes c t n := by
  induction h with
  | done s n _ => exact .done s n
  | next _ _ ih => exact .next ih

theorem SpaceExecutes.mono_space {m : StackVM.Machine} {W W' n : ℕ} {c : m.State} {t : Store}
    (h : SpaceExecutes m W c t n) (hW : W ≤ W') : SpaceExecutes m W' c t n := by
  induction h with
  | done s n hw => exact .done s n (hw.trans hW)
  | next hw _ ih => exact .next (hw.trans hW) ih

theorem SpaceExecutes.mono_time {m : StackVM.Machine} {W n n' : ℕ} {c : m.State} {t : Store}
    (h : SpaceExecutes m W c t n) (hn : n ≤ n') : SpaceExecutes m W c t n' := by
  induction h generalizing n' with
  | done s _ hw => exact .done s n' hw
  | next hw _ ih =>
    cases n' with
    | zero => omega
    | succ n' => exact .next hw (ih (by omega))

theorem SpaceRuns.mono {m : StackVM.Machine} {s t : Store} {n n' W W' : ℕ}
    (h : SpaceRuns m s t n W) (hn : n ≤ n') (hW : W ≤ W') : SpaceRuns m s t n' W' :=
  (h.mono_time hn).mono_space hW

/-- Direct space-bounded upgrade of `BinaryPT.SingleTape.simulate_executes`:
`SingleTape.machine m` simulates any space-`W`, time-`n` execution in
`≤ n * (6 + 3 * W)` TM0 steps (replacing the quadratic `3 * n * (width + n + 3)` bound). -/
theorem simulate_space_executes {m : StackVM.Machine} {W n : ℕ} {c : m.State} {t : Store}
    (h : SpaceExecutes m W c t n) :
    ∃ j ≤ n * (6 + 3 * W),
      SingleTape.Steps m j ⟨.ready c.1, Tape.mk₁ (columns c.2)⟩
        ⟨.ready none, Tape.mk₁ (columns t)⟩ := by
  induction h with
  | done s _ _ => exact ⟨0, Nat.zero_le _, .refl⟩
  | @next q s t n _ hnext ih =>
    obtain ⟨j, hj, hr⟩ := ih
    have hw' : width (m.step (some q, s)).2 ≤ W := hnext.width_start
    refine ⟨6 + 3 * width (m.step (some q, s)).2 + j, ?_, (simulate_step m q s).trans hr⟩
    calc
      6 + 3 * width (m.step (some q, s)).2 + j
          ≤ 6 + 3 * W + n * (6 + 3 * W) := by omega
      _ = (n + 1) * (6 + 3 * W) := by ring

theorem simulate_space {m : StackVM.Machine} {x y : Word} {n W : ℕ}
    (h : SpaceRuns m (io x []) (io y []) n W) :
    ∃ j ≤ n * (6 + 3 * W),
      SingleTape.Steps m j (TM0.init (x.map embed)) ⟨.ready none, Tape.mk₁ (y.map embed)⟩ ∧
      TM0.step (SingleTape.machine m) ⟨.ready none, Tape.mk₁ (y.map embed)⟩ = none := by
  obtain ⟨j, hj, hr⟩ := simulate_space_executes h
  simp only [columns_io] at hr
  exact ⟨j, hj, hr, halt_step _ _⟩

/-! ### Zero-Drift (In-Place) Single-Tape Simulator

`BinaryPT.SingleTape.machine` shifts the active tape two cells to the right on every
stack transition (so after `n` steps the head sits at address `2 * n`).
Below we add a single temporary origin marker `Sym.mark` and shift the output left by
2 cells during the return sweep. Every stack transition starts at address `0`, stays
strictly inside `[0, W + 2]`, erases `Sym.mark`, and ends at exact address `0`
without ever reading any cell `x < 0`.
-/

namespace InPlace

/-- Tape alphabet extending `Column` with one temporary boundary marker. -/
inductive Sym where
  | col (c : Column)
  | mark
  deriving DecidableEq, Fintype

instance : Inhabited Sym := ⟨.col default⟩

def Sym.toCol : Sym → Column
  | .col c => c
  | .mark  => default

def embedSym (b : Bool) : Sym := .col (SingleTape.embed b)

theorem embedSym_injective : Function.Injective embedSym := by
  intro a b h
  exact embed_injective (Sym.col.inj h)

@[simp] theorem embedSym_ne_default (b : Bool) : embedSym b ≠ default := by
  intro h
  exact embed_ne_default b (Sym.col.inj h)

def storeList (s : Store) : List Sym :=
  (columns s).map .col

@[simp] theorem storeList_io (bs : Word) : storeList (io bs []) = bs.map embedSym := by
  simp [storeList, embedSym, columns_io]

@[simp] theorem storeList_empty : storeList (io [] []) = [] := by
  simp [storeList]

/-- Finite control for the zero-drift in-place single-tape simulator. -/
inductive Phase (Q : Type) where
  | ready (q : Option Q)
  | toSecond (q : Q) (c : Column)
  | second (q : Q) (c : Column)
  | forward (q : Option Q) (a : Action) (w : Window)
  | sweep (q : Option Q) (a : Action) (w : Window)
  | shift (q : Option Q) (b1 b2 : Option Column)
  | shiftMove (q : Option Q) (b1 b2 : Option Column)
  deriving Fintype

abbrev Control (m : StackVM.Machine) := Phase m.Q

instance (m : StackVM.Machine) : Inhabited (Control m) := ⟨.ready (some m.start)⟩

instance (m : StackVM.Machine) : Finite (Control m) := by
  let _ := Fintype.ofFinite m.Q
  exact Fintype.finite (inferInstance : Fintype (Phase m.Q))

/-- Transition table for the zero-drift single-tape simulation of `m`. -/
def machine (m : StackVM.Machine) : TM0.Machine Sym (Control m)
  | .ready none, _ => none
  | .ready (some q), u => some (.toSecond q u.toCol, .write .mark)
  | .toSecond q c, _ => some (.second q c, .move .right)
  | .second q c, u =>
      let d := u.toCol
      let v := m.trans q (view c d)
      some (.forward v.1 v.2 (initial c d), .write default)
  | .forward q a w, _ => some (.sweep q a w, .move .right)
  | .sweep q a w, u =>
      let c := u.toCol
      if emit a w c = default then some (.shift q none none, .move .left)
      else some (.forward q a (advance w c), .write (.col (emit a w c)))
  | .shift q _ b2, .mark =>
      some (.ready q, .write (.col (b2.getD default)))
  | .shift q b1 b2, .col c =>
      let next1 := if c = default then none else some c
      some (.shiftMove q next1 b1, .write (.col (b2.getD default)))
  | .shiftMove q b1 b2, _ =>
      some (.shift q b1 b2, .move .left)

theorem halt_step (m : StackVM.Machine) (T : Tape Sym) :
    TM0.step (machine m) ⟨.ready none, T⟩ = none := rfl

private def unread (xs : List Sym) (i : ℕ) : ListBlank Sym :=
  ListBlank.mk (xs.drop i)

private def written (ys : List Column) (i : ℕ) : ListBlank Sym :=
  ListBlank.mk (((ys.take i).map .col).reverse ++ [default, .mark])

private theorem unread_head (xs : List Sym) (i : ℕ) :
    (unread xs i).head = xs.getD i default := by
  rw [unread, ListBlank.head_mk, List.getD_eq_getElem?_getD, ← List.head?_drop]
  cases xs.drop i <;> rfl

private theorem unread_tail (xs : List Sym) (i : ℕ) :
    (unread xs i).tail = unread xs (i + 1) := by
  rw [unread, unread, ListBlank.tail_mk, List.tail_drop]

private theorem unread_end {xs : List Sym} {i : ℕ} (h : xs.length ≤ i) :
    unread xs i = default := by
  rw [unread, List.drop_eq_nil_of_le h]
  rfl

private theorem getD_storeList (s : Store) (i : ℕ) :
    (storeList s).getD i default = .col (column s i) := by
  rw [storeList, List.getD_eq_getElem?_getD, List.getElem?_map, ← getD_columns,
    List.getD_eq_getElem?_getD]
  cases (columns s)[i]? <;> rfl

private theorem written_cons {ys : List Column} {i : ℕ} (h : i < ys.length) :
    (written ys i).cons (.col (ys.getD i default)) = written ys (i + 1) := by
  rw [written, written, ListBlank.cons_mk, List.getD_eq_getElem _ _ h,
    List.take_succ_eq_append_getElem h, List.map_append, List.map_singleton,
    List.reverse_append, List.reverse_singleton, List.singleton_append]
  rfl

private theorem written_end {ys : List Column} {i : ℕ} (h : ys.length ≤ i) :
    written ys i = ListBlank.mk ((ys.map .col).reverse ++ [default, .mark]) := by
  rw [written, List.take_of_length_le h]

private theorem write_right (m : StackVM.Machine) (p q r : Control m) (x : Sym)
    (L R : ListBlank Sym) (hw : machine m p R.head = some (q, .write x))
    (hr : machine m q x = some (r, .move .right)) :
    OffsetRun (machine m) ⟨p, Tape.mk' L R⟩ ⟨r, Tape.mk' (L.cons x) R.tail⟩ 2 1 0 1 := by
  have h₁ : OffsetRun (machine m) ⟨p, Tape.mk' L R⟩ ⟨q, (Tape.mk' L R).write x⟩ 1 0 0 0 :=
    OffsetRun.single_write (by simpa only [Tape.mk'_head] using hw)
  have h₂ : OffsetRun (machine m) ⟨q, (Tape.mk' L R).write x⟩
      ⟨r, Tape.mk' (L.cons x) R.tail⟩ 1 1 0 1 :=
    OffsetRun.single_right (M := machine m) (a := ⟨q, (Tape.mk' L R).write x⟩) (q := r) hr
  have h := h₁.trans h₂
  simpa only [Int.zero_add, min_self, max_self, show (1:ℕ)+1 = 2 from rfl, show max (0:ℤ) 1 = 1 from by norm_num] using h

private def scanCfg (m : StackVM.Machine) (q : Option m.Q) (s : Store) (a : Action) (i : ℕ) :
    TM0.Cfg Sym (Control m) :=
  ⟨.sweep q a (window s i),
    Tape.mk' (written (columns (perform s a)) i) (unread (storeList s) (i + 2))⟩

private theorem begin_scan (m : StackVM.Machine) (q : m.Q) (s : Store) :
    OffsetRun (machine m)
      ⟨.ready (some q), Tape.mk₁ (storeList s)⟩
      (scanCfg m (m.trans q (observe s)).1 s (m.trans q (observe s)).2 0)
      4 2 0 2 := by
  let R := unread (storeList s) 0
  let L0 : ListBlank Sym := default
  have hR0 : R.head = .col (column s 0) := by
    simpa only [R, unread_head] using getD_storeList s 0
  have hR1 : R.tail.head = .col (column s 1) := by
    simpa only [R, unread_tail, unread_head] using getD_storeList s 1
  let v := m.trans q (observe s)
  let w := initial (column s 0) (column s 1)
  have h₁ : OffsetRun (machine m)
      ⟨.ready (some q), Tape.mk' L0 R⟩
      ⟨.second q (column s 0), Tape.mk' (L0.cons .mark) R.tail⟩ 2 1 0 1 := by
    refine write_right m _ (.toSecond q (column s 0)) _ .mark L0 R ?_ rfl
    rw [hR0]; rfl
  have h₂ : OffsetRun (machine m)
      ⟨.second q (column s 0), Tape.mk' (L0.cons .mark) R.tail⟩
      ⟨.sweep v.1 v.2 w, Tape.mk' ((L0.cons .mark).cons default) R.tail.tail⟩ 2 1 0 1 := by
    refine write_right m _ (.forward v.1 v.2 w) _ default (L0.cons .mark) R.tail ?_ rfl
    rw [hR1]; simp [machine, Sym.toCol, view_column, v, w]
  have h := h₁.trans h₂
  have hmark : (L0.cons .mark).cons default =
      written (columns (perform s v.2)) 0 := rfl
  have htail : R.tail.tail = unread (storeList s) (0 + 2) := by
    simp only [R, unread_tail]
  have hmk₁ : Tape.mk' L0 R = Tape.mk₁ (storeList s) := rfl
  rw [hmark, htail, hmk₁] at h
  exact h.weaken (by omega) (by omega)

private theorem advance_scan (m : StackVM.Machine) (q : Option m.Q) (s : Store) (a : Action)
    (i : ℕ) (hi : i < width (perform s a)) :
    OffsetRun (machine m) (scanCfg m q s a i) (scanCfg m q s a (i + 1)) 2 1 0 1 := by
  have hhead : (unread (storeList s) (i + 2)).head = .col (column s (i + 2)) := by
    rw [unread_head, getD_storeList]
  have hn : emit a (window s i) (column s (i + 2)) ≠ default := by
    rw [emit_window]
    exact (column_ne_default_iff _ _).mpr hi
  have hw : i < (columns (perform s a)).length := by
    rw [length_columns]; exact hi
  have h := write_right m (.sweep q a (window s i))
    (.forward q a (advance (window s i) (column s (i + 2))))
    (.sweep q a (advance (window s i) (column s (i + 2))))
    (.col (emit a (window s i) (column s (i + 2))))
    (written (columns (perform s a)) i) (unread (storeList s) (i + 2))
    (by rw [hhead, machine]; simp only [Sym.toCol, hn, if_false]) rfl
  rw [← window_succ, emit_window, unread_tail, ← getD_columns (perform s a) i,
    written_cons hw] at h
  exact h

private theorem scan_steps (m : StackVM.Machine) (q : Option m.Q) (s : Store) (a : Action)
    (i : ℕ) (hi : i ≤ width (perform s a)) :
    OffsetRun (machine m) (scanCfg m q s a 0) (scanCfg m q s a i) (2 * i) (i : ℤ) 0 (i : ℤ) := by
  induction i with
  | zero => exact OffsetRun.refl _
  | succ i ih =>
    have h₁ := ih (Nat.le_of_succ_le hi)
    have h₂ := advance_scan m q s a i hi
    have h := h₁.trans h₂
    have h2 : 2 * i + 2 = 2 * (i + 1) := by omega
    rw [h2] at h
    exact (by simpa only [Nat.cast_add, Nat.cast_one] using h.weaken (by omega) (by omega))

private def optCons (o : Option Column) (Z : ListBlank Sym) : ListBlank Sym :=
  Z.cons (.col (o.getD default))

private theorem optCons_none_default : optCons none default = default :=
  ListBlank.cons_head_tail default

private def shiftInv (xs : List Column) (b1 b2 : Option Column) (Z : ListBlank Sym) : ListBlank Sym :=
  ListBlank.append ((xs.reverse).map .col) (optCons b1 (optCons b2 Z))

private theorem shift_loop (m : StackVM.Machine) (q : Option m.Q)
    (xs : List Column) (hne : ∀ c ∈ xs, c ≠ default)
    (b1 b2 : Option Column) (Z : ListBlank Sym) :
    ∃ b1' b2' Z',
      optCons b1' (optCons b2' Z') = shiftInv xs b1 b2 Z ∧
      OffsetRun (machine m)
        ⟨.shift q b1 b2,
          (Tape.mk' (ListBlank.mk (xs.map .col ++ [default, .mark])) Z).move .left⟩
        ⟨.shift q b1' b2',
          (Tape.mk' (ListBlank.mk [default, .mark]) Z').move .left⟩
        (2 * xs.length) (-(xs.length : ℤ)) (-(xs.length : ℤ)) 0 := by
  induction xs generalizing b1 b2 Z with
  | nil =>
    exact ⟨b1, b2, Z, rfl, OffsetRun.refl _⟩
  | cons x xs ih =>
    have hx : x ≠ default := hne x List.mem_cons_self
    have hL : ListBlank.mk ((x :: xs).map Sym.col ++ [default, Sym.mark]) =
        (ListBlank.mk (xs.map Sym.col ++ [default, Sym.mark])).cons (Sym.col x) := rfl
    have hmove : (Tape.mk' (ListBlank.mk ((x :: xs).map .col ++ [default, .mark])) Z).move .left =
        Tape.mk' (ListBlank.mk (xs.map .col ++ [default, .mark])) (Z.cons (.col x)) := by
      rw [hL, Tape.move_left_mk', ListBlank.tail_cons, ListBlank.head_cons]
    have h₁ : OffsetRun (machine m)
        ⟨.shift q b1 b2, Tape.mk' (ListBlank.mk (xs.map .col ++ [default, .mark])) (Z.cons (.col x))⟩
        ⟨.shiftMove q (some x) b1,
          Tape.mk' (ListBlank.mk (xs.map .col ++ [default, .mark])) (optCons b2 Z)⟩
        1 0 0 0 := by
      have hs := OffsetRun.single_write (M := machine m)
        (a := ⟨.shift q b1 b2, Tape.mk' (ListBlank.mk (xs.map .col ++ [default, .mark])) (Z.cons (.col x))⟩)
        (q := .shiftMove q (some x) b1) (u := .col (b2.getD default))
        (by simp [machine, hx])
      have hwr : (Tape.mk' (ListBlank.mk (xs.map .col ++ [default, .mark])) (Z.cons (.col x))).write
          (.col (b2.getD default)) =
          Tape.mk' (ListBlank.mk (xs.map .col ++ [default, .mark])) (optCons b2 Z) := by
        simp [Tape.mk', Tape.write, optCons, ListBlank.head_cons, ListBlank.tail_cons]
      rwa [hwr] at hs
    have h₂ : OffsetRun (machine m)
        ⟨.shiftMove q (some x) b1,
          Tape.mk' (ListBlank.mk (xs.map .col ++ [default, .mark])) (optCons b2 Z)⟩
        ⟨.shift q (some x) b1,
          (Tape.mk' (ListBlank.mk (xs.map .col ++ [default, .mark])) (optCons b2 Z)).move .left⟩
        1 (-1) (-1) 0 :=
      OffsetRun.single_left rfl
    obtain ⟨b1', b2', Z', hinv, hrest⟩ :=
      ih (fun c hc => hne c (List.mem_cons_of_mem _ hc)) (some x) b1 (optCons b2 Z)
    have hstep : OffsetRun (machine m)
        ⟨.shift q b1 b2,
          (Tape.mk' (ListBlank.mk ((x :: xs).map .col ++ [default, .mark])) Z).move .left⟩
        ⟨.shift q b1' b2',
          (Tape.mk' (ListBlank.mk [default, .mark]) Z').move .left⟩
        (2 * (x :: xs).length) (-((x :: xs).length : ℤ)) (-((x :: xs).length : ℤ)) 0 := by
      rw [hmove]
      have hc := (h₁.trans h₂).trans hrest
      have hlen : 1 + 1 + 2 * xs.length = 2 * (x :: xs).length := by simp; omega
      have hΔ : (0 : ℤ) + -1 + -(xs.length : ℤ) = -((x :: xs).length : ℤ) := by simp
      rw [hlen, hΔ] at hc
      exact hc.weaken (by simp) (by omega)
    refine ⟨b1', b2', Z', ?_, hstep⟩
    rw [hinv]
    simp only [shiftInv, List.reverse_cons, List.map_append, List.map_singleton,
      ListBlank.append_assoc]
    rfl

private theorem listBlank_append_default (xs : List Sym) :
    ListBlank.append xs default = ListBlank.mk xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [ListBlank.append, ih, ListBlank.cons_mk]

private theorem end_scan (m : StackVM.Machine) (q : Option m.Q) (s : Store) (a : Action) :
    let w := width (perform s a)
    OffsetRun (machine m)
      (scanCfg m q s a w)
      ⟨.ready q, Tape.mk₁ (storeList (perform s a))⟩
      (2 * w + 4) (-(w + 2 : ℤ)) (-(w + 2 : ℤ)) 0 := by
  intro w
  have hr : width s ≤ w + 2 := width_le_perform s a
  have hcol : column s (w + 2) = default := (column_eq_default_iff s (w + 2)).mpr hr
  have he : emit a (window s w) default = default := by
    calc
      emit a (window s w) default = emit a (window s w) (column s (w + 2)) := by rw [hcol]
      _ = column (perform s a) w := emit_window s a w
      _ = default := (column_eq_default_iff _ _).mpr le_rfl
  have hunread : unread (storeList s) (w + 2) = default := by
    apply unread_end
    simpa only [storeList, List.length_map, length_columns] using hr
  have hwritten : written (columns (perform s a)) w =
      ListBlank.mk (((columns (perform s a)).reverse).map .col ++ [default, .mark]) := by
    rw [written_end (length_columns _).le, List.map_reverse]
  have hstart : OffsetRun (machine m)
      (scanCfg m q s a w)
      ⟨.shift q none none,
        (Tape.mk' (ListBlank.mk (((columns (perform s a)).reverse).map .col ++ [default, .mark])) default).move .left⟩
      1 (-1) (-1) 0 := by
    unfold scanCfg
    rw [hwritten, hunread]
    apply OffsetRun.single_left
    change machine m (.sweep q a (window s w)) (.col default) = _
    simp only [machine, Sym.toCol, he, ite_true]
  obtain ⟨b1', b2', Z', hinv, hloop⟩ := shift_loop m q (columns (perform s a)).reverse
    (fun c hc => mem_columns_ne_default _ c (List.mem_reverse.mp hc)) none none default
  have hlen : (columns (perform s a)).reverse.length = w := by simp [w]
  rw [hlen] at hloop
  -- Cell 1 (reads default, writes b2', moves left to cell 0)
  have hmove1 : (Tape.mk' (ListBlank.mk [default, .mark]) Z').move .left =
      Tape.mk' (ListBlank.mk [.mark]) (Z'.cons default) := by
    have hL : ListBlank.mk ([default, .mark] : List Sym) = (ListBlank.mk [.mark]).cons default := rfl
    rw [hL, Tape.move_left_mk', ListBlank.tail_cons, ListBlank.head_cons]
  have hc1a : OffsetRun (machine m)
      ⟨.shift q b1' b2', Tape.mk' (ListBlank.mk [.mark]) (Z'.cons default)⟩
      ⟨.shiftMove q none b1', Tape.mk' (ListBlank.mk [.mark]) (optCons b2' Z')⟩
      1 0 0 0 := by
    have hs := OffsetRun.single_write (M := machine m)
      (a := ⟨.shift q b1' b2', Tape.mk' (ListBlank.mk [.mark]) (Z'.cons default)⟩)
      (q := .shiftMove q none b1') (u := .col (b2'.getD default))
      (by simp [machine, default])
    have hwr : (Tape.mk' (ListBlank.mk [.mark]) (Z'.cons default)).write (.col (b2'.getD default)) =
        Tape.mk' (ListBlank.mk [.mark]) (optCons b2' Z') := by
      simp [Tape.mk', Tape.write, optCons, ListBlank.head_cons, ListBlank.tail_cons]
    rwa [hwr] at hs
  have hc1b : OffsetRun (machine m)
      ⟨.shiftMove q none b1', Tape.mk' (ListBlank.mk [.mark]) (optCons b2' Z')⟩
      ⟨.shift q none b1', Tape.mk' default ((optCons b2' Z').cons .mark)⟩
      1 (-1) (-1) 0 := by
    have hs := OffsetRun.single_left (M := machine m)
      (a := ⟨.shiftMove q none b1', Tape.mk' (ListBlank.mk [.mark]) (optCons b2' Z')⟩)
      (q := .shift q none b1') rfl
    have hmv : (Tape.mk' (ListBlank.mk [.mark]) (optCons b2' Z')).move .left =
        Tape.mk' default ((optCons b2' Z').cons .mark) := by
      have hL : ListBlank.mk ([.mark] : List Sym) = (default : ListBlank Sym).cons .mark := rfl
      rw [hL, Tape.move_left_mk', ListBlank.tail_cons, ListBlank.head_cons]
    rwa [hmv] at hs
  -- Cell 0 (reads .mark, writes b1', enters .ready q)
  have hc0 : OffsetRun (machine m)
      ⟨.shift q none b1', Tape.mk' default ((optCons b2' Z').cons .mark)⟩
      ⟨.ready q, Tape.mk' default (optCons b1' (optCons b2' Z'))⟩
      1 0 0 0 := by
    have hs := OffsetRun.single_write (M := machine m)
      (a := ⟨.shift q none b1', Tape.mk' default ((optCons b2' Z').cons .mark)⟩)
      (q := .ready q) (u := .col (b1'.getD default))
      (by simp [machine])
    have hwr : (Tape.mk' default ((optCons b2' Z').cons .mark)).write (.col (b1'.getD default)) =
        Tape.mk' default (optCons b1' (optCons b2' Z')) := by
      simp [Tape.mk', Tape.write, optCons, ListBlank.head_cons, ListBlank.tail_cons]
    rwa [hwr] at hs
  have hfinal_tape : optCons b1' (optCons b2' Z') = ListBlank.mk (storeList (perform s a)) := by
    rw [hinv, shiftInv, List.reverse_reverse, optCons_none_default, optCons_none_default]
    exact listBlank_append_default _
  rw [hfinal_tape] at hc0
  rw [hmove1] at hloop
  have hall := (((hstart.trans hloop).trans hc1a).trans hc1b).trans hc0
  have hsteps : 1 + 2 * w + 1 + 1 + 1 = 2 * w + 4 := by omega
  have hΔ : (-1 : ℤ) + -(w : ℤ) + 0 + -1 + 0 = -(w + 2 : ℤ) := by omega
  rw [hsteps, hΔ] at hall
  exact hall.weaken (by omega) (by omega)

/-- One stack transition of `m` is simulated in-place in `8 + 4 * width s'` TM0 steps,
starting and ending at exact address `0`, staying strictly in `[0, width s' + 2]`. -/
theorem simulate_step (m : StackVM.Machine) (q : m.Q) (s : Store) :
    let st := m.step (some q, s)
    let w := width st.2
    OffsetRun (machine m)
      ⟨.ready (some q), Tape.mk₁ (storeList s)⟩
      ⟨.ready st.1, Tape.mk₁ (storeList st.2)⟩
      (8 + 4 * w) 0 0 (w + 2 : ℤ) := by
  intro st w
  let v := m.trans q (observe s)
  have h1 := begin_scan m q s
  have h2 := scan_steps m v.1 s v.2 w le_rfl
  have h3 := end_scan m v.1 s v.2
  have hall := (h1.trans h2).trans h3
  change OffsetRun (machine m) _ _ (4 + 2 * w + (2 * w + 4)) ((2 : ℤ) + (w : ℤ) + -(w + 2 : ℤ))
    (min (min 0 (2 + 0)) (2 + (w : ℤ) + -(w + 2 : ℤ))) (max (max 2 (2 + (w : ℤ))) (2 + (w : ℤ) + 0)) at hall
  have hsteps : 4 + 2 * w + (2 * w + 4) = 8 + 4 * w := by omega
  have hΔ : (2 : ℤ) + (w : ℤ) + -(w + 2 : ℤ) = 0 := by omega
  rw [hsteps, hΔ] at hall
  exact hall.weaken (by omega) (by omega)

/-- Space-bounded multi-step simulation by `InPlace.machine m`:
completes in `≤ n * (8 + 4 * W)` steps, stays strictly in `[0, W + 2]`, and returns to `0`. -/
theorem simulate_space_executes {m : StackVM.Machine} {W n : ℕ} {c : m.State} {t : Store}
    (h : SpaceExecutes m W c t n) :
    ∃ j ≤ n * (8 + 4 * W),
      OffsetRun (machine m)
        ⟨.ready c.1, Tape.mk₁ (storeList c.2)⟩
        ⟨.ready none, Tape.mk₁ (storeList t)⟩
        j 0 0 (W + 2 : ℤ) := by
  induction h with
  | done s _ _ =>
    exact ⟨0, Nat.zero_le _, (OffsetRun.refl _).weaken le_rfl (by omega)⟩
  | @next q s t n _ hnext ih =>
    obtain ⟨j, hj, hr⟩ := ih
    have hw' : width (m.step (some q, s)).2 ≤ W := hnext.width_start
    have hstep := (simulate_step m q s).weaken le_rfl (by omega : (width (m.step (some q, s)).2 + 2 : ℤ) ≤ W + 2)
    refine ⟨8 + 4 * width (m.step (some q, s)).2 + j, ?_, hstep.trans_zero hr⟩
    calc
      8 + 4 * width (m.step (some q, s)).2 + j
          ≤ 8 + 4 * W + n * (8 + 4 * W) := by omega
      _ = (n + 1) * (8 + 4 * W) := by ring

theorem simulate_space {m : StackVM.Machine} {x y : Word} {n W : ℕ}
    (h : SpaceRuns m (io x []) (io y []) n W) :
    ∃ j ≤ n * (8 + 4 * W),
      OffsetRun (machine m)
        ⟨.ready (some m.start), Tape.mk₁ (x.map embedSym)⟩
        ⟨.ready none, Tape.mk₁ (y.map embedSym)⟩
        j 0 0 (W + 2 : ℤ) ∧
      TM0.step (machine m) ⟨.ready none, Tape.mk₁ (y.map embedSym)⟩ = none := by
  obtain ⟨j, hj, hr⟩ := simulate_space_executes h
  simp only [storeList_io] at hr
  exact ⟨j, hj, hr, halt_step _ _⟩

end InPlace

/-! ## Part B: Mirrored Left-Zone `SingleTape` Machine via `LocalTape.left_return` -/

namespace LeftZone

open InPlace

/-- The left-going mirror of `InPlace.machine inner`, running strictly on addresses `≤ 0`. -/
def machine (inner : StackVM.Machine) : TM0.Machine Sym (InPlace.Control inner) :=
  mirrorMachine (InPlace.machine inner)

/-- Running `LeftZone.machine inner` on an arbitrary right half-tape `R` preserves `R`
completely untouched, stays strictly within `[-(S₀ + 2), 0]`, returns to address `0`,
and completes in `≤ L₀ * (8 + 4 * S₀)` TM0 steps. -/
theorem simulate_left_return {inner : StackVM.Machine} {l l' : Store} {L₀ S₀ : ℕ}
    (h : SpaceRuns inner l l' L₀ S₀) (R : ListBlank Sym) :
    ∃ j ≤ L₀ * (8 + 4 * S₀),
      let a : TM0.Cfg Sym (InPlace.Control inner) :=
        ⟨.ready (some inner.start), mirrorTape (Tape.mk₁ (storeList l))⟩
      let e : TM0.Cfg Sym (InPlace.Control inner) :=
        ⟨.ready none, mirrorTape (Tape.mk₁ (storeList l'))⟩
      LocalTape.run (machine inner) (LocalTape.withRight a R) j =
        some (LocalTape.withRight e R) ∧
      LocalTape.position (machine inner) (LocalTape.withRight a R) j = 0 ∧
      (∀ i ≤ j, -(S₀ + 2 : ℤ) ≤ LocalTape.position (machine inner) (LocalTape.withRight a R) i ∧
        LocalTape.position (machine inner) (LocalTape.withRight a R) i ≤ 0) ∧
      TM0.step (machine inner) (LocalTape.withRight e R) = none := by
  obtain ⟨j, hj, hr⟩ := InPlace.simulate_space_executes h
  have hm := hr.mirror
  have hlr := LocalTape.left_return hm.run
    (fun i hi => (hm.bounds i (Nat.le_of_lt hi)).2)
    (by simpa using hm.pos_end) R
  have hstop : TM0.step (machine inner) (mirrorCfg ⟨.ready none, Tape.mk₁ (storeList l')⟩) = none := by
    rw [machine, step_mirror, InPlace.halt_step, Option.map_none]
  refine ⟨j, hj, hlr.2.1, hlr.2.2.1, ?_, hlr.2.2.2.2.mpr hstop⟩
  intro i hi
  have hp := hlr.2.2.2.1 i hi
  change LocalTape.position (machine inner)
      (LocalTape.withRight ⟨.ready (some inner.start), mirrorTape (Tape.mk₁ (storeList l))⟩ R) i =
      LocalTape.position (mirrorMachine (InPlace.machine inner))
        (mirrorCfg ⟨.ready (some inner.start), Tape.mk₁ (storeList l)⟩) i at hp
  rw [hp]
  simpa using hm.bounds i hi

end LeftZone

/-! ## Part C: Two-Zone `StackVM` with Local Calls → Numbered `TM0.Machine` -/

namespace TwoZone

open InPlace

/-- Outer transition: either one simultaneous stack update on the right and left zones,
or a local subroutine call invoking `inner` on the left zone. -/
inductive OuterStep (Q : Type) where
  | step (next : Option Q) (actR : Action) (actL : Action)
  | call (ret : Option Q)

/-- A two-zone system consists of a finite-control outer machine working on the
right half-tape (with boundary access to the left half-tape) and a fixed inner
`StackVM.Machine` invoked locally on the left half-tape. -/
structure System where
  Q : Type
  [finite : Finite Q]
  start : Q
  inner : StackVM.Machine
  trans : Q → View → View → OuterStep Q

attribute [instance] System.finite

/-- Operational semantics of `TwoZone.System` tracking:
- `G`: outer steps, `S`: outer space (`width right ≤ S`),
- `N₀`: local calls, `L₀`: per-call inner steps, `S₀`: local space (`width left ≤ S₀`). -/
inductive System.Executes (sys : System) (S L₀ S₀ : ℕ) :
    Option sys.Q → Store → Store → Store → ℕ → ℕ → Prop where
  | done (r l : Store) (G N₀ : ℕ)
      (hr : width r ≤ S) (hl : width l ≤ S₀) :
      System.Executes sys S L₀ S₀ none r l r G N₀
  | step {q : sys.Q} {next : Option sys.Q} {actR actL : Action}
      {r l rOut : Store} {G N₀ : ℕ}
      (ht : sys.trans q (observe r) (observe l) = .step next actR actL)
      (hr : width r ≤ S) (hl : width l ≤ S₀)
      (hrest : System.Executes sys S L₀ S₀ next
        (perform r actR) (perform l actL) rOut G N₀) :
      System.Executes sys S L₀ S₀ (some q) r l rOut (G + 1) N₀
  | call {q : sys.Q} {ret : Option sys.Q}
      {r l l' rOut : Store} {G N₀ : ℕ}
      (ht : sys.trans q (observe r) (observe l) = .call ret)
      (hr : width r ≤ S) (hl : width l ≤ S₀)
      (hinner : SpaceRuns sys.inner l l' L₀ S₀)
      (hrest : System.Executes sys S L₀ S₀ ret r l' rOut G N₀) :
      System.Executes sys S L₀ S₀ (some q) r l rOut G (N₀ + 1)

/-- Full run of `sys` from input word `w` to output word `v` within the 5-parameter budget. -/
def System.Runs (sys : System) (w v : Word) (G S N₀ L₀ S₀ : ℕ) : Prop :=
  sys.Executes S L₀ S₀ (some sys.start) (io w []) (io [] []) (io v []) G N₀

theorem System.Executes.width_start {sys : System} {S L₀ S₀ G N₀ : ℕ}
    {q : Option sys.Q} {r l rOut : Store}
    (h : sys.Executes S L₀ S₀ q r l rOut G N₀) :
    width r ≤ S ∧ width l ≤ S₀ := by
  cases h with
  | done _ _ _ _ hr hl => exact ⟨hr, hl⟩
  | step _ hr hl _ => exact ⟨hr, hl⟩
  | call _ hr hl _ _ => exact ⟨hr, hl⟩

theorem System.Executes.mono {sys : System} {S S' L₀ L₀' S₀ S₀' G G' N₀ N₀' : ℕ}
    {q : Option sys.Q} {r l rOut : Store}
    (h : sys.Executes S L₀ S₀ q r l rOut G N₀)
    (hG : G ≤ G') (hS : S ≤ S') (hN : N₀ ≤ N₀') (hL : L₀ ≤ L₀') (hS₀ : S₀ ≤ S₀') :
    sys.Executes S' L₀' S₀' q r l rOut G' N₀' := by
  induction h generalizing G' N₀' with
  | done r l _ _ hr hl =>
    exact .done r l G' N₀' (hr.trans hS) (hl.trans hS₀)
  | step ht hr hl _ ih =>
    cases G' with
    | zero => omega
    | succ G' => exact .step ht (hr.trans hS) (hl.trans hS₀) (ih (by omega) hN)
  | call ht hr hl hinner _ ih =>
    cases N₀' with
    | zero => omega
    | succ N₀' =>
      exact .call ht (hr.trans hS) (hl.trans hS₀) (hinner.mono hL hS₀) (ih hG (by omega))

theorem System.Runs.mono {sys : System} {w v : Word} {G G' S S' N₀ N₀' L₀ L₀' S₀ S₀' : ℕ}
    (h : sys.Runs w v G S N₀ L₀ S₀)
    (hG : G ≤ G') (hS : S ≤ S') (hN : N₀ ≤ N₀') (hL : L₀ ≤ L₀') (hS₀ : S₀ ≤ S₀') :
    sys.Runs w v G' S' N₀' L₀' S₀' :=
  System.Executes.mono h hG hS hN hL hS₀

/-- Tape layout for a two-zone configuration: `right` on cells `0, 1, ...` and
`left` on cells `-1, -2, ...` with the head at cell `0`. -/
def twoZoneTape (right left : Store) : Tape Sym :=
  Tape.mk' (ListBlank.mk (storeList left)) (ListBlank.mk (storeList right))

/-- Finite control of the compiled single-tape TM0 for `sys`. -/
inductive Control (sys : System) where
  | outer (q : Option sys.Q)
  | obsR1 (q : sys.Q) (cR0 : Column)
  | obsL0Step (q : sys.Q) (vR : View)
  | obsL0 (q : sys.Q) (vR : View)
  | obsL1 (q : sys.Q) (vR : View) (cL0 : Column)
  | obsBack (q : sys.Q) (vR : View) (vL : View)
  | doR (q' : Option sys.Q) (actR actL : Action) (p : InPlace.Phase Unit)
  | doL (q' : Option sys.Q) (actL : Action) (p : InPlace.Phase Unit)
  | enterInner (ret : Option sys.Q)
  | inner (ret : Option sys.Q) (p : InPlace.Phase sys.inner.Q)
  | cleanStart (c0 : Column)
  | cleanErase (c0 : Column)
  | cleanStep (c0 : Column)
  | cleanReturn (c0 : Column)
  | halted

instance (sys : System) : Inhabited (Control sys) := ⟨.outer (some sys.start)⟩

instance (sys : System) : Finite (Control sys) := by
  let _ := Fintype.ofFinite sys.Q
  let _ := Fintype.ofFinite sys.inner.Q
  let A := (Option sys.Q ⊕ (sys.Q × Column)) ⊕ ((sys.Q × View) ⊕ (sys.Q × View))
  let B := ((sys.Q × View × Column) ⊕ (sys.Q × View × View)) ⊕
    ((Option sys.Q × Action × Action × InPlace.Phase Unit) ⊕
     (Option sys.Q × Action × InPlace.Phase Unit))
  let C := (Option sys.Q ⊕ (Option sys.Q × InPlace.Phase sys.inner.Q)) ⊕
    ((Column ⊕ Column) ⊕ ((Column ⊕ Column) ⊕ Unit))
  let enc : Control sys → (A ⊕ B) ⊕ C
    | .outer q => .inl (.inl (.inl (.inl q)))
    | .obsR1 q c => .inl (.inl (.inl (.inr (q, c))))
    | .obsL0Step q vR => .inl (.inl (.inr (.inl (q, vR))))
    | .obsL0 q vR => .inl (.inl (.inr (.inr (q, vR))))
    | .obsL1 q vR cL0 => .inl (.inr (.inl (.inl (q, vR, cL0))))
    | .obsBack q vR vL => .inl (.inr (.inl (.inr (q, vR, vL))))
    | .doR q' aR aL p => .inl (.inr (.inr (.inl (q', aR, aL, p))))
    | .doL q' aL p => .inl (.inr (.inr (.inr (q', aL, p))))
    | .enterInner r => .inr (.inl (.inl r))
    | .inner r p => .inr (.inl (.inr (r, p)))
    | .cleanStart c => .inr (.inr (.inl (.inl c)))
    | .cleanErase c => .inr (.inr (.inl (.inr c)))
    | .cleanStep c => .inr (.inr (.inr (.inl (.inl c))))
    | .cleanReturn c => .inr (.inr (.inr (.inl (.inr c))))
    | .halted => .inr (.inr (.inr (.inr ())))
  let dec : (A ⊕ B) ⊕ C → Control sys
    | .inl (.inl (.inl (.inl q))) => .outer q
    | .inl (.inl (.inl (.inr (q, c)))) => .obsR1 q c
    | .inl (.inl (.inr (.inl (q, vR)))) => .obsL0Step q vR
    | .inl (.inl (.inr (.inr (q, vR)))) => .obsL0 q vR
    | .inl (.inr (.inl (.inl (q, vR, cL0)))) => .obsL1 q vR cL0
    | .inl (.inr (.inl (.inr (q, vR, vL)))) => .obsBack q vR vL
    | .inl (.inr (.inr (.inl (q', aR, aL, p)))) => .doR q' aR aL p
    | .inl (.inr (.inr (.inr (q', aL, p)))) => .doL q' aL p
    | .inr (.inl (.inl r)) => .enterInner r
    | .inr (.inl (.inr (r, p))) => .inner r p
    | .inr (.inr (.inl (.inl c))) => .cleanStart c
    | .inr (.inr (.inl (.inr c))) => .cleanErase c
    | .inr (.inr (.inr (.inl (.inl c)))) => .cleanStep c
    | .inr (.inr (.inr (.inl (.inr c)))) => .cleanReturn c
    | .inr (.inr (.inr (.inr ()))) => .halted
  have hleft : Function.LeftInverse dec enc := by
    intro x
    cases x <;> rfl
  exact Finite.of_injective enc hleft.injective

/-- Transition table of the compiled single-tape TM0 for a two-zone system `sys`. -/
def machine (sys : System) : TM0.Machine Sym (Control sys)
  | .outer none, u => some (.cleanStart u.toCol, .write .mark)
  | .outer (some q), u => some (.obsR1 q u.toCol, .move .right)
  | .obsR1 q cR0, u => some (.obsL0Step q (view cR0 u.toCol), .move .left)
  | .obsL0Step q vR, _ => some (.obsL0 q vR, .move .left)
  | .obsL0 q vR, u => some (.obsL1 q vR u.toCol, .move .left)
  | .obsL1 q vR cL0, u => some (.obsBack q vR (view cL0 u.toCol), .move .right)
  | .obsBack q vR vL, _ =>
      match sys.trans q vR vL with
      | .step q' actR actL => some (.doR q' actR actL (.ready (some ())), .move .right)
      | .call ret => some (.enterInner ret, .move .right)
  | .doR q' actR actL p, u =>
      match InPlace.machine (StackVM.Machine.atom (fun _ => actR)) p u with
      | some (p', s) => some (.doR q' actR actL p', s)
      | none => some (.doL q' actL (.ready (some ())), .move .left)
  | .doL q' actL p, u =>
      match LeftZone.machine (StackVM.Machine.atom (fun _ => actL)) p u with
      | some (p', s) => some (.doL q' actL p', s)
      | none => some (.outer q', .move .right)
  | .enterInner ret, _ =>
      some (.inner ret (.ready (some sys.inner.start)), .move .left)
  | .inner ret p, u =>
      match LeftZone.machine sys.inner p u with
      | some (p', s) => some (.inner ret p', s)
      | none => some (.outer ret, .move .right)
  | .cleanStart c0, _ => some (.cleanErase c0, .move .left)
  | .cleanErase c0, .col c =>
      if c = default then some (.cleanReturn c0, .move .right)
      else some (.cleanStep c0, .write default)
  | .cleanErase c0, .mark => some (.cleanReturn c0, .move .right)
  | .cleanStep c0, _ => some (.cleanErase c0, .move .left)
  | .cleanReturn c0, .mark => some (.halted, .write (.col c0))
  | .cleanReturn c0, .col _ => some (.cleanReturn c0, .move .right)
  | .halted, _ => none

private theorem head_storeList (s : Store) :
    (ListBlank.mk (storeList s)).head = .col (column s 0) := by
  have h : (ListBlank.mk (storeList s)).head = (storeList s).getD 0 default := by
    rw [ListBlank.head_mk, List.getD_eq_getElem?_getD]
    cases storeList s <;> rfl
  rw [h, getD_storeList]

private theorem tail_head_storeList (s : Store) :
    (ListBlank.mk (storeList s)).tail.head = .col (column s 1) := by
  have h : (ListBlank.mk (storeList s)).tail.head = (storeList s).getD 1 default := by
    rw [ListBlank.tail_mk, ListBlank.head_mk, List.getD_eq_getElem?_getD]
    cases storeList s with
    | nil => rfl
    | cons _ tl => cases tl <;> rfl
  rw [h, getD_storeList]

/-- Six-step read-only observation of `(observe r, observe l)`, returning to cell 0
with the tape unchanged and dispatching according to `sys.trans`. -/
private theorem observe_dispatch (sys : System) (q : sys.Q) (r l : Store) :
    LocalTape.run (machine sys) ⟨.outer (some q), twoZoneTape r l⟩ 6 =
      some ⟨match sys.trans q (observe r) (observe l) with
            | .step q' actR actL => .doR q' actR actL (.ready (some ()))
            | .call ret => .enterInner ret,
            twoZoneTape r l⟩ := by
  let L := ListBlank.mk (storeList l)
  let R := ListBlank.mk (storeList r)
  have hR0 : R.head = .col (column r 0) := head_storeList r
  have hR1 : R.tail.head = .col (column r 1) := tail_head_storeList r
  have hL0 : L.head = .col (column l 0) := head_storeList l
  have hL1 : L.tail.head = .col (column l 1) := tail_head_storeList l
  have s1 : LocalTape.run (machine sys) ⟨.outer (some q), Tape.mk' L R⟩ 1 =
      some ⟨.obsR1 q (column r 0), (Tape.mk' L R).move .right⟩ := by
    rw [run_one, TM0.step, Tape.mk'_head, hR0]; rfl
  have s2 : LocalTape.run (machine sys) ⟨.obsR1 q (column r 0), (Tape.mk' L R).move .right⟩ 1 =
      some ⟨.obsL0Step q (observe r), Tape.mk' L R⟩ := by
    rw [run_one, TM0.step]
    have hh : ((Tape.mk' L R).move .right).head = .col (column r 1) := by
      simp [Tape.mk', Tape.move, hR1]
    rw [hh, machine, Sym.toCol, view_column, Option.map_some]
    dsimp only
    rw [Tape.move_right_left]
  have s3 : LocalTape.run (machine sys) ⟨.obsL0Step q (observe r), Tape.mk' L R⟩ 1 =
      some ⟨.obsL0 q (observe r), (Tape.mk' L R).move .left⟩ := rfl
  have s4 : LocalTape.run (machine sys) ⟨.obsL0 q (observe r), (Tape.mk' L R).move .left⟩ 1 =
      some ⟨.obsL1 q (observe r) (column l 0), ((Tape.mk' L R).move .left).move .left⟩ := by
    rw [run_one, TM0.step]
    have hh : ((Tape.mk' L R).move .left).head = .col (column l 0) := by
      simp [Tape.mk', Tape.move, hL0]
    rw [hh]; rfl
  have s5 : LocalTape.run (machine sys)
      ⟨.obsL1 q (observe r) (column l 0), ((Tape.mk' L R).move .left).move .left⟩ 1 =
      some ⟨.obsBack q (observe r) (observe l), (Tape.mk' L R).move .left⟩ := by
    rw [run_one, TM0.step]
    have hh : (((Tape.mk' L R).move .left).move .left).head = .col (column l 1) := by
      simp [Tape.mk', Tape.move, hL1]
    rw [hh, machine, Sym.toCol, view_column, Option.map_some]
    dsimp only
    rw [Tape.move_left_right]
  have s6 : LocalTape.run (machine sys)
      ⟨.obsBack q (observe r) (observe l), (Tape.mk' L R).move .left⟩ 1 =
      some ⟨match sys.trans q (observe r) (observe l) with
            | .step q' actR actL => .doR q' actR actL (.ready (some ()))
            | .call ret => .enterInner ret,
            Tape.mk' L R⟩ := by
    rw [run_one, TM0.step, machine]
    cases sys.trans q (observe r) (observe l) <;> simp
  exact run_trans (run_trans (run_trans (run_trans (run_trans s1 s2) s3) s4) s5) s6

private theorem move_left_twoZoneTape (r l : Store) :
    (twoZoneTape r l).move .left =
      (LocalTape.withRight (⟨(), mirrorTape (Tape.mk₁ (storeList l))⟩ : TM0.Cfg Sym Unit)
        (ListBlank.mk (storeList r))).Tape := by
  simp only [twoZoneTape, Tape.mk', Tape.move, Tape.mk₁, Tape.mk₂, mirrorTape, LocalTape.withRight]
  simp only [ListBlank.cons_head_tail]

private theorem move_right_from_left (r l : Store) :
    (LocalTape.withRight (⟨(), mirrorTape (Tape.mk₁ (storeList l))⟩ : TM0.Cfg Sym Unit)
        (ListBlank.mk (storeList r))).Tape.move .right = twoZoneTape r l := by
  rw [← move_left_twoZoneTape, Tape.move_left_right]

/-- Simulate one outer `.step` transition (updating both `r` and `l`). -/
private theorem simulate_outer_step (sys : System) (q : sys.Q) (q' : Option sys.Q)
    (actR actL : Action) (r l : Store)
    (ht : sys.trans q (observe r) (observe l) = .step q' actR actL) :
    LocalTape.run (machine sys) ⟨.outer (some q), twoZoneTape r l⟩
      (24 + 4 * width (perform r actR) + 4 * width (perform l actL)) =
      some ⟨.outer q', twoZoneTape (perform r actR) (perform l actL)⟩ := by
  have hobs := observe_dispatch sys q r l
  rw [ht] at hobs
  -- Phase 1: Update `r` on right half-tape using `InPlace.simulate_step` + `right_return`
  let mR := StackVM.Machine.atom (fun _ => actR)
  have hR_step := InPlace.simulate_step mR () r
  have hR_ret := right_return hR_step.run
    (fun i hi => (hR_step.bounds i (Nat.le_of_lt hi)).1) hR_step.pos_end
    (ListBlank.mk (storeList l))
  have hR_lift := (embed_run (M₁ := InPlace.machine mR) (M₂ := machine sys)
    (fun p => .doR q' actR actL p)
    (fun p u p' s h => by simp [machine, mR, h]) hR_ret.2.1).1
  dsimp only [withLeft, mR, StackVM.Machine.step, StackVM.Machine.atom] at hR_lift
  change LocalTape.run (machine sys)
      ⟨.doR q' actR actL (.ready (some ())), twoZoneTape r l⟩
      (8 + 4 * width (perform r actR)) =
      some ⟨.doR q' actR actL (.ready none), twoZoneTape (perform r actR) l⟩ at hR_lift
  -- Step from `.doR ... (.ready none)` left to `.doL ... (.ready (some ()))`
  have hCrossL : LocalTape.run (machine sys)
      ⟨.doR q' actR actL (.ready none), twoZoneTape (perform r actR) l⟩ 1 =
      some ⟨.doL q' actL (.ready (some ())), (twoZoneTape (perform r actR) l).move .left⟩ := rfl
  -- Phase 2: Update `l` on left half-tape using `LeftZone.simulate_left_return`
  let mL := StackVM.Machine.atom (fun _ => actL)
  have hL_step := (InPlace.simulate_step mL () l).mirror
  have hL_ret := LocalTape.left_return hL_step.run
    (fun i hi => (hL_step.bounds i (Nat.le_of_lt hi)).2) (by simpa using hL_step.pos_end)
    (ListBlank.mk (storeList (perform r actR)))
  have hL_lift := (embed_run (M₁ := LeftZone.machine mL) (M₂ := machine sys)
    (fun p => .doL q' actL p)
    (fun p u p' s h => by simp [machine, mL, h]) hL_ret.2.1).1
  dsimp only [LocalTape.withRight, mirrorCfg, mL, StackVM.Machine.step, StackVM.Machine.atom] at hL_lift
  have hL_eq_start : (⟨Control.doL q' actL (.ready (some ())),
      { mirrorTape (Tape.mk₁ (storeList l)) with right := ListBlank.mk (storeList (perform r actR)) }⟩ :
      TM0.Cfg Sym (Control sys)) =
      ⟨.doL q' actL (.ready (some ())), (twoZoneTape (perform r actR) l).move .left⟩ := by
    congr 1
    exact (move_left_twoZoneTape (perform r actR) l).symm
  rw [hL_eq_start] at hL_lift
  -- Step from `.doL ... (.ready none)` right back to `.outer q'`
  have hCrossR : LocalTape.run (machine sys)
      ⟨.doL q' actL (.ready none),
        { mirrorTape (Tape.mk₁ (storeList (perform l actL))) with
          right := ListBlank.mk (storeList (perform r actR)) }⟩ 1 =
      some ⟨.outer q', twoZoneTape (perform r actR) (perform l actL)⟩ := by
    change some (TM0.Cfg.mk (Control.outer q') _) = _
    congr 2
    exact move_right_from_left (perform r actR) (perform l actL)
  have hall := run_trans (run_trans (run_trans (run_trans hobs hR_lift) hCrossL) hL_lift) hCrossR
  have hcnt : 6 + (8 + 4 * width (perform r actR)) + 1 + (8 + 4 * width (perform l actL)) + 1 =
      24 + 4 * width (perform r actR) + 4 * width (perform l actL) := by omega
  rwa [hcnt] at hall

/-- Simulate one outer `.call` transition using `LeftZone.simulate_left_return`. -/
private theorem simulate_outer_call (sys : System) (q : sys.Q) (ret : Option sys.Q)
    (r l l' : Store) (L₀ S₀ : ℕ)
    (ht : sys.trans q (observe r) (observe l) = .call ret)
    (hinner : SpaceRuns sys.inner l l' L₀ S₀) :
    ∃ j ≤ L₀ * (8 + 4 * S₀),
      LocalTape.run (machine sys) ⟨.outer (some q), twoZoneTape r l⟩ (8 + j) =
        some ⟨.outer ret, twoZoneTape r l'⟩ := by
  have hobs := observe_dispatch sys q r l
  rw [ht] at hobs
  have hEnter : LocalTape.run (machine sys) ⟨.enterInner ret, twoZoneTape r l⟩ 1 =
      some ⟨.inner ret (.ready (some sys.inner.start)), (twoZoneTape r l).move .left⟩ := rfl
  obtain ⟨j, hj, hrunL, _, _, _⟩ :=
    LeftZone.simulate_left_return hinner (ListBlank.mk (storeList r))
  have hLift := (embed_run (M₁ := LeftZone.machine sys.inner) (M₂ := machine sys)
    (fun p => .inner ret p)
    (fun p u p' s h => by simp [machine, h]) hrunL).1
  dsimp only [LocalTape.withRight] at hLift
  have hEqStart : (⟨Control.inner ret (.ready (some sys.inner.start)),
      { mirrorTape (Tape.mk₁ (storeList l)) with right := ListBlank.mk (storeList r) }⟩ :
        TM0.Cfg Sym (Control sys)) =
      ⟨.inner ret (.ready (some sys.inner.start)), (twoZoneTape r l).move .left⟩ := by
    congr 1
    exact (move_left_twoZoneTape r l).symm
  rw [hEqStart] at hLift
  have hExit : LocalTape.run (machine sys)
      ⟨.inner ret (.ready none),
        { mirrorTape (Tape.mk₁ (storeList l')) with right := ListBlank.mk (storeList r) }⟩ 1 =
      some ⟨.outer ret, twoZoneTape r l'⟩ := by
    rw [run_one, TM0.step, machine]
    have hnone : ∀ u, LeftZone.machine sys.inner (.ready none) u = none := fun _ => rfl
    rw [hnone]
    simp only [Option.map_some, Option.some.injEq, TM0.Cfg.mk.injEq, true_and]
    exact move_right_from_left r l'
  have hall := run_trans (run_trans (run_trans hobs hEnter) hLift) hExit
  have hcnt : 6 + 1 + j + 1 = 8 + j := by omega
  rw [hcnt] at hall
  exact ⟨j, hj, hall⟩

private theorem clean_erase_loop (sys : System) (c0 : Column)
    (ys : List Column) (hne : ∀ c ∈ ys, c ≠ default) (R' : ListBlank Sym) (n : ℕ) :
    LocalTape.run (machine sys)
      ⟨.cleanErase c0,
        (Tape.mk' (ListBlank.mk (ys.map .col))
          (ListBlank.append (List.replicate n default) (R'.cons .mark))).move .left⟩
      (2 * ys.length + 1) =
      some ⟨.cleanReturn c0,
        Tape.mk' default (ListBlank.append (List.replicate (n + ys.length) default) (R'.cons .mark))⟩ := by
  induction ys generalizing n with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
    rw [run_one, TM0.step]
    have hL : ListBlank.mk (([] : List Column).map Sym.col) = default := rfl
    have hhd : (default : ListBlank Sym).head = default := rfl
    have htl : (default : ListBlank Sym).tail = default := rfl
    rw [hL, Tape.move_left_mk', hhd, htl]
    simp only [Tape.mk'_head, ListBlank.head_cons]
    change Option.map _ (machine sys (.cleanErase c0) (.col default)) = _
    simp only [machine, ite_true, Option.map_some, Option.some.injEq, TM0.Cfg.mk.injEq, true_and]
    have hdef : (default : ListBlank Sym).cons default = default := ListBlank.cons_head_tail default
    simp only [Tape.mk', Tape.move, ListBlank.head_cons, ListBlank.tail_cons, hdef]
  | cons y ys ih =>
    have hy : y ≠ default := hne y List.mem_cons_self
    have hL : ListBlank.mk ((y :: ys).map Sym.col) = (ListBlank.mk (ys.map Sym.col)).cons (Sym.col y) := rfl
    have hmv : (Tape.mk' (ListBlank.mk ((y :: ys).map .col))
        (ListBlank.append (List.replicate n default) (R'.cons .mark))).move .left =
        Tape.mk' (ListBlank.mk (ys.map .col))
          ((ListBlank.append (List.replicate n default) (R'.cons .mark)).cons (.col y)) := by
      rw [hL, Tape.move_left_mk', ListBlank.head_cons, ListBlank.tail_cons]
    have s1 : LocalTape.run (machine sys)
        ⟨.cleanErase c0, Tape.mk' (ListBlank.mk (ys.map .col))
          ((ListBlank.append (List.replicate n default) (R'.cons .mark)).cons (.col y))⟩ 1 =
        some ⟨.cleanStep c0, Tape.mk' (ListBlank.mk (ys.map .col))
          (ListBlank.append (List.replicate (n + 1) default) (R'.cons .mark))⟩ := by
      rw [run_one, TM0.step]
      simp only [Tape.mk'_head, ListBlank.head_cons, machine, if_neg hy, Option.map_some]
      simp only [Tape.mk', Tape.write, ListBlank.head_cons, ListBlank.tail_cons,
        List.replicate_succ, ListBlank.append]
    have s2 : LocalTape.run (machine sys)
        ⟨.cleanStep c0, Tape.mk' (ListBlank.mk (ys.map .col))
          (ListBlank.append (List.replicate (n + 1) default) (R'.cons .mark))⟩ 1 =
        some ⟨.cleanErase c0, (Tape.mk' (ListBlank.mk (ys.map .col))
          (ListBlank.append (List.replicate (n + 1) default) (R'.cons .mark))).move .left⟩ := rfl
    have hrest := ih (fun c hc => hne c (List.mem_cons_of_mem _ hc)) (n + 1)
    have hall := run_trans (run_trans s1 s2) hrest
    rw [hmv]
    have hcnt : 1 + 1 + (2 * ys.length + 1) = 2 * (y :: ys).length + 1 := by simp; omega
    have hrep : n + 1 + ys.length = n + (y :: ys).length := by simp; omega
    rwa [hcnt, hrep] at hall

private theorem clean_return_loop (sys : System) (c0 : Column) (R' : ListBlank Sym) (n : ℕ) :
    LocalTape.run (machine sys)
      ⟨.cleanReturn c0,
        Tape.mk' default (ListBlank.append (List.replicate n default) (R'.cons .mark))⟩
      (n + 1) =
      some ⟨.halted, Tape.mk' default (R'.cons (.col c0))⟩ := by
  induction n with
  | zero =>
    rw [run_one, TM0.step]
    simp only [List.replicate_zero, ListBlank.append, Tape.mk'_head, ListBlank.head_cons,
      machine, Option.map_some]
    simp [Tape.mk', Tape.write, ListBlank.tail_cons]
  | succ n ih =>
    have s1 : LocalTape.run (machine sys)
        ⟨.cleanReturn c0,
          Tape.mk' default (ListBlank.append (List.replicate (n + 1) default) (R'.cons .mark))⟩ 1 =
        some ⟨.cleanReturn c0,
          Tape.mk' default (ListBlank.append (List.replicate n default) (R'.cons .mark))⟩ := by
      rw [run_one, TM0.step]
      simp only [List.replicate_succ, ListBlank.append, Tape.mk'_head, ListBlank.head_cons]
      change Option.map _ (machine sys (.cleanReturn c0) (.col default)) = _
      simp only [machine, Option.map_some]
      have hdef : (default : ListBlank Sym).cons default = default := ListBlank.cons_head_tail default
      simp [Tape.mk', Tape.move, ListBlank.head_cons, ListBlank.tail_cons, hdef]
    have hall := run_trans s1 ih
    rwa [Nat.add_comm 1 (n + 1)] at hall

/-- Final cleanup erasing the left zone of width `≤ S₀` and halting with
`Tape.mk₁ (storeList r)` in `4 + 3 * width l` TM0 steps. -/
private theorem simulate_cleanup (sys : System) (r l : Store) :
    LocalTape.run (machine sys) ⟨.outer none, twoZoneTape r l⟩ (4 + 3 * width l) =
      some ⟨.halted, Tape.mk₁ (storeList r)⟩ := by
  let R := ListBlank.mk (storeList r)
  let c0 := column r 0
  have hR0 : R.head = .col c0 := head_storeList r
  have s1 : LocalTape.run (machine sys) ⟨.outer none, twoZoneTape r l⟩ 1 =
      some ⟨.cleanStart c0, Tape.mk' (ListBlank.mk (storeList l)) (R.tail.cons .mark)⟩ := by
    rw [run_one, TM0.step]
    change Option.map _ (machine sys (.outer none) R.head) = _
    rw [hR0]
    simp only [machine, Sym.toCol, Option.map_some]
    simp [twoZoneTape, Tape.mk', Tape.write, R]
  have s2 : LocalTape.run (machine sys)
      ⟨.cleanStart c0, Tape.mk' (ListBlank.mk (storeList l)) (R.tail.cons .mark)⟩ 1 =
      some ⟨.cleanErase c0, (Tape.mk' (ListBlank.mk (storeList l)) (R.tail.cons .mark)).move .left⟩ :=
    rfl
  have s3 := clean_erase_loop sys c0 (columns l) (mem_columns_ne_default l) R.tail 0
  simp only [List.replicate_zero, ListBlank.append, Nat.zero_add, length_columns] at s3
  have s4 := clean_return_loop sys c0 R.tail (width l)
  have hfinal : Tape.mk' default (R.tail.cons (.col c0)) = Tape.mk₁ (storeList r) := by
    rw [← hR0, ListBlank.cons_head_tail]
    rfl
  rw [hfinal] at s4
  have hall := run_trans (run_trans (run_trans s1 s2) s3) s4
  have hcnt : 1 + 1 + (2 * width l + 1) + (width l + 1) = 4 + 3 * width l := by omega
  rwa [hcnt] at hall

/-- Master simulation theorem on the `Sym` alphabet for `TwoZone.System`. -/
theorem simulate_executes {sys : System} {S L₀ S₀ G N₀ : ℕ}
    {q : Option sys.Q} {r l rOut : Store}
    (h : sys.Executes S L₀ S₀ q r l rOut G N₀) :
    ∃ j ≤ 24 * ((G + 1) * (1 + S + S₀) + N₀ * (L₀ + 1) * (1 + S₀)),
      LocalTape.run (machine sys) ⟨.outer q, twoZoneTape r l⟩ j =
        some ⟨.halted, Tape.mk₁ (storeList rOut)⟩ ∧
      TM0.step (machine sys) ⟨.halted, Tape.mk₁ (storeList rOut)⟩ = none := by
  induction h with
  | done r l G N₀ _ hl =>
    refine ⟨4 + 3 * width l, ?_, simulate_cleanup sys r l, rfl⟩
    have h1 : 4 + 3 * width l ≤ 24 * (1 + S + S₀) := by omega
    have h2 : 1 + S + S₀ ≤ (G + 1) * (1 + S + S₀) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos G)
    calc
      4 + 3 * width l ≤ 24 * (1 + S + S₀) := h1
      _ ≤ 24 * ((G + 1) * (1 + S + S₀)) := Nat.mul_le_mul_left 24 h2
      _ ≤ 24 * ((G + 1) * (1 + S + S₀) + N₀ * (L₀ + 1) * (1 + S₀)) :=
        Nat.mul_le_mul_left 24 (Nat.le_add_right _ _)
  | @step q next actR actL r l rOut G N₀ ht _ _ hrest ih =>
    obtain ⟨j, hj, hrun, hstop⟩ := ih
    obtain ⟨hr', hl'⟩ := hrest.width_start
    have hstep := simulate_outer_step sys q next actR actL r l ht
    refine ⟨24 + 4 * width (perform r actR) + 4 * width (perform l actL) + j, ?_,
      run_trans hstep hrun, hstop⟩
    have hcur : 24 + 4 * width (perform r actR) + 4 * width (perform l actL) ≤
        24 * (1 + S + S₀) := by omega
    calc
      24 + 4 * width (perform r actR) + 4 * width (perform l actL) + j
          ≤ 24 * (1 + S + S₀) + 24 * ((G + 1) * (1 + S + S₀) + N₀ * (L₀ + 1) * (1 + S₀)) :=
        Nat.add_le_add hcur hj
      _ = 24 * ((G + 1 + 1) * (1 + S + S₀) + N₀ * (L₀ + 1) * (1 + S₀)) := by
        ring
  | @call q ret r l l' rOut G N₀ ht _ _ hinner _ ih =>
    obtain ⟨j, hj, hrun, hstop⟩ := ih
    obtain ⟨k, hk, hcall⟩ := simulate_outer_call sys q ret r l l' L₀ S₀ ht hinner
    refine ⟨8 + k + j, ?_, run_trans hcall hrun, hstop⟩
    have hcur : 8 + k ≤ 24 * ((L₀ + 1) * (1 + S₀)) := by
      have h1 : 8 + L₀ * (8 + 4 * S₀) ≤ 8 * ((L₀ + 1) * (1 + S₀)) := by
        have : 8 * ((L₀ + 1) * (1 + S₀)) = 8 + 8 * S₀ + L₀ * (8 + 8 * S₀) := by ring
        rw [this]
        have : L₀ * (8 + 4 * S₀) ≤ L₀ * (8 + 8 * S₀) := Nat.mul_le_mul_left L₀ (by omega)
        omega
      have h2 : 8 * ((L₀ + 1) * (1 + S₀)) ≤ 24 * ((L₀ + 1) * (1 + S₀)) :=
        Nat.mul_le_mul_right _ (by decide)
      omega
    calc
      8 + k + j
          ≤ 24 * ((L₀ + 1) * (1 + S₀)) +
            24 * ((G + 1) * (1 + S + S₀) + N₀ * (L₀ + 1) * (1 + S₀)) :=
        Nat.add_le_add hcur hj
      _ = 24 * ((G + 1) * (1 + S + S₀) + (N₀ + 1) * (L₀ + 1) * (1 + S₀)) := by
        ring

/-! ### Relabeling `Sym` and `Control sys` to `Fin (a + 3)` and `Fin (s + 1)` -/

private def prepend {A : Type} {n : ℕ} (x : A) (f : Fin n → A) : Fin (n + 1) → A :=
  Fin.cases (motive := fun _ => A) x f

private theorem stateCodes {Q : Type} [Inhabited Q] (h : Finite Q) :
    ∃ (s : ℕ) (g : Q → Fin (s + 1)) (d : Fin (s + 1) → Q),
      g default = 0 ∧ ∀ q, d (g q) = q := by
  classical
  obtain ⟨s, ⟨e⟩⟩ := finite_iff_exists_equiv_fin.mp h
  let g : Q → Fin (s + 1) := fun q => if q = default then 0 else (e q).succ
  refine ⟨s, g, prepend default e.symm, if_pos rfl, fun q => ?_⟩
  unfold g
  split
  next hq => exact hq.symm
  next => exact e.symm_apply_apply q

private theorem symCodes :
    ∃ (a : ℕ) (f : PointedMap Sym (Fin (a + 3))) (d : PointedMap (Fin (a + 3)) Sym),
      Function.RightInverse f d ∧ ∀ b, f (embedSym b) = if b then 2 else 1 := by
  obtain ⟨a, ⟨e⟩⟩ := finite_iff_exists_equiv_fin.mp (inferInstance : Finite Sym)
  let code : Sym → Fin (a + 3) := fun c =>
    if c = default then 0 else if c = embedSym false then 1 else
    if c = embedSym true then 2 else (e c).succ.succ.succ
  let read := prepend default (prepend (embedSym false) (prepend (embedSym true) e.symm))
  refine ⟨a, ⟨code, if_pos rfl⟩, ⟨read, rfl⟩, fun c => ?_, fun b => ?_⟩
  · change read (code c) = c
    unfold code
    split_ifs with h₀ h₁ h₂
    · exact h₀.symm
    · exact h₁.symm
    · exact h₂.symm
    · exact e.symm_apply_apply c
  · change code (embedSym b) = _
    cases b <;> simp [code, embedSym_ne_default, embedSym_injective.eq_iff]

private theorem mapTape {a : ℕ} (f : PointedMap Sym (Fin (a + 3)))
    (hb : ∀ b, f (embedSym b) = if b then 2 else 1) (w : List Bool) :
    (Tape.mk₁ (w.map embedSym)).map f = ECSolve.Specification.tape w := by
  simp only [Tape.map_mk₁, List.map_map, Function.comp_def, hb, ECSolve.Specification.tape]

private theorem mapStep {Q : Type} [Inhabited Q] {a s : ℕ}
    (M : TM0.Machine Sym Q) (f : PointedMap Sym (Fin (a + 3)))
    (d : PointedMap (Fin (a + 3)) Sym) (g : Q → Fin (s + 1)) (r : Fin (s + 1) → Q)
    (hf : Function.RightInverse f d) (hg : ∀ q, r (g q) = q) :
    Function.Semiconj (Option.map (TM0.Cfg.map f g))
      (fun z => z.bind (TM0.step M)) (fun z => z.bind (TM0.step (M.map f d g r))) := by
  intro z
  cases z with
  | none => rfl
  | some c =>
    exact M.map_step f d g r (S := Set.univ) hf (fun q _ => hg q) c (Set.mem_univ _)

/-- Relabel any finite-state TM0 over `Sym` to a numbered `TM0.Machine (Fin (a+3)) (Fin (s+1))`
preserving `ECSolve.Specification.halts`. -/
theorem number_tape_sym {Q : Type} [Inhabited Q] (hq : Finite Q) (M : TM0.Machine Sym Q) :
    ∃ a s : ℕ, ∃ N : TM0.Machine (Fin (a + 3)) (Fin (s + 1)),
      ∀ {w v : ECSolve.Specification.Bits} {t : ℕ},
        (∃ j ≤ t, ∃ q : Q,
          LocalTape.run M ⟨default, Tape.mk₁ (w.map embedSym)⟩ j =
            some ⟨q, Tape.mk₁ (v.map embedSym)⟩ ∧
          TM0.step M ⟨q, Tape.mk₁ (v.map embedSym)⟩ = none) →
        ECSolve.Specification.halts N w v t := by
  obtain ⟨s, g, r, hzero, hg⟩ := stateCodes hq
  obtain ⟨a, f, d, hd, hb⟩ := symCodes
  have hstep := mapStep M f d g r hd hg
  refine ⟨a, s, M.map f d g r, ?_⟩
  rintro w v t ⟨j, hj, q, hr, hh⟩
  refine ⟨j, hj, g q, ?_, ?_⟩
  · have h := hstep.iterate_right j (some ⟨default, Tape.mk₁ (w.map embedSym)⟩)
    change (Option.map (TM0.Cfg.map f g)) (LocalTape.run M ⟨default, Tape.mk₁ (w.map embedSym)⟩ j) =
      (fun u => u.bind (TM0.step (M.map f d g r)))^[j]
        (Option.map (TM0.Cfg.map f g) (some ⟨default, Tape.mk₁ (w.map embedSym)⟩)) at h
    rw [hr] at h
    simp only [Option.map_some, TM0.Cfg.map, hzero, mapTape f hb] at h
    exact h.symm
  · have h := M.map_step f d g r (S := Set.univ) hd (fun q _ => hg q)
      ⟨q, Tape.mk₁ (v.map embedSym)⟩ (Set.mem_univ _)
    rw [hh] at h
    simp only [Option.map_none, TM0.Cfg.map, mapTape f hb] at h
    exact h.symm

/-- **Master Theorem (Two-Zone Single-Tape Compiler, Lemma 10.4):**
For any fixed `sys : TwoZone.System`, there exists a single fixed numbered
`TM0.Machine (Fin (a+3)) (Fin (s+1))` such that for every input `w`, output `v`,
and resource counts `(G, S, N₀, L₀, S₀)`, any valid run of `sys` compiles to a
TM0 computation halting in at most
`24 * ((G + N₀ + 1) * (1 + S + S₀) + N₀ * (L₀ + 1) * (1 + S₀))` steps. -/
theorem compile (sys : System) :
    ∃ a s : ℕ, ∃ M : TM0.Machine (Fin (a + 3)) (Fin (s + 1)),
      ∀ {w v : ECSolve.Specification.Bits} {G S N₀ L₀ S₀ : ℕ},
        sys.Runs w v G S N₀ L₀ S₀ →
        ECSolve.Specification.halts M w v
          (24 * ((G + N₀ + 1) * (1 + S + S₀) + N₀ * (L₀ + 1) * (1 + S₀))) := by
  obtain ⟨a, s, M, hm⟩ := number_tape_sym (inferInstance : Finite (Control sys)) (machine sys)
  refine ⟨a, s, M, fun {w v G S N₀ L₀ S₀} hr => hm ?_⟩
  obtain ⟨j, hj, hrun, hstop⟩ := simulate_executes hr
  have hstart : twoZoneTape (io w []) (io [] []) = Tape.mk₁ (w.map embedSym) := by
    simp [twoZoneTape, Tape.mk₁, Tape.mk₂]
  have hend : storeList (io v []) = v.map embedSym := storeList_io v
  rw [hstart, hend] at hrun
  rw [hend] at hstop
  refine ⟨j, hj.trans ?_, .halted, hrun, hstop⟩
  apply Nat.mul_le_mul_left 24
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _

end TwoZone

/-! ## Part D: Bridge to `SqrtTwelveRate.Schedule` and `ECSolve.Specification.rate` -/

section RateBridge

open Filter Real ECIdentity.Rate SqrtTwelveRate SqrtTwelveInterface ECSolve.Specification

/-- Monotonicity of `ECSolve.Specification.halts` in the step budget. -/
theorem halts_mono {a s : ℕ} {M : TM0.Machine (Fin (a + 3)) (Fin (s + 1))}
    {w v : Bits} {t₁ t₂ : ℕ} (h : halts M w v t₁) (hle : t₁ ≤ t₂) :
    halts M w v t₂ := by
  obtain ⟨j, hj, q, hr, hs⟩ := h
  exact ⟨j, hj.trans hle, q, hr, hs⟩

/-- Raw compiled step budget from `TwoZone.compile`. -/
def compiledTime (G S N₀ L₀ S₀ : ℕ) : ℕ :=
  24 * ((G + N₀ + 1) * (1 + S + S₀) + N₀ * (L₀ + 1) * (1 + S₀))

private theorem overhead_mono {C₁ C₂ : ℝ} {n : ℕ} (hC : C₁ ≤ C₂) :
    overhead C₁ n ≤ overhead C₂ n := by
  unfold overhead
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _))

private theorem twentyFour_le_overhead {C : ℝ} {n : ℕ} (hC : 5 ≤ C) (hn : 1 < n) :
    (24 : ℝ) ≤ overhead C n := by
  unfold overhead
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.le
  have hsq : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.mpr hn1
  have hexp : (5 : ℝ) ≤ C * √(n : ℝ) :=
    hC.trans (le_mul_of_one_le_right (by linarith) hsq)
  calc
    (24 : ℝ) ≤ (2 : ℝ) ^ (5 : ℝ) := by norm_num
    _ ≤ (2 : ℝ) ^ (C * √(n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

/-- Any five stage bounds meeting the `SqrtTwelveRate` asymptotic budgets yield a
`SqrtTwelveRate.Schedule` for `compiledTime`. -/
theorem compiledTime_schedule {n G S N₀ L₀ S₀ : ℕ} {C : ℝ}
    (hn : 1 < n)
    (hG : (G : ℝ) ≤ overhead C n * outerOps n)
    (hS : (S : ℝ) ≤ overhead C n * scan n)
    (hN : (N₀ : ℝ) ≤ overhead C n * nodes n)
    (hL : (L₀ : ℝ) ≤ overhead C n * nodeTime n)
    (hS₀ : (S₀ : ℝ) ≤ overhead C n) :
    Schedule n (max C 5) (compiledTime G S N₀ L₀ S₀) G S N₀ L₀ S₀ := by
  let C' := max C 5
  have hCC' : C ≤ C' := le_max_left _ _
  have h5C' : 5 ≤ C' := le_max_right _ _
  have hoh : overhead C n ≤ overhead C' n := overhead_mono hCC'
  refine ⟨by linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hG.trans (mul_le_mul_of_nonneg_right hoh (by unfold outerOps Y B; positivity))
  · exact hS.trans (mul_le_mul_of_nonneg_right hoh (by unfold scan Y B; positivity))
  · exact hN.trans (mul_le_mul_of_nonneg_right hoh (by unfold nodes Y B; positivity))
  · exact hL.trans (mul_le_mul_of_nonneg_right hoh (by unfold nodeTime Y B; positivity))
  · exact hS₀.trans hoh
  · unfold compiledTime
    push_cast
    exact mul_le_mul_of_nonneg_right (twentyFour_le_overhead h5C' hn) (by positivity)

/-- **Part D Bridge Theorem:**
Combining `TwoZone.compile` with `SqrtTwelveRate.exact_clock` and
`SqrtTwelveInterface.rate_at_v1` produces a single fixed numbered `TM0.Machine`
and a clock `t : ℕ → ℕ` satisfying `ECSolve.Specification.rate t √12` whenever
a `TwoZone.System` achieves the five `Schedule` stage bounds. -/
theorem twoZone_rate_sqrt12 {I : Type*} {X V : I → Bits} {Q : I → ℕ}
    (sys : TwoZone.System)
    (G S N₀ L₀ S₀ : ℕ → ℕ)
    (hrun : ∀ i, sys.Runs (X i) (V i) (G (Q i)) (S (Q i)) (N₀ (Q i)) (L₀ (Q i)) (S₀ (Q i)))
    {C : ℝ}
    (hG : ∀ᶠ q in atTop, (G q : ℝ) ≤ overhead C (bits q) * outerOps (bits q))
    (hS : ∀ᶠ q in atTop, (S q : ℝ) ≤ overhead C (bits q) * scan (bits q))
    (hN : ∀ᶠ q in atTop, (N₀ q : ℝ) ≤ overhead C (bits q) * nodes (bits q))
    (hL : ∀ᶠ q in atTop, (L₀ q : ℝ) ≤ overhead C (bits q) * nodeTime (bits q))
    (hS₀ : ∀ᶠ q in atTop, (S₀ q : ℝ) ≤ overhead C (bits q)) :
    ∃ a s : ℕ, ∃ M : TM0.Machine (Fin (a + 3)) (Fin (s + 1)), ∃ t : ℕ → ℕ,
      ECSolve.Specification.rate t (Real.sqrt 12) ∧
      ∀ i, ECSolve.Specification.halts M (X i) (V i) (t (Q i)) := by
  obtain ⟨a, s, M, hcomp⟩ := TwoZone.compile sys
  let raw : ℕ → ℕ := fun q => compiledTime (G q) (S q) (N₀ q) (L₀ q) (S₀ q)
  have hsched : ∀ᶠ q in atTop,
      ∃ g s' n' l' a', Schedule (bits q) (max C 5) (raw q) g s' n' l' a' := by
    filter_upwards [hG, hS, hN, hL, hS₀] with q hGq hSq hNq hLq hS₀q
    exact ⟨G q, S q, N₀ q, L₀ q, S₀ q,
      compiledTime_schedule (bits_gt_one q) hGq hSq hNq hLq hS₀q⟩
  obtain ⟨hdom, hrate⟩ := SqrtTwelveInterface.rate_at_v1 hsched
  refine ⟨a, s, M, clock raw, hrate, fun i => ?_⟩
  exact halts_mono (hcomp (hrun i)) (hdom (Q i))

/-- Direct reduction from a `TwoZone.System` meeting the `Schedule` bounds to
`ECSolve.Specification.SearchAt √12`. -/
theorem twoZone_searchAt_sqrt12
    (sys : TwoZone.System)
    (G S N₀ L₀ S₀ : ℕ → ℕ)
    (hrun : ∀ D : ECSolve.Primary.CurveInput, ∃ z : Option ℕ,
      correct D z ∧ sys.Runs (input D) (output z) (G D.q) (S D.q) (N₀ D.q) (L₀ D.q) (S₀ D.q))
    {C : ℝ}
    (hG : ∀ᶠ q in atTop, (G q : ℝ) ≤ overhead C (bits q) * outerOps (bits q))
    (hS : ∀ᶠ q in atTop, (S q : ℝ) ≤ overhead C (bits q) * scan (bits q))
    (hN : ∀ᶠ q in atTop, (N₀ q : ℝ) ≤ overhead C (bits q) * nodes (bits q))
    (hL : ∀ᶠ q in atTop, (L₀ q : ℝ) ≤ overhead C (bits q) * nodeTime (bits q))
    (hS₀ : ∀ᶠ q in atTop, (S₀ q : ℝ) ≤ overhead C (bits q)) :
    SearchAt (Real.sqrt 12) := by
  choose z hz hsys using hrun
  obtain ⟨a, s, M, t, hrate, hhalts⟩ :=
    twoZone_rate_sqrt12 (X := input) (V := fun D => output (z D)) (Q := fun D => D.q)
      sys G S N₀ L₀ S₀ hsys hG hS hN hL hS₀
  exact ⟨a, s, M, t, hrate, fun D => ⟨z D, hz D, hhalts D⟩⟩

/-- Direct reduction from a `TwoZone.System` meeting the `Schedule` bounds to
`ECSolve.Specification.OrderAndSearchAt √12`. -/
theorem twoZone_orderAndSearchAt_sqrt12
    (sys : TwoZone.System)
    (G S N₀ L₀ S₀ : ℕ → ℕ)
    (hrun : ∀ D : ECSolve.Primary.CurveInput, ∃ r : ℕ, ∃ z : Option ℕ,
      correctPair D r z ∧
      sys.Runs (input D) (pair (number r) (output z)) (G D.q) (S D.q) (N₀ D.q) (L₀ D.q) (S₀ D.q))
    {C : ℝ}
    (hG : ∀ᶠ q in atTop, (G q : ℝ) ≤ overhead C (bits q) * outerOps (bits q))
    (hS : ∀ᶠ q in atTop, (S q : ℝ) ≤ overhead C (bits q) * scan (bits q))
    (hN : ∀ᶠ q in atTop, (N₀ q : ℝ) ≤ overhead C (bits q) * nodes (bits q))
    (hL : ∀ᶠ q in atTop, (L₀ q : ℝ) ≤ overhead C (bits q) * nodeTime (bits q))
    (hS₀ : ∀ᶠ q in atTop, (S₀ q : ℝ) ≤ overhead C (bits q)) :
    OrderAndSearchAt (Real.sqrt 12) := by
  choose r z hrz hsys using hrun
  obtain ⟨a, s, M, t, hrate, hhalts⟩ :=
    twoZone_rate_sqrt12 (X := input) (V := fun D => pair (number (r D)) (output (z D)))
      (Q := fun D => D.q) sys G S N₀ L₀ S₀ hsys hG hS hN hL hS₀
  exact ⟨a, s, M, t, hrate, fun D => ⟨r D, z D, hrz D, hhalts D⟩⟩

end RateBridge

end Sqrt12.TwoZoneTape

#print axioms Sqrt12.TwoZoneTape.simulate_space_executes
#print axioms Sqrt12.TwoZoneTape.simulate_space
#print axioms Sqrt12.TwoZoneTape.InPlace.simulate_step
#print axioms Sqrt12.TwoZoneTape.InPlace.simulate_space_executes
#print axioms Sqrt12.TwoZoneTape.InPlace.simulate_space
#print axioms Sqrt12.TwoZoneTape.LeftZone.simulate_left_return
#print axioms Sqrt12.TwoZoneTape.TwoZone.simulate_executes
#print axioms Sqrt12.TwoZoneTape.TwoZone.compile
#print axioms Sqrt12.TwoZoneTape.twoZone_rate_sqrt12
#print axioms Sqrt12.TwoZoneTape.twoZone_searchAt_sqrt12
#print axioms Sqrt12.TwoZoneTape.twoZone_orderAndSearchAt_sqrt12
