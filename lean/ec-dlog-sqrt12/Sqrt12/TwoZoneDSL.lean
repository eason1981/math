import Sqrt12.TwoZoneTape
import Sqrt12.StackLoop
import ECSolve.TraceCRTBit

/-!
# Compositional Space-Bounded DSL for `StackVM` and `TwoZone.System`

Provides a reusable, zero-sorry programming & space-bounded array library for:

1. **Part 1 (`StackVM` Space-Bounded Combinators & Arrays):**
   - Exact equivalence between `TwoZoneTape.SpaceRuns` and `StackLoop.SpaceRuns`.
   - `P_spaceRuns`: compiles any `BinaryPT.P X f` (using `BinaryPT.arithmetic`) to a
     space-bounded `StackVM.Machine`.
   - Compositional combinators: `seq_space`, `branchBit`, `iterLoop`, `flip_space`,
     `swapAuxWork`, and `WorkFree` framing.
   - Space-bounded tree movement (`stash`, `restore`, `duplicate`, `discard`, `pairTag`,
     `unpairTag`, `pushWord`, `tagTree`, `untagWord`).
   - Linear-time, space-bounded array-of-trees primitives (`arrayBits`, `arrayRevToAux`,
     `arrayRevFromAux`, `arrayMap`, `arrayFold`, `arrayGet`, `arraySet`, `arrayZip`).

2. **Part 2 (`TwoZoneProg` Compositional DSL for `TwoZone.System`):**
   - `TwoZoneProg inner` with two-sided operational semantics `TwoZoneProg.Runs`
     and direct lowering `TwoZoneProg.toSystem`.
   - Combinators: `liftR`, `liftL`, `seq`, `branch`, `iterLoop`, `moveTaggedRL`,
     `moveTaggedLR`, `callInner`, and `callInnerTree`.
-/

namespace Sqrt12.TwoZoneDSL

open ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT ECSolve.TraceCRT.BinaryPT.StackVM
open ECSolve.TraceCRT.BinaryPT.SingleTape
open Sqrt12.TwoZoneTape

/-! ## Section 1: `SpaceExecutes` / `SpaceRuns` Unification & Core `StackVM` Combinators -/

section CoreSpaceVM

variable {m m₁ m₂ : StackVM.Machine} {c : m.State} {s t u : Store} {n n₁ n₂ W W₁ W₂ : ℕ}

/-- Exact equivalence between `TwoZoneTape.SpaceExecutes` and `StackLoop.SpaceExecutes`. -/
theorem spaceExecutes_iff_stackLoop :
    TwoZoneTape.SpaceExecutes m W c t n ↔ Sqrt12.StackLoop.SpaceExecutes m c t n W := by
  constructor
  · intro h
    induction h with
    | done s n hw => exact .done s n W hw
    | next hw _ ih => exact .next hw ih
  · intro h
    induction h with
    | done s n _ hw => exact .done s n hw
    | next hw _ ih => exact .next hw ih

/-- Exact equivalence between `TwoZoneTape.SpaceRuns` and `StackLoop.SpaceRuns`. -/
theorem spaceRuns_iff_stackLoop :
    TwoZoneTape.SpaceRuns m s t n W ↔ Sqrt12.StackLoop.SpaceRuns m s t n W :=
  spaceExecutes_iff_stackLoop

theorem spaceExecutes_final_width (h : SpaceExecutes m W c t n) : width t ≤ W :=
  (spaceExecutes_iff_stackLoop.mp h).final_width

theorem spaceRuns_width_start (h : SpaceRuns m s t n W) : width s ≤ W :=
  SpaceExecutes.width_start h

theorem spaceRuns_width_end (h : SpaceRuns m s t n W) : width t ≤ W :=
  spaceExecutes_final_width h

theorem spaceExecutes_of_executes (h : m.Executes c t n) :
    SpaceExecutes m (width c.2 + 2 * n) c t n :=
  spaceExecutes_iff_stackLoop.mpr (Sqrt12.StackLoop.SpaceExecutes.of_executes h)

theorem spaceRuns_of_runs (h : m.Runs s t n) :
    SpaceRuns m s t n (width s + 2 * n) :=
  spaceExecutes_of_executes h

theorem spaceExecutes_redirect_to {m' : StackVM.Machine}
    (h : SpaceExecutes m W c t n₁)
    (f : m.Q → m'.Q) (k : Option m'.Q)
    (sim : ∀ q v, m'.trans (f q) v = Machine.redirect f k (m.trans q v))
    (tail : SpaceExecutes m' W (k, t) u n₂) :
    SpaceExecutes m' W (Machine.redirect f k c) u (n₁ + n₂) :=
  spaceExecutes_iff_stackLoop.mpr
    ((spaceExecutes_iff_stackLoop.mp h).redirect_to f k sim (spaceExecutes_iff_stackLoop.mp tail))

/-- Single-step `SpaceRuns` for `Machine.atom`. -/
theorem atom_space (a : View → Action) (s : Store) :
    SpaceRuns (Machine.atom a) s (perform s (a (observe s))) 1
      (max (width s) (width (perform s (a (observe s))))) :=
  .next (le_max_left _ _) (.done _ 0 (le_max_right _ _))

/-- Sequential composition of `SpaceRuns`, adding steps and taking `max` width. -/
theorem seq_space (h₁ : SpaceRuns m₁ s t n₁ W₁) (h₂ : SpaceRuns m₂ t u n₂ W₂) :
    SpaceRuns (m₁.seq m₂) s u (n₁ + n₂) (max W₁ W₂) :=
  spaceRuns_iff_stackLoop.mpr
    ((spaceRuns_iff_stackLoop.mp (h₁.mono le_rfl (le_max_left W₁ W₂))).seq
      (spaceRuns_iff_stackLoop.mp (h₂.mono le_rfl (le_max_right W₁ W₂))))

theorem branch_yes_space {g : View → Bool} (hg : g (observe s) = true)
    (h₁ : SpaceRuns m₁ s t n W) :
    SpaceRuns (Machine.branch g m₁ m₂) s t (n + 1) W :=
  spaceRuns_iff_stackLoop.mpr
    (Sqrt12.StackLoop.SpaceRuns.yes hg (spaceRuns_iff_stackLoop.mp h₁))

theorem branch_no_space {g : View → Bool} (hg : g (observe s) = false)
    (h₂ : SpaceRuns m₂ s t n W) :
    SpaceRuns (Machine.branch g m₁ m₂) s t (n + 1) W :=
  spaceRuns_iff_stackLoop.mpr
    (Sqrt12.StackLoop.SpaceRuns.no hg (spaceRuns_iff_stackLoop.mp h₂))

theorem loop_stop_space {g : View → Bool} (hg : g (observe s) = false) (hw : width s ≤ W)
    (body : StackVM.Machine) :
    SpaceRuns (Machine.loop g body) s s 1 W :=
  spaceRuns_iff_stackLoop.mpr (Sqrt12.StackLoop.SpaceRuns.loop_stop hg hw body)

theorem loop_go_space {g : View → Bool} (hg : g (observe s) = true)
    (hb : SpaceRuns m₁ s t n₁ W) (hl : SpaceRuns (Machine.loop g m₁) t u n₂ W) :
    SpaceRuns (Machine.loop g m₁) s u (n₁ + n₂ + 1) W :=
  spaceRuns_iff_stackLoop.mpr
    (Sqrt12.StackLoop.SpaceRuns.loop_go hg
      (spaceRuns_iff_stackLoop.mp hb) (spaceRuns_iff_stackLoop.mp hl))

theorem loop_series_space {g : View → Bool} (states : ℕ → Store) (N stepTime W : ℕ)
    (hgo : ∀ j < N, g (observe (states j)) = true)
    (hstep : ∀ j < N, SpaceRuns m (states j) (states (j + 1)) stepTime W)
    (hend : g (observe (states N)) = false)
    (hwend : width (states N) ≤ W) :
    SpaceRuns (Machine.loop g m) (states 0) (states N) (N * (stepTime + 1) + 1) W :=
  spaceRuns_iff_stackLoop.mpr
    (Sqrt12.StackLoop.SpaceRuns.loop_series states N stepTime W hgo
      (fun j hj => spaceRuns_iff_stackLoop.mp (hstep j hj)) hend hwend)

/-- Tight space-bounded compilation of any `BinaryPT.P X f`. -/
theorem P_spaceRuns_tight {I : Type} {X : I → Tree} {A : I → Type} [∀ i, Pack (A i)]
    {f : ∀ i, A i} (h : P X f) :
    ∃ M : StackVM.Machine, ∃ k : ℕ, ∀ i, ∀ s u : Word,
      SpaceRuns M (io ((X i).bits ++ s) u) (io ((encode (f i)).bits ++ s) u)
        (((X i).width + 2) ^ k)
        (max (2 * (X i).width + s.length) u.length + 2 * ((X i).width + 2) ^ k) := by
  obtain ⟨M, k, hM⟩ := Sqrt12.StackLoop.P_spaceMachineSuffix h BinaryPT.arithmetic
  exact ⟨M, k, fun i s u => spaceRuns_iff_stackLoop.mpr (hM i s u)⟩

/-- Space-bounded compilation of any `BinaryPT.P X f` with additive space bound
`(X i).width + s.length + u.length + ((X i).width + 2)^k`. -/
theorem P_spaceRuns {I : Type} {X : I → Tree} {A : I → Type} [∀ i, Pack (A i)]
    {f : ∀ i, A i} (h : P X f) :
    ∃ M : StackVM.Machine, ∃ k : ℕ, ∀ i, ∀ s u : Word,
      SpaceRuns M (io ((X i).bits ++ s) u) (io ((encode (f i)).bits ++ s) u)
        (((X i).width + 2) ^ k)
        ((X i).width + s.length + u.length + ((X i).width + 2) ^ k) := by
  obtain ⟨M, k, hM⟩ := P_spaceRuns_tight h
  refine ⟨M, k + 1, fun i s u => ?_⟩
  have hpow : 1 ≤ ((X i).width + 2) ^ k := Nat.one_le_pow k ((X i).width + 2) (by omega)
  have htime : ((X i).width + 2) ^ k ≤ ((X i).width + 2) ^ (k + 1) := by
    rw [Nat.pow_succ]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hdom : (X i).width + 2 * ((X i).width + 2) ^ k ≤ ((X i).width + 2) ^ (k + 1) := by
    rw [Nat.pow_succ, Nat.mul_add]
    have hw : (X i).width ≤ ((X i).width + 2) ^ k * (X i).width :=
      Nat.le_mul_of_pos_left (X i).width (by omega)
    omega
  exact (hM i s u).mono htime (by omega)

/-! ### Bank Permutations (`flip`, `swapAuxWork`) and `WorkFree` Framing -/

/-- Maximum length across all 64 work stacks. -/
def workWidth (w : Fin 64 → Word) : ℕ :=
  Finset.univ.sup fun j => (w j).length

/-- Store with explicit `main`, `aux`, and `work` banks (empty `buffer` and `marks`). -/
def ioWork (m a : Word) (w : Fin 64 → Word) : Store :=
  ⟨m, a, [], [], w⟩

@[simp] theorem ioWork_empty (m a : Word) : ioWork m a (fun _ => []) = io m a := rfl

@[simp] theorem workWidth_empty : workWidth (fun _ => []) = 0 :=
  Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ => le_rfl)

theorem workWidth_le_iff (w : Fin 64 → Word) (n : ℕ) :
    workWidth w ≤ n ↔ ∀ j, (w j).length ≤ n := by
  simp [workWidth]

theorem le_workWidth (w : Fin 64 → Word) (j : Fin 64) : (w j).length ≤ workWidth w :=
  Finset.le_sup (f := fun i => (w i).length) (Finset.mem_univ j)

theorem width_io_two (s a : Word) : width (io s a) = max s.length a.length := by
  simp [width, io]

theorem width_ioWork (m a : Word) (w : Fin 64 → Word) :
    width (ioWork m a w) = max m.length (max a.length (workWidth w)) := by
  simp [width, ioWork, workWidth]

theorem width_flip (s : Store) : width s.flip = width s := by
  apply le_antisymm
  · rw [width_le_iff]
    have h := (width_le_iff s (width s)).mp le_rfl
    exact ⟨h.2.1, h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  · rw [width_le_iff]
    have h := (width_le_iff s.flip (width s.flip)).mp le_rfl
    exact ⟨h.2.1, h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem flip_spaceExecutes (h : SpaceExecutes m W c t n) :
    SpaceExecutes m.flip W (c.1, c.2.flip) t.flip n := by
  induction h with
  | done s n hw => exact .done s.flip n (by rwa [width_flip])
  | next hw _ ih => exact .next (by rwa [width_flip]) ih

theorem flip_space (h : SpaceRuns m s t n W) :
    SpaceRuns m.flip s.flip t.flip n W :=
  flip_spaceExecutes h

/-- Swap `aux` and `work k` in a `Bank`. -/
def swapAuxWorkBank {α : Type} (k : Fin 64) (s : Bank α) : Bank α :=
  ⟨s.main, s.work k, s.buffer, s.marks, fun j => if j = k then s.aux else s.work j⟩

theorem swapAuxWorkBank_invol {α : Type} (k : Fin 64) (s : Bank α) :
    swapAuxWorkBank k (swapAuxWorkBank k s) = s := by
  rcases s with ⟨m, a, b, d, w⟩
  simp only [swapAuxWorkBank, ite_true, Bank.mk.injEq, true_and]
  funext j
  by_cases hj : j = k <;> simp [hj]

theorem observe_swapAuxWork (k : Fin 64) (s : Store) :
    observe (swapAuxWorkBank k s) = swapAuxWorkBank k (observe s) := by
  rcases s with ⟨m, a, b, d, w⟩
  simp only [observe, swapAuxWorkBank, Bank.mk.injEq, true_and]
  funext j
  by_cases hj : j = k <;> simp [hj]

theorem perform_swapAuxWork (k : Fin 64) (s : Store) (act : Action) :
    perform (swapAuxWorkBank k s) (swapAuxWorkBank k act) = swapAuxWorkBank k (perform s act) := by
  rcases s with ⟨m, a, b, d, w⟩
  rcases act with ⟨am, aa, ab, ad, aw⟩
  simp only [perform, swapAuxWorkBank, Bank.mk.injEq, true_and]
  funext j
  by_cases hj : j = k <;> simp [hj]

private theorem width_swapAuxWork_le (k : Fin 64) (s : Store) :
    width (swapAuxWorkBank k s) ≤ width s := by
  have h := (width_le_iff s (width s)).mp le_rfl
  rw [width_le_iff]
  refine ⟨h.1, h.2.2.2.2 k, h.2.2.1, h.2.2.2.1, fun j => ?_⟩
  simp only [swapAuxWorkBank]
  split_ifs
  · exact h.2.1
  · exact h.2.2.2.2 j

theorem width_swapAuxWork (k : Fin 64) (s : Store) :
    width (swapAuxWorkBank k s) = width s := by
  apply le_antisymm (width_swapAuxWork_le k s)
  simpa only [swapAuxWorkBank_invol] using width_swapAuxWork_le k (swapAuxWorkBank k s)

/-- Conjugate a `StackVM.Machine` so `aux` and `work k` exchange roles. -/
def swapAuxWorkMachine (k : Fin 64) (m : StackVM.Machine) : StackVM.Machine where
  Q := m.Q
  start := m.start
  trans q v :=
    let p := m.trans q (swapAuxWorkBank k v)
    (p.1, swapAuxWorkBank k p.2)

theorem swapAuxWork_spaceExecutes (k : Fin 64) (h : SpaceExecutes m W c t n) :
    SpaceExecutes (swapAuxWorkMachine k m) W (c.1, swapAuxWorkBank k c.2) (swapAuxWorkBank k t) n := by
  induction h with
  | done s n hw => exact .done (swapAuxWorkBank k s) n (by rwa [width_swapAuxWork])
  | @next q s t n hw _ ih =>
    apply SpaceExecutes.next (by rwa [width_swapAuxWork])
    simpa only [Machine.step, swapAuxWorkMachine, observe_swapAuxWork,
      swapAuxWorkBank_invol, perform_swapAuxWork] using ih

theorem swapAuxWork_space (k : Fin 64) (h : SpaceRuns m s t n W) :
    SpaceRuns (swapAuxWorkMachine k m) (swapAuxWorkBank k s) (swapAuxWorkBank k t) n W :=
  swapAuxWork_spaceExecutes k h

/-- A `StackVM.Machine` that neither inspects nor modifies any `work` stack. -/
def WorkFree (m : StackVM.Machine) : Prop :=
  ∀ q (v₁ v₂ : View),
    v₁.main = v₂.main → v₁.aux = v₂.aux → v₁.buffer = v₂.buffer → v₁.marks = v₂.marks →
    m.trans q v₁ = m.trans q v₂ ∧ ∀ i, (m.trans q v₁).2.work i = .keep

namespace WorkFree

theorem atom {a : View → Action}
    (ha : ∀ v₁ v₂, v₁.main = v₂.main → v₁.aux = v₂.aux → v₁.buffer = v₂.buffer →
      v₁.marks = v₂.marks → a v₁ = a v₂ ∧ ∀ i, (a v₁).work i = .keep) :
    WorkFree (Machine.atom a) := by
  intro _ v₁ v₂ hm ha' hb hd
  obtain ⟨heq, hk⟩ := ha v₁ v₂ hm ha' hb hd
  exact ⟨congrArg (none, ·) heq, hk⟩

theorem seq {a b : StackVM.Machine} (ha : WorkFree a) (hb : WorkFree b) :
    WorkFree (a.seq b) := by
  rintro (q | q) v₁ v₂ hm ha' hb' hd
  · obtain ⟨heq, hk⟩ := ha q v₁ v₂ hm ha' hb' hd
    exact ⟨by simp [Machine.seq, heq], hk⟩
  · obtain ⟨heq, hk⟩ := hb q v₁ v₂ hm ha' hb' hd
    exact ⟨by simp [Machine.seq, heq], hk⟩

theorem branch {g : View → Bool} {a b : StackVM.Machine}
    (hg : ∀ v₁ v₂, v₁.main = v₂.main → v₁.aux = v₂.aux → v₁.buffer = v₂.buffer →
      v₁.marks = v₂.marks → g v₁ = g v₂)
    (ha : WorkFree a) (hb : WorkFree b) :
    WorkFree (Machine.branch g a b) := by
  intro q v₁ v₂ hm ha' hb' hd
  cases q with
  | none => exact ⟨by simp [Machine.branch, hg v₁ v₂ hm ha' hb' hd], fun _ => rfl⟩
  | some q =>
    cases q with
    | inl q =>
      obtain ⟨heq, hk⟩ := ha q v₁ v₂ hm ha' hb' hd
      exact ⟨by simp [Machine.branch, heq], hk⟩
    | inr q =>
      obtain ⟨heq, hk⟩ := hb q v₁ v₂ hm ha' hb' hd
      exact ⟨by simp [Machine.branch, heq], hk⟩

theorem loop {g : View → Bool} {a : StackVM.Machine}
    (hg : ∀ v₁ v₂, v₁.main = v₂.main → v₁.aux = v₂.aux → v₁.buffer = v₂.buffer →
      v₁.marks = v₂.marks → g v₁ = g v₂)
    (ha : WorkFree a) :
    WorkFree (Machine.loop g a) := by
  intro q v₁ v₂ hm ha' hb' hd
  cases q with
  | none => exact ⟨by simp [Machine.loop, hg v₁ v₂ hm ha' hb' hd], fun _ => rfl⟩
  | some q =>
    obtain ⟨heq, hk⟩ := ha q v₁ v₂ hm ha' hb' hd
    exact ⟨by simp [Machine.loop, heq], hk⟩

theorem flip {a : StackVM.Machine} (ha : WorkFree a) : WorkFree a.flip := by
  intro q v₁ v₂ hm ha' hb hd
  obtain ⟨heq, hk⟩ := ha q v₁.flip v₂.flip ha' hm hb hd
  exact ⟨by simp [Machine.flip, heq], hk⟩

private theorem width_withWork (s : Store) (w : Fin 64 → Word) :
    width { s with work := w } ≤ max (width s) (workWidth w) := by
  have hs := (width_le_iff s (width s)).mp le_rfl
  rw [width_le_iff]
  exact ⟨hs.1.trans (le_max_left _ _), hs.2.1.trans (le_max_left _ _),
    hs.2.2.1.trans (le_max_left _ _), hs.2.2.2.1.trans (le_max_left _ _),
    fun j => (le_workWidth w j).trans (le_max_right _ _)⟩

/-- Framing theorem: any `WorkFree` execution preserves an arbitrary `work` bank `w`. -/
theorem spaceExecutes (hf : WorkFree m) (h : SpaceExecutes m W c t n) (w : Fin 64 → Word) :
    SpaceExecutes m (max W (workWidth w)) (c.1, { c.2 with work := w }) { t with work := w } n := by
  induction h with
  | done s n hw =>
    exact .done { s with work := w } n ((width_withWork s w).trans (max_le_max_right _ hw))
  | @next q s t n hw _ ih =>
    apply SpaceExecutes.next ((width_withWork s w).trans (max_le_max_right _ hw))
    obtain ⟨heq, hk⟩ := hf q (observe { s with work := w }) (observe s) rfl rfl rfl rfl
    have hstep : m.step (some q, { s with work := w }) =
        ((m.step (some q, s)).1, { (m.step (some q, s)).2 with work := w }) := by
      simp only [Machine.step, heq, perform, Prod.mk.injEq, Bank.mk.injEq, true_and]
      funext i
      have hki : (m.trans q (observe s)).2.work i = .keep := by rw [← heq]; exact hk i
      rw [hki]
      rfl
    rw [hstep]
    exact ih

theorem spaceRuns (hf : WorkFree m) (h : SpaceRuns m s t n W) (w : Fin 64 → Word) :
    SpaceRuns m { s with work := w } { t with work := w } n (max W (workWidth w)) :=
  hf.spaceExecutes h w

/-- Run `swapAuxWorkMachine k m` on `(main, work k)`, preserving `aux` and all other `work` slots. -/
theorem swapAuxWork_spaceRuns (hf : WorkFree m) (k : Fin 64) {ms mt as at_ : Word}
    (h : SpaceRuns m (io ms as) (io mt at_) n W)
    (auxKeep : Word) (w : Fin 64 → Word) (hwk : w k = as) :
    SpaceRuns (swapAuxWorkMachine k m) (ioWork ms auxKeep w)
      (ioWork mt auxKeep (Function.update w k at_)) n
      (max W (max auxKeep.length (workWidth w))) := by
  let w' : Fin 64 → Word := Function.update w k auxKeep
  have h1 := hf.spaceRuns h w'
  have h2 := swapAuxWork_space k h1
  have hstart : swapAuxWorkBank k { io ms as with work := w' } = ioWork ms auxKeep w := by
    simp only [io, ioWork, swapAuxWorkBank, Bank.mk.injEq, true_and]
    refine ⟨by simp [w'], ?_⟩
    funext j
    by_cases hj : j = k
    · subst hj; simp [hwk]
    · simp [w', hj]
  have hend : swapAuxWorkBank k { io mt at_ with work := w' } =
      ioWork mt auxKeep (Function.update w k at_) := by
    simp only [io, ioWork, swapAuxWorkBank, Bank.mk.injEq, true_and]
    refine ⟨by simp [w'], ?_⟩
    funext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [w', hj]
  have hww : workWidth w' ≤ max auxKeep.length (workWidth w) := by
    rw [workWidth_le_iff]
    intro j
    by_cases hj : j = k
    · subst hj; simp [w']
    · simp only [w', Function.update_of_ne hj]
      exact (le_workWidth w j).trans (le_max_right _ _)
  rw [hstart, hend] at h2
  exact h2.mono le_rfl (max_le_max_left W hww)

end WorkFree

end CoreSpaceVM

/-! ## Section 2: `iterLoop`, `branchBit`, and Self-Delimiting Tree / Tagged Primitives -/

section TreeAndControlPrimitives

/-- Pop one bit from `main`. -/
def popMain : StackVM.Machine :=
  Machine.atom (fun _ => { idle with main := .pop })

/-- Push a constant bit `b` onto `main`. -/
def pushMainBit (b : Bool) : StackVM.Machine :=
  Machine.atom (fun _ => { idle with main := .push b })

/-- Push a constant bit `b` onto `aux`. -/
def pushAuxBit (b : Bool) : StackVM.Machine :=
  Machine.atom (fun _ => { idle with aux := .push b })

/-- Guard checking whether the top bit of `main` is `some true`. -/
def headMainTrue (v : View) : Bool := v.main.1 == some true

theorem workFree_popMain : WorkFree popMain :=
  WorkFree.atom fun _ _ _ _ _ _ => ⟨rfl, fun _ => rfl⟩

theorem workFree_pushMainBit (b : Bool) : WorkFree (pushMainBit b) :=
  WorkFree.atom fun _ _ _ _ _ _ => ⟨rfl, fun _ => rfl⟩

theorem workFree_pushAuxBit (b : Bool) : WorkFree (pushAuxBit b) :=
  WorkFree.atom fun _ _ _ _ _ _ => ⟨rfl, fun _ => rfl⟩

theorem headMainTrue_workFree (v₁ v₂ : View) (hm : v₁.main = v₂.main) :
    headMainTrue v₁ = headMainTrue v₂ := by
  simp [headMainTrue, hm]

theorem popMain_space (b : Bool) (w u : Word) :
    SpaceRuns popMain (io (b :: w) u) (io w u) 1 (width (io (b :: w) u)) := by
  have h := atom_space (fun _ => { idle with main := .pop }) (io (b :: w) u)
  have hp : perform (io (b :: w) u) { idle with main := .pop } = io w u := rfl
  rw [hp] at h
  exact h.mono le_rfl (max_le le_rfl (by simp [width_io_two]; omega))

theorem popMain_empty_space (u : Word) :
    SpaceRuns popMain (io [] u) (io [] u) 1 (width (io [] u)) := by
  have h := atom_space (fun _ => { idle with main := .pop }) (io [] u)
  have hp : perform (io [] u) { idle with main := .pop } = io [] u := rfl
  rw [hp] at h
  exact h.mono le_rfl (max_le le_rfl le_rfl)

theorem pushMainBit_space (b : Bool) (w u : Word) :
    SpaceRuns (pushMainBit b) (io w u) (io (b :: w) u) 1 (width (io (b :: w) u)) := by
  have h := atom_space (fun _ => { idle with main := .push b }) (io w u)
  have hp : perform (io w u) { idle with main := .push b } = io (b :: w) u := rfl
  rw [hp] at h
  exact h.mono le_rfl (max_le (by simp [width_io_two]; omega) le_rfl)

theorem pushAuxBit_space (b : Bool) (w u : Word) :
    SpaceRuns (pushAuxBit b) (io w u) (io w (b :: u)) 1 (width (io w (b :: u))) := by
  have h := atom_space (fun _ => { idle with aux := .push b }) (io w u)
  have hp : perform (io w u) { idle with aux := .push b } = io w (b :: u) := rfl
  rw [hp] at h
  exact h.mono le_rfl (max_le (by simp [width_io_two]; omega) le_rfl)

/-- While-loop on `StackVM`: inspects top bit of `main`.
If `true`, pops it, runs `body`, and repeats; if `false` (or empty), pops it (if present) and halts. -/
def iterLoop (body : StackVM.Machine) : StackVM.Machine :=
  (Machine.loop headMainTrue (popMain.seq body)).seq popMain

theorem workFree_iterLoop {body : StackVM.Machine} (hb : WorkFree body) :
    WorkFree (iterLoop body) :=
  WorkFree.seq
    (WorkFree.loop (fun v₁ v₂ hm _ _ _ => headMainTrue_workFree v₁ v₂ hm)
      (WorkFree.seq workFree_popMain hb))
    workFree_popMain

/-- Inductive space-bounded theorem for `iterLoop`: given `N` iterations where each
iteration `j < N` runs `body` on `io (w j) (u j)` in `≤ T_step` steps and width `≤ W`
to `io (b (j+1) :: w (j+1)) (u (j+1))`, with `b j = true` for `j < N` and `b N = false`,
`iterLoop body` runs from `io (b 0 :: w 0) (u 0)` to `io (w N) (u N)` in
`≤ N * (T_step + 2) + 2` steps and width `≤ W + 1`. -/
theorem iterLoop_space (body : StackVM.Machine)
    (b : ℕ → Bool) (w u : ℕ → Word) (N T_step W : ℕ)
    (hgo : ∀ j < N, b j = true)
    (hbody : ∀ j < N,
      SpaceRuns body (io (w j) (u j)) (io (b (j + 1) :: w (j + 1)) (u (j + 1))) T_step W)
    (hend : b N = false)
    (hwend : width (io (w N) (u N)) ≤ W) :
    SpaceRuns (iterLoop body) (io (b 0 :: w 0) (u 0)) (io (w N) (u N))
      (N * (T_step + 2) + 2) (W + 1) := by
  let st : ℕ → Store := fun j => io (b j :: w j) (u j)
  have hloop : SpaceRuns (Machine.loop headMainTrue (popMain.seq body))
      (st 0) (st N) (N * ((1 + T_step) + 1) + 1) (W + 1) := by
    refine loop_series_space st N (1 + T_step) (W + 1) ?_ ?_ ?_ ?_
    · intro j hj
      simp [st, headMainTrue, observe, io, peek, hgo j hj]
    · intro j hj
      have hbj := hbody j hj
      have hwj : width (io (b j :: w j) (u j)) ≤ W + 1 := by
        have hws := spaceRuns_width_start hbj
        simp only [width_io_two, List.length_cons] at hws ⊢
        omega
      exact (seq_space ((popMain_space (b j) (w j) (u j)).mono le_rfl hwj)
        (hbj.mono le_rfl (Nat.le_succ W))).mono le_rfl (by simp)
    · simp [st, headMainTrue, observe, io, peek, hend]
    · simp only [st, width_io_two, List.length_cons] at hwend ⊢
      omega
  have hpop : SpaceRuns popMain (st N) (io (w N) (u N)) 1 (W + 1) := by
    refine (popMain_space (b N) (w N) (u N)).mono le_rfl ?_
    simp only [width_io_two, List.length_cons] at hwend ⊢
    omega
  have hall := seq_space hloop hpop
  have htime : N * ((1 + T_step) + 1) + 1 + 1 = N * (T_step + 2) + 2 := by ring
  simpa only [iterLoop, st, max_self, htime] using hall

/-- Variant of `iterLoop_space` when the loop terminates on an empty `main` stack. -/
theorem iterLoop_space_empty (body : StackVM.Machine)
    (m_st u : ℕ → Word) (N T_step W : ℕ)
    (hgo : ∀ j < N, ∃ w', m_st j = true :: w' ∧
      SpaceRuns body (io w' (u j)) (io (m_st (j + 1)) (u (j + 1))) T_step W)
    (hend : m_st N = [])
    (hwend : width (io [] (u N)) ≤ W) :
    SpaceRuns (iterLoop body) (io (m_st 0) (u 0)) (io [] (u N))
      (N * (T_step + 2) + 2) (W + 1) := by
  let st : ℕ → Store := fun j => io (m_st j) (u j)
  have hloop : SpaceRuns (Machine.loop headMainTrue (popMain.seq body))
      (st 0) (st N) (N * ((1 + T_step) + 1) + 1) (W + 1) := by
    refine loop_series_space st N (1 + T_step) (W + 1) ?_ ?_ ?_ ?_
    · intro j hj
      obtain ⟨w', hmw, _⟩ := hgo j hj
      simp [st, hmw, headMainTrue, observe, io, peek]
    · intro j hj
      obtain ⟨w', hmw, hbj⟩ := hgo j hj
      have hwj : width (io (true :: w') (u j)) ≤ W + 1 := by
        have hws := spaceRuns_width_start hbj
        simp only [width_io_two, List.length_cons] at hws ⊢
        omega
      rw [show st j = io (true :: w') (u j) from by simp [st, hmw]]
      exact (seq_space ((popMain_space true w' (u j)).mono le_rfl hwj)
        (hbj.mono le_rfl (Nat.le_succ W))).mono le_rfl (by simp)
    · simp [st, hend, headMainTrue, observe, io, peek]
    · simp only [st, hend]
      exact hwend.trans (Nat.le_succ W)
  have hpop : SpaceRuns popMain (st N) (io [] (u N)) 1 (W + 1) := by
    rw [show st N = io [] (u N) from by simp [st, hend]]
    exact (popMain_empty_space (u N)).mono le_rfl (hwend.trans (Nat.le_succ W))
  have hall := seq_space hloop hpop
  have htime : N * ((1 + T_step) + 1) + 1 + 1 = N * (T_step + 2) + 2 := by ring
  simpa only [iterLoop, st, max_self, htime] using hall

/-- Pop the top bit of `main` and branch to `mT` if `true`, else `mF`. -/
def branchBit (mT mF : StackVM.Machine) : StackVM.Machine :=
  Machine.branch headMainTrue (popMain.seq mT) (popMain.seq mF)

theorem workFree_branchBit {mT mF : StackVM.Machine} (hT : WorkFree mT) (hF : WorkFree mF) :
    WorkFree (branchBit mT mF) :=
  WorkFree.branch (fun v₁ v₂ hm _ _ _ => headMainTrue_workFree v₁ v₂ hm)
    (WorkFree.seq workFree_popMain hT) (WorkFree.seq workFree_popMain hF)

theorem branchBit_true_space {mT mF : StackVM.Machine} {w u : Word} {t : Store} {n W : ℕ}
    (h : SpaceRuns mT (io w u) t n W) :
    SpaceRuns (branchBit mT mF) (io (true :: w) u) t (n + 2) (W + 1) := by
  have hw : width (io (true :: w) u) ≤ W + 1 := by
    have hws := spaceRuns_width_start h
    simp only [width_io_two, List.length_cons] at hws ⊢
    omega
  have hseq := seq_space ((popMain_space true w u).mono le_rfl hw) (h.mono le_rfl (Nat.le_succ W))
  have hbr := branch_yes_space (m₂ := popMain.seq mF) (g := headMainTrue)
    (by simp [headMainTrue, observe, io, peek]) (hseq.mono (W' := W + 1) le_rfl (by omega))
  exact hbr.mono (by omega) le_rfl

theorem branchBit_false_space {mT mF : StackVM.Machine} {w u : Word} {t : Store} {n W : ℕ}
    (h : SpaceRuns mF (io w u) t n W) :
    SpaceRuns (branchBit mT mF) (io (false :: w) u) t (n + 2) (W + 1) := by
  have hw : width (io (false :: w) u) ≤ W + 1 := by
    have hws := spaceRuns_width_start h
    simp only [width_io_two, List.length_cons] at hws ⊢
    omega
  have hseq := seq_space ((popMain_space false w u).mono le_rfl hw) (h.mono le_rfl (Nat.le_succ W))
  have hbr := branch_no_space (m₁ := popMain.seq mT) (g := headMainTrue)
    (by simp [headMainTrue, observe, io, peek]) (hseq.mono (W' := W + 1) le_rfl (by omega))
  exact hbr.mono (by omega) le_rfl

/-! ### `WorkFree` and `SpaceRuns` Bounds for `ECSolve`'s Built-In Tree Primitives -/

theorem workFree_primeScan : WorkFree primeScan :=
  WorkFree.atom fun _ _ _ _ _ _ => ⟨rfl, fun _ => rfl⟩

theorem workFree_scanLoop : WorkFree scanLoop :=
  WorkFree.loop (fun _ _ _ _ _ hd => by simp [scanning, hd])
    (WorkFree.atom fun v₁ v₂ hm _ _ _ => by
      refine ⟨by simp [scanEdit, hm], fun i => ?_⟩
      unfold scanEdit
      cases v₁.main with
      | mk a b =>
        cases a <;> cases b <;> try rfl
        all_goals (rename_i x; cases x <;> try rfl)
        all_goals (rename_i y; cases y <;> rfl))

theorem workFree_emitLoop (l r : Bool) : WorkFree (emitLoop l r) :=
  WorkFree.loop (fun _ _ _ _ hb _ => by simp [emitting, hb])
    (WorkFree.atom fun v₁ v₂ _ _ hb _ => by
      refine ⟨by simp [emitEdit, hb], fun i => ?_⟩
      unfold emitEdit
      cases v₁.buffer.1 <;> rfl)

theorem workFree_transfer (l r : Bool) : WorkFree (transfer l r) :=
  WorkFree.seq workFree_primeScan (WorkFree.seq workFree_scanLoop (workFree_emitLoop l r))

theorem workFree_duplicate : WorkFree duplicate := workFree_transfer true true
theorem workFree_discard : WorkFree discard := workFree_transfer false false
theorem workFree_stash : WorkFree stash := workFree_transfer false true
theorem workFree_restore : WorkFree restore := WorkFree.flip workFree_stash

theorem workFree_pairTag : WorkFree pairTag :=
  WorkFree.atom fun _ _ _ _ _ _ => ⟨rfl, fun _ => rfl⟩

theorem workFree_unpairTag : WorkFree unpairTag :=
  WorkFree.atom fun _ _ _ _ _ _ => ⟨rfl, fun _ => rfl⟩

theorem workFree_pushWord (w : Word) : WorkFree (pushWord w) := by
  induction w with
  | nil => exact WorkFree.atom fun _ _ _ _ _ _ => ⟨rfl, fun _ => rfl⟩
  | cons b bs ih => exact WorkFree.seq ih (WorkFree.atom fun _ _ _ _ _ _ => ⟨rfl, fun _ => rfl⟩)

theorem transfer_space (l r : Bool) (x : Tree) (s a : Word) :
    SpaceRuns (transfer l r) (io (x.bits ++ s) a)
      (io (if l then x.bits ++ s else s) (if r then x.bits ++ a else a))
      (6 * x.width + 3)
      (max (2 * x.width + s.length) a.length + 12 * x.width + 6) := by
  have h := spaceRuns_of_runs (transfer_runs l r x s a)
  refine h.mono le_rfl ?_
  have hw : width (io (x.bits ++ s) a) = max (2 * x.width + s.length) a.length := by
    simp [width_io_two, List.length_append, Tree.bits_length]
  rw [hw, moveCost]
  omega

theorem duplicate_space (x : Tree) (s a : Word) :
    SpaceRuns duplicate (io (x.bits ++ s) a) (io (x.bits ++ s) (x.bits ++ a))
      (6 * x.width + 3)
      (max (2 * x.width + s.length) a.length + 12 * x.width + 6) :=
  transfer_space true true x s a

theorem discard_space (x : Tree) (s a : Word) :
    SpaceRuns discard (io (x.bits ++ s) a) (io s a)
      (6 * x.width + 3)
      (max (2 * x.width + s.length) a.length + 12 * x.width + 6) :=
  transfer_space false false x s a

theorem stash_space (x : Tree) (s a : Word) :
    SpaceRuns stash (io (x.bits ++ s) a) (io s (x.bits ++ a))
      (6 * x.width + 3)
      (max (2 * x.width + s.length) a.length + 12 * x.width + 6) :=
  transfer_space false true x s a

theorem restore_space (x : Tree) (s a : Word) :
    SpaceRuns restore (io s (x.bits ++ a)) (io (x.bits ++ s) a)
      (6 * x.width + 3)
      (max (2 * x.width + a.length) s.length + 12 * x.width + 6) :=
  flip_space (stash_space x a s)

theorem pairTag_space (x y : Tree) (s a : Word) :
    SpaceRuns pairTag (io (x.bits ++ (y.bits ++ s)) a) (io ((Tree.pair x y).bits ++ s) a)
      1 (max (2 * x.width + 2 * y.width + s.length + 2) a.length) := by
  have h := atom_space (fun _ => { idle with main := .push₂ false true })
    (io (x.bits ++ (y.bits ++ s)) a)
  have hp : perform (io (x.bits ++ (y.bits ++ s)) a) { idle with main := .push₂ false true } =
      io ((Tree.pair x y).bits ++ s) a := by
    simp [perform, io, idle, Edit.apply, Tree.bits]
  rw [hp] at h
  refine h.mono le_rfl ?_
  simp only [width_io_two, List.length_append, Tree.bits_length, Tree.width]
  omega

theorem unpairTag_space (x y : Tree) (s a : Word) :
    SpaceRuns unpairTag (io ((Tree.pair x y).bits ++ s) a) (io (x.bits ++ (y.bits ++ s)) a)
      1 (max (2 * x.width + 2 * y.width + s.length + 2) a.length) := by
  have h := atom_space (fun _ => { idle with main := .pop₂ })
    (io ((Tree.pair x y).bits ++ s) a)
  have hp : perform (io ((Tree.pair x y).bits ++ s) a) { idle with main := .pop₂ } =
      io (x.bits ++ (y.bits ++ s)) a := by
    simp [perform, io, idle, Edit.apply, Tree.bits]
  rw [hp] at h
  refine h.mono le_rfl ?_
  simp only [width_io_two, List.length_append, Tree.bits_length, Tree.width]
  omega

theorem pushWord_space (w s a : Word) :
    SpaceRuns (pushWord w) (io s a) (io (w ++ s) a)
      (w.length + 1) (max (w.length + s.length) a.length) := by
  induction w with
  | nil =>
    have h := atom_space (fun _ => idle) (io s a)
    simpa [pushWord, width_io_two] using h
  | cons b bs ih =>
    have h2 := pushMainBit_space b (bs ++ s) a
    have h := seq_space ih h2
    refine h.mono (by simp) ?_
    simp only [width_io_two, List.length_cons, List.length_append]
    omega

/-! ### Self-Delimiting Tagged-Bit Framing (`tagged`, `tagTree`, `untagWord`) -/

/-- Self-delimiting bit framing of an arbitrary word:
`tagged [b₀, b₁, ...] = [true, b₀, true, b₁, ..., false]`. -/
def tagged : Word → Word
  | [] => [false]
  | b :: bs => true :: b :: tagged bs

@[simp] theorem tagged_nil : tagged [] = [false] := rfl
@[simp] theorem tagged_cons (b : Bool) (bs : Word) : tagged (b :: bs) = true :: b :: tagged bs := rfl

theorem tagged_length (w : Word) : (tagged w).length = 2 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [ih]; omega

theorem tagged_eq_flatMap (w : Word) :
    tagged w = w.flatMap (fun b => [true, b]) ++ [false] := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp [ih]

private def emitTaggedEdit (v : View) : Action :=
  match v.buffer.1 with
  | some b => { idle with main := .push₂ true b, buffer := .pop }
  | none => idle

private def emitTaggedLoop : StackVM.Machine :=
  Machine.loop emitting (Machine.atom emitTaggedEdit)

/-- Convert a complete `Tree` at the top of `main` into `tagged x.bits`,
preserving suffix `s` and `aux` `a`. -/
def tagTree : StackVM.Machine :=
  primeScan.seq (scanLoop.seq ((pushMainBit false).seq emitTaggedLoop))

private theorem emitTaggedLoop_runs (buf acc s a : Word) :
    emitTaggedLoop.Runs (scanStore ⟨tagged acc ++ s, buf, []⟩ a)
      (io (tagged (buf.reverse ++ acc) ++ s) a) (buf.length * 2 + 1) := by
  induction buf generalizing acc with
  | nil =>
    simpa [emitTaggedLoop, io, scanStore] using Machine.loop_stop (g := emitting) rfl (Machine.atom emitTaggedEdit)
  | cons b buf ih =>
    have hstep : (Machine.atom emitTaggedEdit).Runs
        (scanStore ⟨tagged acc ++ s, b :: buf, []⟩ a)
        (scanStore ⟨tagged (b :: acc) ++ s, buf, []⟩ a) 1 :=
      Machine.atom_runs emitTaggedEdit _
    have h := Machine.Runs.loop_go (g := emitting) rfl hstep (ih (b :: acc))
    have ht : 1 + (buf.length * 2 + 1) + 1 = (b :: buf).length * 2 + 1 := by
      simp; omega
    rw [ht] at h
    simpa [emitTaggedLoop, List.reverse_cons, List.append_assoc] using h

theorem tagTree_runs (x : Tree) (s a : Word) :
    tagTree.Runs (io (x.bits ++ s) a) (io (tagged x.bits ++ s) a) (6 * x.width + 4) := by
  have h1 : primeScan.Runs (io (x.bits ++ s) a) (scanStore ⟨x.bits ++ s, [], [true]⟩ a) 1 :=
    Machine.atom_runs _ _
  have h2 := scan_loop x s a
  have h3 : (pushMainBit false).Runs (scanStore ⟨s, x.bits.reverse, []⟩ a)
      (scanStore ⟨tagged [] ++ s, x.bits.reverse, []⟩ a) 1 :=
    Machine.atom_runs _ _
  have h4 := emitTaggedLoop_runs x.bits.reverse [] s a
  rw [List.reverse_reverse, List.append_nil, List.length_reverse, Tree.bits_length] at h4
  exact (h1.seq (h2.seq (h3.seq h4))).mono (by omega)

theorem tagTree_space (x : Tree) (s a : Word) :
    SpaceRuns tagTree (io (x.bits ++ s) a) (io (tagged x.bits ++ s) a)
      (6 * x.width + 4)
      (max (2 * x.width + s.length) a.length + 12 * x.width + 8) := by
  have h := spaceRuns_of_runs (tagTree_runs x s a)
  refine h.mono le_rfl ?_
  have hw : width (io (x.bits ++ s) a) = max (2 * x.width + s.length) a.length := by
    simp [width_io_two, List.length_append, Tree.bits_length]
  rw [hw]
  omega

private def untagScanEdit (v : View) : Action :=
  { idle with main := .pop₂, buffer := .push (v.main.2.getD false) }

/-- Convert `tagged w ++ s` on `main` back into `w ++ s`, preserving `s` and `aux` `a`. -/
def untagWord : StackVM.Machine :=
  ((Machine.loop headMainTrue (Machine.atom untagScanEdit)).seq popMain).seq (emitLoop true false)

private theorem untagScan_runs (w acc s a : Word) :
    (Machine.loop headMainTrue (Machine.atom untagScanEdit)).Runs
      (scanStore ⟨tagged w ++ s, acc, []⟩ a)
      (scanStore ⟨false :: s, w.reverse ++ acc, []⟩ a) (w.length * 2 + 1) := by
  induction w generalizing acc with
  | nil =>
    simpa [tagged] using
      Machine.loop_stop (g := headMainTrue) (s := scanStore ⟨false :: s, acc, []⟩ a) rfl
        (Machine.atom untagScanEdit)
  | cons b bs ih =>
    have hstep : (Machine.atom untagScanEdit).Runs
        (scanStore ⟨tagged (b :: bs) ++ s, acc, []⟩ a)
        (scanStore ⟨tagged bs ++ s, b :: acc, []⟩ a) 1 :=
      Machine.atom_runs untagScanEdit _
    have h := Machine.Runs.loop_go (g := headMainTrue) rfl hstep (ih (b :: acc))
    have ht : 1 + (bs.length * 2 + 1) + 1 = (b :: bs).length * 2 + 1 := by
      simp; omega
    rw [ht] at h
    simpa [List.reverse_cons, List.append_assoc] using h

theorem untagWord_runs (w s a : Word) :
    untagWord.Runs (io (tagged w ++ s) a) (io (w ++ s) a) (4 * w.length + 3) := by
  have h1 := untagScan_runs w [] s a
  rw [List.append_nil] at h1
  have h2 : popMain.Runs (scanStore ⟨false :: s, w.reverse, []⟩ a)
      (scanStore ⟨s, w.reverse, []⟩ a) 1 :=
    Machine.atom_runs _ _
  have h3 := emit_loop true false w.reverse s a
  simp only [ite_true, Bool.false_eq_true, ite_false, List.reverse_reverse, List.length_reverse] at h3
  exact ((h1.seq h2).seq h3).mono (by omega)

theorem untagWord_space (w s a : Word) :
    SpaceRuns untagWord (io (tagged w ++ s) a) (io (w ++ s) a)
      (4 * w.length + 3)
      (max (2 * w.length + 1 + s.length) a.length + 8 * w.length + 6) := by
  have h := spaceRuns_of_runs (untagWord_runs w s a)
  refine h.mono le_rfl ?_
  have hw : width (io (tagged w ++ s) a) = max (2 * w.length + 1 + s.length) a.length := by
    simp [width_io_two, List.length_append, tagged_length]
  rw [hw]
  omega

end TreeAndControlPrimitives

/-! ## Section 3: Space-Bounded Array-of-Trees Primitives on `StackVM` -/

section ArrayPrimitives

/-- Self-delimiting bit encoding of a list of `Tree`s:
`arrayBits [] = [false]`, `arrayBits (t :: ts) = true :: t.bits ++ arrayBits ts`. -/
def arrayBits : List Tree → Word
  | [] => [false]
  | t :: ts => true :: (t.bits ++ arrayBits ts)

/-- Open prefix of an array encoding without the trailing `false` sentinel. -/
def arrayPrefix : List Tree → Word
  | [] => []
  | t :: ts => true :: (t.bits ++ arrayPrefix ts)

/-- Unary encoding of a natural number `k`: `k` copies of `true` followed by `false`. -/
def unary (k : ℕ) : Word := List.replicate k true ++ [false]

@[simp] theorem arrayBits_nil : arrayBits [] = [false] := rfl
@[simp] theorem arrayBits_cons (t : Tree) (ts : List Tree) :
    arrayBits (t :: ts) = true :: (t.bits ++ arrayBits ts) := rfl

@[simp] theorem arrayPrefix_nil : arrayPrefix [] = [] := rfl
@[simp] theorem arrayPrefix_cons (t : Tree) (ts : List Tree) :
    arrayPrefix (t :: ts) = true :: (t.bits ++ arrayPrefix ts) := rfl

theorem unary_length (k : ℕ) : (unary k).length = k + 1 := by
  simp [unary]

theorem arrayPrefix_append (xs ys : List Tree) :
    arrayPrefix (xs ++ ys) = arrayPrefix xs ++ arrayPrefix ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [arrayPrefix, ih, List.append_assoc]

theorem arrayPrefix_append_arrayBits (xs ys : List Tree) :
    arrayPrefix xs ++ arrayBits ys = arrayBits (xs ++ ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [arrayPrefix, ih, List.append_assoc]

theorem arrayPrefix_length (ts : List Tree) :
    (arrayPrefix ts).length = (ts.map fun t => 2 * t.width + 1).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [arrayPrefix, List.length_cons, List.length_append, Tree.bits_length, ih,
      List.map_cons, List.sum_cons]
    omega

theorem arrayBits_length (ts : List Tree) :
    (arrayBits ts).length = (arrayPrefix ts).length + 1 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [arrayBits, arrayPrefix, List.length_cons, List.length_append, ih]
    omega

theorem arrayPrefix_reverse_length (ts : List Tree) :
    (arrayPrefix ts.reverse).length = (arrayPrefix ts).length := by
  simp only [arrayPrefix_length, List.map_reverse, List.sum_reverse]

theorem arrayBits_reverse_length (ts : List Tree) :
    (arrayBits ts.reverse).length = (arrayBits ts).length := by
  simp only [arrayBits_length, arrayPrefix_reverse_length]

theorem arrayPrefix_length_le {ts : List Tree} {D : ℕ} (h : ∀ t ∈ ts, t.width ≤ D) :
    (arrayPrefix ts).length ≤ ts.length * (2 * D + 1) := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have ht : t.width ≤ D := h t List.mem_cons_self
    have hts := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [arrayPrefix, List.length_cons, List.length_append, Tree.bits_length]
    have : (ts.length + 1) * (2 * D + 1) = ts.length * (2 * D + 1) + (2 * D + 1) := by ring
    omega

theorem arrayBits_length_le {ts : List Tree} {D : ℕ} (h : ∀ t ∈ ts, t.width ≤ D) :
    (arrayBits ts).length ≤ ts.length * (2 * D + 1) + 1 := by
  rw [arrayBits_length]
  exact Nat.succ_le_succ (arrayPrefix_length_le h)

private theorem arrayPrefix_take_length_le (ts : List Tree) (j : ℕ) :
    (arrayPrefix (ts.take j)).length ≤ (arrayPrefix ts).length := by
  have h := congrArg List.length (congrArg arrayPrefix (List.take_append_drop j ts))
  rw [arrayPrefix_append, List.length_append] at h
  omega

private theorem arrayBits_drop_length_le (ts : List Tree) (j : ℕ) :
    (arrayBits (ts.drop j)).length ≤ (arrayBits ts).length := by
  have h := congrArg List.length (arrayPrefix_append_arrayBits (ts.take j) (ts.drop j))
  rw [List.take_append_drop, List.length_append] at h
  omega

private theorem arrayBits_drop_succ_step (ts : List Tree) {j : ℕ} (hj : j < ts.length) :
    2 * (ts[j]'hj).width + (arrayBits (ts.drop (j + 1))).length ≤ (arrayBits ts).length := by
  have h1 : arrayBits (ts.drop j) = true :: ((ts[j]'hj).bits ++ arrayBits (ts.drop (j + 1))) := by
    rw [List.drop_eq_getElem_cons hj, arrayBits_cons]
  have h2 := congrArg List.length h1
  simp only [List.length_cons, List.length_append, Tree.bits_length] at h2
  have h3 := arrayBits_drop_length_le ts j
  omega

/-! ### `arrayPrependToAux`, `arrayRevToAux`, `arrayPrependFromAux`, `arrayRevFromAux` -/

/-- Pop `arrayBits ts` from `main` and prepend `arrayPrefix ts.reverse` onto `aux`. -/
def arrayPrependToAux : StackVM.Machine :=
  iterLoop (stash.seq (pushAuxBit true))

/-- Move `arrayBits ts` from `main` onto `aux` in reversed order (`arrayBits ts.reverse`). -/
def arrayRevToAux : StackVM.Machine :=
  (pushAuxBit false).seq arrayPrependToAux

/-- Pop `arrayBits ts` from `aux` and prepend `arrayPrefix ts.reverse` onto `main`. -/
def arrayPrependFromAux : StackVM.Machine :=
  arrayPrependToAux.flip

/-- Move `arrayBits ts` from `aux` onto `main` in reversed order (`arrayBits ts.reverse`). -/
def arrayRevFromAux : StackVM.Machine :=
  arrayRevToAux.flip

theorem workFree_arrayPrependToAux : WorkFree arrayPrependToAux :=
  workFree_iterLoop (WorkFree.seq workFree_stash (workFree_pushAuxBit true))

theorem workFree_arrayRevToAux : WorkFree arrayRevToAux :=
  WorkFree.seq (workFree_pushAuxBit false) workFree_arrayPrependToAux

theorem workFree_arrayPrependFromAux : WorkFree arrayPrependFromAux :=
  WorkFree.flip workFree_arrayPrependToAux

theorem workFree_arrayRevFromAux : WorkFree arrayRevFromAux :=
  WorkFree.flip workFree_arrayRevToAux

theorem arrayPrependToAux_space (ts : List Tree) (s v : Word) (D : ℕ)
    (hD : ∀ t ∈ ts, t.width ≤ D) :
    SpaceRuns arrayPrependToAux (io (arrayBits ts ++ s) v)
      (io s (arrayPrefix ts.reverse ++ v))
      (ts.length * (6 * D + 6) + 2)
      (max ((arrayBits ts).length + s.length) ((arrayPrefix ts).length + v.length) + 12 * D + 7) := by
  let W := max ((arrayBits ts).length + s.length) ((arrayPrefix ts).length + v.length) + 12 * D + 6
  let b : ℕ → Bool := fun j => decide (j < ts.length)
  let w : ℕ → Word := fun j =>
    if hj : j < ts.length then (ts[j]'hj).bits ++ (arrayBits (ts.drop (j + 1)) ++ s) else s
  let u : ℕ → Word := fun j => arrayPrefix (ts.take j).reverse ++ v
  have hbw : ∀ j ≤ ts.length, b j :: w j = arrayBits (ts.drop j) ++ s := by
    intro j hj
    by_cases hlt : j < ts.length
    · simp only [b, w, hlt, decide_true, dite_true]
      rw [List.drop_eq_getElem_cons hlt, arrayBits_cons]
      simp [List.append_assoc]
    · have heq : j = ts.length := by omega
      subst heq
      simp [b, w]
  have hloop : SpaceRuns arrayPrependToAux (io (b 0 :: w 0) (u 0)) (io (w ts.length) (u ts.length))
      (ts.length * ((6 * D + 4) + 2) + 2) (W + 1) := by
    refine iterLoop_space (stash.seq (pushAuxBit true)) b w u ts.length (6 * D + 4) W
      (fun j hj => by simp [b, hj]) ?_ (by simp [b]) ?_
    · intro j hj
      have htD : (ts[j]'hj).width ≤ D := hD _ (List.getElem_mem hj)
      have hwj : w j = (ts[j]'hj).bits ++ (arrayBits (ts.drop (j + 1)) ++ s) := by simp [w, hj]
      rw [hwj]
      have h1 := stash_space (ts[j]'hj) (arrayBits (ts.drop (j + 1)) ++ s) (u j)
      have h2 := pushAuxBit_space true (arrayBits (ts.drop (j + 1)) ++ s) ((ts[j]'hj).bits ++ u j)
      have hu_next : true :: ((ts[j]'hj).bits ++ u j) = u (j + 1) := by
        simp only [u, List.take_succ_eq_append_getElem hj, List.reverse_append, List.reverse_cons,
          List.reverse_nil, List.nil_append, arrayPrefix_cons, List.cons_append, List.append_assoc]
      have hbw_next : arrayBits (ts.drop (j + 1)) ++ s = b (j + 1) :: w (j + 1) :=
        (hbw (j + 1) (by omega)).symm
      have hlen_m : 2 * (ts[j]'hj).width + (arrayBits (ts.drop (j + 1)) ++ s).length ≤
          (arrayBits ts).length + s.length := by
        rw [List.length_append]
        have := arrayBits_drop_succ_step ts hj
        omega
      have hlen_u : (u j).length ≤ (arrayPrefix ts).length + v.length := by
        simp only [u, List.length_append, arrayPrefix_reverse_length]
        have := arrayPrefix_take_length_le ts j
        omega
      have hlen_unext : (u (j + 1)).length ≤ (arrayPrefix ts).length + v.length := by
        simp only [u, List.length_append, arrayPrefix_reverse_length]
        have := arrayPrefix_take_length_le ts (j + 1)
        omega
      have hlen_drop : (arrayBits (ts.drop (j + 1)) ++ s).length ≤ (arrayBits ts).length + s.length := by
        rw [List.length_append]
        have := arrayBits_drop_length_le ts (j + 1)
        omega
      have h1' : SpaceRuns stash (io ((ts[j]'hj).bits ++ (arrayBits (ts.drop (j + 1)) ++ s)) (u j))
          (io (arrayBits (ts.drop (j + 1)) ++ s) ((ts[j]'hj).bits ++ u j)) (6 * D + 3) W :=
        h1.mono (by omega) (by dsimp only [W]; omega)
      have h2' : SpaceRuns (pushAuxBit true)
          (io (arrayBits (ts.drop (j + 1)) ++ s) ((ts[j]'hj).bits ++ u j))
          (io (arrayBits (ts.drop (j + 1)) ++ s) (u (j + 1))) 1 W := by
        rw [hu_next] at h2
        refine h2.mono le_rfl ?_
        simp only [width_io_two, W]; omega
      have hbody : SpaceRuns (stash.seq (pushAuxBit true))
          (io ((ts[j]'hj).bits ++ (arrayBits (ts.drop (j + 1)) ++ s)) (u j))
          (io (arrayBits (ts.drop (j + 1)) ++ s) (u (j + 1))) (6 * D + 4) W :=
        (seq_space h1' h2').mono (by omega) (by omega)
      rw [← hbw_next]
      exact hbody
    · simp only [w, lt_irrefl, dite_false, u, List.take_length, width_io_two,
        List.length_append, arrayPrefix_reverse_length, W]
      omega
  have hstart : b 0 :: w 0 = arrayBits ts ++ s := by simpa using hbw 0 (Nat.zero_le _)
  have hu0 : u 0 = v := by simp [u]
  have hwend_eq : w ts.length = s := by simp [w]
  have huend_eq : u ts.length = arrayPrefix ts.reverse ++ v := by simp [u]
  rw [hstart, hu0, hwend_eq, huend_eq] at hloop
  refine hloop.mono ?_ (by dsimp only [W]; omega)
  have : 6 * D + 4 + 2 = 6 * D + 6 := by omega
  rw [this]

theorem arrayRevToAux_space (ts : List Tree) (s u : Word) (D : ℕ)
    (hD : ∀ t ∈ ts, t.width ≤ D) :
    SpaceRuns arrayRevToAux (io (arrayBits ts ++ s) u) (io s (arrayBits ts.reverse ++ u))
      (ts.length * (6 * D + 6) + 3)
      (max ((arrayBits ts).length + s.length) ((arrayBits ts).length + u.length) + 12 * D + 7) := by
  have h1 := pushAuxBit_space false (arrayBits ts ++ s) u
  have h2 := arrayPrependToAux_space ts s (false :: u) D hD
  have hcat : arrayPrefix ts.reverse ++ (false :: u) = arrayBits ts.reverse ++ u := by
    have := arrayPrefix_append_arrayBits ts.reverse []
    simp only [arrayBits_nil, List.append_nil] at this
    rw [← this, List.append_assoc]; rfl
  rw [hcat] at h2
  have h := seq_space h1 h2
  refine h.mono (by omega) ?_
  simp only [width_io_two, List.length_append, List.length_cons, arrayBits_length]
  omega

theorem arrayPrependFromAux_space (ts : List Tree) (s u : Word) (D : ℕ)
    (hD : ∀ t ∈ ts, t.width ≤ D) :
    SpaceRuns arrayPrependFromAux (io s (arrayBits ts ++ u))
      (io (arrayPrefix ts.reverse ++ s) u)
      (ts.length * (6 * D + 6) + 2)
      (max ((arrayBits ts).length + u.length) ((arrayPrefix ts).length + s.length) + 12 * D + 7) :=
  flip_space (arrayPrependToAux_space ts u s D hD)

theorem arrayRevFromAux_space (ts : List Tree) (s u : Word) (D : ℕ)
    (hD : ∀ t ∈ ts, t.width ≤ D) :
    SpaceRuns arrayRevFromAux (io s (arrayBits ts ++ u)) (io (arrayBits ts.reverse ++ s) u)
      (ts.length * (6 * D + 6) + 3)
      (max ((arrayBits ts).length + u.length) ((arrayBits ts).length + s.length) + 12 * D + 7) :=
  flip_space (arrayRevToAux_space ts u s D hD)

/-! ### `arrayMap`: Linear-Time Space-Bounded Map over `arrayBits` -/

/-- Map `elemOp` over `arrayBits ts` on `main`, writing the reversed result to `aux`. -/
def arrayMapToAuxRev (elemOp : StackVM.Machine) : StackVM.Machine :=
  (pushAuxBit false).seq (iterLoop (elemOp.seq (stash.seq (pushAuxBit true))))

/-- Map `elemOp` over `arrayBits ts` on `main`, leaving `arrayBits (ts.map f)` on `main`. -/
def arrayMap (elemOp : StackVM.Machine) : StackVM.Machine :=
  (arrayMapToAuxRev elemOp).seq arrayRevFromAux

theorem arrayMapToAuxRev_space (elemOp : StackVM.Machine) (f : Tree → Tree)
    (ts : List Tree) (s u : Word) (D' T_op W_op : ℕ)
    (hD' : ∀ t ∈ ts, (f t).width ≤ D')
    (hop : ∀ (j : ℕ) (hj : j < ts.length),
      SpaceRuns elemOp
        (io ((ts[j]'hj).bits ++ (arrayBits (ts.drop (j + 1)) ++ s))
            (arrayBits ((ts.take j).map f).reverse ++ u))
        (io ((f (ts[j]'hj)).bits ++ (arrayBits (ts.drop (j + 1)) ++ s))
            (arrayBits ((ts.take j).map f).reverse ++ u))
        T_op W_op) :
    SpaceRuns (arrayMapToAuxRev elemOp) (io (arrayBits ts ++ s) u)
      (io s (arrayBits (ts.map f).reverse ++ u))
      (ts.length * (T_op + 6 * D' + 6) + 3)
      (max W_op (max ((arrayBits ts).length + s.length)
        ((arrayBits (ts.map f)).length + u.length) + 14 * D' + 7) + 1) := by
  let W := max W_op (max ((arrayBits ts).length + s.length)
    ((arrayBits (ts.map f)).length + u.length) + 14 * D' + 7)
  let b : ℕ → Bool := fun j => decide (j < ts.length)
  let w : ℕ → Word := fun j =>
    if hj : j < ts.length then (ts[j]'hj).bits ++ (arrayBits (ts.drop (j + 1)) ++ s) else s
  let auxSt : ℕ → Word := fun j => arrayBits ((ts.take j).map f).reverse ++ u
  have hbw : ∀ j ≤ ts.length, b j :: w j = arrayBits (ts.drop j) ++ s := by
    intro j hj
    by_cases hlt : j < ts.length
    · simp only [b, w, hlt, decide_true, dite_true]
      rw [List.drop_eq_getElem_cons hlt, arrayBits_cons]
      simp [List.append_assoc]
    · have heq : j = ts.length := by omega
      subst heq
      simp [b, w]
  have h0 : b 0 :: w 0 = arrayBits ts ++ s := by simpa using hbw 0 (Nat.zero_le _)
  have ha0 : auxSt 0 = false :: u := by simp [auxSt]
  have hpush : SpaceRuns (pushAuxBit false) (io (arrayBits ts ++ s) u)
      (io (arrayBits ts ++ s) (auxSt 0)) 1 (W + 1) := by
    have hp := pushAuxBit_space false (arrayBits ts ++ s) u
    rw [← ha0] at hp
    refine hp.mono le_rfl ?_
    rw [width_io_two, ha0, List.length_append, List.length_cons]
    have hge1 : 1 ≤ (arrayBits (ts.map f)).length := by rw [arrayBits_length]; omega
    dsimp only [W]; omega
  have hloop : SpaceRuns (iterLoop (elemOp.seq (stash.seq (pushAuxBit true))))
      (io (b 0 :: w 0) (auxSt 0)) (io (w ts.length) (auxSt ts.length))
      (ts.length * ((T_op + 6 * D' + 4) + 2) + 2) (W + 1) := by
    refine iterLoop_space (elemOp.seq (stash.seq (pushAuxBit true))) b w auxSt ts.length
      (T_op + 6 * D' + 4) W (fun j hj => by simp [b, hj]) ?_ (by simp [b]) ?_
    · intro j hj
      have hftD : (f (ts[j]'hj)).width ≤ D' := hD' _ (List.getElem_mem hj)
      have hwj : w j = (ts[j]'hj).bits ++ (arrayBits (ts.drop (j + 1)) ++ s) := by simp [w, hj]
      rw [hwj]
      have h1 : SpaceRuns elemOp
          (io ((ts[j]'hj).bits ++ (arrayBits (ts.drop (j + 1)) ++ s)) (auxSt j))
          (io ((f (ts[j]'hj)).bits ++ (arrayBits (ts.drop (j + 1)) ++ s)) (auxSt j))
          T_op W :=
        (hop j hj).mono le_rfl (le_max_left _ _)
      have h2 := stash_space (f (ts[j]'hj)) (arrayBits (ts.drop (j + 1)) ++ s) (auxSt j)
      have h3 := pushAuxBit_space true (arrayBits (ts.drop (j + 1)) ++ s)
        ((f (ts[j]'hj)).bits ++ auxSt j)
      have hau_next : true :: ((f (ts[j]'hj)).bits ++ auxSt j) = auxSt (j + 1) := by
        simp only [auxSt, List.take_succ_eq_append_getElem hj, List.map_append, List.map_singleton,
          List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          arrayBits_cons, List.cons_append, List.append_assoc]
      have hbw_next : arrayBits (ts.drop (j + 1)) ++ s = b (j + 1) :: w (j + 1) :=
        (hbw (j + 1) (by omega)).symm
      have hlen_drop : (arrayBits (ts.drop (j + 1)) ++ s).length ≤
          (arrayBits ts).length + s.length := by
        rw [List.length_append]
        have := arrayBits_drop_length_le ts (j + 1)
        omega
      have hlen_auxj : (auxSt j).length ≤ (arrayBits (ts.map f)).length + u.length := by
        simp only [auxSt, List.length_append, arrayBits_reverse_length]
        have htake : (ts.take j).map f = (ts.map f).take j := by simp [List.map_take]
        rw [htake, arrayBits_length, arrayBits_length]
        have := arrayPrefix_take_length_le (ts.map f) j
        omega
      have hlen_auxn : (auxSt (j + 1)).length ≤ (arrayBits (ts.map f)).length + u.length := by
        simp only [auxSt, List.length_append, arrayBits_reverse_length]
        have htake : (ts.take (j + 1)).map f = (ts.map f).take (j + 1) := by simp [List.map_take]
        rw [htake, arrayBits_length, arrayBits_length]
        have := arrayPrefix_take_length_le (ts.map f) (j + 1)
        omega
      have h2' : SpaceRuns stash
          (io ((f (ts[j]'hj)).bits ++ (arrayBits (ts.drop (j + 1)) ++ s)) (auxSt j))
          (io (arrayBits (ts.drop (j + 1)) ++ s) ((f (ts[j]'hj)).bits ++ auxSt j)) (6 * D' + 3) W :=
        h2.mono (by omega) (by dsimp only [W]; omega)
      have h3' : SpaceRuns (pushAuxBit true)
          (io (arrayBits (ts.drop (j + 1)) ++ s) ((f (ts[j]'hj)).bits ++ auxSt j))
          (io (arrayBits (ts.drop (j + 1)) ++ s) (auxSt (j + 1))) 1 W := by
        rw [hau_next] at h3
        refine h3.mono le_rfl ?_
        rw [width_io_two]
        dsimp only [W]
        omega
      have hbody : SpaceRuns (elemOp.seq (stash.seq (pushAuxBit true)))
          (io ((ts[j]'hj).bits ++ (arrayBits (ts.drop (j + 1)) ++ s)) (auxSt j))
          (io (arrayBits (ts.drop (j + 1)) ++ s) (auxSt (j + 1))) (T_op + 6 * D' + 4) W :=
        (seq_space h1 (seq_space h2' h3')).mono (by omega) (by omega)
      rw [← hbw_next]
      exact hbody
    · simp only [w, lt_irrefl, dite_false, auxSt, List.take_length, width_io_two,
        List.length_append, arrayBits_reverse_length, W]
      omega
  have hwend_eq : w ts.length = s := by simp [w]
  have hauend_eq : auxSt ts.length = arrayBits (ts.map f).reverse ++ u := by
    dsimp only [auxSt]
    rw [List.take_length]
  rw [h0, hwend_eq, hauend_eq] at hloop
  refine (seq_space hpush hloop).mono ?_ (by simp [W])
  have : 1 + (ts.length * (T_op + 6 * D' + 4 + 2) + 2) = ts.length * (T_op + 6 * D' + 6) + 3 := by
    ring
  omega

theorem arrayMap_space (elemOp : StackVM.Machine) (f : Tree → Tree)
    (ts : List Tree) (s u : Word) (D' T_op W_op : ℕ)
    (hD' : ∀ t ∈ ts, (f t).width ≤ D')
    (hop : ∀ (j : ℕ) (hj : j < ts.length),
      SpaceRuns elemOp
        (io ((ts[j]'hj).bits ++ (arrayBits (ts.drop (j + 1)) ++ s))
            (arrayBits ((ts.take j).map f).reverse ++ u))
        (io ((f (ts[j]'hj)).bits ++ (arrayBits (ts.drop (j + 1)) ++ s))
            (arrayBits ((ts.take j).map f).reverse ++ u))
        T_op W_op) :
    SpaceRuns (arrayMap elemOp) (io (arrayBits ts ++ s) u)
      (io (arrayBits (ts.map f) ++ s) u)
      (ts.length * (T_op + 12 * D' + 12) + 6)
      (max W_op (max ((arrayBits ts).length + s.length)
        (max ((arrayBits (ts.map f)).length + s.length)
             ((arrayBits (ts.map f)).length + u.length)) + 14 * D' + 7) + 1) := by
  have h1 := arrayMapToAuxRev_space elemOp f ts s u D' T_op W_op hD' hop
  have hDrev : ∀ t ∈ (ts.map f).reverse, t.width ≤ D' := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ht)
    exact hD' x hx
  have h2 := arrayRevFromAux_space (ts.map f).reverse s u D' hDrev
  simp only [List.reverse_reverse, List.length_reverse, List.length_map,
    arrayBits_reverse_length] at h2
  have h := seq_space h1 h2
  refine h.mono ?_ ?_
  · have : ts.length * (T_op + 6 * D' + 6) + 3 + (ts.length * (6 * D' + 6) + 3) =
        ts.length * (T_op + 12 * D' + 12) + 6 := by ring
    omega
  · omega

/-- Convenient corollary of `arrayMap_space` for suffix-parametric `elemOp`. -/
theorem arrayMap_space_of_suffix (elemOp : StackVM.Machine) (f : Tree → Tree)
    (ts : List Tree) (s u : Word) (D' T_op W_extra : ℕ)
    (hD' : ∀ t ∈ ts, (f t).width ≤ D')
    (hop : ∀ t ∈ ts, ∀ s' u' : Word,
      SpaceRuns elemOp (io (t.bits ++ s') u') (io ((f t).bits ++ s') u')
        T_op (max (2 * t.width + s'.length) u'.length + W_extra)) :
    SpaceRuns (arrayMap elemOp) (io (arrayBits ts ++ s) u)
      (io (arrayBits (ts.map f) ++ s) u)
      (ts.length * (T_op + 12 * D' + 12) + 6)
      (max ((arrayBits ts).length + s.length)
        (max ((arrayBits (ts.map f)).length + s.length)
             ((arrayBits (ts.map f)).length + u.length)) + max W_extra (14 * D' + 7) + 1) := by
  let W_op := max ((arrayBits ts).length + s.length)
    ((arrayBits (ts.map f)).length + u.length) + W_extra
  have h := arrayMap_space elemOp f ts s u D' T_op W_op hD' (fun j hj => ?_)
  · exact h.mono le_rfl (by dsimp only [W_op]; omega)
  · have hrun := hop (ts[j]'hj) (List.getElem_mem hj)
      (arrayBits (ts.drop (j + 1)) ++ s) (arrayBits ((ts.take j).map f).reverse ++ u)
    refine hrun.mono le_rfl ?_
    have hm : 2 * (ts[j]'hj).width + (arrayBits (ts.drop (j + 1)) ++ s).length ≤
        (arrayBits ts).length + s.length := by
      rw [List.length_append]
      have := arrayBits_drop_succ_step ts hj
      omega
    have ha : (arrayBits ((ts.take j).map f).reverse ++ u).length ≤
        (arrayBits (ts.map f)).length + u.length := by
      simp only [List.length_append, arrayBits_reverse_length]
      have htake : (ts.take j).map f = (ts.map f).take j := by simp [List.map_take]
      rw [htake, arrayBits_length, arrayBits_length]
      have := arrayPrefix_take_length_le (ts.map f) j
      omega
    dsimp only [W_op]
    omega

/-! ### `arrayFold`: Single-Pass Space-Bounded Left Fold over `arrayBits` -/

/-- Single-pass left fold over `arrayBits ts`, given initial accumulator `acc` on top of `main`.
`stepOp` receives `Tree.pair acc t` on top of `main` and leaves `f acc t` on top of `main`. -/
def arrayFold (stepOp : StackVM.Machine) : StackVM.Machine :=
  stash.seq ((iterLoop (restore.seq (pairTag.seq (stepOp.seq stash)))).seq restore)

theorem arrayFold_space (stepOp : StackVM.Machine) (f : Tree → Tree → Tree)
    (acc : Tree) (ts : List Tree) (s u : Word) (D_acc T_op W_op : ℕ)
    (hD : ∀ j ≤ ts.length, ((ts.take j).foldl f acc).width ≤ D_acc)
    (hop : ∀ (j : ℕ) (hj : j < ts.length),
      SpaceRuns stepOp
        (io ((Tree.pair ((ts.take j).foldl f acc) (ts[j]'hj)).bits ++
              (arrayBits (ts.drop (j + 1)) ++ s)) u)
        (io ((f ((ts.take j).foldl f acc) (ts[j]'hj)).bits ++
              (arrayBits (ts.drop (j + 1)) ++ s)) u)
        T_op W_op) :
    SpaceRuns (arrayFold stepOp) (io (acc.bits ++ (arrayBits ts ++ s)) u)
      (io ((ts.foldl f acc).bits ++ s) u)
      (ts.length * (T_op + 12 * D_acc + 9) + 12 * D_acc + 8)
      (max W_op (max ((arrayBits ts).length + 2 * D_acc + s.length + 2)
        (2 * D_acc + u.length) + 12 * D_acc + 7) + 1) := by
  let accAt : ℕ → Tree := fun j => (ts.take j).foldl f acc
  let W := max W_op (max ((arrayBits ts).length + 2 * D_acc + s.length + 2)
    (2 * D_acc + u.length) + 12 * D_acc + 7)
  have hacc0 : accAt 0 = acc := rfl
  have haccN : accAt ts.length = ts.foldl f acc := by simp [accAt]
  have hD0 : acc.width ≤ D_acc := hD 0 (Nat.zero_le _)
  have hDN : (ts.foldl f acc).width ≤ D_acc := by simpa [accAt] using hD ts.length le_rfl
  -- Step 1: stash initial acc
  have hinit : SpaceRuns stash (io (acc.bits ++ (arrayBits ts ++ s)) u)
      (io (arrayBits ts ++ s) (acc.bits ++ u)) (6 * D_acc + 3) (W + 1) := by
    refine (stash_space acc (arrayBits ts ++ s) u).mono (by omega) ?_
    rw [List.length_append]
    dsimp only [W]; omega
  -- Step 2: iterLoop
  let b : ℕ → Bool := fun j => decide (j < ts.length)
  let w : ℕ → Word := fun j =>
    if hj : j < ts.length then (ts[j]'hj).bits ++ (arrayBits (ts.drop (j + 1)) ++ s) else s
  let auxSt : ℕ → Word := fun j => (accAt j).bits ++ u
  have hbw : ∀ j ≤ ts.length, b j :: w j = arrayBits (ts.drop j) ++ s := by
    intro j hj
    by_cases hlt : j < ts.length
    · simp only [b, w, hlt, decide_true, dite_true]
      rw [List.drop_eq_getElem_cons hlt, arrayBits_cons]
      simp [List.append_assoc]
    · have heq : j = ts.length := by omega
      subst heq
      simp [b, w]
  have hloop : SpaceRuns (iterLoop (restore.seq (pairTag.seq (stepOp.seq stash))))
      (io (b 0 :: w 0) (auxSt 0)) (io (w ts.length) (auxSt ts.length))
      (ts.length * ((T_op + 12 * D_acc + 7) + 2) + 2) (W + 1) := by
    refine iterLoop_space (restore.seq (pairTag.seq (stepOp.seq stash))) b w auxSt ts.length
      (T_op + 12 * D_acc + 7) W (fun j hj => by simp [b, hj]) ?_ (by simp [b]) ?_
    · intro j hj
      have hDj : (accAt j).width ≤ D_acc := hD j (Nat.le_of_lt hj)
      have hDsucc : (accAt (j + 1)).width ≤ D_acc := hD (j + 1) hj
      have hacc_succ : accAt (j + 1) = f (accAt j) (ts[j]'hj) := by
        simp only [accAt, List.take_succ_eq_append_getElem hj, List.foldl_append,
          List.foldl_cons, List.foldl_nil]
      have hwj : w j = (ts[j]'hj).bits ++ (arrayBits (ts.drop (j + 1)) ++ s) := by simp [w, hj]
      rw [hwj]
      have hlen_wj : ((ts[j]'hj).bits ++ (arrayBits (ts.drop (j + 1)) ++ s)).length ≤
          (arrayBits ts).length + s.length := by
        simp only [List.length_append, Tree.bits_length]
        have := arrayBits_drop_succ_step ts hj
        omega
      have hlen_drop : (arrayBits (ts.drop (j + 1)) ++ s).length ≤
          (arrayBits ts).length + s.length := by
        rw [List.length_append]
        have := arrayBits_drop_length_le ts (j + 1)
        omega
      have h1 : SpaceRuns restore
          (io ((ts[j]'hj).bits ++ (arrayBits (ts.drop (j + 1)) ++ s)) (auxSt j))
          (io ((accAt j).bits ++ ((ts[j]'hj).bits ++ (arrayBits (ts.drop (j + 1)) ++ s))) u)
          (6 * D_acc + 3) W := by
        refine (restore_space (accAt j)
          ((ts[j]'hj).bits ++ (arrayBits (ts.drop (j + 1)) ++ s)) u).mono (by omega) ?_
        dsimp only [W]; omega
      have h2 : SpaceRuns pairTag
          (io ((accAt j).bits ++ ((ts[j]'hj).bits ++ (arrayBits (ts.drop (j + 1)) ++ s))) u)
          (io ((Tree.pair (accAt j) (ts[j]'hj)).bits ++ (arrayBits (ts.drop (j + 1)) ++ s)) u)
          1 W := by
        refine (pairTag_space (accAt j) (ts[j]'hj) (arrayBits (ts.drop (j + 1)) ++ s) u).mono
          le_rfl ?_
        have := arrayBits_drop_succ_step ts hj
        rw [List.length_append]
        dsimp only [W]; omega
      have h3 : SpaceRuns stepOp
          (io ((Tree.pair (accAt j) (ts[j]'hj)).bits ++ (arrayBits (ts.drop (j + 1)) ++ s)) u)
          (io ((accAt (j + 1)).bits ++ (arrayBits (ts.drop (j + 1)) ++ s)) u)
          T_op W := by
        rw [hacc_succ]
        exact (hop j hj).mono le_rfl (le_max_left _ _)
      have h4 : SpaceRuns stash
          (io ((accAt (j + 1)).bits ++ (arrayBits (ts.drop (j + 1)) ++ s)) u)
          (io (b (j + 1) :: w (j + 1)) (auxSt (j + 1)))
          (6 * D_acc + 3) W := by
        rw [hbw (j + 1) hj]
        exact (stash_space (accAt (j + 1)) (arrayBits (ts.drop (j + 1)) ++ s) u).mono
          (by omega) (by dsimp only [W]; omega)
      exact (seq_space h1 (seq_space h2 (seq_space h3 h4))).mono (by omega) (by simp)
    · simp only [w, lt_irrefl, dite_false, auxSt, width_io_two, List.length_append,
        Tree.bits_length, haccN, W]
      omega
  -- Step 3: restore final acc
  have hfin : SpaceRuns restore (io s ((ts.foldl f acc).bits ++ u))
      (io ((ts.foldl f acc).bits ++ s) u) (6 * D_acc + 3) (W + 1) := by
    refine (restore_space (ts.foldl f acc) s u).mono (by omega) ?_
    dsimp only [W]; omega
  have hstart : b 0 :: w 0 = arrayBits ts ++ s := by simpa using hbw 0 (Nat.zero_le _)
  have hwend_eq : w ts.length = s := by simp [w]
  rw [hstart, hwend_eq] at hloop
  simp only [auxSt, hacc0, haccN] at hloop
  have hall := seq_space hinit (seq_space hloop hfin)
  refine hall.mono ?_ (by simp [W])
  have : 6 * D_acc + 3 + (ts.length * (T_op + 12 * D_acc + 7 + 2) + 2 + (6 * D_acc + 3)) =
      ts.length * (T_op + 12 * D_acc + 9) + 12 * D_acc + 8 := by ring
  omega

/-- Convenient corollary of `arrayFold_space` for suffix-parametric `stepOp`. -/
theorem arrayFold_space_of_suffix (stepOp : StackVM.Machine) (f : Tree → Tree → Tree)
    (acc : Tree) (ts : List Tree) (s u : Word) (D_acc T_op W_extra : ℕ)
    (hD : ∀ j ≤ ts.length, ((ts.take j).foldl f acc).width ≤ D_acc)
    (hop : ∀ (a t : Tree), a.width ≤ D_acc → t ∈ ts → ∀ s' u' : Word,
      SpaceRuns stepOp (io ((Tree.pair a t).bits ++ s') u') (io ((f a t).bits ++ s') u')
        T_op (max (2 * (Tree.pair a t).width + s'.length) u'.length + W_extra)) :
    SpaceRuns (arrayFold stepOp) (io (acc.bits ++ (arrayBits ts ++ s)) u)
      (io ((ts.foldl f acc).bits ++ s) u)
      (ts.length * (T_op + 12 * D_acc + 9) + 12 * D_acc + 8)
      (max ((arrayBits ts).length + 2 * D_acc + s.length + 2) (2 * D_acc + u.length) +
        max W_extra (12 * D_acc + 7) + 1) := by
  let W_op := max ((arrayBits ts).length + 2 * D_acc + s.length + 2) (2 * D_acc + u.length) + W_extra
  have h := arrayFold_space stepOp f acc ts s u D_acc T_op W_op hD (fun j hj => ?_)
  · exact h.mono le_rfl (by dsimp only [W_op]; omega)
  · have hrun := hop ((ts.take j).foldl f acc) (ts[j]'hj) (hD j (Nat.le_of_lt hj))
      (List.getElem_mem hj) (arrayBits (ts.drop (j + 1)) ++ s) u
    refine hrun.mono le_rfl ?_
    have hpair : 2 * (Tree.pair ((ts.take j).foldl f acc) (ts[j]'hj)).width +
        (arrayBits (ts.drop (j + 1)) ++ s).length ≤
        (arrayBits ts).length + 2 * D_acc + s.length + 2 := by
      simp only [Tree.width, List.length_append]
      have hDj := hD j (Nat.le_of_lt hj)
      have hstep := arrayBits_drop_succ_step ts hj
      omega
    dsimp only [W_op]; omega

/-! ### `arrayGet`, `arraySet`, and `arrayZip` -/

private def setWork0 (e : Edit) : Fin 64 → Edit := fun j => if j = 0 then e else .keep

private def moveUnaryToWork0 : StackVM.Machine :=
  (Machine.loop headMainTrue
    (Machine.atom fun _ => { idle with main := .pop, work := setWork0 (.push true) })).seq popMain

private def popMainAndWork0 : StackVM.Machine :=
  Machine.atom fun _ => { idle with main := .pop, work := setWork0 .pop }

private def work0NonEmpty (v : View) : Bool := (v.work 0).1.isSome

private def stepPrefixWork0 : StackVM.Machine :=
  Machine.loop work0NonEmpty (popMainAndWork0.seq (stash.seq (pushAuxBit true)))

private theorem moveUnaryToWork0_space (k : ℕ) (s u : Word) :
    SpaceRuns moveUnaryToWork0 (io (unary k ++ s) u)
      (ioWork s u (fun j => if j = 0 then List.replicate k true else []))
      (2 * k + 2) (max (k + 1 + s.length) u.length) := by
  let st : ℕ → Store := fun j =>
    ioWork (unary (k - j) ++ s) u (fun i => if i = 0 then List.replicate j true else [])
  let W := max (k + 1 + s.length) u.length
  have hloop : SpaceRuns
      (Machine.loop headMainTrue
        (Machine.atom fun _ => { idle with main := .pop, work := setWork0 (.push true) }))
      (st 0) (st k) (k * (1 + 1) + 1) W := by
    refine loop_series_space st k 1 W ?_ ?_ ?_ ?_
    · intro j hj
      have hsub : k - j = (k - j - 1) + 1 := by omega
      dsimp only [st]
      rw [hsub]
      simp [unary, List.replicate_succ, headMainTrue, observe, ioWork, peek]
    · intro j hj
      have hsub : k - j = (k - (j + 1)) + 1 := by omega
      have hstep := atom_space
        (fun _ => { idle with main := .pop, work := setWork0 (.push true) }) (st j)
      have hp : perform (st j) { idle with main := .pop, work := setWork0 (.push true) } =
          st (j + 1) := by
        simp only [st, ioWork, perform, idle, Edit.apply, Bank.mk.injEq, true_and]
        refine ⟨?_, ?_⟩
        · rw [hsub]; simp [unary, List.replicate_succ]
        · funext i
          by_cases hi : i = 0
          · subst hi; simp [setWork0, List.replicate_succ]
          · simp [setWork0, hi]
      rw [hp] at hstep
      refine hstep.mono le_rfl (max_le ?_ ?_)
      · rw [width_ioWork, List.length_append, unary_length]
        have hww : workWidth (fun i : Fin 64 => if i = 0 then List.replicate j true else []) ≤ k := by
          rw [workWidth_le_iff]; intro i
          by_cases hi : i = 0
          · subst hi; simp; omega
          · simp [hi]
        dsimp only [W]; omega
      · rw [width_ioWork, List.length_append, unary_length]
        have hww : workWidth (fun i : Fin 64 => if i = 0 then List.replicate (j + 1) true else []) ≤ k := by
          rw [workWidth_le_iff]; intro i
          by_cases hi : i = 0
          · subst hi; simp; omega
          · simp [hi]
        dsimp only [W]; omega
    · simp [st, unary, headMainTrue, observe, ioWork, peek]
    · simp only [st, Nat.sub_self, unary, List.replicate_zero, List.nil_append,
        List.singleton_append, width_ioWork, List.length_cons]
      have hww : workWidth (fun i : Fin 64 => if i = 0 then List.replicate k true else []) ≤ k := by
        rw [workWidth_le_iff]; intro i; split_ifs <;> simp
      dsimp only [W]; omega
  have hpop : SpaceRuns popMain (st k)
      (ioWork s u (fun i => if i = 0 then List.replicate k true else [])) 1 W := by
    have hp := atom_space (fun _ => { idle with main := .pop }) (st k)
    have hperf : perform (st k) { idle with main := .pop } =
        ioWork s u (fun i => if i = 0 then List.replicate k true else []) := by
      simp [st, ioWork, unary, perform, idle, Edit.apply]
    rw [hperf] at hp
    refine hp.mono le_rfl (max_le ?_ ?_)
    · simp only [st, Nat.sub_self, unary, List.replicate_zero, List.nil_append,
        List.singleton_append, width_ioWork, List.length_cons]
      have hww : workWidth (fun i : Fin 64 => if i = 0 then List.replicate k true else []) ≤ k := by
        rw [workWidth_le_iff]; intro i; split_ifs <;> simp
      dsimp only [W]; omega
    · rw [width_ioWork]
      have hww : workWidth (fun i : Fin 64 => if i = 0 then List.replicate k true else []) ≤ k := by
        rw [workWidth_le_iff]; intro i; split_ifs <;> simp
      dsimp only [W]; omega
  have hst0 : st 0 = io (unary k ++ s) u := by
    simp only [st, Nat.sub_zero, ioWork, io, Bank.mk.injEq, true_and]
    funext i; split_ifs <;> rfl
  rw [hst0] at hloop
  exact (seq_space hloop hpop).mono (by omega) (by simp [W])

private theorem stepPrefixWork0_space (ts : List Tree) (k : ℕ) (hk : k ≤ ts.length)
    (s u : Word) (wRest : Fin 64 → Word) (hw0 : wRest 0 = []) (D : ℕ)
    (hD : ∀ t ∈ ts, t.width ≤ D) :
    SpaceRuns stepPrefixWork0
      (ioWork (arrayBits ts ++ s) (false :: u) (Function.update wRest 0 (List.replicate k true)))
      (ioWork (arrayBits (ts.drop k) ++ s) (arrayBits (ts.take k).reverse ++ u) wRest)
      (k * (6 * D + 6) + 1)
      (max (max ((arrayBits ts).length + s.length) ((arrayBits ts).length + u.length) + 12 * D + 6)
        (max k (workWidth wRest))) := by
  let st : ℕ → Store := fun j =>
    ioWork (arrayBits (ts.drop j) ++ s) (arrayBits (ts.take j).reverse ++ u)
      (Function.update wRest 0 (List.replicate (k - j) true))
  let W := max (max ((arrayBits ts).length + s.length) ((arrayBits ts).length + u.length) + 12 * D + 6)
    (max k (workWidth wRest))
  have hww_upd : ∀ j ≤ k, workWidth (Function.update wRest 0 (List.replicate (k - j) true)) ≤
      max k (workWidth wRest) := by
    intro j _
    rw [workWidth_le_iff]
    intro i
    by_cases hi : i = 0
    · subst hi; simp; exact (le_max_left _ _).trans (Nat.le_add_right _ _)
    · simp only [Function.update_of_ne hi]
      exact (le_workWidth wRest i).trans (le_max_right _ _)
  have hloop : SpaceRuns stepPrefixWork0 (st 0) (st k) (k * ((1 + (6 * D + 4)) + 1) + 1) W := by
    refine loop_series_space st k (1 + (6 * D + 4)) W ?_ ?_ ?_ ?_
    · intro j hj
      have hsub : k - j = (k - j - 1) + 1 := by omega
      dsimp only [st]
      rw [hsub]
      simp [work0NonEmpty, observe, ioWork, peek, List.replicate_succ]
    · intro j hj
      have hjts : j < ts.length := by omega
      have hsub : k - j = (k - (j + 1)) + 1 := by omega
      have hdrop : arrayBits (ts.drop j) ++ s =
          true :: ((ts[j]'hjts).bits ++ (arrayBits (ts.drop (j + 1)) ++ s)) := by
        rw [List.drop_eq_getElem_cons hjts, arrayBits_cons]; simp [List.append_assoc]
      let wNext : Fin 64 → Word := Function.update wRest 0 (List.replicate (k - (j + 1)) true)
      have hpop1 : SpaceRuns popMainAndWork0 (st j)
          (ioWork ((ts[j]'hjts).bits ++ (arrayBits (ts.drop (j + 1)) ++ s))
            (arrayBits (ts.take j).reverse ++ u) wNext) 1 W := by
        have hp := atom_space
          (fun _ => { idle with main := .pop, work := setWork0 .pop }) (st j)
        have hperf : perform (st j) { idle with main := .pop, work := setWork0 .pop } =
            ioWork ((ts[j]'hjts).bits ++ (arrayBits (ts.drop (j + 1)) ++ s))
              (arrayBits (ts.take j).reverse ++ u) wNext := by
          simp only [st, ioWork, perform, idle, Edit.apply, hdrop, List.tail_cons,
            Bank.mk.injEq, true_and]
          funext i
          by_cases hi : i = 0
          · subst hi; rw [hsub]; simp [setWork0, wNext, List.replicate_succ]
          · simp [setWork0, wNext, hi]
        rw [hperf] at hp
        refine hp.mono le_rfl (max_le ?_ ?_)
        · rw [width_ioWork, List.length_append, List.length_append, arrayBits_reverse_length]
          have hd1 := arrayBits_drop_length_le ts j
          have ht1 := arrayPrefix_take_length_le ts j
          have hbl := arrayBits_length ts
          have hbt := arrayBits_length (ts.take j)
          have hww1 := hww_upd j (Nat.le_of_lt hj)
          dsimp only [W]; omega
        · simp only [width_ioWork, List.length_append, Tree.bits_length, arrayBits_reverse_length]
          have hd1 := arrayBits_drop_succ_step ts hjts
          have ht1 := arrayPrefix_take_length_le ts j
          have hbl := arrayBits_length ts
          have hbt := arrayBits_length (ts.take j)
          have hww1 := hww_upd (j + 1) hj
          dsimp only [W, wNext]; omega
      have hst_io := stash_space (ts[j]'hjts) (arrayBits (ts.drop (j + 1)) ++ s)
        (arrayBits (ts.take j).reverse ++ u)
      have hst_wf := workFree_stash.spaceRuns hst_io wNext
      have hpush_io := pushAuxBit_space true (arrayBits (ts.drop (j + 1)) ++ s)
        ((ts[j]'hjts).bits ++ (arrayBits (ts.take j).reverse ++ u))
      have hpush_wf := (workFree_pushAuxBit true).spaceRuns hpush_io wNext
      have haux_next : true :: ((ts[j]'hjts).bits ++ (arrayBits (ts.take j).reverse ++ u)) =
          arrayBits (ts.take (j + 1)).reverse ++ u := by
        simp only [List.take_succ_eq_append_getElem hjts, List.reverse_append, List.reverse_cons,
          List.reverse_nil, List.nil_append, arrayBits_cons, List.cons_append, List.append_assoc]
      rw [haux_next] at hpush_wf
      have htD : (ts[j]'hjts).width ≤ D := hD _ (List.getElem_mem hjts)
      have hww_n := hww_upd (j + 1) hj
      have hst' : SpaceRuns stash
          (ioWork ((ts[j]'hjts).bits ++ (arrayBits (ts.drop (j + 1)) ++ s))
            (arrayBits (ts.take j).reverse ++ u) wNext)
          (ioWork (arrayBits (ts.drop (j + 1)) ++ s)
            ((ts[j]'hjts).bits ++ (arrayBits (ts.take j).reverse ++ u)) wNext)
          (6 * D + 3) W := by
        refine hst_wf.mono (by omega) ?_
        have hd1 := arrayBits_drop_succ_step ts hjts
        have ht1 := arrayPrefix_take_length_le ts j
        have hbl := arrayBits_length ts
        have hbt := arrayBits_length (ts.take j)
        simp only [List.length_append, arrayBits_reverse_length]
        dsimp only [W, wNext]; omega
      have hpush' : SpaceRuns (pushAuxBit true)
          (ioWork (arrayBits (ts.drop (j + 1)) ++ s)
            ((ts[j]'hjts).bits ++ (arrayBits (ts.take j).reverse ++ u)) wNext)
          (st (j + 1)) 1 W := by
        refine hpush_wf.mono le_rfl ?_
        have hd1 := arrayBits_drop_length_le ts (j + 1)
        have ht1 := arrayPrefix_take_length_le ts (j + 1)
        have hbl := arrayBits_length ts
        have hbt := arrayBits_length (ts.take (j + 1))
        simp only [width_io_two, List.length_append, arrayBits_reverse_length]
        dsimp only [W, wNext]; omega
      exact (seq_space hpop1 (seq_space hst' hpush')).mono (by omega) (by simp)
    · simp [st, work0NonEmpty, observe, ioWork, peek]
    · simp only [st, width_ioWork, List.length_append, arrayBits_reverse_length]
      have hd1 := arrayBits_drop_length_le ts k
      have ht1 := arrayPrefix_take_length_le ts k
      have hww1 := hww_upd k le_rfl
      have hbl := arrayBits_length ts
      have hbt := arrayBits_length (ts.take k)
      dsimp only [W]; omega
  have hst0 : st 0 = ioWork (arrayBits ts ++ s) (false :: u)
      (Function.update wRest 0 (List.replicate k true)) := by
    simp [st]
  have hstk : st k = ioWork (arrayBits (ts.drop k) ++ s) (arrayBits (ts.take k).reverse ++ u) wRest := by
    simp only [st, Nat.sub_self, List.replicate_zero, ioWork, Bank.mk.injEq, true_and]
    funext i
    by_cases hi : i = 0
    · subst hi; simp [hw0]
    · simp [hi]
  rw [hst0, hstk] at hloop
  refine hloop.mono ?_ le_rfl
  have : 1 + (6 * D + 4) + 1 = 6 * D + 6 := by omega
  rw [this]

/-- Non-destructive random read at unary index `k`:
`io (unary k ++ arrayBits ts ++ s) u ──▶ io (ts[k].bits ++ arrayBits ts ++ s) u`. -/
def arrayGet : StackVM.Machine :=
  moveUnaryToWork0.seq
    ((pushAuxBit false).seq
      (stepPrefixWork0.seq
        (popMain.seq
          ((swapAuxWorkMachine 0 duplicate).seq
            ((pushMainBit true).seq
              (arrayPrependFromAux.seq (swapAuxWorkMachine 0 restore)))))))

theorem arrayGet_space (ts : List Tree) (k : ℕ) (hk : k < ts.length) (s u : Word) (D : ℕ)
    (hD : ∀ t ∈ ts, t.width ≤ D) :
    SpaceRuns arrayGet (io (unary k ++ (arrayBits ts ++ s)) u)
      (io ((ts[k]'hk).bits ++ (arrayBits ts ++ s)) u)
      (k * (12 * D + 14) + 12 * D + 14)
      (max (k + 1 + (arrayBits ts).length + s.length)
        (max ((arrayBits ts).length + 2 * D + s.length) ((arrayBits ts).length + u.length)) +
        12 * D + 8) := by
  let W := max (k + 1 + (arrayBits ts).length + s.length)
    (max ((arrayBits ts).length + 2 * D + s.length) ((arrayBits ts).length + u.length)) + 12 * D + 8
  have htkD : (ts[k]'hk).width ≤ D := hD _ (List.getElem_mem hk)
  let w0 : Fin 64 → Word := fun j => if j = 0 then List.replicate k true else []
  have hw0_eq : w0 = Function.update (fun _ : Fin 64 => []) 0 (List.replicate k true) := by
    funext i
    by_cases hi : i = 0
    · subst hi; simp [w0]
    · simp [w0, hi]
  have hww0 : workWidth w0 ≤ k := by
    rw [workWidth_le_iff]; intro i; dsimp only [w0]; split_ifs <;> simp
  -- 1. moveUnaryToWork0
  have h1 : SpaceRuns moveUnaryToWork0 (io (unary k ++ (arrayBits ts ++ s)) u)
      (ioWork (arrayBits ts ++ s) u w0) (2 * k + 2) W := by
    refine (moveUnaryToWork0_space k (arrayBits ts ++ s) u).mono le_rfl ?_
    rw [List.length_append]; dsimp only [W]; omega
  -- 2. pushAuxBit false
  have h2 : SpaceRuns (pushAuxBit false) (ioWork (arrayBits ts ++ s) u w0)
      (ioWork (arrayBits ts ++ s) (false :: u) w0) 1 W := by
    refine ((workFree_pushAuxBit false).spaceRuns
      (pushAuxBit_space false (arrayBits ts ++ s) u) w0).mono le_rfl ?_
    simp only [width_io_two, List.length_append, List.length_cons]
    have hge1 : 1 ≤ (arrayBits ts).length := by rw [arrayBits_length]; omega
    dsimp only [W]; omega
  -- 3. stepPrefixWork0
  have h3 : SpaceRuns stepPrefixWork0
      (ioWork (arrayBits ts ++ s) (false :: u) w0)
      (io (arrayBits (ts.drop k) ++ s) (arrayBits (ts.take k).reverse ++ u))
      (k * (6 * D + 6) + 1) W := by
    rw [hw0_eq]
    refine (stepPrefixWork0_space ts k (Nat.le_of_lt hk) s u (fun _ => []) rfl D hD).mono
      le_rfl ?_
    simp only [workWidth_empty]; dsimp only [W]; omega
  -- 4. popMain
  have hdrop : arrayBits (ts.drop k) ++ s =
      true :: ((ts[k]'hk).bits ++ (arrayBits (ts.drop (k + 1)) ++ s)) := by
    rw [List.drop_eq_getElem_cons hk, arrayBits_cons]; simp [List.append_assoc]
  have h4 : SpaceRuns popMain
      (io (arrayBits (ts.drop k) ++ s) (arrayBits (ts.take k).reverse ++ u))
      (io ((ts[k]'hk).bits ++ (arrayBits (ts.drop (k + 1)) ++ s))
        (arrayBits (ts.take k).reverse ++ u)) 1 W := by
    rw [hdrop]
    refine (popMain_space true _ _).mono le_rfl ?_
    rw [← hdrop, width_io_two, List.length_append, List.length_append, arrayBits_reverse_length]
    have := arrayBits_drop_length_le ts k
    have := arrayPrefix_take_length_le ts k
    have := arrayBits_length ts
    have := arrayBits_length (ts.take k)
    dsimp only [W]; omega
  -- 5. swapAuxWorkMachine 0 duplicate
  let wVal : Fin 64 → Word := Function.update (fun _ => []) 0 (ts[k]'hk).bits
  have hwwVal : workWidth wVal ≤ 2 * D := by
    rw [workWidth_le_iff]; intro i
    by_cases hi : i = 0
    · subst hi; simp [wVal, Tree.bits_length]; omega
    · simp [wVal, hi]
  have h5 : SpaceRuns (swapAuxWorkMachine 0 duplicate)
      (io ((ts[k]'hk).bits ++ (arrayBits (ts.drop (k + 1)) ++ s))
        (arrayBits (ts.take k).reverse ++ u))
      (ioWork ((ts[k]'hk).bits ++ (arrayBits (ts.drop (k + 1)) ++ s))
        (arrayBits (ts.take k).reverse ++ u) wVal)
      (6 * D + 3) W := by
    have hdup := duplicate_space (ts[k]'hk) (arrayBits (ts.drop (k + 1)) ++ s) []
    rw [List.append_nil] at hdup
    have hs := workFree_duplicate.swapAuxWork_spaceRuns 0 hdup
      (arrayBits (ts.take k).reverse ++ u) (fun _ => []) rfl
    refine hs.mono (by omega) ?_
    simp only [List.length_nil, List.length_append, workWidth_empty, arrayBits_reverse_length]
    have := arrayBits_drop_succ_step ts hk
    have := arrayPrefix_take_length_le ts k
    have := arrayBits_length ts
    have := arrayBits_length (ts.take k)
    dsimp only [W]; omega
  -- 6. pushMainBit true
  have h6 : SpaceRuns (pushMainBit true)
      (ioWork ((ts[k]'hk).bits ++ (arrayBits (ts.drop (k + 1)) ++ s))
        (arrayBits (ts.take k).reverse ++ u) wVal)
      (ioWork (arrayBits (ts.drop k) ++ s) (arrayBits (ts.take k).reverse ++ u) wVal) 1 W := by
    have hp := (workFree_pushMainBit true).spaceRuns
      (pushMainBit_space true ((ts[k]'hk).bits ++ (arrayBits (ts.drop (k + 1)) ++ s))
        (arrayBits (ts.take k).reverse ++ u)) wVal
    rw [← hdrop] at hp
    refine hp.mono le_rfl ?_
    simp only [width_io_two, List.length_append, arrayBits_reverse_length]
    have := arrayBits_drop_length_le ts k
    have := arrayPrefix_take_length_le ts k
    have := arrayBits_length ts
    have := arrayBits_length (ts.take k)
    dsimp only [W]; omega
  -- 7. arrayPrependFromAux
  have hDtake : ∀ t ∈ (ts.take k).reverse, t.width ≤ D :=
    fun t ht => hD t (List.mem_of_mem_take (List.mem_reverse.mp ht))
  have h7 : SpaceRuns arrayPrependFromAux
      (ioWork (arrayBits (ts.drop k) ++ s) (arrayBits (ts.take k).reverse ++ u) wVal)
      (ioWork (arrayBits ts ++ s) u wVal) (k * (6 * D + 6) + 2) W := by
    have hp := workFree_arrayPrependFromAux.spaceRuns
      (arrayPrependFromAux_space (ts.take k).reverse (arrayBits (ts.drop k) ++ s) u D hDtake) wVal
    have hrejoin : arrayPrefix (ts.take k).reverse.reverse ++ (arrayBits (ts.drop k) ++ s) =
        arrayBits ts ++ s := by
      rw [List.reverse_reverse, ← List.append_assoc, arrayPrefix_append_arrayBits,
        List.take_append_drop]
    rw [hrejoin] at hp
    refine hp.mono ?_ ?_
    · simp only [List.length_reverse, List.length_take]
      have : min k ts.length = k := Nat.min_eq_left (Nat.le_of_lt hk)
      rw [this]
    · simp only [List.length_append, arrayBits_reverse_length, arrayPrefix_reverse_length]
      have hrejoin_len : (arrayPrefix (ts.take k)).length + (arrayBits (ts.drop k)).length =
          (arrayBits ts).length := by
        have hc := congrArg List.length (arrayPrefix_append_arrayBits (ts.take k) (ts.drop k))
        rw [List.take_append_drop, List.length_append] at hc
        exact hc
      have := arrayPrefix_take_length_le ts k
      have := arrayBits_length ts
      have := arrayBits_length (ts.take k)
      dsimp only [W]; omega
  -- 8. swapAuxWorkMachine 0 restore
  have h8 : SpaceRuns (swapAuxWorkMachine 0 restore)
      (ioWork (arrayBits ts ++ s) u wVal)
      (io ((ts[k]'hk).bits ++ (arrayBits ts ++ s)) u) (6 * D + 3) W := by
    have hres := restore_space (ts[k]'hk) (arrayBits ts ++ s) []
    rw [List.append_nil] at hres
    have hs := workFree_restore.swapAuxWork_spaceRuns 0 hres u wVal (by simp [wVal])
    have hw_empty : Function.update wVal 0 [] = fun _ => [] := by
      funext i; by_cases hi : i = 0 <;> simp [wVal, hi]
    rw [hw_empty, ioWork_empty] at hs
    refine hs.mono (by omega) ?_
    simp only [List.length_nil, List.length_append]
    dsimp only [W]; omega
  -- Compose all 8 steps
  have hall := seq_space h1 (seq_space h2 (seq_space h3 (seq_space h4
    (seq_space h5 (seq_space h6 (seq_space h7 h8))))))
  refine hall.mono ?_ (by omega)
  have : 2 * k + 2 + (1 + (k * (6 * D + 6) + 1 + (1 + (6 * D + 3 + (1 + (k * (6 * D + 6) + 2 +
      (6 * D + 3))))))) = k * (12 * D + 14) + 12 * D + 14 := by ring
  omega

/-- In-place array update at unary index `k`:
`io (unary k ++ newVal.bits ++ arrayBits ts ++ s) u ──▶ io (arrayBits (ts.set k newVal) ++ s) u`. -/
def arraySet : StackVM.Machine :=
  moveUnaryToWork0.seq
    ((swapAuxWorkMachine 1 stash).seq
      ((pushAuxBit false).seq
        (stepPrefixWork0.seq
          (popMain.seq
            (discard.seq
              ((swapAuxWorkMachine 1 restore).seq
                ((pushMainBit true).seq arrayPrependFromAux)))))))

private theorem take_append_cons_drop_eq_set {α : Type*} (xs : List α) (k : ℕ) (hk : k < xs.length)
    (v : α) : xs.take k ++ v :: xs.drop (k + 1) = xs.set k v := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, List.set]
      congr 1
      exact ih k (by simpa using hk)

theorem arraySet_space (ts : List Tree) (k : ℕ) (hk : k < ts.length) (newVal : Tree)
    (s u : Word) (D : ℕ) (hD : ∀ t ∈ ts, t.width ≤ D) (hDv : newVal.width ≤ D) :
    SpaceRuns arraySet (io (unary k ++ (newVal.bits ++ (arrayBits ts ++ s))) u)
      (io (arrayBits (ts.set k newVal) ++ s) u)
      (k * (12 * D + 14) + 18 * D + 17)
      (max (k + 1 + 2 * D + (arrayBits ts).length + s.length)
        (max ((arrayBits (ts.set k newVal)).length + s.length)
          ((arrayBits ts).length + u.length)) + 14 * D + 8) := by
  let W := max (k + 1 + 2 * D + (arrayBits ts).length + s.length)
    (max ((arrayBits (ts.set k newVal)).length + s.length)
      ((arrayBits ts).length + u.length)) + 14 * D + 8
  have htkD : (ts[k]'hk).width ≤ D := hD _ (List.getElem_mem hk)
  let w0 : Fin 64 → Word := fun j => if j = 0 then List.replicate k true else []
  let w1 : Fin 64 → Word := Function.update (fun _ => []) 1 newVal.bits
  let w01 : Fin 64 → Word := Function.update w0 1 newVal.bits
  have hw01_eq : w01 = Function.update w1 0 (List.replicate k true) := by
    funext i
    by_cases h0 : i = 0
    · subst h0; simp [w01, w1, w0]
    · by_cases h1 : i = 1
      · subst h1; simp [w01, w1, w0]
      · simp [w01, w1, w0, h0, h1]
  have hww0 : workWidth w0 ≤ k := by
    rw [workWidth_le_iff]; intro i; dsimp only [w0]; split_ifs <;> simp
  have hww1 : workWidth w1 ≤ 2 * D := by
    rw [workWidth_le_iff]; intro i
    by_cases hi : i = 1
    · subst hi; simp [w1, Tree.bits_length]; omega
    · simp [w1, hi]
  have hww01 : workWidth w01 ≤ max k (2 * D) := by
    rw [workWidth_le_iff]; intro i
    by_cases h1 : i = 1
    · subst h1; simp [w01, Tree.bits_length]; omega
    · simp only [w01, Function.update_of_ne h1]
      exact (le_workWidth w0 i).trans (hww0.trans (le_max_left _ _))
  -- 1. moveUnaryToWork0
  have h1 : SpaceRuns moveUnaryToWork0
      (io (unary k ++ (newVal.bits ++ (arrayBits ts ++ s))) u)
      (ioWork (newVal.bits ++ (arrayBits ts ++ s)) u w0) (2 * k + 2) W := by
    refine (moveUnaryToWork0_space k (newVal.bits ++ (arrayBits ts ++ s)) u).mono le_rfl ?_
    simp only [List.length_append, Tree.bits_length]; dsimp only [W]; omega
  -- 2. swapAuxWorkMachine 1 stash
  have h2 : SpaceRuns (swapAuxWorkMachine 1 stash)
      (ioWork (newVal.bits ++ (arrayBits ts ++ s)) u w0)
      (ioWork (arrayBits ts ++ s) u w01) (6 * D + 3) W := by
    have hst := stash_space newVal (arrayBits ts ++ s) []
    rw [List.append_nil] at hst
    have hs := workFree_stash.swapAuxWork_spaceRuns 1 hst u w0 (by simp [w0])
    refine hs.mono (by omega) ?_
    simp only [List.length_nil, List.length_append]
    dsimp only [W]; omega
  -- 3. pushAuxBit false
  have h3 : SpaceRuns (pushAuxBit false) (ioWork (arrayBits ts ++ s) u w01)
      (ioWork (arrayBits ts ++ s) (false :: u) w01) 1 W := by
    refine ((workFree_pushAuxBit false).spaceRuns
      (pushAuxBit_space false (arrayBits ts ++ s) u) w01).mono le_rfl ?_
    simp only [width_io_two, List.length_append, List.length_cons]
    have hge1 : 1 ≤ (arrayBits ts).length := by rw [arrayBits_length]; omega
    dsimp only [W]; omega
  -- 4. stepPrefixWork0
  have h4 : SpaceRuns stepPrefixWork0
      (ioWork (arrayBits ts ++ s) (false :: u) w01)
      (ioWork (arrayBits (ts.drop k) ++ s) (arrayBits (ts.take k).reverse ++ u) w1)
      (k * (6 * D + 6) + 1) W := by
    rw [hw01_eq]
    refine (stepPrefixWork0_space ts k (Nat.le_of_lt hk) s u w1 (by simp [w1]) D hD).mono
      le_rfl ?_
    dsimp only [W]; omega
  -- 5. popMain
  have hdrop : arrayBits (ts.drop k) ++ s =
      true :: ((ts[k]'hk).bits ++ (arrayBits (ts.drop (k + 1)) ++ s)) := by
    rw [List.drop_eq_getElem_cons hk, arrayBits_cons]; simp [List.append_assoc]
  have h5 : SpaceRuns popMain
      (ioWork (arrayBits (ts.drop k) ++ s) (arrayBits (ts.take k).reverse ++ u) w1)
      (ioWork ((ts[k]'hk).bits ++ (arrayBits (ts.drop (k + 1)) ++ s))
        (arrayBits (ts.take k).reverse ++ u) w1) 1 W := by
    rw [hdrop]
    refine (workFree_popMain.spaceRuns (popMain_space true _ _) w1).mono le_rfl ?_
    rw [← hdrop, width_io_two, List.length_append, List.length_append, arrayBits_reverse_length]
    have := arrayBits_drop_length_le ts k
    have := arrayPrefix_take_length_le ts k
    have := arrayBits_length ts
    have := arrayBits_length (ts.take k)
    dsimp only [W]; omega
  -- 6. discard
  have h6 : SpaceRuns discard
      (ioWork ((ts[k]'hk).bits ++ (arrayBits (ts.drop (k + 1)) ++ s))
        (arrayBits (ts.take k).reverse ++ u) w1)
      (ioWork (arrayBits (ts.drop (k + 1)) ++ s)
        (arrayBits (ts.take k).reverse ++ u) w1) (6 * D + 3) W := by
    have hd := workFree_discard.spaceRuns
      (discard_space (ts[k]'hk) (arrayBits (ts.drop (k + 1)) ++ s)
        (arrayBits (ts.take k).reverse ++ u)) w1
    refine hd.mono (by omega) ?_
    simp only [List.length_append, arrayBits_reverse_length]
    have := arrayBits_drop_succ_step ts hk
    have := arrayPrefix_take_length_le ts k
    have := arrayBits_length ts
    have := arrayBits_length (ts.take k)
    dsimp only [W]; omega
  -- 7. swapAuxWorkMachine 1 restore
  have h7 : SpaceRuns (swapAuxWorkMachine 1 restore)
      (ioWork (arrayBits (ts.drop (k + 1)) ++ s)
        (arrayBits (ts.take k).reverse ++ u) w1)
      (io (newVal.bits ++ (arrayBits (ts.drop (k + 1)) ++ s))
        (arrayBits (ts.take k).reverse ++ u)) (6 * D + 3) W := by
    have hres := restore_space newVal (arrayBits (ts.drop (k + 1)) ++ s) []
    rw [List.append_nil] at hres
    have hs := workFree_restore.swapAuxWork_spaceRuns 1 hres
      (arrayBits (ts.take k).reverse ++ u) w1 (by simp [w1])
    have hw_empty : Function.update w1 1 [] = fun _ => [] := by
      funext i; by_cases hi : i = 1 <;> simp [w1, hi]
    rw [hw_empty, ioWork_empty] at hs
    refine hs.mono (by omega) ?_
    simp only [List.length_nil, List.length_append, arrayBits_reverse_length]
    have := arrayBits_drop_length_le ts (k + 1)
    have := arrayPrefix_take_length_le ts k
    have := arrayBits_length ts
    have := arrayBits_length (ts.take k)
    dsimp only [W]; omega
  -- 8. pushMainBit true
  have h8 : SpaceRuns (pushMainBit true)
      (io (newVal.bits ++ (arrayBits (ts.drop (k + 1)) ++ s))
        (arrayBits (ts.take k).reverse ++ u))
      (io (arrayBits (newVal :: ts.drop (k + 1)) ++ s)
        (arrayBits (ts.take k).reverse ++ u)) 1 W := by
    have hp := pushMainBit_space true (newVal.bits ++ (arrayBits (ts.drop (k + 1)) ++ s))
      (arrayBits (ts.take k).reverse ++ u)
    have hcons : true :: (newVal.bits ++ (arrayBits (ts.drop (k + 1)) ++ s)) =
        arrayBits (newVal :: ts.drop (k + 1)) ++ s := by simp [arrayBits_cons, List.append_assoc]
    rw [hcons] at hp
    refine hp.mono le_rfl ?_
    simp only [width_io_two, List.length_append, arrayBits_cons, List.length_cons,
      Tree.bits_length, arrayBits_reverse_length]
    have := arrayBits_drop_length_le ts (k + 1)
    have := arrayPrefix_take_length_le ts k
    have := arrayBits_length ts
    have := arrayBits_length (ts.take k)
    dsimp only [W]; omega
  -- 9. arrayPrependFromAux
  have hDtake : ∀ t ∈ (ts.take k).reverse, t.width ≤ D :=
    fun t ht => hD t (List.mem_of_mem_take (List.mem_reverse.mp ht))
  have h9 : SpaceRuns arrayPrependFromAux
      (io (arrayBits (newVal :: ts.drop (k + 1)) ++ s)
        (arrayBits (ts.take k).reverse ++ u))
      (io (arrayBits (ts.set k newVal) ++ s) u) (k * (6 * D + 6) + 2) W := by
    have hp := arrayPrependFromAux_space (ts.take k).reverse
      (arrayBits (newVal :: ts.drop (k + 1)) ++ s) u D hDtake
    have hrejoin : arrayPrefix (ts.take k).reverse.reverse ++
        (arrayBits (newVal :: ts.drop (k + 1)) ++ s) = arrayBits (ts.set k newVal) ++ s := by
      rw [List.reverse_reverse, ← List.append_assoc, arrayPrefix_append_arrayBits,
        take_append_cons_drop_eq_set ts k hk newVal]
    rw [hrejoin] at hp
    refine hp.mono ?_ ?_
    · simp only [List.length_reverse, List.length_take]
      rw [Nat.min_eq_left (Nat.le_of_lt hk)]
    · have hlen_rejoin : (arrayPrefix (ts.take k)).length +
          (arrayBits (newVal :: ts.drop (k + 1))).length =
          (arrayBits (ts.set k newVal)).length := by
        have hc := congrArg List.length
          (arrayPrefix_append_arrayBits (ts.take k) (newVal :: ts.drop (k + 1)))
        rw [take_append_cons_drop_eq_set ts k hk newVal, List.length_append] at hc
        exact hc
      simp only [List.length_append, arrayBits_reverse_length, arrayPrefix_reverse_length]
      have := arrayPrefix_take_length_le ts k
      have := arrayBits_length ts
      have := arrayBits_length (ts.take k)
      dsimp only [W]; omega
  -- Compose all 9 steps
  have hall := seq_space h1 (seq_space h2 (seq_space h3 (seq_space h4
    (seq_space h5 (seq_space h6 (seq_space h7 (seq_space h8 h9)))))))
  refine hall.mono ?_ (by omega)
  have : 2 * k + 2 + (6 * D + 3 + (1 + (k * (6 * D + 6) + 1 + (1 + (6 * D + 3 +
      (6 * D + 3 + (1 + (k * (6 * D + 6) + 2)))))))) = k * (12 * D + 14) + 18 * D + 17 := by ring
  omega

private def auxHeadTrue (v : View) : Bool := v.aux.1 == some true

private def popAuxAndWork0 : StackVM.Machine :=
  Machine.atom fun _ => { idle with aux := .pop, work := setWork0 .pop }

/-- Zip two equal-length `arrayBits` on `main` into `arrayBits (List.zipWith Tree.pair xs ys)`. -/
def arrayZip : StackVM.Machine :=
  arrayRevToAux.seq
    ((swapAuxWorkMachine 0 arrayRevToAux).seq
      ((pushMainBit false).seq
        ((Machine.loop auxHeadTrue
          (popAuxAndWork0.seq
            ((swapAuxWorkMachine 0 restore).seq
              (restore.seq (pairTag.seq (pushMainBit true)))))).seq
          popAuxAndWork0)))

private theorem zipWith_take_drop_step (xs ys : List Tree) (j : ℕ)
    (hjx : j < xs.length) (hjy : j < ys.length) :
    Tree.pair (xs.reverse[j]'(by simpa)) (ys.reverse[j]'(by simpa)) ::
      List.zipWith Tree.pair (xs.reverse.take j).reverse (ys.reverse.take j).reverse =
      List.zipWith Tree.pair (xs.reverse.take (j + 1)).reverse (ys.reverse.take (j + 1)).reverse := by
  have hx : (xs.reverse.take (j + 1)).reverse =
      xs.reverse[j]'(by simpa) :: (xs.reverse.take j).reverse := by
    rw [List.take_succ_eq_append_getElem (by simpa), List.reverse_append, List.reverse_singleton,
      List.singleton_append]
  have hy : (ys.reverse.take (j + 1)).reverse =
      ys.reverse[j]'(by simpa) :: (ys.reverse.take j).reverse := by
    rw [List.take_succ_eq_append_getElem (by simpa), List.reverse_append, List.reverse_singleton,
      List.singleton_append]
  rw [hx, hy, List.zipWith_cons_cons]

theorem arrayZip_space (xs ys : List Tree) (hlen : xs.length = ys.length)
    (s u : Word) (D : ℕ)
    (hDx : ∀ x ∈ xs, x.width ≤ D) (hDy : ∀ y ∈ ys, y.width ≤ D) :
    SpaceRuns arrayZip (io (arrayBits xs ++ (arrayBits ys ++ s)) u)
      (io (arrayBits (List.zipWith Tree.pair xs ys) ++ s) u)
      (xs.length * (24 * D + 22) + 9)
      (max ((arrayBits xs).length + (arrayBits ys).length + s.length)
        (max ((arrayBits (List.zipWith Tree.pair xs ys)).length + s.length)
          ((arrayBits xs).length + u.length)) + 16 * D + 12) := by
  let m := xs.length
  let zs := List.zipWith Tree.pair xs ys
  let W := max ((arrayBits xs).length + (arrayBits ys).length + s.length)
    (max ((arrayBits zs).length + s.length) ((arrayBits xs).length + u.length)) + 16 * D + 12
  -- 1. arrayRevToAux moves xs to aux
  have h1 : SpaceRuns arrayRevToAux (io (arrayBits xs ++ (arrayBits ys ++ s)) u)
      (io (arrayBits ys ++ s) (arrayBits xs.reverse ++ u))
      (m * (6 * D + 6) + 3) W := by
    refine (arrayRevToAux_space xs (arrayBits ys ++ s) u D hDx).mono le_rfl ?_
    rw [List.length_append]; dsimp only [W]; omega
  -- 2. swapAuxWorkMachine 0 arrayRevToAux moves ys to work 0
  let wY : Fin 64 → Word := Function.update (fun _ => []) 0 (arrayBits ys.reverse)
  have h2 : SpaceRuns (swapAuxWorkMachine 0 arrayRevToAux)
      (io (arrayBits ys ++ s) (arrayBits xs.reverse ++ u))
      (ioWork s (arrayBits xs.reverse ++ u) wY)
      (m * (6 * D + 6) + 3) W := by
    have hr := arrayRevToAux_space ys s [] D hDy
    rw [List.append_nil] at hr
    have hs := workFree_arrayRevToAux.swapAuxWork_spaceRuns 0 hr
      (arrayBits xs.reverse ++ u) (fun _ => []) rfl
    refine hs.mono (by simp [m, hlen]) ?_
    simp only [List.length_nil, List.length_append, workWidth_empty, arrayBits_reverse_length]
    dsimp only [W]; omega
  -- 3. pushMainBit false
  have h3 : SpaceRuns (pushMainBit false)
      (ioWork s (arrayBits xs.reverse ++ u) wY)
      (ioWork (false :: s) (arrayBits xs.reverse ++ u) wY) 1 W := by
    have hp := (workFree_pushMainBit false).spaceRuns
      (pushMainBit_space false s (arrayBits xs.reverse ++ u)) wY
    have hwwY : workWidth wY ≤ (arrayBits ys).length := by
      rw [workWidth_le_iff]; intro i
      by_cases hi : i = 0
      · subst hi; simp [wY, arrayBits_reverse_length]
      · simp [wY, hi]
    refine hp.mono le_rfl ?_
    simp only [width_io_two, List.length_cons, List.length_append, arrayBits_reverse_length]
    have hge1 : 1 ≤ (arrayBits xs).length := by rw [arrayBits_length]; omega
    dsimp only [W]; omega
  -- 4. Main zip loop
  let st : ℕ → Store := fun j =>
    ioWork
      (arrayBits (List.zipWith Tree.pair (xs.reverse.take j).reverse (ys.reverse.take j).reverse) ++ s)
      (arrayBits (xs.reverse.drop j) ++ u)
      (Function.update (fun _ : Fin 64 => []) 0 (arrayBits (ys.reverse.drop j)))
  have hzip_prefix_le : ∀ j ≤ m,
      (arrayBits (List.zipWith Tree.pair (xs.reverse.take j).reverse
        (ys.reverse.take j).reverse)).length ≤ (arrayBits zs).length := by
    intro j hj
    have hdrop_eq : List.zipWith Tree.pair (xs.reverse.take j).reverse (ys.reverse.take j).reverse =
        zs.drop (m - j) := by
      have hx : (xs.reverse.take j).reverse = xs.drop (m - j) := by
        rw [List.take_reverse, List.reverse_reverse]
      have hy : (ys.reverse.take j).reverse = ys.drop (m - j) := by
        rw [List.take_reverse, List.reverse_reverse, ← hlen]
      rw [hx, hy, ← List.drop_zipWith]
    rw [hdrop_eq]
    exact arrayBits_drop_length_le zs (m - j)
  have hloop : SpaceRuns
      (Machine.loop auxHeadTrue
        (popAuxAndWork0.seq ((swapAuxWorkMachine 0 restore).seq
          (restore.seq (pairTag.seq (pushMainBit true))))))
      (st 0) (st m) (m * ((12 * D + 9) + 1) + 1) W := by
    refine loop_series_space st m (12 * D + 9) W ?_ ?_ ?_ ?_
    · intro j hj
      have hjx : j < xs.reverse.length := by simpa [m] using hj
      have hdx : arrayBits (xs.reverse.drop j) ++ u =
          true :: ((xs.reverse[j]'hjx).bits ++ (arrayBits (xs.reverse.drop (j + 1)) ++ u)) := by
        rw [List.drop_eq_getElem_cons hjx, arrayBits_cons, List.cons_append, List.append_assoc]
      dsimp only [st]
      rw [hdx]
      simp [auxHeadTrue, observe, ioWork, peek]
    · intro j hj
      have hjx : j < xs.reverse.length := by simpa [m] using hj
      have hjy : j < ys.reverse.length := by simpa [m, ← hlen] using hj
      let x := xs.reverse[j]'hjx
      let y := ys.reverse[j]'hjy
      have hxD : x.width ≤ D := hDx x (List.mem_reverse.mp (List.getElem_mem hjx))
      have hyD : y.width ≤ D := hDy y (List.mem_reverse.mp (List.getElem_mem hjy))
      let curZ := List.zipWith Tree.pair (xs.reverse.take j).reverse (ys.reverse.take j).reverse
      let nextZ := List.zipWith Tree.pair (xs.reverse.take (j + 1)).reverse
        (ys.reverse.take (j + 1)).reverse
      have hnextZ : nextZ = Tree.pair x y :: curZ := (zipWith_take_drop_step xs ys j hj (by omega)).symm
      have hdx : arrayBits (xs.reverse.drop j) ++ u =
          true :: (x.bits ++ (arrayBits (xs.reverse.drop (j + 1)) ++ u)) := by
        rw [List.drop_eq_getElem_cons hjx, arrayBits_cons, List.cons_append, List.append_assoc]
      have hdy : arrayBits (ys.reverse.drop j) =
          true :: (y.bits ++ arrayBits (ys.reverse.drop (j + 1))) := by
        rw [List.drop_eq_getElem_cons hjy, arrayBits_cons]
      have hsub_x : 2 * x.width + (arrayBits (xs.reverse.drop (j + 1))).length ≤
          (arrayBits xs).length := by
        have h := arrayBits_drop_succ_step xs.reverse hjx
        rw [arrayBits_reverse_length] at h
        exact h
      let wMid : Fin 64 → Word := Function.update (fun _ : Fin 64 => []) 0
        (y.bits ++ arrayBits (ys.reverse.drop (j + 1)))
      let wEnd : Fin 64 → Word := Function.update (fun _ : Fin 64 => []) 0
        (arrayBits (ys.reverse.drop (j + 1)))
      have hlen_curZ : (arrayBits curZ).length ≤ (arrayBits zs).length := hzip_prefix_le j (Nat.le_of_lt hj)
      have hlen_nextZ : (arrayBits nextZ).length ≤ (arrayBits zs).length := hzip_prefix_le (j + 1) hj
      have hlen_dx : (arrayBits (xs.reverse.drop j)).length ≤ (arrayBits xs).length := by
        simpa [arrayBits_reverse_length] using arrayBits_drop_length_le xs.reverse j
      have hlen_dx1 : (arrayBits (xs.reverse.drop (j + 1))).length ≤ (arrayBits xs).length := by
        simpa [arrayBits_reverse_length] using arrayBits_drop_length_le xs.reverse (j + 1)
      have hlen_dy : (arrayBits (ys.reverse.drop j)).length ≤ (arrayBits ys).length := by
        simpa [arrayBits_reverse_length] using arrayBits_drop_length_le ys.reverse j
      have hlen_dy1 : (arrayBits (ys.reverse.drop (j + 1))).length ≤ (arrayBits ys).length := by
        simpa [arrayBits_reverse_length] using arrayBits_drop_length_le ys.reverse (j + 1)
      have hww_dy : workWidth (Function.update (fun _ : Fin 64 => []) 0 (arrayBits (ys.reverse.drop j))) ≤
          (arrayBits ys).length := by
        rw [workWidth_le_iff]; intro i
        by_cases hi : i = 0
        · subst hi; simp [hlen_dy]
        · simp [hi]
      have hww_mid : workWidth wMid ≤ (arrayBits ys).length := by
        rw [workWidth_le_iff]; intro i
        by_cases hi : i = 0
        · subst hi
          have hsub : (y.bits ++ arrayBits (ys.reverse.drop (j + 1))).length ≤
              (arrayBits (ys.reverse.drop j)).length := by rw [hdy]; simp
          simp only [wMid, Function.update_self]; omega
        · simp [wMid, hi]
      have hww_end : workWidth wEnd ≤ (arrayBits ys).length := by
        rw [workWidth_le_iff]; intro i
        by_cases hi : i = 0
        · subst hi; simp [wEnd, hlen_dy1]
        · simp [wEnd, hi]
      -- 4a. popAuxAndWork0
      have ha : SpaceRuns popAuxAndWork0 (st j)
          (ioWork (arrayBits curZ ++ s) (x.bits ++ (arrayBits (xs.reverse.drop (j + 1)) ++ u)) wMid)
          1 W := by
        have hp := atom_space (fun _ => { idle with aux := .pop, work := setWork0 .pop }) (st j)
        have hperf : perform (st j) { idle with aux := .pop, work := setWork0 .pop } =
            ioWork (arrayBits curZ ++ s) (x.bits ++ (arrayBits (xs.reverse.drop (j + 1)) ++ u)) wMid := by
          simp only [st, curZ, ioWork, perform, idle, Edit.apply, hdx, List.tail_cons,
            Bank.mk.injEq, true_and]
          funext i
          by_cases hi : i = 0
          · subst hi; simp [setWork0, wMid, hdy]
          · simp [setWork0, wMid, hi]
        rw [hperf] at hp
        refine hp.mono le_rfl (max_le ?_ ?_)
        · simp only [st, width_ioWork, List.length_append]
          change max ((arrayBits curZ).length + s.length) _ ≤ W
          dsimp only [W]; omega
        · simp only [width_ioWork, List.length_append, Tree.bits_length]
          dsimp only [W]; omega
      -- 4b. swapAuxWorkMachine 0 restore (moves y from work 0 to main)
      have hb : SpaceRuns (swapAuxWorkMachine 0 restore)
          (ioWork (arrayBits curZ ++ s) (x.bits ++ (arrayBits (xs.reverse.drop (j + 1)) ++ u)) wMid)
          (ioWork (y.bits ++ (arrayBits curZ ++ s))
            (x.bits ++ (arrayBits (xs.reverse.drop (j + 1)) ++ u)) wEnd)
          (6 * D + 3) W := by
        have hres := restore_space y (arrayBits curZ ++ s) (arrayBits (ys.reverse.drop (j + 1)))
        have hs := workFree_restore.swapAuxWork_spaceRuns 0 hres
          (x.bits ++ (arrayBits (xs.reverse.drop (j + 1)) ++ u)) wMid (by simp [wMid])
        have hupd : Function.update wMid 0 (arrayBits (ys.reverse.drop (j + 1))) = wEnd := by
          funext i
          by_cases hi : i = 0
          · subst hi; simp [wMid, wEnd]
          · simp [wMid, wEnd, hi]
        rw [hupd] at hs
        refine hs.mono (by omega) ?_
        simp only [List.length_append, Tree.bits_length]
        dsimp only [W]; omega
      -- 4c. restore (moves x from aux to main)
      have hc : SpaceRuns restore
          (ioWork (y.bits ++ (arrayBits curZ ++ s))
            (x.bits ++ (arrayBits (xs.reverse.drop (j + 1)) ++ u)) wEnd)
          (ioWork (x.bits ++ (y.bits ++ (arrayBits curZ ++ s)))
            (arrayBits (xs.reverse.drop (j + 1)) ++ u) wEnd)
          (6 * D + 3) W := by
        have hres := workFree_restore.spaceRuns
          (restore_space x (y.bits ++ (arrayBits curZ ++ s))
            (arrayBits (xs.reverse.drop (j + 1)) ++ u)) wEnd
        refine hres.mono (by omega) ?_
        simp only [List.length_append, Tree.bits_length]
        dsimp only [W]; omega
      -- 4d. pairTag
      have hd : SpaceRuns pairTag
          (ioWork (x.bits ++ (y.bits ++ (arrayBits curZ ++ s)))
            (arrayBits (xs.reverse.drop (j + 1)) ++ u) wEnd)
          (ioWork ((Tree.pair x y).bits ++ (arrayBits curZ ++ s))
            (arrayBits (xs.reverse.drop (j + 1)) ++ u) wEnd)
          1 W := by
        have hp := workFree_pairTag.spaceRuns
          (pairTag_space x y (arrayBits curZ ++ s) (arrayBits (xs.reverse.drop (j + 1)) ++ u)) wEnd
        refine hp.mono le_rfl ?_
        simp only [List.length_append]
        dsimp only [W]; omega
      -- 4e. pushMainBit true
      have he : SpaceRuns (pushMainBit true)
          (ioWork ((Tree.pair x y).bits ++ (arrayBits curZ ++ s))
            (arrayBits (xs.reverse.drop (j + 1)) ++ u) wEnd)
          (st (j + 1)) 1 W := by
        have hp := (workFree_pushMainBit true).spaceRuns
          (pushMainBit_space true ((Tree.pair x y).bits ++ (arrayBits curZ ++ s))
            (arrayBits (xs.reverse.drop (j + 1)) ++ u)) wEnd
        have heq_main : true :: ((Tree.pair x y).bits ++ (arrayBits curZ ++ s)) =
            arrayBits nextZ ++ s := by
          rw [hnextZ, arrayBits_cons]; simp [List.append_assoc]
        rw [heq_main] at hp
        refine hp.mono le_rfl ?_
        simp only [width_io_two, List.length_append]
        dsimp only [W]; omega
      exact (seq_space ha (seq_space hb (seq_space hc (seq_space hd he)))).mono (by omega) (by omega)
    · have hdxm : xs.reverse.drop m = [] := List.drop_eq_nil_of_le (by simp [m])
      simp [st, hdxm, auxHeadTrue, observe, ioWork, peek]
    · have hdxm : xs.reverse.drop m = [] := List.drop_eq_nil_of_le (by simp [m])
      have hdym : ys.reverse.drop m = [] := List.drop_eq_nil_of_le (by simp [m, hlen])
      have htxm : (xs.reverse.take m).reverse = xs := by
        rw [List.take_of_length_le (by simp [m]), List.reverse_reverse]
      have htym : (ys.reverse.take m).reverse = ys := by
        rw [List.take_of_length_le (by simp [m, hlen]), List.reverse_reverse]
      have hww1 : workWidth (Function.update (fun _ : Fin 64 => []) 0 [false]) ≤ 1 := by
        rw [workWidth_le_iff]; intro i
        by_cases hi : i = 0
        · subst hi; simp
        · simp [hi]
      have hge1 : 1 ≤ (arrayBits xs).length := by rw [arrayBits_length]; omega
      simp only [st, hdxm, hdym, htxm, htym, width_ioWork, List.length_append, arrayBits_nil,
        List.length_singleton]
      dsimp only [W, zs]; omega
  -- 5. Final popAuxAndWork0
  have h5 : SpaceRuns popAuxAndWork0 (st m) (io (arrayBits zs ++ s) u) 1 W := by
    have hp := atom_space (fun _ => { idle with aux := .pop, work := setWork0 .pop }) (st m)
    have hdxm : xs.reverse.drop m = [] := List.drop_eq_nil_of_le (by simp [m])
    have hdym : ys.reverse.drop m = [] := List.drop_eq_nil_of_le (by simp [m, hlen])
    have htxm : (xs.reverse.take m).reverse = xs := by
      rw [List.take_of_length_le (by simp [m]), List.reverse_reverse]
    have htym : (ys.reverse.take m).reverse = ys := by
      rw [List.take_of_length_le (by simp [m, hlen]), List.reverse_reverse]
    have hst_m : st m = ioWork (arrayBits zs ++ s) (false :: u)
        (Function.update (fun _ : Fin 64 => []) 0 [false]) := by
      simp [st, hdxm, hdym, htxm, htym, zs]
    have hperf : perform (st m) { idle with aux := .pop, work := setWork0 .pop } =
        io (arrayBits zs ++ s) u := by
      rw [hst_m]
      simp only [ioWork, io, perform, idle, Edit.apply, List.tail_cons, Bank.mk.injEq, true_and]
      funext i
      by_cases hi : i = 0
      · subst hi; simp [setWork0]
      · simp [setWork0, hi]
    rw [hperf] at hp
    refine hp.mono le_rfl (max_le ?_ ?_)
    · rw [hst_m, width_ioWork, List.length_append, List.length_cons]
      have hww1 : workWidth (Function.update (fun _ : Fin 64 => []) 0 [false]) ≤ 1 := by
        rw [workWidth_le_iff]; intro i
        by_cases hi : i = 0
        · subst hi; simp
        · simp [hi]
      have hge1 : 1 ≤ (arrayBits xs).length := by rw [arrayBits_length]; omega
      dsimp only [W]; omega
    · simp only [width_io_two, List.length_append]
      dsimp only [W]; omega
  have hst0 : st 0 = ioWork (false :: s) (arrayBits xs.reverse ++ u) wY := by
    simp [st, wY]
  rw [hst0] at hloop
  have hall := seq_space h1 (seq_space h2 (seq_space h3 (seq_space hloop h5)))
  refine hall.mono ?_ (by dsimp only [W, zs]; omega)
  have : m * (6 * D + 6) + 3 + (m * (6 * D + 6) + 3 + (1 + (m * (12 * D + 9 + 1) + 1 + 1))) =
      m * (24 * D + 22) + 9 := by ring
  dsimp only [m] at this ⊢
  omega

end ArrayPrimitives

/-! ## Section 4: `TwoZoneProg` Compositional DSL for `TwoZone.System` -/

/-- Composable outer-zone program parameterized by a fixed inner `StackVM.Machine`.
Unlike `TwoZone.System`, `TwoZoneProg` shares `inner` statically across subprograms and
tracks both final zones `(r', l')` in its operational semantics for clean composition. -/
structure TwoZoneProg (inner : StackVM.Machine) where
  Q : Type
  [finite : Finite Q]
  start : Q
  trans : Q → View → View → TwoZone.OuterStep Q

attribute [instance] TwoZoneProg.finite

namespace TwoZoneProg

variable {inner : StackVM.Machine}

/-- Lower a `TwoZoneProg inner` directly into a `TwoZone.System`. -/
def toSystem (P : TwoZoneProg inner) : TwoZone.System where
  Q := P.Q
  finite := P.finite
  start := P.start
  inner := inner
  trans := P.trans

/-- Operational semantics of `TwoZoneProg` tracking BOTH final right store `r'` and
final left store `l'`, along with outer space `S`, per-call inner time `L₀`, local space `S₀`,
outer step count `G`, and local call count `N₀`. -/
inductive Executes (P : TwoZoneProg inner) (S L₀ S₀ : ℕ) :
    Option P.Q → Store → Store → Store → Store → ℕ → ℕ → Prop where
  | done (r l : Store) (G N₀ : ℕ)
      (hr : width r ≤ S) (hl : width l ≤ S₀) :
      Executes P S L₀ S₀ none r l r l G N₀
  | step {q : P.Q} {next : Option P.Q} {actR actL : Action}
      {r l r' l' : Store} {G N₀ : ℕ}
      (ht : P.trans q (observe r) (observe l) = .step next actR actL)
      (hr : width r ≤ S) (hl : width l ≤ S₀)
      (hrest : Executes P S L₀ S₀ next
        (perform r actR) (perform l actL) r' l' G N₀) :
      Executes P S L₀ S₀ (some q) r l r' l' (G + 1) N₀
  | call {q : P.Q} {ret : Option P.Q}
      {r l lMid r' l' : Store} {G N₀ : ℕ}
      (ht : P.trans q (observe r) (observe l) = .call ret)
      (hr : width r ≤ S) (hl : width l ≤ S₀)
      (hinner : SpaceRuns inner l lMid L₀ S₀)
      (hrest : Executes P S L₀ S₀ ret r lMid r' l' G N₀) :
      Executes P S L₀ S₀ (some q) r l r' l' G (N₀ + 1)

/-- Full run of `P` from `(r, l)` to `(r', l')` within budget `(S, L₀, S₀, G, N₀)`. -/
def Runs (P : TwoZoneProg inner) (S L₀ S₀ : ℕ) (r l r' l' : Store) (G N₀ : ℕ) : Prop :=
  P.Executes S L₀ S₀ (some P.start) r l r' l' G N₀

theorem Executes.width_start {P : TwoZoneProg inner} {S L₀ S₀ G N₀ : ℕ}
    {q : Option P.Q} {r l r' l' : Store}
    (h : P.Executes S L₀ S₀ q r l r' l' G N₀) :
    width r ≤ S ∧ width l ≤ S₀ := by
  cases h with
  | done _ _ _ _ hr hl => exact ⟨hr, hl⟩
  | step _ hr hl _ => exact ⟨hr, hl⟩
  | call _ hr hl _ _ => exact ⟨hr, hl⟩

theorem Executes.width_end {P : TwoZoneProg inner} {S L₀ S₀ G N₀ : ℕ}
    {q : Option P.Q} {r l r' l' : Store}
    (h : P.Executes S L₀ S₀ q r l r' l' G N₀) :
    width r' ≤ S ∧ width l' ≤ S₀ := by
  induction h with
  | done _ _ _ _ hr hl => exact ⟨hr, hl⟩
  | step _ _ _ _ ih => exact ih
  | call _ _ _ _ _ ih => exact ih

theorem Runs.width_start {P : TwoZoneProg inner} {S L₀ S₀ G N₀ : ℕ} {r l r' l' : Store}
    (h : P.Runs S L₀ S₀ r l r' l' G N₀) : width r ≤ S ∧ width l ≤ S₀ :=
  Executes.width_start h

theorem Runs.width_end {P : TwoZoneProg inner} {S L₀ S₀ G N₀ : ℕ} {r l r' l' : Store}
    (h : P.Runs S L₀ S₀ r l r' l' G N₀) : width r' ≤ S ∧ width l' ≤ S₀ :=
  Executes.width_end h

theorem Executes.mono {P : TwoZoneProg inner}
    {S S' L₀ L₀' S₀ S₀' G G' N₀ N₀' : ℕ}
    {q : Option P.Q} {r l r' l' : Store}
    (h : P.Executes S L₀ S₀ q r l r' l' G N₀)
    (hS : S ≤ S') (hL : L₀ ≤ L₀') (hS₀ : S₀ ≤ S₀') (hG : G ≤ G') (hN : N₀ ≤ N₀') :
    P.Executes S' L₀' S₀' q r l r' l' G' N₀' := by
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

theorem Runs.mono {P : TwoZoneProg inner}
    {S S' L₀ L₀' S₀ S₀' G G' N₀ N₀' : ℕ} {r l r' l' : Store}
    (h : P.Runs S L₀ S₀ r l r' l' G N₀)
    (hS : S ≤ S') (hL : L₀ ≤ L₀') (hS₀ : S₀ ≤ S₀') (hG : G ≤ G') (hN : N₀ ≤ N₀') :
    P.Runs S' L₀' S₀' r l r' l' G' N₀' :=
  Executes.mono h hS hL hS₀ hG hN

/-- Lowering theorem from `TwoZoneProg.Executes` to `TwoZone.System.Executes`. -/
theorem toSystem_executes {P : TwoZoneProg inner} {S L₀ S₀ G N₀ : ℕ}
    {q : Option P.Q} {r l r' l' : Store}
    (h : P.Executes S L₀ S₀ q r l r' l' G N₀) :
    P.toSystem.Executes S L₀ S₀ q r l r' G N₀ := by
  induction h with
  | done r l G N₀ hr hl => exact .done r l G N₀ hr hl
  | step ht hr hl _ ih => exact .step ht hr hl ih
  | call ht hr hl hinner _ ih => exact .call ht hr hl hinner ih

/-- Lowering theorem from `TwoZoneProg.Runs` to `TwoZone.System.Runs`. -/
theorem toSystem_runs {P : TwoZoneProg inner} {S L₀ S₀ G N₀ : ℕ} {w v : Word}
    (h : P.Runs S L₀ S₀ (io w []) (io [] []) (io v []) (io [] []) G N₀) :
    P.toSystem.Runs w v G S N₀ L₀ S₀ :=
  toSystem_executes h

/-- Redirect control states in an `OuterStep`, sending `none` to continuation `k`. -/
def redirectStep {A B : Type} (f : A → B) (k : Option B) :
    TwoZone.OuterStep A → TwoZone.OuterStep B
  | .step next aR aL => .step (match next with | some q => some (f q) | none => k) aR aL
  | .call ret => .call (match ret with | some q => some (f q) | none => k)

/-- Redirect an optional state, sending `none` to `k`. -/
def redirectOpt {A B : Type} (f : A → B) (k : Option B) : Option A → Option B
  | some q => some (f q)
  | none => k

theorem Executes.redirect_to {P P' : TwoZoneProg inner}
    {S L₀ S₀ G₁ G₂ N₁ N₂ : ℕ} {q : Option P.Q} {r l r₁ l₁ r₂ l₂ : Store}
    (h : P.Executes S L₀ S₀ q r l r₁ l₁ G₁ N₁)
    (f : P.Q → P'.Q) (k : Option P'.Q)
    (sim : ∀ p vR vL, P'.trans (f p) vR vL = redirectStep f k (P.trans p vR vL))
    (tail : P'.Executes S L₀ S₀ k r₁ l₁ r₂ l₂ G₂ N₂) :
    P'.Executes S L₀ S₀ (redirectOpt f k q) r l r₂ l₂ (G₁ + G₂) (N₁ + N₂) := by
  induction h with
  | done r l G₁ N₁ _ _ =>
    exact tail.mono le_rfl le_rfl le_rfl (Nat.le_add_left _ _) (Nat.le_add_left _ _)
  | @step q next actR actL r l r₁ l₁ G₁ N₁ ht hr hl _ ih =>
    rw [Nat.succ_add]
    exact .step (by rw [sim, ht]; rfl) hr hl (ih tail)
  | @call q ret r l lMid r₁ l₁ G₁ N₁ ht hr hl hinner _ ih =>
    rw [Nat.succ_add]
    exact .call (by rw [sim, ht]; rfl) hr hl hinner (ih tail)

/-! ### Atomic Operations, `liftR`, `liftL`, `seq`, `branch`, `loop`, `iterLoop` -/

/-- Single simultaneous outer step updating `(r, l)` according to `f (observe r) (observe l)`. -/
def atom (f : View → View → Action × Action) : TwoZoneProg inner where
  Q := Unit
  start := ()
  trans := fun _ vR vL =>
    let p := f vR vL
    .step none p.1 p.2

theorem atom_runs (f : View → View → Action × Action) (r l : Store) (L₀ : ℕ) :
    let act := f (observe r) (observe l)
    (atom (inner := inner) f).Runs
      (max (width r) (width (perform r act.1))) L₀
      (max (width l) (width (perform l act.2)))
      r l (perform r act.1) (perform l act.2) 1 0 :=
  .step rfl (le_max_left _ _) (le_max_left _ _)
    (.done _ _ 0 0 (le_max_right _ _) (le_max_right _ _))

/-- Single local call invoking `inner` on the left zone `l`. -/
def callOp : TwoZoneProg inner where
  Q := Unit
  start := ()
  trans := fun _ _ _ => .call none

theorem callOp_runs {r l l' : Store} {L₀ S₀ : ℕ}
    (hinner : SpaceRuns inner l l' L₀ S₀) :
    (callOp (inner := inner)).Runs (width r) L₀ S₀ r l r l' 0 1 :=
  .call rfl le_rfl (spaceRuns_width_start hinner) hinner
    (.done r l' 0 0 le_rfl (spaceRuns_width_end hinner))

/-- Lift a `StackVM.Machine` to run purely on the right zone `r` (preserving `l` untouched). -/
def liftR (M : StackVM.Machine) : TwoZoneProg inner where
  Q := M.Q
  start := M.start
  trans q vR _ :=
    let p := M.trans q vR
    .step p.1 p.2 idle

theorem liftR_executes {M : StackVM.Machine} {W n L₀ : ℕ} {c : M.State} {r' l : Store}
    (h : SpaceExecutes M W c r' n) :
    (liftR (inner := inner) M).Executes W L₀ (width l) c.1 c.2 l r' l n 0 := by
  induction h with
  | done r n hw => exact .done r l n 0 hw le_rfl
  | @next q r r' n hw _ ih =>
    exact .step rfl hw le_rfl (by simpa only [Machine.step, perform_idle] using ih)

theorem liftR_runs {M : StackVM.Machine} {r r' l : Store} {T W L₀ : ℕ}
    (h : SpaceRuns M r r' T W) :
    (liftR (inner := inner) M).Runs W L₀ (width l) r l r' l T 0 :=
  liftR_executes h

/-- Lift a `StackVM.Machine` to run purely on the left zone `l` (preserving `r` untouched). -/
def liftL (M : StackVM.Machine) : TwoZoneProg inner where
  Q := M.Q
  start := M.start
  trans q _ vL :=
    let p := M.trans q vL
    .step p.1 idle p.2

theorem liftL_executes {M : StackVM.Machine} {W n L₀ : ℕ} {c : M.State} {r l' : Store}
    (h : SpaceExecutes M W c l' n) :
    (liftL (inner := inner) M).Executes (width r) L₀ W c.1 r c.2 r l' n 0 := by
  induction h with
  | done l n hw => exact .done r l n 0 le_rfl hw
  | @next q l l' n hw _ ih =>
    exact .step rfl le_rfl hw (by simpa only [Machine.step, perform_idle] using ih)

theorem liftL_runs {M : StackVM.Machine} {r l l' : Store} {T W L₀ : ℕ}
    (h : SpaceRuns M l l' T W) :
    (liftL (inner := inner) M).Runs (width r) L₀ W r l r l' T 0 :=
  liftL_executes h

/-- Sequential composition of two `TwoZoneProg`s sharing the same `inner`. -/
def seq (P₁ P₂ : TwoZoneProg inner) : TwoZoneProg inner where
  Q := P₁.Q ⊕ P₂.Q
  start := .inl P₁.start
  trans
    | .inl q, vR, vL => redirectStep Sum.inl (some (.inr P₂.start)) (P₁.trans q vR vL)
    | .inr q, vR, vL => redirectStep Sum.inr none (P₂.trans q vR vL)

theorem seq_runs {P₁ P₂ : TwoZoneProg inner}
    {S₁ S₂ L₀₁ L₀₂ S₀₁ S₀₂ G₁ G₂ N₁ N₂ : ℕ} {r l r₁ l₁ r₂ l₂ : Store}
    (h₁ : P₁.Runs S₁ L₀₁ S₀₁ r l r₁ l₁ G₁ N₁)
    (h₂ : P₂.Runs S₂ L₀₂ S₀₂ r₁ l₁ r₂ l₂ G₂ N₂) :
    (P₁.seq P₂).Runs (max S₁ S₂) (max L₀₁ L₀₂) (max S₀₁ S₀₂)
      r l r₂ l₂ (G₁ + G₂) (N₁ + N₂) := by
  have h₁' := h₁.mono (le_max_left S₁ S₂) (le_max_left L₀₁ L₀₂) (le_max_left S₀₁ S₀₂) le_rfl le_rfl
  have h₂' := h₂.mono (le_max_right S₁ S₂) (le_max_right L₀₁ L₀₂) (le_max_right S₀₁ S₀₂) le_rfl le_rfl
  obtain ⟨hr₂, hl₂⟩ := h₂'.width_end
  have h₂_emb := h₂'.redirect_to (P' := P₁.seq P₂) Sum.inr none
    (fun _ _ _ => rfl) (.done r₂ l₂ 0 0 hr₂ hl₂)
  rw [Nat.add_zero, Nat.add_zero] at h₂_emb
  exact h₁'.redirect_to (P' := P₁.seq P₂) Sum.inl (some (.inr P₂.start))
    (fun _ _ _ => rfl) h₂_emb

/-- General conditional branch on `(observe r, observe l)`. -/
def branchOn (g : View → View → Bool) (P₁ P₂ : TwoZoneProg inner) : TwoZoneProg inner where
  Q := Option (P₁.Q ⊕ P₂.Q)
  start := none
  trans
    | none, vR, vL => .step (some (some (if g vR vL then .inl P₁.start else .inr P₂.start))) idle idle
    | some (.inl q), vR, vL => redirectStep (fun p => some (.inl p)) none (P₁.trans q vR vL)
    | some (.inr q), vR, vL => redirectStep (fun p => some (.inr p)) none (P₂.trans q vR vL)

theorem branchOn_true_runs {g : View → View → Bool} {P₁ P₂ : TwoZoneProg inner}
    {S L₀ S₀ G N₀ : ℕ} {r l r' l' : Store}
    (hg : g (observe r) (observe l) = true)
    (h₁ : P₁.Runs S L₀ S₀ r l r' l' G N₀) :
    (branchOn g P₁ P₂).Runs S L₀ S₀ r l r' l' (G + 1) N₀ := by
  obtain ⟨hr, hl⟩ := h₁.width_start
  obtain ⟨hr', hl'⟩ := h₁.width_end
  have h₁_emb := h₁.redirect_to (P' := branchOn g P₁ P₂) (fun p => some (.inl p)) none
    (fun _ _ _ => rfl) (.done r' l' 0 0 hr' hl')
  rw [Nat.add_zero, Nat.add_zero] at h₁_emb
  exact .step (next := some (some (.inl P₁.start))) (actR := idle) (actL := idle)
    (by simp [branchOn, hg]) hr hl (by simpa only [perform_idle, redirectOpt] using h₁_emb)

theorem branchOn_false_runs {g : View → View → Bool} {P₁ P₂ : TwoZoneProg inner}
    {S L₀ S₀ G N₀ : ℕ} {r l r' l' : Store}
    (hg : g (observe r) (observe l) = false)
    (h₂ : P₂.Runs S L₀ S₀ r l r' l' G N₀) :
    (branchOn g P₁ P₂).Runs S L₀ S₀ r l r' l' (G + 1) N₀ := by
  obtain ⟨hr, hl⟩ := h₂.width_start
  obtain ⟨hr', hl'⟩ := h₂.width_end
  have h₂_emb := h₂.redirect_to (P' := branchOn g P₁ P₂) (fun p => some (.inr p)) none
    (fun _ _ _ => rfl) (.done r' l' 0 0 hr' hl')
  rw [Nat.add_zero, Nat.add_zero] at h₂_emb
  exact .step (next := some (some (.inr P₂.start))) (actR := idle) (actL := idle)
    (by simp [branchOn, hg]) hr hl (by simpa only [perform_idle, redirectOpt] using h₂_emb)

/-- Pop top bit of `r.main` (leaving `l` untouched). -/
def popMainR : TwoZoneProg inner :=
  atom fun _ _ => ({ idle with main := .pop }, idle)

private theorem popMainR_runs (b : Bool) (w u : Word) (l : Store) (L₀ : ℕ) :
    (popMainR (inner := inner)).Runs (width (io (b :: w) u)) L₀ (width l)
      (io (b :: w) u) l (io w u) l 1 0 := by
  have ha := atom_runs (inner := inner) (fun _ _ => ({ idle with main := .pop }, idle))
    (io (b :: w) u) l L₀
  have hp : perform (io (b :: w) u) { idle with main := .pop } = io w u := rfl
  dsimp only at ha
  rw [hp, perform_idle] at ha
  refine ha.mono ?_ le_rfl (by simp) le_rfl le_rfl
  simp only [width_io_two, List.length_cons]; omega

/-- Branch by popping the top bit of `r.main`: runs `P₁` if `true`, else `P₂`. -/
def branch (P₁ P₂ : TwoZoneProg inner) : TwoZoneProg inner :=
  branchOn (fun vR _ => vR.main.1 == some true) (popMainR.seq P₁) (popMainR.seq P₂)

theorem branch_true_runs {P₁ P₂ : TwoZoneProg inner}
    {S L₀ S₀ G N₀ : ℕ} {w u : Word} {l r' l' : Store}
    (h₁ : P₁.Runs S L₀ S₀ (io w u) l r' l' G N₀) :
    (branch P₁ P₂).Runs (S + 1) L₀ S₀ (io (true :: w) u) l r' l' (G + 2) N₀ := by
  obtain ⟨hr, hl⟩ := h₁.width_start
  have hpop : (popMainR (inner := inner)).Runs (S + 1) L₀ S₀ (io (true :: w) u) l (io w u) l 1 0 :=
    (popMainR_runs true w u l L₀).mono
      (by simp only [width_io_two, List.length_cons] at hr ⊢; omega) le_rfl hl le_rfl le_rfl
  have hseq : (popMainR.seq P₁).Runs (S + 1) L₀ S₀ (io (true :: w) u) l r' l' (G + 1) N₀ :=
    (seq_runs hpop (h₁.mono (Nat.le_succ S) le_rfl le_rfl le_rfl le_rfl)).mono
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have hbr := branchOn_true_runs (g := fun vR _ => vR.main.1 == some true)
    (P₁ := popMainR.seq P₁) (P₂ := popMainR.seq P₂) (by simp [observe, io, peek]) hseq
  exact hbr.mono le_rfl le_rfl le_rfl (by omega) le_rfl

theorem branch_false_runs {P₁ P₂ : TwoZoneProg inner}
    {S L₀ S₀ G N₀ : ℕ} {w u : Word} {l r' l' : Store}
    (h₂ : P₂.Runs S L₀ S₀ (io w u) l r' l' G N₀) :
    (branch P₁ P₂).Runs (S + 1) L₀ S₀ (io (false :: w) u) l r' l' (G + 2) N₀ := by
  obtain ⟨hr, hl⟩ := h₂.width_start
  have hpop : (popMainR (inner := inner)).Runs (S + 1) L₀ S₀ (io (false :: w) u) l (io w u) l 1 0 :=
    (popMainR_runs false w u l L₀).mono
      (by simp only [width_io_two, List.length_cons] at hr ⊢; omega) le_rfl hl le_rfl le_rfl
  have hseq : (popMainR.seq P₂).Runs (S + 1) L₀ S₀ (io (false :: w) u) l r' l' (G + 1) N₀ :=
    (seq_runs hpop (h₂.mono (Nat.le_succ S) le_rfl le_rfl le_rfl le_rfl)).mono
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have hbr := branchOn_false_runs (g := fun vR _ => vR.main.1 == some true)
    (P₁ := popMainR.seq P₁) (P₂ := popMainR.seq P₂) (by simp [observe, io, peek]) hseq
  exact hbr.mono le_rfl le_rfl le_rfl (by omega) le_rfl

/-- General while-loop guarded by `g (observe r) (observe l)`. -/
def loop (g : View → View → Bool) (body : TwoZoneProg inner) : TwoZoneProg inner where
  Q := Option body.Q
  start := none
  trans
    | none, vR, vL => .step (if g vR vL then some (some body.start) else none) idle idle
    | some q, vR, vL => redirectStep some (some none) (body.trans q vR vL)

theorem loop_stop_runs {g : View → View → Bool} (body : TwoZoneProg inner)
    {S L₀ S₀ : ℕ} {r l : Store}
    (hg : g (observe r) (observe l) = false) (hr : width r ≤ S) (hl : width l ≤ S₀) :
    (loop g body).Runs S L₀ S₀ r l r l 1 0 :=
  .step (next := none) (actR := idle) (actL := idle) (by simp [loop, hg]) hr hl
    (by simpa only [perform_idle] using .done r l 0 0 hr hl)

theorem loop_go_runs {g : View → View → Bool} {body : TwoZoneProg inner}
    {S L₀ S₀ G₁ G₂ N₁ N₂ : ℕ} {r l rMid lMid r' l' : Store}
    (hg : g (observe r) (observe l) = true)
    (hb : body.Runs S L₀ S₀ r l rMid lMid G₁ N₁)
    (hl : (loop g body).Runs S L₀ S₀ rMid lMid r' l' G₂ N₂) :
    (loop g body).Runs S L₀ S₀ r l r' l' (G₁ + G₂ + 1) (N₁ + N₂) := by
  obtain ⟨hr, hwl⟩ := hb.width_start
  have hb_emb := hb.redirect_to (P' := loop g body) some (some none) (fun _ _ _ => rfl) hl
  exact .step (next := some (some body.start)) (actR := idle) (actL := idle)
    (by simp [loop, hg]) hr hwl (by simpa only [perform_idle, redirectOpt] using hb_emb)

/-- General series theorem for `loop` summing variable per-iteration outer steps `G j`
and inner call counts `N j` while keeping peak space `S`, `S₀` independent of iteration count. -/
theorem loop_series_sum {g : View → View → Bool} (body : TwoZoneProg inner)
    (rs ls : ℕ → Store) (G_step N_step : ℕ → ℕ) (K S L₀ S₀ : ℕ)
    (hgo : ∀ j < K, g (observe (rs j)) (observe (ls j)) = true)
    (hbody : ∀ j < K, body.Runs S L₀ S₀ (rs j) (ls j) (rs (j + 1)) (ls (j + 1))
      (G_step j) (N_step j))
    (hend : g (observe (rs K)) (observe (ls K)) = false)
    (hrend : width (rs K) ≤ S) (hlend : width (ls K) ≤ S₀) :
    (loop g body).Runs S L₀ S₀ (rs 0) (ls 0) (rs K) (ls K)
      ((Finset.range K).sum G_step + K + 1) ((Finset.range K).sum N_step) := by
  induction K generalizing rs ls G_step N_step with
  | zero =>
    simpa using loop_stop_runs body hend hrend hlend
  | succ K ih =>
    have hrest := ih (fun j => rs (j + 1)) (fun j => ls (j + 1))
      (fun j => G_step (j + 1)) (fun j => N_step (j + 1))
      (fun j hj => hgo (j + 1) (Nat.succ_lt_succ hj))
      (fun j hj => hbody (j + 1) (Nat.succ_lt_succ hj))
      hend hrend hlend
    have h1 := loop_go_runs (hgo 0 (Nat.succ_pos K)) (hbody 0 (Nat.succ_pos K)) hrest
    refine h1.mono le_rfl le_rfl le_rfl ?_ ?_
    · rw [Finset.sum_range_succ']; omega
    · rw [Finset.sum_range_succ']; omega

/-- Uniform per-iteration series theorem for `loop`. -/
theorem loop_series {g : View → View → Bool} (body : TwoZoneProg inner)
    (rs ls : ℕ → Store) (K G_step N_step S L₀ S₀ : ℕ)
    (hgo : ∀ j < K, g (observe (rs j)) (observe (ls j)) = true)
    (hbody : ∀ j < K, body.Runs S L₀ S₀ (rs j) (ls j) (rs (j + 1)) (ls (j + 1)) G_step N_step)
    (hend : g (observe (rs K)) (observe (ls K)) = false)
    (hrend : width (rs K) ≤ S) (hlend : width (ls K) ≤ S₀) :
    (loop g body).Runs S L₀ S₀ (rs 0) (ls 0) (rs K) (ls K)
      (K * (G_step + 1) + 1) (K * N_step) := by
  have h := loop_series_sum body rs ls (fun _ => G_step) (fun _ => N_step) K S L₀ S₀
    hgo hbody hend hrend hlend
  refine h.mono le_rfl le_rfl le_rfl ?_ ?_
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring_nf; omega
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]; omega

/-- While top bit of `r.main` is `true`, pop it and run `body`; pop `false` (or empty) on exit. -/
def iterLoop (body : TwoZoneProg inner) : TwoZoneProg inner :=
  (loop (fun vR _ => vR.main.1 == some true) (popMainR.seq body)).seq popMainR

/-- Inductive theorem for `TwoZoneProg.iterLoop` with variable per-iteration costs. -/
theorem iterLoop_runs_sum (body : TwoZoneProg inner)
    (b : ℕ → Bool) (w u : ℕ → Word) (ls : ℕ → Store)
    (G_step N_step : ℕ → ℕ) (K S L₀ S₀ : ℕ)
    (hgo : ∀ j < K, b j = true)
    (hbody : ∀ j < K, body.Runs S L₀ S₀ (io (w j) (u j)) (ls j)
      (io (b (j + 1) :: w (j + 1)) (u (j + 1))) (ls (j + 1)) (G_step j) (N_step j))
    (hend : b K = false)
    (hrend : width (io (w K) (u K)) ≤ S) (hlend : width (ls K) ≤ S₀) :
    (iterLoop body).Runs (S + 1) L₀ S₀ (io (b 0 :: w 0) (u 0)) (ls 0)
      (io (w K) (u K)) (ls K)
      ((Finset.range K).sum G_step + 2 * K + 2) ((Finset.range K).sum N_step) := by
  let rs : ℕ → Store := fun j => io (b j :: w j) (u j)
  have hloop : (loop (fun vR _ => vR.main.1 == some true) (popMainR.seq body)).Runs
      (S + 1) L₀ S₀ (rs 0) (ls 0) (rs K) (ls K)
      ((Finset.range K).sum (fun j => G_step j + 1) + K + 1) ((Finset.range K).sum N_step) := by
    refine loop_series_sum (popMainR.seq body) rs ls (fun j => G_step j + 1) N_step K
      (S + 1) L₀ S₀ ?_ ?_ ?_ ?_ hlend
    · intro j hj
      simp [rs, observe, io, peek, hgo j hj]
    · intro j hj
      have hbj := hbody j hj
      obtain ⟨hrj, hlj⟩ := hbj.width_start
      have hpop : (popMainR (inner := inner)).Runs (S + 1) L₀ S₀
          (rs j) (ls j) (io (w j) (u j)) (ls j) 1 0 :=
        (popMainR_runs (b j) (w j) (u j) (ls j) L₀).mono
          (by simp only [width_io_two, List.length_cons] at hrj ⊢; omega) le_rfl hlj le_rfl le_rfl
      exact (seq_runs hpop (hbj.mono (Nat.le_succ S) le_rfl le_rfl le_rfl le_rfl)).mono
        (by omega) (by simp) (by simp) (by omega) (by omega)
    · simp [rs, observe, io, peek, hend]
    · simp only [rs, width_io_two, List.length_cons] at hrend ⊢; omega
  have hpopEnd : (popMainR (inner := inner)).Runs (S + 1) L₀ S₀
      (rs K) (ls K) (io (w K) (u K)) (ls K) 1 0 :=
    (popMainR_runs (b K) (w K) (u K) (ls K) L₀).mono
      (by simp only [width_io_two, List.length_cons] at hrend ⊢; omega) le_rfl hlend le_rfl le_rfl
  have hall := seq_runs hloop hpopEnd
  refine hall.mono (by omega) (by simp) (by simp) ?_ (by omega)
  have hsum : (Finset.range K).sum (fun j => G_step j + 1) = (Finset.range K).sum G_step + K := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  rw [hsum]
  omega

/-- Uniform per-iteration theorem for `TwoZoneProg.iterLoop`. -/
theorem iterLoop_runs (body : TwoZoneProg inner)
    (b : ℕ → Bool) (w u : ℕ → Word) (ls : ℕ → Store)
    (K G_step N_step S L₀ S₀ : ℕ)
    (hgo : ∀ j < K, b j = true)
    (hbody : ∀ j < K, body.Runs S L₀ S₀ (io (w j) (u j)) (ls j)
      (io (b (j + 1) :: w (j + 1)) (u (j + 1))) (ls (j + 1)) G_step N_step)
    (hend : b K = false)
    (hrend : width (io (w K) (u K)) ≤ S) (hlend : width (ls K) ≤ S₀) :
    (iterLoop body).Runs (S + 1) L₀ S₀ (io (b 0 :: w 0) (u 0)) (ls 0)
      (io (w K) (u K)) (ls K)
      (K * (G_step + 2) + 2) (K * N_step) := by
  have h := iterLoop_runs_sum body b w u ls (fun _ => G_step) (fun _ => N_step) K S L₀ S₀
    hgo hbody hend hrend hlend
  refine h.mono le_rfl le_rfl le_rfl ?_ ?_
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring_nf; omega
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]; omega

/-! ### Moving Tagged Words Across the Zone Boundary & `callInner` -/

private def popTagToAuxL : TwoZoneProg inner :=
  loop (fun vR _ => vR.main.1 == some true)
    (atom fun vR _ => ({ idle with main := .pop₂ }, { idle with aux := .push (vR.main.2.getD false) }))

private def auxToMainL : TwoZoneProg inner :=
  loop (fun _ vL => vL.aux.1.isSome)
    (atom fun _ vL => (idle, { idle with aux := .pop, main := .push (vL.aux.1.getD false) }))

/-- Move `tagged arg` from `r.main` onto `l.main` (preserving exact bit order via `l.aux`). -/
def moveTaggedRL : TwoZoneProg inner :=
  (popTagToAuxL.seq popMainR).seq auxToMainL

private def mainToAuxL : TwoZoneProg inner :=
  loop (fun _ vL => vL.main.1.isSome)
    (atom fun _ vL => (idle, { idle with main := .pop, aux := .push (vL.main.1.getD false) }))

private def pushFalseR : TwoZoneProg inner :=
  atom fun _ _ => ({ idle with main := .push false }, idle)

private def auxToTagR : TwoZoneProg inner :=
  loop (fun _ vL => vL.aux.1.isSome)
    (atom fun _ vL => ({ idle with main := .push₂ true (vL.aux.1.getD false) }, { idle with aux := .pop }))

/-- Move `l.main` (with empty `l.aux`) into `tagged res` on `r.main` (leaving `l` empty). -/
def moveTaggedLR : TwoZoneProg inner :=
  (mainToAuxL.seq pushFalseR).seq auxToTagR

private theorem popTagToAuxL_runs (w acc s u : Word) (L₀ : ℕ) :
    (popTagToAuxL (inner := inner)).Runs
      (width (io (tagged w ++ s) u)) L₀ (w.length + acc.length)
      (io (tagged w ++ s) u) (io [] acc)
      (io (false :: s) u) (io [] (w.reverse ++ acc))
      (2 * w.length + 1) 0 := by
  induction w generalizing acc with
  | nil =>
    simpa [tagged, popTagToAuxL] using
      loop_stop_runs (inner := inner) (g := fun vR _ => vR.main.1 == some true)
        (atom fun vR _ => ({ idle with main := .pop₂ }, { idle with aux := .push (vR.main.2.getD false) }))
        (r := io (false :: s) u) (l := io [] acc) (L₀ := L₀) (by simp [observe, io, peek])
        le_rfl (by simp [width_io_two])
  | cons b bs ih =>
    have hstep := atom_runs (inner := inner)
      (fun vR _ => ({ idle with main := .pop₂ }, { idle with aux := .push (vR.main.2.getD false) }))
      (io (tagged (b :: bs) ++ s) u) (io [] acc) L₀
    have hperfR : perform (io (tagged (b :: bs) ++ s) u) { idle with main := .pop₂ } =
        io (tagged bs ++ s) u := rfl
    have hperfL : perform (io [] acc) { idle with aux := .push b } = io [] (b :: acc) := rfl
    have hobs : (observe (io (tagged (b :: bs) ++ s) u)).main.2.getD false = b := rfl
    dsimp only at hstep
    rw [hobs, hperfR, hperfL] at hstep
    have hstep' : (atom (inner := inner) fun vR _ =>
        ({ idle with main := .pop₂ }, { idle with aux := .push (vR.main.2.getD false) })).Runs
        (width (io (tagged (b :: bs) ++ s) u)) L₀ ((b :: bs).length + acc.length)
        (io (tagged (b :: bs) ++ s) u) (io [] acc)
        (io (tagged bs ++ s) u) (io [] (b :: acc)) 1 0 := by
      refine hstep.mono ?_ le_rfl ?_ le_rfl le_rfl
      · simp only [width_io_two, List.length_append, tagged_length, List.length_cons]; omega
      · simp only [width_io_two, List.length_nil, List.length_cons]; omega
    have hrest : (popTagToAuxL (inner := inner)).Runs
        (width (io (tagged (b :: bs) ++ s) u)) L₀ ((b :: bs).length + acc.length)
        (io (tagged bs ++ s) u) (io [] (b :: acc))
        (io (false :: s) u) (io [] (bs.reverse ++ (b :: acc))) (2 * bs.length + 1) 0 :=
      (ih (b :: acc)).mono
        (by simp only [width_io_two, List.length_append, tagged_length, List.length_cons]; omega)
        le_rfl (by simp; omega) le_rfl le_rfl
    have hgo := loop_go_runs (g := fun vR _ => vR.main.1 == some true)
      (by simp [observe, io, peek, tagged]) hstep' hrest
    simpa [popTagToAuxL, List.reverse_cons, List.append_assoc] using
      hgo.mono le_rfl le_rfl le_rfl (by simp; omega) le_rfl

private theorem auxToMainL_runs (r : Store) (m a : Word) (L₀ : ℕ) :
    (auxToMainL (inner := inner)).Runs
      (width r) L₀ (m.length + a.length)
      r (io m a) r (io (a.reverse ++ m) []) (2 * a.length + 1) 0 := by
  induction a generalizing m with
  | nil =>
    simpa [auxToMainL] using
      loop_stop_runs (inner := inner) (g := fun _ vL => vL.aux.1.isSome)
        (atom fun _ vL => (idle, { idle with aux := .pop, main := .push (vL.aux.1.getD false) }))
        (r := r) (l := io m []) (L₀ := L₀) (by simp [observe, io, peek]) le_rfl (by simp [width_io_two])
  | cons b bs ih =>
    have hstep := atom_runs (inner := inner)
      (fun _ vL => (idle, { idle with aux := .pop, main := .push (vL.aux.1.getD false) }))
      r (io m (b :: bs)) L₀
    have hobs : (observe (io m (b :: bs))).aux.1.getD false = b := rfl
    have hperfL : perform (io m (b :: bs)) { idle with aux := .pop, main := .push b } =
        io (b :: m) bs := rfl
    dsimp only at hstep
    rw [hobs, perform_idle, hperfL] at hstep
    have hstep' : (atom (inner := inner) fun _ vL =>
        (idle, { idle with aux := .pop, main := .push (vL.aux.1.getD false) })).Runs
        (width r) L₀ (m.length + (b :: bs).length)
        r (io m (b :: bs)) r (io (b :: m) bs) 1 0 := by
      refine hstep.mono (by simp) le_rfl ?_ le_rfl le_rfl
      simp only [width_io_two, List.length_cons]; omega
    have hrest : (auxToMainL (inner := inner)).Runs
        (width r) L₀ (m.length + (b :: bs).length)
        r (io (b :: m) bs) r (io (bs.reverse ++ (b :: m)) []) (2 * bs.length + 1) 0 :=
      (ih (b :: m)).mono le_rfl le_rfl (by simp; omega) le_rfl le_rfl
    have hgo := loop_go_runs (g := fun _ vL => vL.aux.1.isSome)
      (by simp [observe, io, peek]) hstep' hrest
    simpa [auxToMainL, List.reverse_cons, List.append_assoc] using
      hgo.mono le_rfl le_rfl le_rfl (by simp; omega) le_rfl

/-- `moveTaggedRL` moves `tagged arg` from `r.main` to `l.main` in exact bit order. -/
theorem moveTaggedRL_runs (arg s u : Word) (L₀ : ℕ) :
    (moveTaggedRL (inner := inner)).Runs
      (width (io (tagged arg ++ s) u)) L₀ arg.length
      (io (tagged arg ++ s) u) (io [] [])
      (io s u) (io arg [])
      (4 * arg.length + 3) 0 := by
  have h1 := popTagToAuxL_runs (inner := inner) arg [] s u L₀
  simp only [List.length_nil, Nat.add_zero, List.append_nil] at h1
  have h2' : (popMainR (inner := inner)).Runs
      (width (io (tagged arg ++ s) u)) L₀ arg.length
      (io (false :: s) u) (io [] arg.reverse)
      (io s u) (io [] arg.reverse) 1 0 :=
    (popMainR_runs false s u (io [] arg.reverse) L₀).mono
      (by simp only [width_io_two, List.length_append, tagged_length, List.length_cons]; omega)
      le_rfl (by simp only [width_io_two, List.length_nil, List.length_reverse]; omega)
      le_rfl le_rfl
  have h3 := auxToMainL_runs (inner := inner) (io s u) [] arg.reverse L₀
  simp only [List.length_nil, Nat.zero_add, List.length_reverse, List.reverse_reverse,
    List.append_nil] at h3
  have h := seq_runs (seq_runs h1 h2') h3
  refine h.mono ?_ (by simp) (by simp) (by omega) (by omega)
  simp only [width_io_two, List.length_append, tagged_length]; omega

private theorem mainToAuxL_runs (r : Store) (m a : Word) (L₀ : ℕ) :
    (mainToAuxL (inner := inner)).Runs
      (width r) L₀ (m.length + a.length)
      r (io m a) r (io [] (m.reverse ++ a)) (2 * m.length + 1) 0 := by
  induction m generalizing a with
  | nil =>
    simpa [mainToAuxL] using
      loop_stop_runs (inner := inner) (g := fun _ vL => vL.main.1.isSome)
        (atom fun _ vL => (idle, { idle with main := .pop, aux := .push (vL.main.1.getD false) }))
        (r := r) (l := io [] a) (L₀ := L₀) (by simp [observe, io, peek]) le_rfl (by simp [width_io_two])
  | cons b bs ih =>
    have hstep := atom_runs (inner := inner)
      (fun _ vL => (idle, { idle with main := .pop, aux := .push (vL.main.1.getD false) }))
      r (io (b :: bs) a) L₀
    have hobs : (observe (io (b :: bs) a)).main.1.getD false = b := rfl
    have hperfL : perform (io (b :: bs) a) { idle with main := .pop, aux := .push b } =
        io bs (b :: a) := rfl
    dsimp only at hstep
    rw [hobs, perform_idle, hperfL] at hstep
    have hstep' : (atom (inner := inner) fun _ vL =>
        (idle, { idle with main := .pop, aux := .push (vL.main.1.getD false) })).Runs
        (width r) L₀ ((b :: bs).length + a.length)
        r (io (b :: bs) a) r (io bs (b :: a)) 1 0 := by
      refine hstep.mono (by simp) le_rfl ?_ le_rfl le_rfl
      simp only [width_io_two, List.length_cons]; omega
    have hrest : (mainToAuxL (inner := inner)).Runs
        (width r) L₀ ((b :: bs).length + a.length)
        r (io bs (b :: a)) r (io [] (bs.reverse ++ (b :: a))) (2 * bs.length + 1) 0 :=
      (ih (b :: a)).mono le_rfl le_rfl (by simp; omega) le_rfl le_rfl
    have hgo := loop_go_runs (g := fun _ vL => vL.main.1.isSome)
      (by simp [observe, io, peek]) hstep' hrest
    simpa [mainToAuxL, List.reverse_cons, List.append_assoc] using
      hgo.mono le_rfl le_rfl le_rfl (by simp; omega) le_rfl

private theorem auxToTagR_runs (a acc s u : Word) (L₀ : ℕ) :
    (auxToTagR (inner := inner)).Runs
      (width (io (tagged (a.reverse ++ acc) ++ s) u)) L₀ a.length
      (io (tagged acc ++ s) u) (io [] a)
      (io (tagged (a.reverse ++ acc) ++ s) u) (io [] [])
      (2 * a.length + 1) 0 := by
  induction a generalizing acc with
  | nil =>
    simpa [auxToTagR] using
      loop_stop_runs (inner := inner) (g := fun _ vL => vL.aux.1.isSome)
        (atom fun _ vL =>
          ({ idle with main := .push₂ true (vL.aux.1.getD false) }, { idle with aux := .pop }))
        (r := io (tagged acc ++ s) u) (l := io [] []) (L₀ := L₀)
        (by simp [observe, io, peek]) le_rfl (by simp [width_io_two])
  | cons b bs ih =>
    have hstep := atom_runs (inner := inner)
      (fun _ vL =>
        ({ idle with main := .push₂ true (vL.aux.1.getD false) }, { idle with aux := .pop }))
      (io (tagged acc ++ s) u) (io [] (b :: bs)) L₀
    have hobs : (observe (io [] (b :: bs))).aux.1.getD false = b := rfl
    have hperfR : perform (io (tagged acc ++ s) u) { idle with main := .push₂ true b } =
        io (tagged (b :: acc) ++ s) u := rfl
    have hperfL : perform (io [] (b :: bs)) { idle with aux := .pop } = io [] bs := rfl
    dsimp only at hstep
    rw [hobs, hperfR, hperfL] at hstep
    have hstep' : (atom (inner := inner) fun _ vL =>
        ({ idle with main := .push₂ true (vL.aux.1.getD false) }, { idle with aux := .pop })).Runs
        (width (io (tagged ((b :: bs).reverse ++ acc) ++ s) u)) L₀ (b :: bs).length
        (io (tagged acc ++ s) u) (io [] (b :: bs))
        (io (tagged (b :: acc) ++ s) u) (io [] bs) 1 0 := by
      refine hstep.mono ?_ le_rfl ?_ le_rfl le_rfl
      · simp only [width_io_two, List.length_append, tagged_length, List.length_reverse,
          List.length_cons]; omega
      · simp only [width_io_two, List.length_nil, List.length_cons]; omega
    have hrest : (auxToTagR (inner := inner)).Runs
        (width (io (tagged ((b :: bs).reverse ++ acc) ++ s) u)) L₀ (b :: bs).length
        (io (tagged (b :: acc) ++ s) u) (io [] bs)
        (io (tagged (bs.reverse ++ (b :: acc)) ++ s) u) (io [] []) (2 * bs.length + 1) 0 :=
      (ih (b :: acc)).mono
        (by simp only [List.reverse_cons, List.append_assoc, List.singleton_append]; exact le_rfl)
        le_rfl (by simp) le_rfl le_rfl
    have hgo := loop_go_runs (g := fun _ vL => vL.aux.1.isSome)
      (by simp [observe, io, peek]) hstep' hrest
    simpa [auxToTagR, List.reverse_cons, List.append_assoc] using
      hgo.mono le_rfl le_rfl le_rfl (by simp; omega) le_rfl

/-- `moveTaggedLR` moves `res` from `l.main` into `tagged res` on `r.main`, emptying `l`. -/
theorem moveTaggedLR_runs (res s u : Word) (L₀ : ℕ) :
    (moveTaggedLR (inner := inner)).Runs
      (width (io (tagged res ++ s) u)) L₀ res.length
      (io s u) (io res [])
      (io (tagged res ++ s) u) (io [] [])
      (4 * res.length + 3) 0 := by
  have h1 := mainToAuxL_runs (inner := inner) (io s u) res [] L₀
  simp only [List.length_nil, Nat.add_zero, List.append_nil] at h1
  have h2 := atom_runs (inner := inner) (fun _ _ => ({ idle with main := .push false }, idle))
    (io s u) (io [] res.reverse) L₀
  have hp2 : perform (io s u) { idle with main := .push false } = io (false :: s) u := rfl
  dsimp only at h2
  rw [hp2, perform_idle] at h2
  have h2' : (pushFalseR (inner := inner)).Runs
      (width (io (tagged res ++ s) u)) L₀ res.length
      (io s u) (io [] res.reverse)
      (io (false :: s) u) (io [] res.reverse) 1 0 := by
    refine h2.mono ?_ le_rfl ?_ le_rfl le_rfl
    · simp only [width_io_two, List.length_append, tagged_length, List.length_cons]; omega
    · simp only [width_io_two, List.length_nil, List.length_reverse]; omega
  have h3 := auxToTagR_runs (inner := inner) res.reverse [] s u L₀
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse, tagged_nil,
    List.singleton_append] at h3
  have h := seq_runs (seq_runs h1 h2') h3
  refine h.mono ?_ (by simp) (by simp) (by omega) (by omega)
  simp only [width_io_two, List.length_append, tagged_length]; omega

/-- Invoke `inner` on a tagged argument at the top of `r.main`, replacing it with the
tagged result of `inner` while preserving `s`, `u`, and leaving `l` empty. -/
def callInner : TwoZoneProg inner :=
  (moveTaggedRL.seq callOp).seq moveTaggedLR

/-- Tight resource theorem for `callInner`. -/
theorem callInner_runs_tight {arg res s u : Word} {L₀ S₀ : ℕ}
    (hinner : SpaceRuns inner (io arg []) (io res []) L₀ S₀) :
    (callInner (inner := inner)).Runs
      (max (width (io (tagged arg ++ s) u)) (width (io (tagged res ++ s) u)))
      L₀ (max S₀ (max arg.length res.length))
      (io (tagged arg ++ s) u) (io [] [])
      (io (tagged res ++ s) u) (io [] [])
      (4 * arg.length + 4 * res.length + 6) 1 := by
  have h1 := moveTaggedRL_runs (inner := inner) arg s u L₀
  have h2 := callOp_runs (r := io s u) hinner
  have h3 := moveTaggedLR_runs (inner := inner) res s u L₀
  have h := seq_runs (seq_runs h1 h2) h3
  refine h.mono ?_ (by simp) ?_ (by omega) (by omega)
  · simp only [width_io_two, List.length_append, tagged_length]; omega
  · omega

/-- Resource theorem for `callInner` with clean slack bounds. -/
theorem callInner_runs {arg res s u : Word} {L₀ S₀ : ℕ}
    (hinner : SpaceRuns inner (io arg []) (io res []) L₀ S₀) :
    (callInner (inner := inner)).Runs
      (max (width (io (tagged arg ++ s) u)) (width (io (tagged res ++ s) u)) + 4)
      L₀ (max S₀ (max arg.length res.length + 4))
      (io (tagged arg ++ s) u) (io [] [])
      (io (tagged res ++ s) u) (io [] [])
      (4 * arg.length + 4 * res.length + 10) 1 :=
  (callInner_runs_tight hinner).mono (by omega) le_rfl (by omega) (by omega) le_rfl

/-- Invoke `inner` directly on a self-delimiting `Tree` `x` at the top of `r.main`
(automatically tagging `x.bits`, running `callInner`, and untagging the result `res`),
preserving caller suffix `s`, `r.aux = u`, and leaving `l` empty. -/
def callInnerTree : TwoZoneProg inner :=
  ((liftR tagTree).seq callInner).seq (liftR untagWord)

theorem callInnerTree_runs {x : Tree} {res s u : Word} {L₀ S₀ : ℕ}
    (hinner : SpaceRuns inner (io x.bits []) (io res []) L₀ S₀) :
    (callInnerTree (inner := inner)).Runs
      (max (max (2 * x.width + s.length) u.length + 12 * x.width + 8)
           (max (2 * res.length + 1 + s.length) u.length + 8 * res.length + 6))
      L₀ (max S₀ (max (2 * x.width) res.length))
      (io (x.bits ++ s) u) (io [] [])
      (io (res ++ s) u) (io [] [])
      (14 * x.width + 8 * res.length + 13) 1 := by
  have h1 := liftR_runs (inner := inner) (l := io [] []) (L₀ := L₀) (tagTree_space x s u)
  have h2 := callInner_runs_tight (s := s) (u := u) hinner
  have h3 := liftR_runs (inner := inner) (l := io [] []) (L₀ := L₀) (untagWord_space res s u)
  have h := seq_runs (seq_runs h1 h2) h3
  refine h.mono ?_ (by simp) ?_ ?_ (by omega)
  · simp only [width_io_two, List.length_append, tagged_length, Tree.bits_length]; omega
  · simp only [width_io_two, List.length_nil, Tree.bits_length]; omega
  · rw [Tree.bits_length]; omega

end TwoZoneProg

end Sqrt12.TwoZoneDSL
