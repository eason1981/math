import ECSolve.DegreeBoxes
import ECSolve.Bounds
import ECSolve.FamilyInput
import ECSolve.FamilySeeds
import ECSolve.ColumnsBitsOrder
import ECSolve.ColumnsPrepare

/-!
# Prefix readout using prepared columns

All unknown coefficients are recovered at once from the two ordinate
rows of each column and one interpolated prefix for each sign vector.
The only inputs beyond field data are the scalar computation and the
routine supplying the ordered jet slots.
-/

namespace ECSolve.Degree

open ECIdentity ECIdentity.Digits
open ECIdentity.Reassembly (Encoding)
open ECSolve.TraceRead (Run)
open ECSolve.TraceRead.Dense (decode)

attribute [local instance] Pullback.colOrder

variable {K A G : Type*} [Field K] [AddCommGroup A] [AddCommGroup G] {B d m : ℕ}

abbrev Initializer (K : Type*) (d : ℕ) :=
  Jet.Input (Col d) K → (Col d → K) → Col d → (Edge.Label d → K) → ℕ →
    Expand.EdgeSlot d → Run (List K)

def Accurate (init : Initializer K d) : Prop :=
  ∀ {z : Col d → K} {o : Col d} {P : Chart.Path z o} {t : ℕ} {I : Jet.Input (Col d) K},
    I.Rep P t → ∀ (hs : Chart.Seeds z o) (c : Edge.Label d → Kˣ) (i : Expand.EdgeSlot d),
      decode (init I z o (fun j => (c j).val) t i).val = Expand.orderedSlots P hs c t i

variable [DecidableEq K]

def seeds (d : ℕ) (pool : List K) : Col d → K :=
  Family.assign (Family.Sieve.scan (pool.take (2*(3*d-1)+4))).val Columns.slot

theorem seeds_ok {pool : List K} (hn : pool.Nodup) (hl : 2*(3*d-1)+4 ≤ pool.length)
    (o : Col d) : Chart.Seeds (seeds d pool) o := by
  apply Family.scan_seeds o _ hn.take _ Columns.slot_injective
  intro i
  rw [List.length_take, min_eq_left hl]
  have := Columns.slot_lt i
  omega

def driver (init : Initializer K d) (run : Scalar.Solver) (E : Encoding K)
    (pool : List K) (w : Word B d) (hd : 0 < d) (a r s : K) (D : Columns.Payload K d)
    (u : Word B d) : K :=
  let z := seeds d pool
  let o := first hd
  let J := Family.input o a r s D.x z
  let U := fun i b => (Family.rows o a r s D.x z (Bounds.precision B d) i b).val
  let start := fun ε => init J (Family.signs o z ε) o (fun j => (D.c j).val)
    (Bounds.precision B d)
  boxes run E w (D.v B hd) u (order B d (netBudget B d)) pool D.y U start

variable {init : Initializer K d} {run : Scalar.Solver} {pool : List K}
    {w : Word B d} {hd : 0 < d} {F : Frame A K} {π : A →+ G} {a : A}
    {D : Columns.Payload K d} {p : Columns.Plan F π a hd w}

omit [DecidableEq K] in
theorem payload_y (H : D.Realizes p) {z : Col d → K} (hz : Chart.Seeds z (first hd)) :
    D.y = (family p hz).y₀ := by
  funext i
  by_cases hi : i = first hd
  · subst i
    simp only [H.anchor_y, Family.Data.y₀, family, if_true]
  simp only [Family.Data.y₀, family, hi]
  exact H.y_eq i

omit [DecidableEq K] in
theorem branch_signs (T : Family.Data (Col d) K) (ε : Signs d) :
    Family.signs T.o T.z ε = T.branch ε := by
  funext i
  by_cases hi : i = T.o <;> simp only [Family.signs, Family.Data.branch, hi, if_true, if_false]

theorem driver_correct (hi : Accurate init) (hr : Scalar.Valid run) (E : Encoding K)
    (hn : pool.Nodup) (hl : Bounds.poolSize B d ≤ pool.length)
    (hB : Odd B) (H : D.Realizes p) (hk : ∀ v, F.W v = 0 ↔ π v = 0)
    (u : Word B d) :
    driver init run E pool w hd F.a F.r F.s D u = Edge.prefixList p.data w p.v 0 u := by
  let hz := seeds_ok hn ((Bounds.sufficient_seeds B d).trans hl) (first hd)
  let T := family p hz
  have hx : D.x = T.x := funext H.x_eq
  have hy : D.y = T.y₀ := payload_y H hz
  obtain ⟨M,hM,ctl⟩ := has_control p hz hk
  have hf := ctl.recoverable hM p.data.c hB p.represents u
  dsimp only [driver]
  rw [H.v_eq, H.c_eq, hx, hy, ← family_data p hz]
  apply boxes_correct (T := T) hr E p.data.c hB p.represents hn u
    ((Bounds.sufficient_scan B d).trans hl) hf
  · intro i b
    have he : @Family.rows (Col d) K _ inferInstance =
        @Family.rows (Col d) K _ (Pullback.colOrder d).toDecidableEq :=
      congrArg (fun eq => @Family.rows (Col d) K _ eq) (Subsingleton.elim _ _)
    rw [he]
    exact T.rows_correct (Bounds.precision B d) i b
  · intro ε i
    change decode (init (Family.input T.o T.F.a T.F.r T.F.s T.x T.z)
      (Family.signs T.o T.z ε) T.o (fun j => (p.data.c j).val) (Bounds.precision B d) i).val = _
    rw [branch_signs]
    exact hi (T.input_rep ε (Bounds.precision B d)) (T.seed ε) p.data.c i

end ECSolve.Degree
