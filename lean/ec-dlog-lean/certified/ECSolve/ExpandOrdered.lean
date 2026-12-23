import ECSolve.ExpandExplicit
import ECSolve.ExpandScalar

/-!
# A prefix evaluated in explicit order

The argument and label permutations do not occur in the phase
computation. Their only use is to identify the output with the
original edge prefix. The scalar queries share the same slot values
for all edges, all mode choices and all prefix digits.
-/

namespace ECSolve.Expand

open Finset Polynomial ECIdentity ECIdentity.Digits
open ECIdentity.Uniqueness (cut)
open ECIdentity.Reassembly (Encoding)

attribute [local instance] Pullback.colOrder

variable {L : Type*} {B d K : ℕ} {w : Word B d} {v : Pullback.Forms B d}
    {hd : 0 < d} {h : Col d → ℕ}

def boxDomain (K : ℕ) (u : Word B d) (r : Request w) :
    Scalar.Domain (Edge.Axis w r.2.1.val) (dimension r) where
  axis := axisEquiv _ _ _
  lo := lo K _ (mult w r.2.1) r.2.2 u r.1
  len := len K _ (mult w r.2.1) r.2.2 u r.1

theorem boxDomain_eq (K : ℕ) (u : Word B d) (r : Request w) :
    (boxDomain K u r).box =
      Joint.flatBox K (Edge.ordinaryCount w r.2.1.val) (mult w r.2.1) r.2.2 u r.1 :=
  (box_eq K _ (mult w r.2.1) r.2.2 u r.1).symm

theorem boxDomain_len (hB : Odd B) (K : ℕ) (u : Word B d) (r : Request w)
    (i : Edge.Axis w r.2.1.val) : (boxDomain K u r).len i ≤ 2*K+B+2 :=
  len_le (fun j => (mult_bounds hB r.2.1 j).2.1) K _ r.2.2 u r.1 i

theorem explicitExponent_eq (hv : Edge.RepresentsAll hd h w v) (K : ℕ) (u : Word B d)
    (r : Request w) (i : EdgeSlot d) {z : Edge.Axis w r.2.1.val → ℤ}
    (hz : z ∈ (boxDomain K u r).box) :
    explicitExponent v K u r i z =
      (orderedFactors hv r.2.1).exponent (edgeShift B d K) r.2.2 i z := by
  rw [boxDomain_eq] at hz
  exact ((orderedFactors hv r.2.1).exponent_read _ _ i u r.1 hz).symm

theorem ordered_quadratic (hv : Edge.RepresentsAll hd h w v) (K : ℕ) (u : Word B d)
    (r : Request w) (i : EdgeSlot d) :
    (boxDomain K u r).Quadratic (explicitExponent v K u r i) := by
  obtain ⟨p,hp,he⟩ := (boxDomain K u r).of_poly
    ((orderedFactors hv r.2.1).exponent_poly (edgeShift B d K) r.2.2 i)
  exact ⟨p,hp,fun z hz => by rw [explicitExponent_eq hv K u r i hz, he z hz]⟩

theorem ordered_power (hB : Odd B) (hv : Edge.RepresentsAll hd h w v)
    (K : ℕ) (u : Word B d) (r : Request w) {z : Edge.Axis w r.2.1.val → ℤ}
    (hz : z ∈ (boxDomain K u r).box) :
    (∀ i, 0 ≤ explicitExponent v K u r i z) ∧
      ∑ i, (explicitExponent v K u r i z).natAbs ≤ edgeDegree B d K := by
  have he := fun i => explicitExponent_eq hv K u r i hz
  rw [boxDomain_eq] at hz
  obtain ⟨hn,hs⟩ := (orderedFactors hv r.2.1).exponent_bound
    (ordered_fits hB hv r.2.1 K) r.2.2 u r.1 hz
  simp only [he]
  refine ⟨hn, (sum_le_sum fun i _ => ?_).trans hs⟩
  have := hn i
  omega

variable [Field L]

def explicitReply (run : Scalar.Solver) (E : Encoding L) (v : Pullback.Forms B d)
    (K : ℕ) (u : Word B d) (b : EdgeSlot d → L) (r : Request w) : L :=
  (boxDomain K u r).node run E (edgeDegree B d K) (2*K+B+2) b (explicitExponent v K u r)

theorem explicitReply_eq {run : Scalar.Solver} (hr : Scalar.Valid run)
    (E : Encoding L) (hB : Odd B) (hv : Edge.RepresentsAll hd h w v)
    (K : ℕ) (u : Word B d) (b : EdgeSlot d → L) (hb : ∀ i, b i ≠ 0) (r : Request w) :
    explicitReply run E v K u b r = Flatten.Node (boxDomain K u r).box b
      ((orderedFactors hv r.2.1).exponent (edgeShift B d K) r.2.2) := by
  have hn (z) (hz : z ∈ (boxDomain K u r).box) (i : EdgeSlot d) :
      0 < Scalar.shift 1 (explicitExponent v K u r) i z := by
    have := (ordered_power hB hv K u r hz).1 i
    unfold Scalar.shift
    omega
  refine ((boxDomain K u r).shifted_correct hr E hb (ordered_quadratic hv K u r) hn
    (fun z hz => (ordered_power hB hv K u r hz).2) (boxDomain_len hB K u r)).trans ?_
  refine sum_congr rfl fun z hz => prod_congr rfl fun i _ => ?_
  rw [← explicitExponent_eq hv K u r i hz, ← zpow_natCast,
    Int.toNat_of_nonneg ((ordered_power hB hv K u r hz).1 i)]

noncomputable section
variable {z : Col d → L} {o : Col d}
    (P : Chart.Path z o) (hs : Chart.Seeds z o) (c : Edge.Label d → Lˣ)
    (hv : Edge.RepresentsAll hd h w v)

def orderedPoly (K : ℕ) (u : Word B d) : L[X] :=
  ∑ l, ∑ j : Edge.Step w, (orderedFactors hv j).polynomial (P.main hs).t
    (orderedBases P hs c) K (edgeShift B d K) u l

theorem ordered_eval {run : Scalar.Solver} (hr : Scalar.Valid run) (E : Encoding L)
    (hB : Odd B) (K : ℕ) (u : Word B d) {x : L}
    (hx : ∀ i, scalar (orderedSlots P hs c K) x i ≠ 0) :
    (orderedPoly P hs c hv K u).eval x =
      ∑ r : Request w, explicitReply run E v K u (scalar (orderedSlots P hs c K) x) r := by
  simp only [orderedPoly, eval_finsetSum, Factors.eval, Fintype.sum_prod_type, Fintype.sum_sigma]
  refine sum_congr rfl fun l _ => sum_congr rfl fun j _ => sum_congr rfl fun s _ => ?_
  rw [explicitReply_eq hr E hB hv K u _ hx, boxDomain_eq]
  rfl

theorem ordered_degree (hB : Odd B) (K : ℕ) (u : Word B d) :
    (orderedPoly P hs c hv K u).natDegree ≤ (K+1)*edgeDegree B d K :=
  natDegree_sum_le_of_forall_le _ _ fun l _ => natDegree_sum_le_of_forall_le _ _
    fun j _ => (orderedFactors hv j).degree _ _ (ordered_fits hB hv j K) u l

theorem ordered_cut (hB : Odd B) (K : ℕ) (u : Word B d) :
    cut L K (orderedPoly P hs c hv K u : PowerSeries L) =
      cut L K (Edge.prefixList (pathValues P hs (liftUnits c)) w v 0 u) := by
  rw [orderedPoly, ← Polynomial.coeToPowerSeries.ringHom_apply, Edge.prefixList]
  simp only [map_sum, Polynomial.coeToPowerSeries.ringHom_apply]
  refine sum_congr rfl fun l _ => sum_congr rfl fun j _ => ?_
  rw [(orderedFactors hv j).expansion _ (orderedBases P hs c) (ordered_fits hB hv j K)
    (P.main hs).ht (path_lam P hs (liftUnits c ∘ labelOrder d)) u l]
  rw [← map_sum]
  exact congrArg (cut L K) (ordered_weighted P hs c w j v u l)

variable [DecidableEq L]

theorem ordered_count {pool : List L} (hn : pool.Nodup) (hc : edgeScan B d K ≤ pool.length) :
    (samples B K pool (orderedSlots P hs c K)).card = edgeNodes B d K := by
  rw [edgeScan, ← edge_slot_count] at hc
  exact nodes_card hn hc (fun _ => guard_ne_zero _ _) (fun _ => guard_degree _ _)

include hv in
theorem ordered_recovery {run : Scalar.Solver} (hr : Scalar.Valid run) (E : Encoding L)
    (hB : Odd B) (u : Word B d) {pool : List L} (hn : pool.Nodup)
    (hc : edgeScan B d K ≤ pool.length) {U : EdgeSlot d → L[X]}
    (hU : U = orderedSlots P hs c K) {r : Request w → L → L}
    (ht : ∀ req x, x ∈ samples B K pool U →
      r req x = explicitReply run E v K u (scalar U x) req) :
    cut L K (prefixRead K pool U r : PowerSeries L) =
      cut L K (Edge.prefixList (pathValues P hs (liftUnits c)) w v 0 u) := by
  subst U
  rw [← ordered_cut P hs c hv hB K u]
  suffices he : orderedPoly P hs c hv K u =
      prefixRead K pool (orderedSlots P hs c K) r by rw [he]
  refine Lagrange.eq_interpolate_of_eval_eq _ (Set.injOn_id _) ?_ ?_
  · refine lt_of_le_of_lt degree_le_natDegree ?_
    rw [Nat.cast_lt, ordered_count P hs c hn hc]
    exact Nat.lt_succ_of_le (ordered_degree P hs c hv hB K u)
  · intro x hx
    rw [id_eq, ordered_eval P hs c hv hr E hB K u (samples_nonzero _ _ _ _ hx)]
    exact sum_congr rfl fun req _ => (ht req x hx).symm

end
end ECSolve.Expand
