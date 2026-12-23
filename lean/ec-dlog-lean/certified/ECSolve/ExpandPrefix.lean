import ECSolve.ExpandPath
import ECSolve.ExpandEdge

/-!
# One interpolation for all edges of a prefix on a marked path

The prefix readout uses finite polynomials as its bases.  Its
correctness is stated for those polynomials obtained from the marked
path, so computing the node set and using it does not require access to
untruncated series.
-/

noncomputable section
namespace ECSolve.Expand

open Finset Polynomial ECIdentity ECIdentity.Digits
open ECIdentity.Uniqueness (cut)

attribute [local instance] Pullback.colOrder

variable {L : Type*} {B d K : ℕ} {w : Word B d} {v : Pullback.Forms B d}
    {hd : 0 < d} {h : Col d → ℕ}

section Queries

variable [Field L]

def edgeQuery (hv : Edge.RepresentsAll hd h w v) (U : EdgeSlot d → L[X])
    (K : ℕ) (u : Word B d) (req : Request w) (x : L) : L :=
  Flatten.Node (Edge.flatBox K w req.2.1.val req.2.2 u req.1)
    (scalar U x) ((edgeFactors hv req.2.1).exponent (edgeShift B d K) req.2.2)

variable [DecidableEq L]

def samples (B K : ℕ) (pool : List L) (U : EdgeSlot d → L[X]) : Finset L :=
  nodes K (edgeDegree B d K) pool U

theorem samples_nonzero (B K : ℕ) (pool : List L) (U : EdgeSlot d → L[X])
    {x : L} (hx : x ∈ samples B K pool U) (i : EdgeSlot d) : scalar U x i ≠ 0 :=
  nodes_good _ _ _ _ hx i

/-- Combine the replies at the same node before interpolation. -/
def prefixRead (K : ℕ) (pool : List L) (U : EdgeSlot d → L[X])
    (r : Request w → L → L) : L[X] :=
  Lagrange.interpolate (samples B K pool U) id (fun x => ∑ req, r req x)

end Queries

section Path

variable [Field L] {z : Col d → L} {o : Col d}
    (P : Chart.Path z o) (hs : Chart.Seeds z o) (c : Edge.Label d → Lˣ)

def branchBases :=
  pathBases P hs (liftUnits c ∘ Edge.label d)

def branchSlots (K : ℕ) : EdgeSlot d → L[X] :=
  slotPolys (P.main hs).t (branchBases P hs c) K

theorem branch_degree (K : ℕ) (i : EdgeSlot d) :
    (branchSlots P hs c K i).natDegree ≤ K+1 := guard_degree _ _

theorem branch_nonzero (K : ℕ) (i : EdgeSlot d) : branchSlots P hs c K i ≠ 0 :=
  guard_ne_zero _ _

/-- The number of samples does not depend on the path or its sign. -/
theorem samples_card [DecidableEq L] {pool : List L} (hn : pool.Nodup)
    (hc : edgeScan B d K ≤ pool.length) :
    (samples B K pool (branchSlots P hs c K)).card = edgeNodes B d K := by
  rw [edgeScan, ← edge_slot_count] at hc
  exact nodes_card hn hc (branch_nonzero P hs c K) (branch_degree P hs c K)

theorem query_count [DecidableEq L] (w : Word B d) {pool : List L} (hn : pool.Nodup)
    (hc : edgeScan B d K ≤ pool.length) :
    (univ (α := Request w) ×ˢ samples B K pool (branchSlots P hs c K)).card ≤
      2*d^2*4^d*edgeNodes B d K := by
  rw [card_product, card_univ, samples_card P hs c hn hc]
  exact Nat.mul_le_mul_right _ (requests w)

variable (hv : Edge.RepresentsAll hd h w v)

/-- This polynomial is a proof device.  Its large direct sum does
not occur in the readout. -/
def prefixPoly (K : ℕ) (u : Word B d) : L[X] :=
  ∑ l, ∑ j : Edge.Step w, (edgeFactors hv j).polynomial (P.main hs).t
    (branchBases P hs c) K (edgeShift B d K) u l

theorem prefix_eval (K : ℕ) (u : Word B d) (x : L) :
    (prefixPoly P hs c hv K u).eval x =
      ∑ req, edgeQuery hv (branchSlots P hs c K) K u req x := by
  simp only [prefixPoly, eval_finsetSum, Factors.eval, Fintype.sum_prod_type,
    Fintype.sum_sigma]
  rfl

theorem prefix_degree (hB : Odd B) (K : ℕ) (u : Word B d) :
    (prefixPoly P hs c hv K u).natDegree ≤ (K+1)*edgeDegree B d K :=
  natDegree_sum_le_of_forall_le _ _ fun l _ => natDegree_sum_le_of_forall_le _ _
    fun j _ => (edgeFactors hv j).degree _ _ (edge_fits hB hv j K) u l

theorem prefix_cut (hB : Odd B) (K : ℕ) (u : Word B d) :
    cut L K (prefixPoly P hs c hv K u : PowerSeries L) =
      cut L K (Edge.prefixList (pathValues P hs (liftUnits c)) w v 0 u) := by
  rw [prefixPoly, ← Polynomial.coeToPowerSeries.ringHom_apply, Edge.prefixList]
  simp only [map_sum, Polynomial.coeToPowerSeries.ringHom_apply]
  refine sum_congr rfl fun l _ => sum_congr rfl fun j _ => ?_
  rw [(edgeFactors hv j).expansion _ (branchBases P hs c) (edge_fits hB hv j K)
    (P.main hs).ht (path_lam P hs (liftUnits c ∘ Edge.label d)) u l]
  rw [← map_sum]
  rfl

variable [DecidableEq L] {pool : List L} (hn : pool.Nodup) (hc : edgeScan B d K ≤ pool.length)
    (hB : Odd B) (u : Word B d) {r : Request w → L → L} {U : EdgeSlot d → L[X]}
    (hU : U = branchSlots P hs c K)
    (hr : ∀ req x, x ∈ samples B K pool U → r req x = edgeQuery hv U K u req x)

include hn hc hB hU hr in
theorem prefix_interpolation : prefixRead K pool U r = prefixPoly P hs c hv K u := by
  subst U
  symm
  refine Lagrange.eq_interpolate_of_eval_eq _ (Set.injOn_id _) ?_ ?_
  · refine lt_of_le_of_lt degree_le_natDegree ?_
    rw [Nat.cast_lt, samples_card P hs c hn hc]
    exact Nat.lt_succ_of_le (prefix_degree P hs c hv hB K u)
  · intro x hx
    rw [id_eq, prefix_eval]
    exact sum_congr rfl fun req _ => (hr req x hx).symm

include hn hc hB hU hr in
theorem prefix_recovery :
    cut L K (prefixRead K pool U r : PowerSeries L) =
      cut L K (Edge.prefixList (pathValues P hs (liftUnits c)) w v 0 u) := by
  rw [prefix_interpolation P hs c hv hn hc hB u hU hr]
  exact prefix_cut P hs c hv hB K u

include hn hc hB hU hr in
theorem prefix_truncation :
    PowerSeries.trunc (K+1) (prefixRead K pool U r : PowerSeries L) =
      PowerSeries.trunc (K+1) (Edge.prefixList (pathValues P hs (liftUnits c)) w v 0 u) :=
  (Flatten.cut_iff_trunc _ _ _).mp (prefix_recovery P hs c hv hn hc hB u hU hr)

include hn hc hB hU hr in
/-- A common clearing factor need not be a unit, or even nonzero,
in the jet ring. Only its first K+1 coefficients are used. -/
theorem cleared_truncation (m : PowerSeries L) (m₀ : L[X])
    (hm : PowerSeries.trunc (K+1) m = m₀) :
    PowerSeries.trunc (K+1) ((m₀ * prefixRead K pool U r : L[X]) : PowerSeries L) =
      PowerSeries.trunc (K+1) (m * Edge.prefixList (pathValues P hs (liftUnits c)) w v 0 u) := by
  subst m₀
  rw [← Flatten.cut_iff_trunc, Polynomial.coe_mul, map_mul, map_mul,
    prefix_recovery P hs c hv hn hc hB u hU hr]
  congr 1
  rw [Flatten.cut_iff_trunc]
  exact PowerSeries.trunc_trunc_of_le _ le_rfl

end Path
end ECSolve.Expand
