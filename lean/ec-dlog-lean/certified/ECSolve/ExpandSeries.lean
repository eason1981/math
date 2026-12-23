import ECSolve.ExpandNodes
import ECSolve.ExpandPowers

/-!
# Mixed formal series products from scalar box sums

There is a single set of polynomial bases for all modes. The
individual values and the entire product may vanish. The interpolation
identity uses the ordinary polynomial in the scalar node, followed by
a cut back to the series ring.
-/

noncomputable section
namespace ECSolve.Expand

open Finset Polynomial ECIdentity ECIdentity.Joint ECIdentity.Digits ECIdentity.ExplicitPowers
open ECIdentity.Uniqueness (cut)
open ECIdentity.Flatten (weightedSeries Node)
open ECIdentity.TateAddition (lambdaSeries)

variable {ι L : Type*} {B d h k a K R D : ℕ}

section Bases

variable [CommRing L] (t : PowerSeries L) (A : Bases (PowerSeries L) ι a)

/-- Each inverse in this vector is already formed in the series ring. -/
def slotSeries : Slots ι a → PowerSeries L := Flatten.entries t (bases A)

def slotPolys (K : ℕ) : Slots ι a → L[X] := guard K ∘ slotSeries t A

theorem slotPolys_degree [Nontrivial L] (K : ℕ) (i : Slots ι a) :
    (slotPolys t A K i).natDegree ≤ K+1 :=
  guard_degree _ _

theorem slotPolys_eq (K : ℕ) (u : Slots ι a → L[X])
    (hu : ∀ i, u i = PowerSeries.trunc (K+1) (slotSeries t A i)) :
    slotPolys t A K = fun i => u i + X^(K+1) := by
  funext i
  rw [hu]
  rfl

end Bases

namespace Factors

variable [Fintype ι] [LinearOrder ι] (F : Factors ι B d h k a)

section Series

variable [CommRing L] (t : PowerSeries L) (A : Bases (PowerSeries L) ι a)

/-- The polynomial is only used to prove the reconstruction. -/
def polynomial (K R : ℕ) (u : Word B d) (l : Fin d) : L[X] :=
  ∑ s : Mode k, polySum (flatBox K h F.b s u l) (slotPolys t A K) (F.exponent R s)

/-- A single mode at a single node, in the original scalar field. -/
def query (K R : ℕ) (u : Word B d) (l : Fin d) (s : Mode k) (x : L) : L :=
  Node (flatBox K h F.b s u l) (scalar (slotPolys t A K) x) (F.exponent R s)

theorem eval (K R : ℕ) (u : Word B d) (l : Fin d) (x : L) :
    (F.polynomial t A K R u l).eval x = ∑ s, F.query t A K R u l s x := by
  simp only [polynomial, eval_finsetSum, polySum_eval, query]

/-- Only bounded, directly computable values of the exponent arrays
are used on the box. -/
theorem query_eq (K R : ℕ) (u : Word B d) (l : Fin d) (s : Mode k) (x : L) :
    F.query t A K R u l s x =
      Node (flatBox K h F.b s u l) (scalar (slotPolys t A K) x)
        (fun i z => shiftedE F.b F.v F.w F.Q (fun _ => R) s i (readPoint u z)) := by
  refine sum_congr rfl fun z hz => prod_congr rfl fun i _ => ?_
  rw [F.exponent_read R s i u l hz]

theorem degree [Nontrivial L] (hf : Fits K F.b F.v F.w F.Q (fun _ => R) D)
    (u : Word B d) (l : Fin d) :
    (F.polynomial t A K R u l).natDegree ≤ (K+1)*D := by
  apply natDegree_sum_le_of_forall_le _ _
  intro s _
  exact polySum_degree (slotPolys_degree t A K)
    (fun _ hz => (F.exponent_bound hf s u l hz).2)

theorem expansion (hf : Fits K F.b F.v F.w F.Q (fun _ => R) D)
    (ht : t.constantCoeff = 0) (hl : A.lam.val = lambdaSeries t)
    (u : Word B d) (l : Fin d) :
    cut L K (F.polynomial t A K R u l : PowerSeries L) =
      cut L K (weightedSeries t A F.b F.v F.w F.Q u l) := by
  rw [polynomial, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, map_sum,
    Flatten.cut_weightedSeries ht, Flatten.weighted,
    joint_expansion _ _ (Flatten.cut_lam ht A hl K)]
  refine sum_congr rfl fun s _ => ?_
  rw [Polynomial.coeToPowerSeries.ringHom_apply, slotPolys, polySum_cut,
    ← flat_sum K F.b s u l
      (fun z => ∏ i, (cut L K (slotSeries t A i))^(F.exponent R s i z).toNat)]
  refine sum_congr rfl fun p hp => ?_
  simp only [F.exponent_joint, ← map_pow, ← map_prod, slotSeries]
  rw [shiftedE_eval t A (hf s u l p hp).1]
  exact Flatten.map_jointTerm (cut L K) t A F.b F.v F.w F.Q s p

end Series

section Interpolation

variable [Field L] [DecidableEq L] (t : PowerSeries L) (A : Bases (PowerSeries L) ι a)

/-- First sum the mode answers at each node. A single interpolation
recovers the jet for the mixed product. -/
theorem recover (hf : Fits K F.b F.v F.w F.Q (fun _ => R) D)
    (ht : t.constantCoeff = 0) (hl : A.lam.val = lambdaSeries t)
    (u : Word B d) (l : Fin d)
    {pool : List L} (hn : pool.Nodup) (hc : scanCount K D (Fintype.card (Slots ι a)) ≤ pool.length)
    {r : Mode k → L → L}
    (hr : ∀ s x, x ∈ nodes K D pool (slotPolys t A K) → r s x = F.query t A K R u l s x) :
    cut L K (Lagrange.interpolate (nodes K D pool (slotPolys t A K)) id
        (fun x => ∑ s, r s x) : PowerSeries L) =
      cut L K (weightedSeries t A F.b F.v F.w F.Q u l) := by
  rw [← F.expansion t A hf ht hl u l]
  suffices he : F.polynomial t A K R u l =
      Lagrange.interpolate (nodes K D pool (slotPolys t A K)) id (fun x => ∑ s, r s x) by rw [he]
  refine Lagrange.eq_interpolate_of_eval_eq _ (Set.injOn_id _) ?_ ?_
  · refine lt_of_le_of_lt degree_le_natDegree ?_
    rw [Nat.cast_lt, slotPolys, guarded_nodes hn hc]
    exact Nat.lt_succ_of_le (F.degree t A hf u l)
  · intro x hx
    rw [id_eq, F.eval]
    exact sum_congr rfl fun s _ => (hr s x hx).symm

end Interpolation
end Factors

end ECSolve.Expand
