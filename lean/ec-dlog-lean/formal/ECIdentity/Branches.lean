import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Ring.Units
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.Ring

/-!
# Two-point interpolation at each coordinate and truncated representatives

At a split fibre, the coefficients of a polynomial are mapped by a ring
homomorphism to a commutative ring R, e.g. a truncated series ring.
The input is its reduced representative, of degree at most one separately
in each variable. Each pair of nodes has unit difference. No relation is
imposed on the target.

A second section constructs an ordinary polynomial from representatives
of the bases in a power sum. A product argument justifies truncating after
forming the ordinary polynomial and bounds the degree needed to interpolate it.
A field-size bound yields a set of interpolation nodes with all bases nonzero.
Finally finite branch jets suffice to recover the bounded-degree target.
-/

namespace ECIdentity.Branches

open Finset

variable {R A : Type*} [CommRing R] [CommRing A]

/-- Local barycentric moments for the two exponents of a multilinear form.
All inverses in this theorem are taken on units. -/
theorem pair_moment (y : Bool → R) (x : R) (hy : IsUnit (y true - y false))
    (k : ℕ) (hk : k ≤ 1) :
    ∑ b : Bool, y b ^ k * ((x - y (!b)) * Ring.inverse (y b - y (!b))) =
      x ^ k := by
  have hinv : Ring.inverse (y false - y true) = -Ring.inverse (y true - y false) := by
    apply hy.mul_left_cancel
    rw [mul_neg, Ring.mul_inverse_cancel _ hy]
    apply neg_injective
    rw [← neg_mul, neg_sub, neg_neg,
        Ring.mul_inverse_cancel _ (show IsUnit (y false - y true) by
          rw [← neg_sub]; exact hy.neg)]
  rw [Fintype.sum_bool]
  simp only [Bool.not_true, Bool.not_false, hinv]
  calc
    _ = x ^ k * ((y true - y false) * Ring.inverse (y true - y false)) := by
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> ring
    _ = _ := by rw [Ring.mul_inverse_cancel _ hy, mul_one]

section Interpolation
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Tensor product of the two moments over any finite index type. -/
theorem tensor_moment (y : ι → Bool → R) (x : ι → R)
    (hy : ∀ i, IsUnit (y i true - y i false)) (k : ι → ℕ) (hk : ∀ i, k i ≤ 1) :
    ∑ ε : ι → Bool, (∏ i, y i (ε i) ^ k i) *
      (∏ i, (x i - y i (!(ε i))) * Ring.inverse (y i (ε i) - y i (!(ε i)))) =
    ∏ i, x i ^ k i := by
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : ι => Bool)
    (fun i b => (y i b ^ k i) * ((x i - y i (!b)) * Ring.inverse (y i b - y i (!b))))]
  exact prod_congr rfl fun i _ => pair_moment (y i) (x i) (hy i) (k i) (hk i)

/-- Branch reconstruction for every multiaffine polynomial. The specialization
of coefficients `φ` may introduce zero divisors. In particular x need not be
one of the branches or satisfy any equation defining the nodes. -/
theorem eval₂_from_branches (φ : A →+* R) (F : MvPolynomial ι A)
    (hF : ∀ i, F.degreeOf i ≤ 1) (y : ι → Bool → R)
    (hy : ∀ i, IsUnit (y i true - y i false)) (x : ι → R) :
    F.eval₂ φ x =
      ∑ ε : ι → Bool, F.eval₂ φ (fun i => y i (ε i)) *
        (∏ i, (x i - y i (!(ε i))) * Ring.inverse (y i (ε i) - y i (!(ε i)))) := by
  simp_rw [MvPolynomial.eval₂_eq', sum_mul]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro v hv
  simp_rw [mul_assoc, ← mul_sum]
  rw [tensor_moment y x hy (fun i => v i) (fun i =>
    MvPolynomial.degreeOf_le_iff.mp (hF i) v hv)]

/-- The same formula with coefficients already in the target ring. -/
theorem eval_from_branches (F : MvPolynomial ι R)
    (hF : ∀ i, F.degreeOf i ≤ 1) (y : ι → Bool → R)
    (hy : ∀ i, IsUnit (y i true - y i false)) (x : ι → R) :
    MvPolynomial.eval x F =
      ∑ ε : ι → Bool, MvPolynomial.eval (fun i => y i (ε i)) F *
        (∏ i, (x i - y i (!(ε i))) * Ring.inverse (y i (ε i) - y i (!(ε i)))) :=
  eval₂_from_branches (RingHom.id R) F hF y hy x

end Interpolation

section Representatives

open Polynomial
open PowerSeries (trunc)

variable {ι γ : Type*}

/-- Congruent factors have congruent products, over a ring with zero divisors
as well. Truncations of order n retain the coefficients of degree < n. -/
theorem trunc_prod_congr (n : ℕ) (f g : ι → PowerSeries R) (s : Finset ι)
    (h : ∀ i ∈ s, trunc n (f i) = trunc n (g i)) :
    trunc n (∏ i ∈ s, f i) = trunc n (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h₁ := h i (mem_insert_self i s)
    have h₂ := ih (fun j hj => h j (mem_insert_of_mem hj))
    rw [prod_insert hi, prod_insert hi,
        ← PowerSeries.trunc_trunc_mul_trunc, h₁, h₂, PowerSeries.trunc_trunc_mul_trunc]

/-- The ordinary polynomial has the same K-jet as the series expression.
The natural exponents are the actual exponents after shifting negative ones.
No evaluation homomorphism out of the truncated series ring is used. -/
theorem trunc_ordinary (K : ℕ) (box : Finset γ) (bases : Finset ι)
    (u : ι → PowerSeries R) (p : γ → ι → ℕ) :
    trunc (K + 1) ((∑ z ∈ box, ∏ i ∈ bases, (trunc (K + 1) (u i)) ^ p z i : R[X]) :
        PowerSeries R) =
      trunc (K + 1) (∑ z ∈ box, ∏ i ∈ bases, (u i) ^ p z i) := by
  rw [← Polynomial.coeToPowerSeries.ringHom_apply,
    map_sum, map_sum, map_sum]
  refine sum_congr rfl ?_
  intro z _
  rw [map_prod]
  apply trunc_prod_congr
  intro i _
  rw [map_pow, Polynomial.coeToPowerSeries.ringHom_apply, PowerSeries.trunc_trunc_pow]

/-- The bound K E uses the sum of the exponents, with no factor counting
terms in the box. It is a bound before the final truncation. -/
theorem ordinary_degree (K E : ℕ) (box : Finset γ) (bases : Finset ι)
    (u : ι → PowerSeries R) (p : γ → ι → ℕ)
    (bound : ∀ z ∈ box, ∑ i ∈ bases, p z i ≤ E) :
    (∑ z ∈ box, ∏ i ∈ bases, (trunc (K + 1) (u i)) ^ p z i).natDegree ≤ K * E := by
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro z hz
  refine (natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ bases, p z i * K := by
      refine sum_le_sum ?_
      intro i _
      exact natDegree_pow_le_of_le _ (Nat.lt_succ_iff.mp
        (PowerSeries.natDegree_trunc_lt (u i) K))
    _ = (∑ i ∈ bases, p z i) * K := (sum_mul _ _ _).symm
    _ ≤ K * E := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (bound z hz)

/-- Evaluating a jet at one is justified by a separate degree bound on
the reconstructed ordinary polynomial G. This is not a ring homomorphism
defined by sending a nilpotent variable to one. -/
theorem at_one_after_reconstruction (K : ℕ) (G : R[X])
    (hG : G.natDegree ≤ K) (series : PowerSeries R)
    (h : trunc (K + 1) (G : PowerSeries R) = trunc (K + 1) series) :
    G.eval 1 = ∑ i ∈ range (K + 1), PowerSeries.coeff i series := by
  rw [PowerSeries.trunc_coe_eq_self (Nat.lt_succ_of_le hG)] at h
  rw [h]
  simpa using PowerSeries.eval₂_trunc_eq_sum_range (1 : R) (RingHom.id R) (K + 1) series

end Representatives

section OrdinaryInterpolation

open Polynomial
open PowerSeries (trunc)
variable {ι γ k : Type*} [Field k] [DecidableEq k]

/-- Over a sufficiently large finite field there are K E + 1 distinct nodes
avoiding the zeros of all the nonzero polynomial representatives. The roots
are counted using the single product of the representatives. -/
theorem enough_good_nodes [Fintype k] (K E : ℕ) (bases : Finset ι)
    (u : ι → PowerSeries k) (hu : ∀ i ∈ bases, trunc (K + 1) (u i) ≠ 0)
    (hcard : K * E + K * bases.card < Fintype.card k) :
    ∃ nodes : Finset k, nodes.card = K * E + 1 ∧
      ∀ x ∈ nodes, ∀ i ∈ bases, (trunc (K + 1) (u i)).eval x ≠ 0 := by
  let P := ∏ i ∈ bases, trunc (K + 1) (u i)
  have hp : P ≠ 0 := prod_ne_zero_iff.mpr hu
  have hd : P.natDegree ≤ K * bases.card := by
    refine (natDegree_prod_le _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ bases, K :=
        sum_le_sum fun i _ => Nat.lt_succ_iff.mp (PowerSeries.natDegree_trunc_lt (u i) K)
      _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
  let bad := univ.filter (fun x : k => P.eval x = 0)
  let good := univ.filter (fun x : k => ¬ P.eval x = 0)
  have hb : bad.card ≤ P.natDegree := by
    apply le_of_not_gt
    intro h
    exact hp (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P bad
      (fun _ hx => (mem_filter.mp hx).2) h)
  have hsum : bad.card + good.card = Fintype.card k :=
    (card_filter_add_card_filter_not (fun x : k => P.eval x = 0)).trans card_univ
  obtain ⟨nodes, hs, hc⟩ := exists_subset_card_eq
    (show K * E + 1 ≤ good.card by omega)
  refine ⟨nodes, hc, fun x hx => ?_⟩
  have hn : P.eval x ≠ 0 := (mem_filter.mp (hs hx)).2
  unfold P at hn
  rw [eval_prod] at hn
  exact prod_ne_zero_iff.mp hn

/-- Interpolate the *ordinary* polynomial first. Values away from the
selected nodes are unrestricted, so the oracle need only give values at
the good nodes. Only after this step is the result reduced to a K-jet. -/
theorem interpolate_then_truncate (K E : ℕ) (box : Finset γ) (bases : Finset ι)
    (u : ι → PowerSeries k) (p : γ → ι → ℕ)
    (bound : ∀ z ∈ box, ∑ i ∈ bases, p z i ≤ E)
    (nodes : Finset k) (hcard : K * E < nodes.card) (r : k → k)
    (hr : ∀ x ∈ nodes, r x = ∑ z ∈ box, ∏ i ∈ bases, (trunc (K + 1) (u i)).eval x ^ p z i) :
    trunc (K + 1) (Lagrange.interpolate nodes id r : PowerSeries k) =
      trunc (K + 1) (∑ z ∈ box, ∏ i ∈ bases, (u i) ^ p z i) := by
  have he :
      (∑ z ∈ box, ∏ i ∈ bases, (trunc (K + 1) (u i)) ^ p z i) =
      Lagrange.interpolate nodes id r := by
    refine Lagrange.eq_interpolate_of_eval_eq r (Set.injOn_id _) ?_ ?_
    · refine lt_of_le_of_lt degree_le_natDegree ?_
      rw [Nat.cast_lt]
      exact lt_of_le_of_lt (ordinary_degree K E box bases u p bound) hcard
    · intro x hx
      simp only [id_eq, hr x hx, eval_finsetSum, eval_prod, eval_pow]
  rw [← he, trunc_ordinary]

end OrdinaryInterpolation

section FiniteJets

open Polynomial
open PowerSeries (trunc constantCoeff)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A local interpolation weight can be specified just by its defining
equation modulo S^(K + 1). The denominator has unit constant coefficient.
This lemma does not require an exact inverse series as part of the input. -/
theorem weight_jet (K : ℕ) (d a w : PowerSeries R)
    (hd : IsUnit (constantCoeff d))
    (he : trunc (K + 1) (w * d) = trunc (K + 1) a) :
    trunc (K + 1) (a * Ring.inverse d) = trunc (K + 1) w := by
  have hu := PowerSeries.isUnit_iff_constantCoeff.mpr hd
  rw [← PowerSeries.trunc_trunc_mul, ← he, PowerSeries.trunc_trunc_mul,
      mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]

/-- The complete polynomial G is determined by the branch values and
weights through order K, when the degree bound on G has been established
separately. The two jet hypotheses apply to each independent branch and
each coordinate. They require no evaluation of an infinite series at S=1.
Here ε indexes the full sign vector, and b indexes one sign only. -/
theorem branches_to_polynomial (K : ℕ) (F : MvPolynomial ι R[X])
    (hF : ∀ i, F.degreeOf i ≤ 1) (x : ι → R[X])
    (hG : (MvPolynomial.eval x F).natDegree ≤ K)
    (y : ι → Bool → PowerSeries R)
    (hy : ∀ i, IsUnit (constantCoeff (y i true) - constantCoeff (y i false)))
    (value : (ι → Bool) → PowerSeries R)
    (hv : ∀ ε, trunc (K + 1) (F.eval₂ coeToPowerSeries.ringHom (fun i => y i (ε i))) =
      trunc (K + 1) (value ε))
    (w : ι → Bool → PowerSeries R)
    (hw : ∀ i b, trunc (K + 1) (w i b * (y i b - y i (!b))) =
      trunc (K + 1) ((x i : PowerSeries R) - y i (!b))) :
    MvPolynomial.eval x F =
      trunc (K + 1) (∑ ε : ι → Bool, value ε * ∏ i, w i (ε i)) := by
  have hunit (i : ι) : IsUnit (y i true - y i false) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [map_sub]; exact hy i)
  have hsign (i : ι) (b : Bool) : IsUnit (constantCoeff (y i b - y i (!b))) := by
    rw [map_sub]
    cases b with
    | true => exact hy i
    | false => simpa only [neg_sub, Bool.not_false] using (hy i).neg
  have hcanon :
      (MvPolynomial.eval x F : PowerSeries R) =
        F.eval₂ coeToPowerSeries.ringHom (fun i => (x i : PowerSeries R)) :=
    MvPolynomial.eval₂_comp coeToPowerSeries.ringHom x F
  calc
    _ = trunc (K + 1) (MvPolynomial.eval x F : PowerSeries R) :=
      (PowerSeries.trunc_coe_eq_self (Nat.lt_succ_of_le hG)).symm
    _ = _ := by
      rw [hcanon, eval₂_from_branches _ F hF y hunit, map_sum, map_sum]
      refine sum_congr rfl ?_
      intro ε _
      have weights :
          trunc (K + 1) (∏ i, ((x i : PowerSeries R) - y i (!(ε i))) *
            Ring.inverse (y i (ε i) - y i (!(ε i)))) =
          trunc (K + 1) (∏ i, w i (ε i)) :=
        trunc_prod_congr _ _ _ _ fun i _ =>
          weight_jet K _ _ _ (hsign i (ε i)) (hw i (ε i))
      rw [← PowerSeries.trunc_trunc_mul_trunc, hv ε, weights, PowerSeries.trunc_trunc_mul_trunc]

end FiniteJets

end ECIdentity.Branches

#print axioms ECIdentity.Branches.pair_moment
#print axioms ECIdentity.Branches.tensor_moment
#print axioms ECIdentity.Branches.eval₂_from_branches
#print axioms ECIdentity.Branches.eval_from_branches
#print axioms ECIdentity.Branches.trunc_prod_congr
#print axioms ECIdentity.Branches.trunc_ordinary
#print axioms ECIdentity.Branches.ordinary_degree
#print axioms ECIdentity.Branches.at_one_after_reconstruction
#print axioms ECIdentity.Branches.enough_good_nodes
#print axioms ECIdentity.Branches.interpolate_then_truncate
#print axioms ECIdentity.Branches.weight_jet
#print axioms ECIdentity.Branches.branches_to_polynomial
