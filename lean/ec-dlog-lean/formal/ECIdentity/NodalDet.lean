import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The determinant on the nodal cubic

For K = N+1 nodes we compute the determinant of the first K columns of
[1, x, y, x², xy, …] at x = t(1+t), y = t x. The identity holds over
any commutative ring without dividing the rows by x. We split the first
column into (1+t) minus t. In each term the row factors leave an
evaluation matrix of monic polynomials of successive degrees.

In the multiplicative coordinate u the quotient by the product of
abscissa differences gives the determinant for a zero-one index, retaining
the K coordinates with index one. We compute the constant term of this
quotient for arbitrary power-series lifts of both branches.

Finally we prove multiplicative independence for distinct prime seeds.
The resulting residue comparison assumes a determinant equation and
the proposed constant term for the second family. It verifies equality
and nonvanishing of the two constant terms on this support.
-/

namespace ECIdentity.NodalDet

open Finset Matrix Polynomial

section Nodal

variable {N : ℕ} {R : Type*} [CommRing R]

def x (t : R) := t * (1 + t)

def y (t : R) := t * x t

/-- The usual columns of pole order 2,3,4,5,…, indexed from zero. -/
def pole (a b : R) (j : ℕ) : R :=
  if j % 2 = 0 then a^(j/2+1) else a^(j/2) * b

/-- The constant column followed by the ordinary pole-order columns. -/
def ordinary (a b : Fin (N+1) → R) : Matrix (Fin (N+1)) (Fin (N+1)) R :=
  .of fun i => Fin.cons 1 (fun j : Fin N => pole (a i) (b i) j.val)

/-- A normalized version with columns 1, x, xt, xt²,… . -/
def normal (t : Fin (N+1) → R) : Matrix (Fin (N+1)) (Fin (N+1)) R :=
  .of fun i => Fin.cons 1 (fun j : Fin N => x (t i) * (t i)^j.val)

theorem nodal_equation (t : R) : y t ^ 2 + x t * y t = x t ^ 3 := by
  unfold x y
  unfold x
  ring

/-- Evaluation matrix with columns 1, x p₀, x p₁,…, where x = t(1+t). -/
noncomputable def withBasis (t : Fin (N+1) → R) (p : Fin N → R[X]) :
    Matrix (Fin (N+1)) (Fin (N+1)) R :=
  .of fun i => Fin.cons 1 (fun j : Fin N => x (t i) * (p j).eval (t i))

/-- If x(tᵢ) = aᵢ (tᵢ + b), replacing the first column by aᵢ exposes
a row factor aᵢ and the monic basis 1, (X+b)p₀, (X+b)p₁,… . -/
theorem det_first [Nontrivial R] (t a : Fin (N+1) → R) (b : R)
    (h : ∀ i, x (t i) = a i * (t i + b)) (p : Fin N → R[X])
    (hd : ∀ j, (p j).natDegree = j.val) (hm : ∀ j, (p j).Monic) :
    ((withBasis t p).updateCol 0 a).det = (∏ i, a i) * (vandermonde t).det := by
  let q : Fin (N+1) → R[X] := Fin.cons 1 (fun j => (X + C b) * p j)
  have hd' : ∀ j, (q j).natDegree = j.val := by
    intro j
    cases j using Fin.cases with
    | zero => simp [q]
    | succ j =>
      simp only [q, Fin.cons_succ, Fin.val_succ]
      rw [(monic_X_add_C b).natDegree_mul (hm j), natDegree_X_add_C, hd, add_comm]
  have hm' : ∀ j, (q j).Monic := by
    intro j
    cases j using Fin.cases with
    | zero => simp [q]
    | succ j => simpa only [q, Fin.cons_succ] using (monic_X_add_C b).mul (hm j)
  have mat : (withBasis t p).updateCol 0 a =
      Matrix.of fun i j => a i * (q j).eval (t i) := by
    ext i j
    cases j using Fin.cases with
    | zero => simp [q]
    | succ j =>
      rw [Matrix.updateCol_ne (Fin.succ_ne_zero j)]
      simp only [withBasis, Matrix.of_apply, Fin.cons_succ, q,
        eval_mul, eval_add, eval_X, eval_C, h i, mul_assoc]
  rw [mat, det_eval_matrixOfPolynomials_eq_det_vandermonde t q hd' hm']
  exact det_mul_column a _

/-- The determinant is independent of the particular monic polynomials.
The two uses of det_first do not require any row factor to be a unit. -/
theorem det_basis (t : Fin (N+1) → R) (p : Fin N → R[X])
    (hd : ∀ j, (p j).natDegree = j.val) (hm : ∀ j, (p j).Monic) :
    (withBasis t p).det =
      ((∏ i, (1 + t i)) - ∏ i, t i) * (vandermonde t).det := by
  nontriviality R
  let M := withBasis t p
  have split := det_updateCol_add M 0 (fun _ => 1) t
  have first : M.updateCol 0 (fun _ => 1) = M := by
    simpa only [M, withBasis, Matrix.of_apply, Fin.cons_zero] using M.updateCol_eq_self 0
  rw [first, det_first t t 1 (fun i => by simp [x, add_comm]) p hd hm,
      det_first t ((fun _ => 1) + t) 0 (fun i => by simp [x, mul_comm]) p hd hm] at split
  rw [sub_mul]
  exact eq_sub_of_add_eq split.symm

/-- Pole tail p_j has degree j since it is X^(j−⌊j/2⌋) (X+1)^⌊j/2⌋. -/
noncomputable def tail (R : Type*) [CommRing R] (j : ℕ) : R[X] :=
  X^(j - j/2) * (X + C 1)^(j/2)

theorem tail_monic (j : ℕ) : (tail R j).Monic :=
  (monic_X.pow _).mul ((monic_X_add_C 1).pow _)

theorem tail_degree [Nontrivial R] (j : ℕ) : (tail R j).natDegree = j := by
  unfold tail
  rw [(monic_X.pow _).natDegree_mul ((monic_X_add_C 1).pow _),
      monic_X.natDegree_pow, (monic_X_add_C 1).natDegree_pow,
      natDegree_X, natDegree_X_add_C, mul_one, mul_one]
  omega

theorem tail_evaluation (t : R) (j : ℕ) :
    x t * (tail R j).eval t = pole (x t) (y t) j := by
  simp only [tail, eval_mul, eval_pow, eval_X, eval_add, eval_C, pole, y, x]
  rw [add_comm t 1]
  by_cases h : j % 2 = 0
  · rw [if_pos h, show j - j/2 = j/2 by omega, ← mul_pow, pow_succ']
  · rw [if_neg h, show j - j/2 = j/2+1 by omega, pow_succ, mul_pow t (1+t)]
    ring

theorem ordinary_matrix (t : Fin (N+1) → R) :
    ordinary (fun i => x (t i)) (fun i => y (t i)) =
      withBasis t (fun j => tail R j.val) := by
  ext i j
  cases j using Fin.cases <;> simp [ordinary, withBasis, tail_evaluation]

theorem normal_matrix (t : Fin (N+1) → R) :
    normal t = withBasis t (fun j => X^j.val) := by
  ext i j
  cases j using Fin.cases <;> simp [normal, withBasis]

theorem det_normal (t : Fin (N+1) → R) :
    (normal t).det =
    ((∏ i, (1 + t i)) - ∏ i, t i) * ∏ i, ∏ j ∈ Ioi i, (t j - t i) := by
  nontriviality R
  rw [normal_matrix, det_basis t _ (fun j => natDegree_X_pow (n := j.val)) (fun _ => monic_X.pow _),
      det_vandermonde]

/-- Shift the basis by one degree to reserve matrix index zero for
the unchanged constant column. -/
noncomputable def shifted (N : ℕ) (R : Type*) [CommRing R] : Fin (N+1) → R[X] :=
  Fin.cons 1 (fun j => X * tail R j.val)

/-- Right multiplier taking the normalized columns to the ordinary ones. -/
noncomputable def transition (N : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin (N+1)) (Fin (N+1)) R :=
  Matrix.of fun i j => (shifted N R j).coeff i.val

theorem shifted_monic (j : Fin (N+1)) : (shifted N R j).Monic := by
  cases j using Fin.cases with
  | zero => simp [shifted]
  | succ j => simpa only [shifted, Fin.cons_succ] using (monic_X (R:=R)).mul (tail_monic j.val)

theorem shifted_degree [Nontrivial R] (j : Fin (N+1)) :
    (shifted N R j).natDegree = j.val := by
  cases j using Fin.cases with
  | zero => simp [shifted]
  | succ j =>
    simp only [shifted, Fin.cons_succ, Fin.val_succ]
    rw [monic_X.natDegree_mul (tail_monic _), natDegree_X, tail_degree, add_comm]

theorem transition_triangular (N : ℕ) (R : Type*) [CommRing R] :
    (transition N R).BlockTriangular id := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact fun _ _ _ => Subsingleton.elim _ _
  exact Matrix.matrixOfPolynomials_blockTriangular (shifted N R)
    (fun i => (shifted_degree i).le)

theorem transition_diag (j : Fin (N+1)) : transition N R j j = 1 := by
  nontriviality R
  rw [transition, Matrix.of_apply, ← shifted_degree (R := R) j, coeff_natDegree,
      (shifted_monic j).leadingCoeff]

theorem det_transition (N : ℕ) (R : Type*) [CommRing R] :
    (transition N R).det = 1 := by
  rw [Matrix.det_of_upperTriangular (transition_triangular N R)]
  exact prod_eq_one fun i _ => transition_diag i

/-- A matrix identity over the original base ring. Each new column is
the corresponding normalized column plus a combination of earlier ones. -/
theorem ordinary_factor (t : Fin (N+1) → R) :
    ordinary (fun i => x (t i)) (fun i => y (t i)) = normal t * transition N R := by
  ext i j
  nontriviality R
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases j using Fin.cases with
  | zero => simp [ordinary, normal, shifted, transition, Polynomial.coeff_one]
  | succ j =>
    simp only [ordinary, normal, transition, shifted, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ,
      Fin.val_zero, Fin.val_succ, coeff_X_mul_zero, coeff_X_mul, mul_zero, zero_add]
    rw [← tail_evaluation, Polynomial.eval_eq_sum_range'
      (show (tail R j.val).natDegree < N by rw [tail_degree]; exact j.isLt),
      ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    refine sum_congr rfl ?_
    intro k _
    ring

theorem ordinary_to_normal (t : Fin (N+1) → R) :
    (ordinary (fun i => x (t i)) (fun i => y (t i))).det = (normal t).det := by
  rw [ordinary_factor, Matrix.det_mul, det_transition, mul_one]

theorem det_nodal (t : Fin (N+1) → R) :
    (ordinary (fun i => x (t i)) (fun i => y (t i))).det =
    ((∏ i, (1 + t i)) - ∏ i, t i) * ∏ i, ∏ j ∈ Ioi i, (t j - t i) := by
  rw [ordinary_to_normal, det_normal]

end Nodal

section Products

variable {N : ℕ} {R : Type*} [CommRing R]

/-- Each coordinate occurs in exactly N of the unordered pairs of N+1 nodes. -/
theorem pair_incidence (d : Fin (N+1) → R) :
    (∏ i, ∏ j ∈ Ioi i, d i * d j) = (∏ i, d i)^N := by
  have flip : (∏ i, ∏ j ∈ Ioi i, d j) = ∏ j, ∏ _i ∈ Iio j, d j :=
    prod_comm' (by intro i j; simp)
  simp_rw [prod_mul_distrib]
  rw [flip, ← prod_mul_distrib, ← prod_pow]
  refine prod_congr rfl ?_
  intro i _
  rw [prod_const, prod_const, Fin.card_Ioi, Fin.card_Iio, ← pow_add]
  have hi : i.val ≤ N := Nat.lt_succ_iff.mp i.isLt
  rw [Nat.add_sub_cancel, Nat.sub_add_cancel hi]

/-- Product of abscissa differences, in the orientation used by det_nodal. -/
def differences (a : Fin (N+1) → R) : R := ∏ i, ∏ j ∈ Ioi i, (a j - a i)

/-- Product of the pair factors 1 - u_i u_j. -/
def paired (u : Fin (N+1) → R) : R := ∏ i, ∏ j ∈ Ioi i, (1 - u i * u j)

/-- Product of the individual factors 1 - u_i. -/
def singles (u : Fin (N+1) → R) : R := ∏ i, (1 - u i)

theorem single_inverse {u t : R} (h : t * (1 - u) = u) :
    (1 + t) * (1 - u) = 1 := by
  rw [add_mul, one_mul, h, sub_add_cancel]

theorem product_inverse {t u : Fin (N+1) → R} (h : ∀ i, t i * (1 - u i) = u i) :
    (∏ i, (1 + t i)) * singles u = 1 := by
  rw [singles, ← prod_mul_distrib]
  exact prod_eq_one (fun i _ => single_inverse (h i))

/-- The abscissa identity is polynomial after clearing the two
1-u denominators. It remains valid in characteristic two. -/
theorem pair_identity (a b u v : R) (ha : a * (1-u) = u) (hb : b * (1-v) = v) :
    (x b - x a) * ((1-u) * (1-v)) = (b-a) * (1-u*v) := by
  have hz : (1+a+b) * ((1-u) * (1-v)) = 1-u*v := by
    calc
      _ = ((1+a)*(1-u)) * (1-v) + (1-u)*(b*(1-v)) := by ring
      _ = _ := by rw [single_inverse ha, hb]; ring
  rw [show x b - x a = (b-a)*(1+a+b) by unfold x; ring, mul_assoc, hz]

/-- Paired abscissa identity over an arbitrary commutative ring. -/
theorem abscissa_product {t u : Fin (N+1) → R} (h : ∀ i, t i * (1-u i) = u i) :
    differences (fun i => x (t i)) * (singles u)^N = differences t * paired u := by
  unfold singles differences paired
  rw [← pair_incidence, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl ?_
  intro i _
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun j _ => pair_identity _ _ _ _ (h i) (h j)

/-- Simultaneous clearing for the determinant prefactor. -/
theorem determinant_prefactor {t u : Fin (N+1) → R} (h : ∀ i, t i * (1-u i) = u i) :
    (ordinary (fun i => x (t i)) (fun i => y (t i))).det * singles u =
      (1 - ∏ i, u i) * differences t := by
  have h' : (∏ i, t i) * singles u = ∏ i, u i := by
    rw [singles, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => h i
  rw [det_nodal, mul_right_comm, sub_mul, product_inverse h, h']
  rfl

/-- General cleared identity with no negative exponent, covering K = 1. -/
theorem cleared_all {t u : Fin (N+1) → R} (h : ∀ i, t i * (1-u i) = u i) :
    (ordinary (fun i => x (t i)) (fun i => y (t i))).det * (singles u * paired u) =
      ((1 - ∏ i, u i) * (singles u)^N) * differences (fun i => x (t i)) := by
  rw [← mul_assoc, determinant_prefactor h, mul_assoc, ← abscissa_product h]
  ring

/-- For K = N+2 the remaining individual exponent is K-2 = N.
The explicit inverse proved above cancels the factor singles u
over an arbitrary commutative ring. -/
theorem cleared {t u : Fin (N+2) → R} (h : ∀ i, t i * (1-u i) = u i) :
    (ordinary (fun i => x (t i)) (fun i => y (t i))).det * paired u =
      ((1 - ∏ i, u i) * (singles u)^N) * differences (fun i => x (t i)) := by
  let G := ∏ i, (1+t i)
  have hG : G * singles u = 1 := product_inverse h
  let D := (ordinary (fun i => x (t i)) (fun i => y (t i))).det
  calc
    D * paired u = G * (D * (singles u * paired u)) := by
      rw [show G * (D * (singles u * paired u)) = (G * singles u) * (D * paired u) by ring,
        hG, one_mul]
    _ = _ := by
      unfold D
      rw [cleared_all h, pow_succ]
      rw [show G * ((1 - ∏ i, u i) * ((singles u)^N * singles u) *
                 differences (fun i => x (t i))) =
        (G * singles u) * (((1 - ∏ i, u i) * (singles u)^N) *
                 differences (fun i => x (t i))) by ring, hG, one_mul]

end Products

section Field

variable {N : ℕ} {K : Type*} [Field K]

/-- Nodal coordinates in the multiplicative parameter. -/
def nodalX (u : K) := u / (1-u)^2

def nodalY (u : K) := u^2 / (1-u)^3

theorem param_x (u : K) (hu : u ≠ 1) : x (u / (1-u)) = nodalX u := by
  have h := sub_ne_zero.mpr hu.symm
  unfold x nodalX
  field_simp
  ring

theorem param_y (u : K) (hu : u ≠ 1) : y (u / (1-u)) = nodalY u := by
  rw [y, param_x u hu]
  unfold nodalX nodalY
  rw [div_mul_div_comm, ← pow_two, ← pow_succ']

/-- Abscissa difference in multiplicative coordinates. -/
theorem nodalX_difference (u v : K) (hu : u ≠ 1) (hv : v ≠ 1) :
    nodalX v - nodalX u =
    (v-u)*(1-u*v) / ((1-u)^2 * (1-v)^2) := by
  have hu' := sub_ne_zero.mpr hu.symm
  have hv' := sub_ne_zero.mpr hv.symm
  unfold nodalX
  field_simp
  ring

theorem differences_ne_zero (v : Fin (N+1) → K) (hv : Function.Injective v) :
    differences v ≠ 0 := by
  rw [differences, ← det_vandermonde]
  exact det_vandermonde_ne_zero_iff.mpr hv

theorem paired_ne_zero (u : Fin (N+1) → K) (hu : ∀ i, u i ≠ 1)
    (hx : Function.Injective (fun i => nodalX (u i))) : paired u ≠ 0 := by
  let t (i) := u i / (1 - u i)
  have h (i) : t i * (1-u i) = u i := div_mul_cancel₀ _ (sub_ne_zero.mpr (hu i).symm)
  have hs : singles u ≠ 0 :=
    prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr (hu i).symm)
  have hx' : (fun i => x (t i)) = (fun i => nodalX (u i)) :=
    funext fun i => param_x _ (hu i)
  have hab := abscissa_product h
  rw [hx'] at hab
  intro heq
  rw [heq, mul_zero] at hab
  exact mul_ne_zero (differences_ne_zero _ hx) (pow_ne_zero _ hs) hab

/-- The determinant quotient for an index supported on all the listed
coordinates with value one. Other coordinates of a zero-one index are
omitted from the list. -/
def binaryValue (u : Fin (N+1) → K) : K :=
  (ordinary (fun i => nodalX (u i)) (fun i => nodalY (u i))).det /
    differences (fun i => nodalX (u i))

/-- For support size N+2, the exponent of each individual factor is N.
Only the original abscissa differences and the denominators 1-uᵢ
are assumed nonzero. No assumption on the product of all uᵢ occurs. -/
theorem binary_ratio (u : Fin (N+2) → K) (hu : ∀ i, u i ≠ 1)
    (hx : Function.Injective (fun i => nodalX (u i))) :
    binaryValue u =
      (1 - ∏ i, u i) * (∏ i, (1-u i)^N) / (∏ i, ∏ j ∈ Ioi i, (1-u i*u j)) := by
  let t (i) := u i / (1-u i)
  have h (i) : t i * (1-u i) = u i := div_mul_cancel₀ _ (sub_ne_zero.mpr (hu i).symm)
  have hx' : (fun i => x (t i)) = (fun i => nodalX (u i)) :=
    funext fun i => param_x _ (hu i)
  have hy' : (fun i => y (t i)) = (fun i => nodalY (u i)) :=
    funext fun i => param_y _ (hu i)
  have he := cleared h
  rw [hx', hy'] at he
  unfold binaryValue
  apply (div_eq_div_iff (differences_ne_zero _ hx) (paired_ne_zero u hu hx)).mpr
  rw [prod_pow]
  exact he

theorem binary_singleton (u : Fin 1 → K) : binaryValue u = 1 := by
  simp [binaryValue, ordinary, differences]

/-- Uniform formula for all K ≥ 1, with exponent K-2 in ℤ. -/
theorem binary_ratio_zpow (u : Fin (N+1) → K) (hu : ∀ i, u i ≠ 1)
    (hx : Function.Injective (fun i => nodalX (u i))) :
    binaryValue u =
      (1 - ∏ i, u i) * (∏ i, (1-u i)^((N:ℤ)-1)) /
        (∏ i, ∏ j ∈ Ioi i, (1-u i*u j)) := by
  cases N with
  | zero =>
    have hz : 1 - u 0 ≠ 0 := sub_ne_zero.mpr (hu 0).symm
    simp [binary_singleton, hz]
  | succ n =>
    simpa only [Nat.cast_succ, add_sub_cancel_right, zpow_natCast] using binary_ratio u hu hx

/-- Pairwise distinct parameters with no reciprocal pair give distinct
abscissas. These conditions do not concern products of three or more nodes. -/
theorem injective_nodalX (u : Fin (N+1) → K) (hu : ∀ i, u i ≠ 1)
    (hd : Function.Injective u) (hp : ∀ i j, i ≠ j → u i * u j ≠ 1) :
    Function.Injective (fun i => nodalX (u i)) := by
  intro i j hij
  by_contra hne
  have h := sub_eq_zero.mpr hij.symm
  change nodalX (u j) - nodalX (u i) = 0 at h
  rw [nodalX_difference _ _ (hu i) (hu j)] at h
  exact div_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr (hd.ne (Ne.symm hne))) (sub_ne_zero.mpr (hp _ _ hne).symm))
    (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr (hu i).symm))
      (pow_ne_zero _ (sub_ne_zero.mpr (hu j).symm))) h

/-- The numerator may vanish exactly when the parameter product is one. -/
theorem binary_zero_iff (u : Fin (N+1) → K) (hu : ∀ i, u i ≠ 1)
    (hx : Function.Injective (fun i => nodalX (u i))) :
    binaryValue u = 0 ↔ ∏ i, u i = 1 := by
  have hs : (∏ i, (1-u i)^((N:ℤ)-1)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (sub_ne_zero.mpr (hu i).symm)
  have hp : (∏ i, ∏ j ∈ Ioi i, (1-u i*u j)) ≠ 0 := paired_ne_zero u hu hx
  rw [binary_ratio_zpow u hu hx]
  rw [div_eq_zero_iff, mul_eq_zero, sub_eq_zero]
  simp only [hp, hs, or_false, eq_comm]

/-- At a seed c (a prime in characteristic zero), the two branch
parameters are (c-1)/c and its reciprocal. -/
def branchParameter (c : K) (positive : Bool) : K :=
  if positive then (c-1)/c else c/(c-1)

def branchOrdinate (c : K) (positive : Bool) : K :=
  if positive then c*(c-1)^2 else -(c*(c-1))-c*(c-1)^2

theorem branch_gap (c : K) :
    branchOrdinate c true - branchOrdinate c false = c*(c-1)*(2*c-1) := by
  simp only [branchOrdinate, if_true, Bool.false_eq_true, if_false]
  ring

/-- The ordinate sign and the multiplicative parameter agree for both
branches over the same abscissa. -/
theorem branch_coordinates (c : K) (hc : c ≠ 0) (hc' : c ≠ 1) (positive : Bool) :
    branchParameter c positive ≠ 1 ∧
    nodalX (branchParameter c positive) = c*(c-1) ∧
    nodalY (branchParameter c positive) = branchOrdinate c positive := by
  let u := branchParameter c positive
  let t := if positive then c-1 else -c
  have hc1 := sub_ne_zero.mpr hc'
  have ht : t * (1-u) = u := by
    cases positive <;> simp [t, u, branchParameter] <;> field_simp <;> ring
  have hu : u ≠ 1 := by
    intro h
    rw [h, sub_self, mul_zero] at ht
    exact zero_ne_one ht
  have he : u / (1-u) = t := (div_eq_iff (sub_ne_zero.mpr hu.symm)).mpr ht.symm
  refine ⟨hu, ?_⟩
  rw [← param_x u hu, ← param_y u hu, he]
  constructor <;> cases positive <;> simp [t, x, y, branchOrdinate] <;> ring

end Field

section Specialization

variable {N : ℕ} {R S : Type*} [CommRing R] [CommRing S]

theorem map_ordinary_det (f : R →+* S) (a b : Fin (N+1) → R) :
    f (ordinary a b).det = (ordinary (fun i => f (a i)) (fun i => f (b i))).det := by
  rw [f.map_det]
  apply congrArg Matrix.det
  ext i j
  change f (ordinary a b i j) = _
  cases j using Fin.cases with
  | zero => simp [ordinary]
  | succ j =>
    by_cases h : j.val % 2 = 0 <;> simp [ordinary, pole, h]

theorem map_differences (f : R →+* S) (a : Fin (N+1) → R) :
    f (differences a) = differences (fun i => f (a i)) := by
  simp only [differences, map_prod, map_sub]

variable {K : Type*} [Field K]

/-- A quotient defined by a cleared equation in a commutative ring
specializes at a field-valued point where abscissas remain distinct. -/
theorem specialize_binary (f : R →+* K) (a b : Fin (N+1) → R) (W : R)
    (hw : W * differences a = (ordinary a b).det) (u : Fin (N+1) → K)
    (ha : ∀ i, f (a i) = nodalX (u i)) (hb : ∀ i, f (b i) = nodalY (u i))
    (hx : Function.Injective (fun i => nodalX (u i))) :
    f W = binaryValue u := by
  have h := congrArg f hw
  rw [map_mul, map_differences, map_ordinary_det, funext ha, funext hb] at h
  exact (eq_div_iff (differences_ne_zero _ hx)).mpr h

open PowerSeries (constantCoeff)

/-- Distinct abscissas at the node suffice for power-series division. -/
theorem differences_unit (a : Fin (N+1) → PowerSeries K)
    (hx : Function.Injective (fun i => constantCoeff (a i))) :
    IsUnit (differences a) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_differences]
  exact isUnit_iff_ne_zero.mpr (differences_ne_zero _ hx)

/-- The constant term of the power-series determinant quotient, including
the exponent -1 for singleton support. -/
theorem binary_constantCoeff (a b : Fin (N+1) → PowerSeries K) (u : Fin (N+1) → K)
    (ha : ∀ i, constantCoeff (a i) = nodalX (u i))
    (hb : ∀ i, constantCoeff (b i) = nodalY (u i))
    (hu : ∀ i, u i ≠ 1) (hx : Function.Injective (fun i => nodalX (u i))) :
    constantCoeff ((ordinary a b).det * (differences a)⁻¹) =
      (1 - ∏ i, u i) * (∏ i, (1-u i)^((N:ℤ)-1)) /
        (∏ i, ∏ j ∈ Ioi i, (1-u i*u j)) := by
  rw [← binary_ratio_zpow u hu hx]
  refine specialize_binary PowerSeries.constantCoeff a b _ ?_ u ha hb hx
  rw [mul_assoc, mul_comm (differences a)⁻¹, PowerSeries.mul_inv_cancel, mul_one]
  rw [map_differences, funext ha]
  exact differences_ne_zero _ hx

/-- A unit criterion for the normalized determinant as a formal series. -/
theorem binary_unit_iff (a b : Fin (N+1) → PowerSeries K) (u : Fin (N+1) → K)
    (ha : ∀ i, constantCoeff (a i) = nodalX (u i))
    (hb : ∀ i, constantCoeff (b i) = nodalY (u i))
    (hu : ∀ i, u i ≠ 1) (hx : Function.Injective (fun i => nodalX (u i))) :
    IsUnit ((ordinary a b).det * (differences a)⁻¹) ↔ ∏ i, u i ≠ 1 := by
  rw [PowerSeries.isUnit_iff_constantCoeff, binary_constantCoeff a b u ha hb hu hx,
    ← binary_ratio_zpow u hu hx, isUnit_iff_ne_zero, ne_eq, binary_zero_iff u hu hx]

/-- The nodal comparison for an arbitrary choice of lifted branches
above the seeds cᵢ. The lifts enter only through their constant terms. -/
theorem branch_constantCoeff (a b : Fin (N+1) → PowerSeries K) (c : Fin (N+1) → K)
    (positive : Fin (N+1) → Bool) (hc : ∀ i, c i ≠ 0) (hc' : ∀ i, c i ≠ 1)
    (ha : ∀ i, constantCoeff (a i) = c i * (c i-1))
    (hb : ∀ i, constantCoeff (b i) = branchOrdinate (c i) (positive i))
    (hd : Function.Injective (fun i => c i * (c i-1))) :
    let u := fun i => branchParameter (c i) (positive i)
    constantCoeff ((ordinary a b).det * (differences a)⁻¹) =
      (1 - ∏ i, u i) * (∏ i, (1-u i)^((N:ℤ)-1)) /
        (∏ i, ∏ j ∈ Ioi i, (1-u i*u j)) := by
  intro u
  have H (i) := branch_coordinates (c i) (hc i) (hc' i) (positive i)
  refine binary_constantCoeff a b u (fun i => (ha i).trans (H i).2.1.symm)
    (fun i => (hb i).trans (H i).2.2.symm) (fun i => (H i).1) ?_
  rwa [show (fun i => nodalX (u i)) = (fun i => c i * (c i-1)) from funext fun i => (H i).2.1]

/-- The constant-term test for a nonempty Boolean support. Here D is a
determinant quotient and F is any candidate with the nodal product as
constant term. This is the local hypothesis of Uniqueness.equal_series. -/
theorem residue_test (a b : Fin (N+1) → PowerSeries K) (u : Fin (N+1) → K)
    (ha : ∀ i, constantCoeff (a i) = nodalX (u i))
    (hb : ∀ i, constantCoeff (b i) = nodalY (u i))
    (hu : ∀ i, u i ≠ 1) (hx : Function.Injective (fun i => nodalX (u i)))
    (hp : ∏ i, u i ≠ 1)
    (D F : PowerSeries K) (hD : D * differences a = (ordinary a b).det)
    (hF : constantCoeff F =
      (1 - ∏ i, u i) * (∏ i, (1-u i)^((N:ℤ)-1)) /
        (∏ i, ∏ j ∈ Ioi i, (1-u i*u j))) :
    constantCoeff D = constantCoeff F ∧ constantCoeff D ≠ 0 := by
  rw [specialize_binary PowerSeries.constantCoeff a b D hD u ha hb hx, hF,
    ← binary_ratio_zpow u hu hx]
  exact ⟨rfl, mt (binary_zero_iff u hu hx).mp hp⟩

end Specialization

section PrimeParameters

variable {ι : Type*} [Fintype ι] {K : Type*} [Field K] [CharZero K]

/-- The numerator of ((c-1)/c)^z before cancellation. Its denominator
is the same expression evaluated at -z. -/
def primeNumerator (c : ℕ) (z : ℤ) : ℕ := (c-1)^z.toNat * c^(-z).toNat

theorem primeNumerator_ne_zero {c : ℕ} (hc : Nat.Prime c) (z : ℤ) :
    primeNumerator c z ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by have := hc.one_lt; omega)) (pow_ne_zero _ hc.ne_zero)

theorem prime_power {c : ℕ} (hc : Nat.Prime c) (z : ℤ) :
    (((c : K)-1)/c)^z =
      (primeNumerator c z : K) / (primeNumerator c (-z) : K) := by
  have hc1 : (c : K) - 1 ≠ 0 := sub_ne_zero.mpr fun h =>
    hc.ne_one (Nat.cast_injective (R := K) (by simpa only [Nat.cast_one] using h))
  have hne := div_ne_zero hc1 (Nat.cast_ne_zero.mpr hc.ne_zero)
  conv_lhs => rhs; rw [show z = (z.toNat : ℤ) - ((-z).toNat : ℤ) by omega]
  rw [zpow_natCast_sub_natCast₀ hne, div_pow, div_pow, div_div_div_eq]
  simp only [primeNumerator, neg_neg, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hc.one_le,
    Nat.cast_one, mul_comm]

/-- The largest prime on the support occurs in the numerator exactly
when its exponent is negative. -/
theorem top_prime_dvd (c : ι → ℕ) (hc : ∀ j, Nat.Prime (c j))
    (hd : Function.Injective c) (z : ι → ℤ) (i : ι)
    (htop : ∀ j, z j ≠ 0 → c j ≤ c i) :
    c i ∣ ∏ j, primeNumerator (c j) (z j) ↔ z i < 0 := by
  rw [Prime.dvd_finsetProd_iff (hc i).prime _]
  constructor
  · rintro ⟨j, _, h⟩
    have hz : z j ≠ 0 := by
      intro he
      apply (hc i).not_dvd_one
      simpa [he, primeNumerator] using h
    rcases (hc i).dvd_mul.mp h with h₁ | h₂
    · have hj := (hc j).one_lt
      have hle := Nat.le_of_dvd (show 0 < c j-1 by omega) ((hc i).dvd_of_dvd_pow h₁)
      have := htop j hz
      omega
    · have he : i = j := hd ((Nat.prime_dvd_prime_iff_eq (hc i) (hc j)).mp
        ((hc i).dvd_of_dvd_pow h₂))
      subst j
      by_contra hpos
      have hn : (-(z i)).toNat = 0 := by omega
      exact (hc i).not_dvd_one (by simpa only [hn, pow_zero] using h₂)
  · intro hneg
    exact ⟨i, mem_univ _, (hc i).dvd_mul.mpr (Or.inr (dvd_pow_self _ (by omega)))⟩

/-- Multiplicative independence of any finite family of distinct prime
seeds in characteristic zero, for arbitrary signed integer exponents. -/
theorem prime_independent (c : ι → ℕ) (hc : ∀ i, Nat.Prime (c i))
    (hd : Function.Injective c) (z : ι → ℤ)
    (h : ∏ i, (((c i : K)-1)/c i)^(z i) = 1) : z = 0 := by
  have hn : (∏ i, (primeNumerator (c i) (-z i) : K)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (primeNumerator_ne_zero (hc i) _)
  simp_rw [fun i => prime_power (K := K) (hc i) (z i)] at h
  rw [prod_div_distrib, div_eq_one_iff_eq hn, ← Nat.cast_prod, ← Nat.cast_prod, Nat.cast_inj] at h
  funext k
  change z k = 0
  by_contra hk
  let s := univ.filter (fun i => z i ≠ 0)
  obtain ⟨i, hi, hmax⟩ := exists_max_image s c ⟨k, by simp [s, hk]⟩
  have hi' := (mem_filter.mp hi).2
  have ht : ∀ j, z j ≠ 0 → c j ≤ c i :=
    fun j hj => hmax j (mem_filter.mpr ⟨mem_univ _, hj⟩)
  have he := top_prime_dvd c hc hd z i ht
  rw [h, top_prime_dvd c hc hd (fun j => -z j) i
    (fun j hj => ht j (neg_ne_zero.mp hj))] at he
  omega

/-- Inverting an arbitrary subset of the parameters preserves the full
signed-exponent independence assertion. -/
theorem prime_branches_independent (c : ι → ℕ) (hc : ∀ i, Nat.Prime (c i))
    (hd : Function.Injective c) (positive : ι → Bool) (z : ι → ℤ)
    (h : ∏ i, (branchParameter (c i : K) (positive i)) ^ z i = 1) : z = 0 := by
  let w (i : ι) := if positive i then z i else -z i
  have he (i) : branchParameter (c i : K) (positive i) ^ z i = (((c i : K)-1)/c i)^w i := by
    cases hp : positive i with
    | false =>
      simp only [w, hp, branchParameter, Bool.false_eq_true, if_false]
      rw [← inv_zpow', inv_div]
    | true => simp [w, hp, branchParameter]
  simp_rw [he] at h
  funext i
  have hi : w i = 0 := congrFun (prime_independent c hc hd w h) i
  cases hp : positive i <;> simpa [hp, w] using hi

/-- Choosing either branch at each nonempty list of distinct prime
seeds never makes the full multiplicative parameter product one. -/
theorem prime_branch_product [Nonempty ι] (c : ι → ℕ) (hc : ∀ i, Nat.Prime (c i))
    (hd : Function.Injective c) (positive : ι → Bool) :
    ∏ i, branchParameter (c i : K) (positive i) ≠ 1 := by
  intro h
  have he := prime_branches_independent (K := K) c hc hd positive (fun _ => 1) (by simpa using h)
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact one_ne_zero (congrFun he i)

omit [Fintype ι] in
theorem prime_abscissas (c : ι → ℕ) (hc : ∀ i, Nat.Prime (c i))
    (hd : Function.Injective c) : Function.Injective (fun i => (c i : K) * (c i-1)) := by
  intro i j he
  have h (i) : (c i : K) * (c i-1) = ((c i * (c i-1) : ℕ) : K) := by
    rw [Nat.cast_mul, Nat.cast_sub (hc i).one_le, Nat.cast_one]
  change (c i : K) * (c i-1) = (c j : K) * (c j-1) at he
  rw [h, h, Nat.cast_inj] at he
  apply hd
  have hi := (hc i).one_lt
  have hj := (hc j).one_lt
  rcases lt_trichotomy (c i) (c j) with hl | heq | hg
  · exact False.elim ((Nat.mul_lt_mul_of_lt_of_lt hl (by omega : c i-1 < c j-1)).ne he)
  · exact heq
  · exact False.elim ((Nat.mul_lt_mul_of_lt_of_lt hg (by omega : c j-1 < c i-1)).ne he.symm)

open PowerSeries (constantCoeff)

/-- At the distinct prime seeds of the Tate specialization, no further
denominator or nonvanishing hypotheses are needed for the residue test.
The two input identities are the defining determinant equation for D
and the predicted constant term of F, respectively. -/
theorem prime_residue_test {N : ℕ} (c : Fin (N+1) → ℕ) (hc : ∀ i, Nat.Prime (c i))
    (hd : Function.Injective c) (positive : Fin (N+1) → Bool)
    (a b : Fin (N+1) → PowerSeries K)
    (ha : ∀ i, constantCoeff (a i) = (c i : K) * (c i-1))
    (hb : ∀ i, constantCoeff (b i) = branchOrdinate (c i : K) (positive i))
    (D F : PowerSeries K) (hD : D * differences a = (ordinary a b).det)
    (hF : let u := fun i => branchParameter (c i : K) (positive i)
          constantCoeff F =
            (1 - ∏ i, u i) * (∏ i, (1-u i)^((N:ℤ)-1)) /
              (∏ i, ∏ j ∈ Ioi i, (1-u i*u j))) :
    constantCoeff D = constantCoeff F ∧ constantCoeff D ≠ 0 := by
  let u := fun i => branchParameter (c i : K) (positive i)
  have h0 (i) : (c i : K) ≠ 0 := Nat.cast_ne_zero.mpr (hc i).ne_zero
  have h1 (i) : (c i : K) ≠ 1 := fun h =>
    (hc i).ne_one (Nat.cast_injective (R := K) (by simpa only [Nat.cast_one] using h))
  have H (i) := branch_coordinates (c i : K) (h0 i) (h1 i) (positive i)
  refine residue_test a b u (fun i => (ha i).trans (H i).2.1.symm)
    (fun i => (hb i).trans (H i).2.2.symm) (fun i => (H i).1) ?_
    (prime_branch_product c hc hd positive) D F hD hF
  rw [show (fun i => nodalX (u i)) = (fun i => (c i : K) * (c i-1)) from funext fun i => (H i).2.1]
  exact prime_abscissas c hc hd

end PrimeParameters

end ECIdentity.NodalDet

#print axioms ECIdentity.NodalDet.nodal_equation
#print axioms ECIdentity.NodalDet.det_first
#print axioms ECIdentity.NodalDet.det_basis
#print axioms ECIdentity.NodalDet.tail_monic
#print axioms ECIdentity.NodalDet.tail_degree
#print axioms ECIdentity.NodalDet.tail_evaluation
#print axioms ECIdentity.NodalDet.ordinary_matrix
#print axioms ECIdentity.NodalDet.normal_matrix
#print axioms ECIdentity.NodalDet.det_normal
#print axioms ECIdentity.NodalDet.shifted_monic
#print axioms ECIdentity.NodalDet.shifted_degree
#print axioms ECIdentity.NodalDet.transition_triangular
#print axioms ECIdentity.NodalDet.transition_diag
#print axioms ECIdentity.NodalDet.det_transition
#print axioms ECIdentity.NodalDet.ordinary_factor
#print axioms ECIdentity.NodalDet.ordinary_to_normal
#print axioms ECIdentity.NodalDet.det_nodal
#print axioms ECIdentity.NodalDet.pair_incidence
#print axioms ECIdentity.NodalDet.single_inverse
#print axioms ECIdentity.NodalDet.product_inverse
#print axioms ECIdentity.NodalDet.pair_identity
#print axioms ECIdentity.NodalDet.abscissa_product
#print axioms ECIdentity.NodalDet.determinant_prefactor
#print axioms ECIdentity.NodalDet.cleared_all
#print axioms ECIdentity.NodalDet.cleared
#print axioms ECIdentity.NodalDet.param_x
#print axioms ECIdentity.NodalDet.param_y
#print axioms ECIdentity.NodalDet.nodalX_difference
#print axioms ECIdentity.NodalDet.differences_ne_zero
#print axioms ECIdentity.NodalDet.paired_ne_zero
#print axioms ECIdentity.NodalDet.binary_ratio
#print axioms ECIdentity.NodalDet.binary_singleton
#print axioms ECIdentity.NodalDet.binary_ratio_zpow
#print axioms ECIdentity.NodalDet.injective_nodalX
#print axioms ECIdentity.NodalDet.binary_zero_iff
#print axioms ECIdentity.NodalDet.branch_gap
#print axioms ECIdentity.NodalDet.branch_coordinates
#print axioms ECIdentity.NodalDet.map_ordinary_det
#print axioms ECIdentity.NodalDet.map_differences
#print axioms ECIdentity.NodalDet.specialize_binary
#print axioms ECIdentity.NodalDet.differences_unit
#print axioms ECIdentity.NodalDet.binary_constantCoeff
#print axioms ECIdentity.NodalDet.binary_unit_iff
#print axioms ECIdentity.NodalDet.branch_constantCoeff
#print axioms ECIdentity.NodalDet.residue_test
#print axioms ECIdentity.NodalDet.primeNumerator_ne_zero
#print axioms ECIdentity.NodalDet.prime_power
#print axioms ECIdentity.NodalDet.top_prime_dvd
#print axioms ECIdentity.NodalDet.prime_independent
#print axioms ECIdentity.NodalDet.prime_branches_independent
#print axioms ECIdentity.NodalDet.prime_branch_product
#print axioms ECIdentity.NodalDet.prime_abscissas
#print axioms ECIdentity.NodalDet.prime_residue_test
