import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Exact recurrences for polynomial moments on a unit cube

This file checks the unit-cube calculation in the face-moment lemma of
`paper/analytic.tex`. All quadratic forms use the ordinary transpose.

* `in_image` and `off_image` prove the two recurrences for every order over
  any field of characteristic zero. `normalized_kernel` produces a witness
  in the second case, including for singular symmetric matrices.
* `cube_eq_integral` and `face_eq_integral` identify the algebraic functionals
  with complex Lebesgue integrals over the real cube and its faces.
* `root_paths`, `Local.half` and `card_middles` give the path formula, the
  midpoint split and its bound on the number of intermediate faces.
* `Local.pathTotal_blocks` verifies recursive computation of each block.
  `root_calls` bounds the sum of recursive calls over the vertices by
  2^(8s) in dimension s.
* `denominator_of_coeff` proves the common-denominator bound.
* `recover` proves exact modular recovery of the Taylor integral for
  Gaussian rational data. `certified_cube` also bounds the truncation error.

The exponent is the supplied polynomial p₀. Its construction, the error of
replacing π by a rational, and bounds on bit operations, working space and
local coefficient sizes lie outside these theorems. Classical choices
specify solutions of finite linear systems and compatible residues.
-/

noncomputable section
namespace BinaryEC.Moment

open Finset MvPolynomial Matrix

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K]

/-- The integral of t^n over [0,1]. -/
def beta (n : ℕ) : K := ((n:K) + 1)⁻¹

/-- Evaluate a monomial-functional given by its weights on the monomial basis. -/
def weighted (w : (ι →₀ ℕ) → K) : MvPolynomial ι K →ₗ[K] K :=
  (basisMonomials ι K).constr K w

omit [Fintype ι] [DecidableEq ι] [CharZero K] in
theorem weighted_monomial (w : (ι →₀ ℕ) → K) (d : ι →₀ ℕ) (a : K) :
    weighted w (monomial d a) = a * w d := by
  have he : monomial d a = a • basisMonomials ι K d := by
    simp [coe_basisMonomials, smul_monomial]
  rw [he, map_smul, weighted, Module.Basis.constr_basis, smul_eq_mul]

/-- Product integration on the cube. -/
def cube : MvPolynomial ι K →ₗ[K] K :=
  weighted fun d => ∏ j, beta (K := K) (d j)

/-- Integration with the i-th variable fixed at t, and all other coordinates free. -/
def face (i : ι) (t : K) : MvPolynomial ι K →ₗ[K] K :=
  weighted fun d => t ^ d i * ∏ j ∈ univ.erase i, beta (K := K) (d j)

omit [DecidableEq ι] [CharZero K] in
theorem cube_monomial (d : ι →₀ ℕ) (a : K) :
    cube (monomial d a) = a * ∏ j, beta (d j) :=
  weighted_monomial _ d a

omit [CharZero K] in
theorem face_monomial (i : ι) (t : K) (d : ι →₀ ℕ) (a : K) :
    face i t (monomial d a) = a * (t ^ d i * ∏ j ∈ univ.erase i, beta (d j)) :=
  weighted_monomial _ d a

/-- Coordinatewise Newton–Leibniz, proved by linearity on monomials. -/
theorem newton_leibniz (i : ι) (p : MvPolynomial ι K) :
    cube (pderiv i p) = face i 1 p - face i 0 p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [pderiv_monomial, cube_monomial, face_monomial, face_monomial,
      ← Finset.mul_prod_erase _ _ (mem_univ i)]
    have he : (∏ j ∈ univ.erase i, beta (K := K) ((d - Finsupp.single i 1 : ι →₀ ℕ) j)) =
        ∏ j ∈ univ.erase i, beta (K := K) (d j) := by
      apply prod_congr rfl
      intro j hj
      simp [Finsupp.single_eq_of_ne (mem_erase.mp hj).1]
    rw [he, Finsupp.tsub_apply, Finsupp.single_eq_same]
    cases hdi : d i with
    | zero => simp
    | succ n =>
      simp only [Nat.add_sub_cancel, Nat.cast_succ, one_pow, zero_pow (Nat.succ_ne_zero n),
        zero_mul, mul_zero, sub_zero, one_mul, beta]
      have hn : (n:K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      field_simp
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    ring

omit [CharZero K] in
theorem face_X_mul (i : ι) (t : K) (p : MvPolynomial ι K) :
    face i t (X i * p) = t * face i t p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [X, monomial_mul, one_mul, face_monomial, face_monomial]
    have he : (∏ j ∈ univ.erase i, beta (K := K) ((Finsupp.single i 1 + d : ι →₀ ℕ) j)) =
        ∏ j ∈ univ.erase i, beta (K := K) (d j) := by
      apply prod_congr rfl
      intro j hj
      simp [Finsupp.single_eq_of_ne (mem_erase.mp hj).1]
    rw [he, Finsupp.add_apply, Finsupp.single_eq_same, pow_add, pow_one]
    ring
  | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add, mul_add]

omit [Fintype ι] [DecidableEq ι] [CharZero K] in
theorem apply_C_mul (I : MvPolynomial ι K →ₗ[K] K) (c : K) (p : MvPolynomial ι K) :
    I (C c * p) = c * I p := by
  rw [C_mul', map_smul, smul_eq_mul]

/-- The order-j term of the exponential of a polynomial. -/
def term (p : MvPolynomial ι K) (j : ℕ) : MvPolynomial ι K :=
  C ((j.factorial : K)⁻¹) * p ^ j

/-- We use zero for the term with index -1. -/
def previous (p : MvPolynomial ι K) : ℕ → MvPolynomial ι K
  | 0 => 0
  | j+1 => term p j

omit [Fintype ι] [DecidableEq ι] in
theorem pderiv_term (i : ι) (p : MvPolynomial ι K) (j : ℕ) :
    pderiv i (term p j) = pderiv i p * previous p j := by
  cases j with
  | zero => simp [term, previous]
  | succ j =>
    have hc : C ((↑(Nat.factorial (j+1)) : K)⁻¹) * (↑(j+1:ℕ) : MvPolynomial ι K) =
        C ((↑(Nat.factorial j) : K)⁻¹) := by
      have h : ((↑(Nat.factorial (j+1)) : K)⁻¹) * (↑(j+1:ℕ) : K) =
          ((↑(Nat.factorial j) : K)⁻¹) := by
        rw [Nat.factorial_succ, Nat.cast_mul, _root_.mul_inv_rev, mul_assoc,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)), mul_one]
      simpa only [map_mul, map_natCast] using congrArg (C (σ := ι)) h
    rw [previous, term, pderiv_C_mul, pderiv_pow, Nat.add_sub_cancel, term, ← hc]
    ring

omit [Fintype ι] [DecidableEq ι] in
theorem mul_previous (p : MvPolynomial ι K) (j : ℕ) :
    p * previous p j = C (j : K) * term p j := by
  cases j with
  | zero => simp [previous]
  | succ j =>
    have h : (↑(j+1:ℕ) : K) * ((↑(Nat.factorial (j+1)) : K)⁻¹) =
        ((↑(Nat.factorial j) : K)⁻¹) := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)), one_mul]
    rw [previous, term, term, ← mul_assoc (C _) (C _), ← map_mul, h, pow_succ]
    ring

/-- The linear part of a polynomial, without an independent term. -/
def lin (b : ι → K) : MvPolynomial ι K := ∑ i, C (b i) * X i

/-- The quadratic polynomial xᵀ A x + bᵀ x + c. -/
def quadratic (A : Matrix ι ι K) (b : ι → K) (c : K) : MvPolynomial ι K :=
  (∑ i, X i * lin (A i)) + lin b + C c

omit [DecidableEq ι] [CharZero K] in
@[simp]
theorem lin_zero : lin (0 : ι → K) = 0 := by simp [lin]

omit [CharZero K] in
theorem pderiv_lin (b : ι → K) (i : ι) : pderiv i (lin b) = C (b i) := by
  simp [lin, map_sum, Pi.single_apply, mul_ite]

variable (A : Matrix ι ι K) (b : ι → K) (c : K)

omit [CharZero K] in
theorem pderiv_quadratic (hs : ∀ i j, A i j = A j i) (i : ι) :
    pderiv i (quadratic A b c) = 2 * lin (A i) + C (b i) := by
  simp only [quadratic, map_add, map_sum, pderiv_mul, pderiv_lin, pderiv_C,
    add_zero, pderiv_X, Pi.single_apply, ite_mul, one_mul, zero_mul, sum_add_distrib,
    Finset.sum_ite_eq', mem_univ, ↓reduceIte]
  have ht : (∑ x, X x * C (A x i)) = lin (A i) := by
    apply sum_congr rfl
    intro j hj
    rw [hs j i, mul_comm]
  rw [ht, two_mul]

omit [CharZero K] in
theorem euler (hs : ∀ i j, A i j = A j i) :
    (∑ i, X i * pderiv i (quadratic A b c)) =
      2 * quadratic A b c - lin b - 2 * C c := by
  simp_rw [pderiv_quadratic A b c hs, mul_add, ← mul_assoc, mul_comm (X _) (2: MvPolynomial ι K),
    mul_assoc (2: MvPolynomial ι K), mul_comm (X _) (C _), sum_add_distrib, ← mul_sum]
  unfold quadratic lin
  ring

omit [CharZero K] in
theorem directional (hs : ∀ i j, A i j = A j i) (z : ι → K) :
    (∑ i, C (z i) * pderiv i (quadratic A b c)) =
      lin ((2:K) • (A *ᵥ z)) + C (z ⬝ᵥ b) := by
  simp only [pderiv_quadratic A b c hs, mul_add, sum_add_distrib, dotProduct,
    map_sum, map_mul]
  congr 1
  simp only [lin, mul_sum, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, map_mul, map_sum,
    map_ofNat, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  rw [hs j i]
  ring

/-- Shifted Euler identity, valid also for the constant term j = 0. -/
theorem shifted_divergence (hs : ∀ i j, A i j = A j i) (z : ι → K)
    (hz : (2:K) • (A *ᵥ z) = b) (j : ℕ) :
    (∑ i, pderiv i ((X i + C (z i)) * term (quadratic A b c) j)) =
      C ((Fintype.card ι:K) + 2 * j) * term (quadratic A b c) j -
      C (2 * c - z ⬝ᵥ b) * previous (quadratic A b c) j := by
  simp only [pderiv_mul, map_add, pderiv_X_self, pderiv_C, add_zero, one_mul, pderiv_term,
    sum_add_distrib, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul K, smul_eq_C_mul]
  simp only [← mul_assoc, add_mul, ← sum_mul, sum_add_distrib]
  rw [euler A b c hs, directional A b c hs z, hz, map_sub, map_mul, map_mul, map_ofNat]
  have he := mul_previous (quadratic A b c) j
  linear_combination 2 * he

/-- Constant directional derivative on the kernel branch. -/
theorem kernel_divergence (hs : ∀ i j, A i j = A j i) (z : ι → K)
    (hz : A *ᵥ z = 0) (hzb : z ⬝ᵥ b = 1) (j : ℕ) :
    (∑ i, C (z i) * pderiv i (term (quadratic A b c) (j+1))) =
      term (quadratic A b c) j := by
  simp only [pderiv_term, previous, ← mul_assoc, ← sum_mul, directional A b c hs,
    hz, smul_zero, lin_zero, hzb, map_one, zero_add, one_mul]

/-- Integrating the shifted divergence gives just the 2d face values. -/
theorem cube_divergence (p : MvPolynomial ι K) (z : ι → K) :
    cube (∑ i, pderiv i ((X i + C (z i)) * p)) =
    (∑ i, face i 1 p) + ∑ i, z i * (face i 1 p - face i 0 p) := by
  rw [map_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [newton_leibniz, add_mul, map_add, map_add, face_X_mul, face_X_mul, apply_C_mul,
    apply_C_mul]
  ring

/-- First recurrence for the normalized moments on the cube and its faces. -/
theorem in_image (hs : ∀ i j, A i j = A j i) (z : ι → K)
    (hz : (2:K) • (A *ᵥ z) = b) (j : ℕ) :
    let q := quadratic A b c
    ((Fintype.card ι:K) + 2 * j) * cube (term q j) =
      (∑ i, face i 1 (term q j)) +
      (∑ i, z i * (face i 1 (term q j) - face i 0 (term q j))) +
      (2*c-z ⬝ᵥ b) * cube (previous q j) := by
  have h := cube_divergence (term (quadratic A b c) j) z
  rw [shifted_divergence A b c hs z hz, map_sub, apply_C_mul, apply_C_mul] at h
  exact sub_eq_iff_eq_add.mp h

/-- Second recurrence, with no invertibility or positivity assumptions. -/
theorem off_image (hs : ∀ i j, A i j = A j i) (z : ι → K)
    (hz : A *ᵥ z = 0) (hzb : z ⬝ᵥ b = 1) (j : ℕ) :
    let q := quadratic A b c
    cube (term q j) =
      ∑ i, z i * (face i 1 (term q (j+1)) - face i 0 (term q (j+1))) := by
  dsimp only
  rw [← kernel_divergence A b c hs z hz hzb j, map_sum]
  simp only [apply_C_mul, newton_leibniz]

omit [CharZero K] in
private theorem dual_coordinate (φ : (ι → K) →ₗ[K] K) (x : ι → K) :
    φ x = (fun i => φ (Pi.single i 1)) ⬝ᵥ x := by
  have hx : (∑ i, (x i) • (Pi.single i (1:K) : ι → K)) = x := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  conv_lhs => rw [← hx, map_sum]
  simp only [dotProduct, map_smul, smul_eq_mul]
  apply sum_congr rfl
  intro j hj
  rw [mul_comm]

/-- If the first linear system is insoluble, the second one always admits
a normalized kernel vector, even over fields admitting isotropic vectors. -/
theorem normalized_kernel (hs : ∀ i j, A i j = A j i)
    (h : ¬∃ z, (2:K) • (A *ᵥ z) = b) :
    ∃ z, A *ᵥ z = 0 ∧ z ⬝ᵥ b = 1 := by
  let M := LinearMap.range A.mulVecLin
  have hb : b ∉ M := by
    rintro ⟨x,hx⟩
    apply h
    refine ⟨(2:K)⁻¹ • x, ?_⟩
    change (2:K) • A.mulVecLin ((2:K)⁻¹ • x) = b
    rw [map_smul, hx, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]
  have hb' : M.mkQ b ≠ 0 := fun he => hb ((Submodule.Quotient.mk_eq_zero M).mp he)
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K hb'
  let φ := f.comp M.mkQ
  let z : ι → K := fun i => φ (Pi.single i 1)
  have hp (x : ι → K) : φ x = z ⬝ᵥ x := dual_coordinate _ _
  refine ⟨z, ?_, (hp b).symm.trans hf⟩
  ext i
  have hcol : A.col i ∈ M := ⟨Pi.single i 1, Matrix.mulVec_single_one A i⟩
  have hz : z ⬝ᵥ A.col i = 0 := by
    rw [← hp, show φ (A.col i) = f (M.mkQ (A.col i)) by rfl,
      show M.mkQ (A.col i) = 0 from (Submodule.Quotient.mk_eq_zero M).mpr hcol, map_zero]
  change A i ⬝ᵥ z = 0
  rw [dotProduct_comm, ← hz]
  apply sum_congr rfl
  intro j hj
  simp [Matrix.col_apply, hs i j]

open MeasureTheory

section ComplexIntegrals

/-- The elementary one-dimensional integral, expressed in the coefficient field. -/
theorem integral_pow_unit (n : ℕ) :
    (∫ x in Set.Icc (0 : ℝ) 1, (x:ℂ)^n) = beta n := by
  simp_rw [← Complex.ofReal_pow]
  rw [integral_complex_ofReal, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1), integral_pow]
  simp [beta]

omit [DecidableEq ι] in
theorem integral_prod_pow (d : ι → ℕ) :
    (∫ x in Set.Icc (0 : ι → ℝ) 1, ∏ i, (x i : ℂ) ^ d i) = ∏ i, beta (d i) := by
  rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  refine (integral_fintype_prod_eq_prod (E := fun _ : ι => ℝ) (fun i x => (x:ℂ)^d i)
      (μ := fun _ => volume.restrict (Set.Icc (0:ℝ) 1))).trans ?_
  apply prod_congr rfl
  intro i _
  exact integral_pow_unit (d i)

omit [DecidableEq ι] in
private theorem poly_integrable (p : MvPolynomial ι ℂ) :
    IntegrableOn (fun x : ι → ℝ => eval (fun i => (x i:ℂ)) p)
      (Set.Icc (0:ι → ℝ) 1) := by
  have hc : Continuous (fun x : ι → ℝ => fun i => (x i:ℂ)) :=
    continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  exact ((continuous_eval p).comp hc).integrableOn_Icc

omit [DecidableEq ι] in
/-- The algebraic functional agrees with the actual Lebesgue integral on [0,1]^ι. -/
theorem cube_eq_integral (p : MvPolynomial ι ℂ) :
    cube p = ∫ x in Set.Icc (0:ι → ℝ) 1, eval (fun i => (x i:ℂ)) p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [cube_monomial]
    have he (x : ι → ℝ) : eval (fun i => (x i:ℂ)) (monomial d a) =
        a * ∏ i, (x i:ℂ)^d i := by
      rw [eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp_rw [he]
    erw [integral_const_mul, integral_prod_pow]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    exact (integral_add (poly_integrable p) (poly_integrable q)).symm

end ComplexIntegrals

section LowerDimension

/-- Substitute t for coordinate i and remove that variable from the indexing type. -/
def restrictFace (i : ι) (t : K) :
    MvPolynomial ι K →ₐ[K] MvPolynomial {j // j ≠ i} K :=
  MvPolynomial.aeval fun j => if h : j = i then C t else X ⟨j,h⟩

omit [CharZero K] in
theorem restrict_monomial (i : ι) (t : K) (d : ι →₀ ℕ) (a : K) :
    restrictFace i t (monomial d a) =
      monomial (Finsupp.equivFunOnFinite.symm (fun j : {j // j ≠ i} => d j.1)) (a * t ^ d i) := by
  have hpred (j : ι) : j ∈ univ.erase i ↔ j ≠ i := by simp
  rw [restrictFace, aeval_monomial, Finsupp.prod_fintype _ _ (fun j => pow_zero _),
    ← mul_prod_erase _ _ (mem_univ i),
    prod_subtype (F := inferInstanceAs (Fintype {j : ι // j ≠ i})) _ hpred, monomial_eq,
    Finsupp.prod_fintype _ _ (fun j => pow_zero _)]
  rw [dif_pos rfl, algebraMap_eq, map_mul, map_pow, mul_assoc]
  congr 1
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [dif_neg j.2]
  rfl

omit [CharZero K] in
theorem face_eq_cube (i : ι) (t : K) (p : MvPolynomial ι K) :
    face i t p = cube (restrictFace i t p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
    have hpred (j : ι) : j ∈ univ.erase i ↔ j ≠ i := by simp
    rw [restrict_monomial, cube_monomial, face_monomial,
      prod_subtype (F := inferInstanceAs (Fintype {j : ι // j ≠ i})) _ hpred, mul_assoc]
    rfl
  | add p q hp hq => simp only [map_add, hp, hq]

omit [Fintype ι] [CharZero K] in
theorem eval_restrictFace (i : ι) (t : K) (p : MvPolynomial ι K)
    (x : {j // j ≠ i} → K) :
    eval x (restrictFace i t p) = eval (fun j => if h : j = i then t else x ⟨j,h⟩) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [restrictFace, algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, hp, eval_X]
    unfold restrictFace
    rw [aeval_X]
    by_cases h : j = i
    · simp only [dif_pos h, eval_C]
    · simp only [dif_neg h, eval_X]

/-- An actual integral in one fewer variable, with the prescribed value t
at the omitted coordinate. This also covers zero-dimensional faces. -/
theorem face_eq_integral (i : ι) (t : ℂ) (p : MvPolynomial ι ℂ) :
    face i t p = ∫ x in Set.Icc (0:{j // j ≠ i} → ℝ) 1,
      eval (fun j => if h : j = i then t else (x ⟨j,h⟩:ℂ)) p := by
  rw [face_eq_cube, cube_eq_integral]
  simp only [eval_restrictFace]

end LowerDimension

section QuadraticFaces

/-- Indices of free variables once the i-th coordinate is fixed. -/
abbrev Rest (i : ι) := {j // j ≠ i}

omit [Fintype ι] [CharZero K] in
@[simp] theorem restrict_C (i : ι) (t a : K) :
    restrictFace i t (C a) = C a := by
  simp [restrictFace, algebraMap_eq]

omit [Fintype ι] [CharZero K] in
@[simp] theorem restrict_X_same (i : ι) (t : K) :
    restrictFace i t (X i) = C t := by simp [restrictFace]

omit [Fintype ι] [CharZero K] in
@[simp] theorem restrict_X_other (i : ι) (t : K) (j : Rest i) :
    restrictFace i t (X j.1) = X j := by simp [restrictFace, j.2]

omit [Fintype ι] [CharZero K] in
theorem restrict_term (i : ι) (t : K) (p : MvPolynomial ι K) (j : ℕ) :
    restrictFace i t (term p j) = term (restrictFace i t p) j := by simp [term]

private theorem split_sum {R : Type*} [AddCommMonoid R] (i : ι) (f : ι → R) :
    (∑ j, f j) = f i + ∑ j : Rest i, f j.1 := by
  rw [← add_sum_erase _ _ (mem_univ i), ← sum_subtype (F := inferInstanceAs (Fintype (Rest i)))
    (univ.erase i) (fun j => show j ∈ univ.erase i ↔ j ≠ i by simp) f]

omit [CharZero K] in
theorem restrict_lin (i : ι) (t : K) (u : ι → K) :
    restrictFace i t (lin u) =
      C (u i) * C t + ∑ j : Rest i, C (u j.1) * X j := by
  rw [lin, split_sum i]
  simp only [map_add, map_mul, map_sum, restrict_C, restrict_X_same, restrict_X_other]

/-- A principal submatrix. -/
def nextA (A : Matrix ι ι K) (i : ι) : Matrix (Rest i) (Rest i) K :=
  Matrix.of fun j k => A j.1 k.1

/-- Linear terms after fixing coordinate i to t. -/
def nextB (A : Matrix ι ι K) (b : ι → K) (i : ι) (t : K) : Rest i → K :=
  fun j => b j.1 + t * (A i j.1 + A j.1 i)

/-- Constant term after fixing coordinate i to t. -/
def nextC (A : Matrix ι ι K) (b : ι → K) (c : K) (i : ι) (t : K) : K :=
  t ^ 2 * A i i + t * b i + c

omit [Fintype ι] [DecidableEq ι] [Field K] [CharZero K] in
theorem nextA_symmetric (hs : ∀ i j, A i j = A j i) (i : ι) :
    ∀ j k, nextA A i j k = nextA A i k j := fun j k => hs j.1 k.1

omit [CharZero K] in
theorem restrict_quadratic (i : ι) (t : K) :
    restrictFace i t (quadratic A b c) =
      quadratic (nextA A i) (nextB A b i t) (nextC A b c i t) := by
  rw [quadratic, split_sum i]
  simp only [map_add, map_mul, map_sum, restrict_C, restrict_X_same, restrict_X_other,
    restrict_lin]
  simp only [map_add, map_mul, quadratic, nextA, nextB, nextC, Matrix.of_apply, lin, map_pow,
    mul_add, add_mul, sum_add_distrib, mul_sum]
  have hm (j : Rest i) : X j * (C (A j.1 i) * C t) = C t * C (A j.1 i) * X j := by ring
  simp_rw [hm]
  ring_nf

omit [CharZero K] in
theorem face_moment (i : ι) (t : K) (j : ℕ) :
    face i t (term (quadratic A b c) j) =
      cube (term (quadratic (nextA A i) (nextB A b i t) (nextC A b c i t)) j) := by
  rw [face_eq_cube, restrict_term, restrict_quadratic]

omit [DecidableEq ι] [CharZero K] in
theorem vertex [IsEmpty ι] (j : ℕ) :
    cube (term (quadratic A b c) j) = c ^ j / (j.factorial : K) := by
  have hc (s : K) : cube (C s : MvPolynomial ι K) = s := by
    change cube (monomial 0 s : MvPolynomial ι K) = s
    rw [cube_monomial]
    simp
  simp only [term, quadratic, lin, sum_of_isEmpty, zero_add, ← map_pow, ← map_mul, hc]
  rw [div_eq_mul_inv, mul_comm]

end QuadraticFaces

/-! ## A recursion with strict dimension decrease -/

section Recursive

/-- Triangular forward substitution. -/
def forward (d : ℕ) (e : K) (source : ℕ → K) : ℕ → K
  | 0 => source 0 / d
  | j+1 => (source (j+1) + e * forward d e source j) / ((d:K) + 2 * (↑(j+1:ℕ) : K))

/-- Right hand side in the image branch before adding the previous term. -/
def source (z : ι → K) (F : ι → K → ℕ → K) (j : ℕ) : K :=
  (∑ i, F i 1 j) + ∑ i, z i * (F i 1 j - F i 0 j)

/-- Sequence of moments on the face indexed by i,t. -/
def child (i : ι) (t : K) : ℕ → K :=
  fun j => cube (term (quadratic (nextA A i) (nextB A b i t) (nextC A b c i t)) j)

omit [Fintype ι] [DecidableEq ι] in
private theorem den_ne_zero {d : ℕ} (hd : 0 < d) (j : ℕ) :
    (d:K) + 2 * j ≠ 0 := by exact_mod_cast (show d + 2*j ≠ 0 by omega)

theorem solved_in_image [Nonempty ι] (hs : ∀ i j, A i j = A j i) (z : ι → K)
    (hz : (2:K) • (A *ᵥ z) = b) (j : ℕ) :
    forward (Fintype.card ι) (2*c - z ⬝ᵥ b) (source z (child A b c)) j =
      cube (term (quadratic A b c) j) := by
  induction j with
  | zero =>
    rw [forward, div_eq_iff (Nat.cast_ne_zero.mpr (Fintype.card_pos.ne' : Fintype.card ι ≠ 0)),
      mul_comm]
    have h := in_image A b c hs z hz 0
    simp only [Nat.cast_zero, mul_zero, add_zero, previous, map_zero, face_moment] at h
    exact h.symm
  | succ j ih =>
    rw [forward, ih, div_eq_iff (den_ne_zero Fintype.card_pos (j+1)), mul_comm (cube _)]
    have h := in_image A b c hs z hz (j+1)
    simp only [previous, face_moment] at h
    exact h.symm

open scoped Classical in
/-- One reduction step, using only evaluations on faces in one lower dimension. -/
def step (hs : ∀ i j, A i j = A j i) (F : ι → K → ℕ → K) : ℕ → K :=
  if h : ∃ z, (2:K) • (A *ᵥ z) = b then
    let z := h.choose
    forward (Fintype.card ι) (2*c - z ⬝ᵥ b) (source z F)
  else
    let v := (normalized_kernel A b hs h).choose
    fun j => ∑ i, v i * (F i 1 (j+1) - F i 0 (j+1))

theorem step_child [Nonempty ι] (hs : ∀ i j, A i j = A j i) (j : ℕ) :
    step A b c hs (child A b c) j = cube (term (quadratic A b c) j) := by
  unfold step
  split
  · rename_i h
    exact solved_in_image A b c hs h.choose h.choose_spec j
  · rename_i h
    obtain ⟨hk, hb⟩ := (normalized_kernel A b hs h).choose_spec
    have he := off_image A b c hs _ hk hb j
    simp only [face_moment] at he
    exact he.symm

/-- All moments up to order j use child orders at most j+1. -/
theorem step_congr (hs : ∀ i j, A i j = A j i) (F G : ι → K → ℕ → K) (j : ℕ)
    (h : ∀ i t k, k ≤ j+1 → F i t k = G i t k) :
    step A b c hs F j = step A b c hs G j := by
  unfold step
  split
  · rename_i e
    let z := e.choose
    suffices ∀ k ≤ j, forward (Fintype.card ι) (2*c - z ⬝ᵥ b) (source z F) k =
        forward (Fintype.card ι) (2*c - z ⬝ᵥ b) (source z G) k from this j le_rfl
    intro k hk
    induction k with
    | zero =>
      rw [forward, forward]
      simp only [source, h _ _ _ (Nat.zero_le _)]
    | succ k ih =>
      rw [forward, forward, ih (by omega)]
      simp only [source, h _ _ (k+1) (by omega)]
  · simp only [h _ _ (j+1) le_rfl]

/-- The formal recurrence with a fuel argument. No integrals occur in this
definition. It uses an arbitrary witness of the chosen linear system. -/
def solve (fuel : ℕ) {σ : Type*} [Fintype σ] [DecidableEq σ]
    (Q : Matrix σ σ K) (u : σ → K) (r : K) (hs : ∀ i j, Q i j = Q j i) : ℕ → K :=
  match fuel with
  | 0 => fun j => r ^ j / (j.factorial : K)
  | n+1 =>
    if Fintype.card σ = 0 then fun j => r ^ j / (j.factorial : K)
    else step Q u r hs (fun i t =>
      solve n (nextA Q i) (nextB Q u i t) (nextC Q u r i t) (nextA_symmetric Q hs i))

theorem solve_correct (n : ℕ) {σ : Type*} [Fintype σ] [DecidableEq σ]
    (Q : Matrix σ σ K) (u : σ → K) (r : K) (hs : ∀ i j, Q i j = Q j i)
    (hd : Fintype.card σ ≤ n) (j : ℕ) :
    solve n Q u r hs j = cube (term (quadratic Q u r) j) := by
  induction n generalizing σ r j with
  | zero =>
    haveI : IsEmpty σ := Fintype.card_eq_zero_iff.mp (by omega)
    rw [solve, vertex]
  | succ n ih =>
    rw [solve]
    by_cases hσ : Fintype.card σ = 0
    · haveI : IsEmpty σ := Fintype.card_eq_zero_iff.mp hσ
      rw [if_pos hσ, vertex]
    · haveI : Nonempty σ := Fintype.card_pos_iff.mp (by omega)
      rw [if_neg hσ, ← step_child Q u r hs]
      apply step_congr
      intro i t l _
      have hlt : Fintype.card (Rest i) < Fintype.card σ :=
        Fintype.card_subtype_lt (p := fun j => j ≠ i) (x := i) (not_not.mpr rfl)
      exact ih _ _ _ _ (by omega) l

end Recursive

section Taylor

/-- Evaluate the truncated Taylor integral by a sum of recursively computed moments. -/
def integrateTaylor (hs : ∀ i j, A i j = A j i) (N : ℕ) : K :=
  ∑ j ∈ range (N+1), solve (Fintype.card ι) A b c hs j

theorem integrateTaylor_formula (hs : ∀ i j, A i j = A j i) (N : ℕ) :
    integrateTaylor A b c hs N =
      cube (∑ j ∈ range (N+1), term (quadratic A b c) j) := by
  rw [integrateTaylor, map_sum]
  exact sum_congr rfl fun j _ => solve_correct _ _ _ _ _ le_rfl j

omit [DecidableEq ι] [CharZero K] in
theorem eval_quadratic (x : ι → K) :
    eval x (quadratic A b c) = x ⬝ᵥ A *ᵥ x + b ⬝ᵥ x + c := by
  simp only [quadratic, lin, map_sum, map_mul, map_add, eval_X, eval_C, dotProduct, mulVec]

omit [Fintype ι] [DecidableEq ι] [CharZero K] in
theorem eval_term (x : ι → K) (p : MvPolynomial ι K) (j : ℕ) :
    eval x (term p j) = eval x p ^ j / (j.factorial : K) := by
  rw [term, map_mul, eval_C, map_pow, div_eq_mul_inv, mul_comm]

/-- The entire formal recursion computes the actual complex Taylor integral.
Coordinates are real and no Hermitian conjugation enters the quadratic. -/
theorem integrateTaylor_eq_integral (Q : Matrix ι ι ℂ) (u : ι → ℂ) (r : ℂ)
    (hs : ∀ i j, Q i j = Q j i) (N : ℕ) :
    integrateTaylor Q u r hs N =
      ∫ x in Set.Icc (0:ι → ℝ) 1,
        let z := fun i => (x i:ℂ)
        ∑ j ∈ range (N+1), (z ⬝ᵥ Q *ᵥ z + u ⬝ᵥ z + r)^j / (j.factorial:ℂ) := by
  rw [integrateTaylor_formula, cube_eq_integral]
  simp only [map_sum, eval_term, eval_quadratic]

end Taylor

/-! ## An exact common denominator

The coefficient ring can be any subring of the characteristic zero field.
Bounding each exponent individually suffices because the monomial integral
over a cube is a product of reciprocals.
-/

section Denominator

/-- A sum of monomials with coefficients in R and individual degrees ≤ n. -/
inductive Bounded (R : Subring K) (n : ℕ) : MvPolynomial ι K → Prop
  | mono (d : ι →₀ ℕ) (a : K) (hd : ∀ i, d i ≤ n) (ha : a ∈ R) :
      Bounded R n (monomial d a)
  | add {p q} (hp : Bounded R n p) (hq : Bounded R n q) : Bounded R n (p+q)

variable {R : Subring K} {m n : ℕ} {p q : MvPolynomial ι K}

omit [Fintype ι] [DecidableEq ι] [CharZero K] in
theorem Bounded.const {a : K} (ha : a ∈ R) : Bounded R n (C a : MvPolynomial ι K) :=
  .mono 0 a (fun _ => Nat.zero_le _) ha

omit [Fintype ι] [DecidableEq ι] [CharZero K] in
theorem Bounded.variable (i : ι) : Bounded R 1 (X i) := by
  apply Bounded.mono _ _ _ R.one_mem
  intro j
  by_cases h : i = j
  · simp [h]
  · simp [Finsupp.single_eq_of_ne (Ne.symm h)]

omit [Fintype ι] [DecidableEq ι] [CharZero K] in
theorem Bounded.mono_degree (hmn : m ≤ n) (hp : Bounded R m p) : Bounded R n p := by
  induction hp with
  | mono d a hd ha => exact .mono _ _ (fun i => (hd i).trans hmn) ha
  | add _ _ ih₁ ih₂ => exact .add ih₁ ih₂

omit [Fintype ι] [DecidableEq ι] [CharZero K] in
theorem Bounded.sum {α : Type*} (s : Finset α) (f : α → MvPolynomial ι K)
    (hf : ∀ i ∈ s, Bounded R n (f i)) : Bounded R n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, ← map_zero (C (σ := ι) (R := K))]
    exact .const R.zero_mem
  | @insert i s h ih =>
    rw [sum_insert h]
    exact .add (hf i (mem_insert_self _ _)) (ih fun j hj => hf j (mem_insert_of_mem hj))

omit [Fintype ι] [DecidableEq ι] [CharZero K] in
theorem Bounded.mul (hp : Bounded R m p) (hq : Bounded R n q) : Bounded R (m+n) (p*q) := by
  induction hp with
  | mono d a hd ha =>
    induction hq with
    | mono e b he hb =>
      rw [monomial_mul]
      exact .mono _ _ (fun i => Nat.add_le_add (hd i) (he i)) (R.mul_mem ha hb)
    | add _ _ ih₁ ih₂ =>
      rw [mul_add]
      exact .add ih₁ ih₂
  | add _ _ ih₁ ih₂ =>
    rw [add_mul]
    exact .add ih₁ ih₂

omit [Fintype ι] [DecidableEq ι] [CharZero K] in
theorem Bounded.pow (hp : Bounded R m p) (j : ℕ) : Bounded R (m*j) (p^j) := by
  induction j with
  | zero =>
    rw [pow_zero, ← map_one (C (σ := ι) (R := K))]
    exact .const R.one_mem
  | succ j ih =>
    rw [Nat.mul_succ, pow_succ]
    exact .mul ih hp

omit [DecidableEq ι] [CharZero K] in
theorem bounded_scaled_lin (d : K) (hb : ∀ i, d*b i ∈ R) :
    Bounded R 1 (C d * lin b) := by
  simp only [lin, mul_sum, ← mul_assoc, ← map_mul]
  exact .sum _ _ fun i _ => .mul (.const (n := 0) (hb i)) (.variable i)

omit [DecidableEq ι] [CharZero K] in
theorem bounded_scaled_quadratic (d : K) (hA : ∀ i j, d*A i j ∈ R)
    (hb : ∀ i, d*b i ∈ R) (hc : d*c ∈ R) :
    Bounded R 2 (C d * quadratic A b c) := by
  rw [quadratic, mul_add, mul_add, mul_sum, ← map_mul]
  apply Bounded.add _ (.const hc)
  apply Bounded.add _ (.mono_degree (by decide : 1 ≤ 2) (bounded_scaled_lin b d hb))
  apply Bounded.sum
  intro i hi
  rw [mul_left_comm]
  exact .mul (.variable i) (bounded_scaled_lin (A i) d (hA i))

omit [CharZero K] in
theorem scaled_inv (R : Subring K) (m n : ℕ) (hmn : m ∣ n) (hm : (m:K) ≠ 0) :
    (n:K) * (m:K)⁻¹ ∈ R := by
  obtain ⟨k, rfl⟩ := hmn
  rw [Nat.cast_mul, mul_comm (m:K), mul_assoc, mul_inv_cancel₀ hm, mul_one]
  exact natCast_mem R k

omit [DecidableEq ι] in
theorem Bounded.clear (hp : Bounded R m p) (hmn : m < n) :
    (n.factorial:K)^(Fintype.card ι) * cube p ∈ R := by
  induction hp with
  | mono d a hd ha =>
    rw [cube_monomial, mul_left_comm, ← Finset.card_univ, ← prod_const,
      ← Finset.prod_mul_distrib]
    apply R.mul_mem ha
    apply R.prod_mem
    intro i _
    rw [beta, ← Nat.cast_succ]
    exact scaled_inv R (d i + 1) n.factorial
      (Nat.dvd_factorial (by omega) (Nat.succ_le_of_lt ((hd i).trans_lt hmn)))
      (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  | add _ _ ih₁ ih₂ =>
    rw [map_add, mul_add]
    exact R.add_mem ih₁ ih₂

/-- The common denominator for a Taylor integral in s variables. -/
def denominator (s d N : ℕ) : ℕ :=
  d^N * N.factorial * (2*N+1).factorial ^ s

omit [DecidableEq ι] in
theorem denominator_term (d N j : ℕ) (hp : Bounded R 2 (C (d:K) * p)) (hj : j ≤ N) :
    (denominator (Fintype.card ι) d N:K) * cube (term p j) ∈ R := by
  have clear := (hp.pow j).clear (show 2*j < 2*N+1 by omega)
  have hfac := scaled_inv R j.factorial N.factorial (Nat.factorial_dvd_factorial hj)
      (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')
  have h := R.mul_mem (R.mul_mem (R.pow_mem (natCast_mem R d) (N-j)) hfac) clear
  rw [mul_pow, ← map_pow, apply_C_mul] at h
  rw [denominator, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    term, apply_C_mul]
  rw [show (d:K)^N = (d:K)^(N-j) * (d:K)^j from
    by rw [← pow_add, Nat.sub_add_cancel hj]]
  convert h using 1
  ring

/-- A common denominator d for the polynomial coefficients gives a
denominator d^N N! ((2N+1)!)^s for the integral of its Taylor polynomial. -/
theorem denominator_integrateTaylor (R : Subring K) (hs : ∀ i j, A i j = A j i)
    (d N : ℕ) (hp : Bounded R 2 (C (d:K) * quadratic A b c)) :
    (denominator (Fintype.card ι) d N : K) * integrateTaylor A b c hs N ∈ R := by
  rw [integrateTaylor_formula, map_sum, mul_sum]
  apply R.sum_mem
  intro j hj
  exact denominator_term d N j hp (Nat.le_of_lt_succ (mem_range.mp hj))

theorem denominator_integrateTaylor_of_entries (R : Subring K)
    (hs : ∀ i j, A i j = A j i) (d N : ℕ) (hA : ∀ i j, (d:K)*A i j ∈ R)
    (hb : ∀ i, (d:K)*b i ∈ R) (hc : (d:K)*c ∈ R) :
    (denominator (Fintype.card ι) d N : K) * integrateTaylor A b c hs N ∈ R :=
  denominator_integrateTaylor A b c R hs d N
    (bounded_scaled_quadratic A b c d hA hb hc)

omit [Fintype ι] [CharZero K] in
theorem Bounded.support_le (hp : Bounded R m p) {e : ι →₀ ℕ} (he : e ∈ p.support) :
    ∀ i, e i ≤ m := by
  induction hp with
  | mono d a hd ha =>
    have h : e = d := mem_singleton.mp (support_monomial_subset he)
    exact h.symm ▸ hd
  | add _ _ ih₁ ih₂ =>
    rcases mem_union.mp (support_add he) with h|h
    · exact ih₁ h
    · exact ih₂ h

omit [Fintype ι] [CharZero K] in
theorem Bounded.change_ring {S : Subring K} (hp : Bounded R m p)
    (h : ∀ e, p.coeff e ∈ S) : Bounded S m p := by
  rw [p.as_sum]
  exact .sum _ _ fun e he => .mono _ _ (hp.support_le he) (h e)

/-- The denominator need only clear actual polynomial coefficients.
Mixed terms can combine entries of the symmetric matrix. -/
theorem denominator_of_coeff (R : Subring K) (hs : ∀ i j, A i j = A j i) (d N : ℕ)
    (h : ∀ e, (d:K) * (quadratic A b c).coeff e ∈ R) :
    (denominator (Fintype.card ι) d N : K) * integrateTaylor A b c hs N ∈ R := by
  apply denominator_integrateTaylor A b c R hs d N
  have hb := bounded_scaled_quadratic A b c (R := ⊤) (d:K)
    (fun _ _ => trivial) (fun _ => trivial) trivial
  apply hb.change_ring
  simpa only [coeff_C_mul] using h

/-- Gaussian-integer specialization of the denominator formula. -/
theorem gaussian_denominator (Q : Matrix ι ι ℂ) (u : ι → ℂ) (r : ℂ)
    (hs : ∀ i j, Q i j = Q j i) (d N : ℕ)
    (h : ∀ e, (d:ℂ) * (quadratic Q u r).coeff e ∈ GaussianInt.toComplex.range) :
    ∃ a b : ℤ, (denominator (Fintype.card ι) d N : ℂ) * integrateTaylor Q u r hs N =
      (a:ℂ) + (b:ℂ) * Complex.I := by
  obtain ⟨z, hz⟩ := denominator_of_coeff Q u r GaussianInt.toComplex.range hs d N h
  exact ⟨z.re, z.im, hz.symm.trans (GaussianInt.toComplex_def z)⟩

end Denominator

/-! ## Explicit finite edge matrices

The bound N is the largest order required at the current face. In one step
the child vector only needs orders through N+1. Each edge matrix has N+1
rows and N+2 columns. -/

section Edges

/-- Column k of the triangular solution operator. -/
def forwardEntry (d : ℕ) (e : K) (j k : ℕ) : K :=
  forward d e (fun n => if n = k then 1 else 0) j

omit [CharZero K] in
theorem forward_eq_sum (d : ℕ) (e : K) (w : ℕ → K) {N j : ℕ} (hj : j < N) :
    forward d e w j = ∑ k ∈ range N, forwardEntry d e j k * w k := by
  unfold forwardEntry
  induction j with
  | zero =>
    simp only [forward, div_mul_eq_mul_div, ite_mul, one_mul, zero_mul, ← sum_div,
      Finset.sum_ite_eq, mem_range, if_pos hj]
  | succ j ih =>
    simp only [forward, div_mul_eq_mul_div, add_mul, ite_mul, one_mul, zero_mul,
      ← sum_div, sum_add_distrib, Finset.sum_ite_eq, mem_range, if_pos hj,
      mul_assoc, ← mul_sum, ih (by omega)]

/-- A facet is indexed by its fixed coordinate and its endpoint. -/
def endpoint (upper : Bool) : K := if upper then 1 else 0

open scoped Classical in
/-- The entry at row j and column k for a single child. -/
def edgeEntry (hs : ∀ i j, A i j = A j i) (i : ι) (upper : Bool) (j k : ℕ) : K :=
  if h : ∃ z, (2:K) • (A *ᵥ z) = b then
    let z := h.choose
    forwardEntry (Fintype.card ι) (2*c - z ⬝ᵥ b) j k *
      (if upper then 1 + z i else -z i)
  else
    let v := (normalized_kernel A b hs h).choose
    if j + 1 = k then (if upper then v i else -v i) else 0

theorem step_eq_sum (hs : ∀ i j, A i j = A j i) (F : ι → K → ℕ → K)
    {N j : ℕ} (hj : j ≤ N) :
    step A b c hs F j = ∑ i, ∑ t : Bool, ∑ k ∈ range (N+2),
      edgeEntry A b c hs i t j k * F i (endpoint t) k := by
  unfold step
  split
  · rename_i h
    simp only [edgeEntry, dif_pos h, Fintype.sum_bool, endpoint, Bool.false_eq_true,
      ↓reduceIte]
    rw [forward_eq_sum _ _ _ (show j < N+2 by omega)]
    simp only [source, mul_add, mul_sum, ← sum_add_distrib]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro k _
    ring
  · rename_i h
    have hlt : j+1 < N+2 := by omega
    simp only [edgeEntry, dif_neg h, Fintype.sum_bool, endpoint, Bool.false_eq_true,
      ↓reduceIte, ite_mul, zero_mul, Finset.sum_ite_eq, mem_range, if_pos hlt]
    apply sum_congr rfl
    intro i _
    ring

def edgeMatrix (hs : ∀ i j, A i j = A j i) (N : ℕ) (i : ι) (upper : Bool) :
    Matrix (Fin (N+1)) (Fin (N+2)) K :=
  Matrix.of fun j k => edgeEntry A b c hs i upper j.val k.val

/-- The finite matrix relation, valid for arbitrary prescribed child data. -/
theorem step_eq_matrix (hs : ∀ i j, A i j = A j i) (F : ι → K → ℕ → K) (N : ℕ) :
    (fun j : Fin (N+1) => step A b c hs F j.val) =
      ∑ i, ∑ t : Bool, edgeMatrix A b c hs N i t *ᵥ
        (fun k : Fin (N+2) => F i (endpoint t) k.val) := by
  funext j
  rw [step_eq_sum A b c hs F (Nat.le_of_lt_succ j.isLt)]
  simp only [Finset.sum_apply, mulVec, dotProduct, edgeMatrix, Matrix.of_apply]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro t _
  exact (Fin.sum_univ_eq_sum_range
    (fun k => edgeEntry A b c hs i t j.val k * F i (endpoint t) k) (N+2)).symm

/-- Application of the finite matrices to the actual child moments. -/
theorem moment_eq_matrix [Nonempty ι] (hs : ∀ i j, A i j = A j i) (N : ℕ) :
    (fun j : Fin (N+1) => cube (term (quadratic A b c) j.val)) =
      ∑ i, ∑ t : Bool, edgeMatrix A b c hs N i t *ᵥ
        (fun k : Fin (N+2) => child A b c i (endpoint t) k.val) := by
  rw [← step_eq_matrix]
  exact funext fun j => (step_child A b c hs j.val).symm

end Edges

/-! ## The finite set of faces and the midpoint identity

A fixed coordinate carries its endpoint, and an unfixed coordinate carries
none. We use the same labels regardless of the order in which coordinates
were fixed. This allows products along different paths to be collected by
the intermediate face. -/

section Graph

/-- A ternary state per coordinate. -/
abbrev State (ι : Type*) := ι → Option Bool

/-- Coordinates that are still free on a face. -/
abbrev Free (F : State ι) := {i // F i = none}

/-- Number of free coordinates. -/
def dim (F : State ι) : ℕ := Fintype.card (Free F)

/-- G is contained in F. -/
def extendsFace (F G : State ι) : Prop :=
  ∀ (i : ι) (t : Bool), F i = some t → G i = some t

/-- Fix one of the currently free coordinates. -/
def fixAt (F : State ι) (i : Free F) (t : Bool) : State ι :=
  Function.update F i.val (some t)

theorem card_faces : Fintype.card (State ι) = 3 ^ Fintype.card ι := by
  simp [State]

omit [Fintype ι] in
theorem extends_fixAt (F : State ι) (i : Free F) (t : Bool) :
    extendsFace F (fixAt F i t) := by
  intro j u h
  have hne : j ≠ i.val := by
    intro he
    rw [he, i.property] at h
    contradiction
  simpa only [fixAt, Function.update_of_ne hne] using h

omit [Fintype ι] in
theorem free_fixAt (F : State ι) (i : Free F) (t : Bool) (j : ι) :
    fixAt F i t j = none ↔ j ≠ i.val ∧ F j = none := by
  by_cases h : j = i.val
  · subst j
    simp [fixAt]
  · simp [h, fixAt, Function.update_of_ne]

/-- Forgetting the removed coordinate preserves the remaining index set. -/
def restEquiv (F : State ι) (i : Free F) (t : Bool) : Rest i ≃ Free (fixAt F i t) where
  toFun j := ⟨j.val.val, (free_fixAt F i t _).mpr
    ⟨fun h => j.property (Subtype.ext h), j.val.property⟩⟩
  invFun j := ⟨⟨j.val, ((free_fixAt F i t _).mp j.property).2⟩,
    fun h => ((free_fixAt F i t _).mp j.property).1 (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem dim_fixAt (F : State ι) (i : Free F) (t : Bool) :
    dim (fixAt F i t) + 1 = dim F := by
  rw [dim, ← Fintype.card_congr (restEquiv F i t)]
  have h := Fintype.card_subtype_compl (fun j : Free F => j = i)
  have hs : Fintype.card {j : Free F // j = i} = 1 := by simp
  rw [hs] at h
  change Fintype.card {j : Free F // ¬j = i} + 1 = Fintype.card (Free F)
  rw [h, Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨i⟩)]

omit [Fintype ι] [DecidableEq ι] in
theorem extendsFace.trans {F G H : State ι} (h₁ : extendsFace F G)
    (h₂ : extendsFace G H) : extendsFace F H :=
  fun i t h => h₂ _ _ (h₁ i t h)

omit [Fintype ι] [DecidableEq ι] in
theorem extendsFace.free {F G : State ι} (h : extendsFace F G) {i : ι}
    (hi : G i = none) : F i = none := by
  cases e : F i with
  | none => rfl
  | some t => rw [h i t e] at hi; contradiction

/-- Changeable positions of a comparable pair of faces. -/
abbrev Diff (F G : State ι) := {i : Free F // G i.val ≠ none}

omit [DecidableEq ι] in
theorem card_diff {F G : State ι} (h : extendsFace F G) :
    Fintype.card (Diff F G) = dim F - dim G := by
  let e : {i : Free F // G i.val = none} ≃ Free G :=
    { toFun := fun i => ⟨i.val.val, i.property⟩
      invFun := fun i => ⟨⟨i.val, h.free i.property⟩, i.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change Fintype.card {i : Free F // ¬ G i.val = none} = _
  rw [Fintype.card_subtype_compl (fun i : Free F => G i.val = none),
    Fintype.card_congr e]
  rfl

open scoped Classical in
/-- Faces occurring between a prescribed pair at a specified depth. -/
def middles (F G : State ι) (a : ℕ) : Finset (State ι) :=
  univ.filter fun H => extendsFace F H ∧ extendsFace H G ∧ dim H + a = dim F

theorem mem_middles {F G H : State ι} {a : ℕ} :
    H ∈ middles F G a ↔ extendsFace F H ∧ extendsFace H G ∧ dim H + a = dim F := by
  classical
  simp [middles]

/-- At most two choices per newly fixed coordinate, independently of depth. -/
theorem card_middles {F G : State ι} (h : extendsFace F G) (a : ℕ) :
    (middles F G a).card ≤ 2^(dim F - dim G) := by
  let encode (H : ↥(middles F G a)) (i : Diff F G) : Bool :=
    (H.val i.val.val).isSome
  have hinj : Function.Injective encode := by
    intro H L he
    have hH := mem_middles.mp H.property
    have hL := mem_middles.mp L.property
    apply Subtype.ext
    funext i
    cases hfi : F i with
    | some t => exact (hH.1 i t hfi).trans (hL.1 i t hfi).symm
    | none =>
      cases hgi : G i with
      | none => exact (hH.2.1.free hgi).trans (hL.2.1.free hgi).symm
      | some t =>
        have e := congrFun he ⟨⟨i,hfi⟩, by simp [hgi]⟩
        change (H.val i).isSome = (L.val i).isSome at e
        cases eH : H.val i <;> cases eL : L.val i <;> simp [eH,eL] at e ⊢
        exact Option.some.inj ((hH.2.1 _ _ eH).symm.trans (hL.2.1 _ _ eL))
  have he := Fintype.card_le_of_injective encode hinj
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, card_diff h] using he

end Graph

/-! ## Ordered sums of products of the edge matrices

The outer matrix is indexed by faces and its entries are themselves matrices.
The proofs work over an arbitrary semiring, including residue rings. -/

section Paths

variable {κ S : Type*} [Fintype κ] [DecidableEq κ] [Semiring S]

abbrev Transfer (ι κ S : Type*) := Matrix (State ι) (State ι) (Matrix κ κ S)

/-- Only edges to faces of codimension one can have a nonzero weight. -/
def Local (E : Transfer ι κ S) : Prop :=
  ∀ F G, E F G ≠ 0 → extendsFace F G ∧ dim G + 1 = dim F

variable {E : Transfer ι κ S}

theorem Local.power (h : Local E) (a : ℕ) (F G : State ι) (he : (E^a) F G ≠ 0) :
    extendsFace F G ∧ dim G + a = dim F := by
  induction a generalizing G with
  | zero =>
    rw [pow_zero, Matrix.one_apply] at he
    by_cases hfg : F = G
    · subst G
      exact ⟨fun _ _ x => x, rfl⟩
    · simp [hfg] at he
  | succ a ih =>
    rw [pow_succ, Matrix.mul_apply] at he
    obtain ⟨H, _, hH⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    have h1 := ih H (left_ne_zero_of_mul hH)
    have h2 := h H G (right_ne_zero_of_mul hH)
    exact ⟨h1.1.trans h2.1, by omega⟩

/-- An arbitrary split of the path length, allowing in particular the
floor-half split used to evaluate a single block by divide and conquer. -/
theorem Local.split (h : Local E) (a b : ℕ) (F G : State ι) :
    (E^(a+b)) F G = ∑ H ∈ middles F G a, (E^a) F H * (E^b) H G := by
  rw [pow_add, Matrix.mul_apply]
  symm
  apply sum_subset (subset_univ _)
  intro H _ hH
  by_contra hn
  have h1 := h.power a F H (left_ne_zero_of_mul hn)
  have h2 := h.power b H G (right_ne_zero_of_mul hn)
  exact hH (mem_middles.mpr ⟨h1.1,h2.1,h1.2⟩)

theorem Local.half (h : Local E) (a : ℕ) (F G : State ι) :
    (E^a) F G = ∑ H ∈ middles F G (a/2), (E^(a/2)) F H * (E^(a-a/2)) H G := by
  simpa only [Nat.add_sub_of_le (show a/2 ≤ a by omega)] using h.split (a/2) (a-a/2) F G

/-- Any system of local face recurrences is solved by all ordered path
products, with no commutation of the factors. -/
theorem Local.apply_power (h : Local E) (V : State ι → κ → S)
    (hV : ∀ F, 0 < dim F → V F = ∑ G, E F G *ᵥ V G)
    (a : ℕ) (F : State ι) (ha : a ≤ dim F) :
    V F = ∑ G, (E^a) F G *ᵥ V G := by
  induction a with
  | zero =>
    rw [pow_zero, Finset.sum_eq_single F]
    · rw [Matrix.one_apply_eq, Matrix.one_mulVec]
    · intro G _ hne
      simp [Ne.symm hne]
    · simp
  | succ a ih =>
    rw [ih (by omega), pow_succ]
    simp only [Matrix.mul_apply, Matrix.sum_mulVec, ← Matrix.mulVec_mulVec]
    rw [sum_comm (f := fun G H => (E^a) F H *ᵥ E H G *ᵥ V G)]
    apply sum_congr rfl
    intro H _
    by_cases he : (E^a) F H = 0
    · simp [he]
    · have hd := (h.power a F H he).2
      rw [← Matrix.mulVec_sum, ← hV H (by omega)]

/-- After dim F steps only vertices contribute. -/
theorem Local.terminal (h : Local E) (V : State ι → κ → S)
    (hV : ∀ F, 0 < dim F → V F = ∑ G, E F G *ᵥ V G) (F : State ι) :
    V F = ∑ G ∈ univ.filter (fun G => dim G = 0), (E^dim F) F G *ᵥ V G := by
  rw [h.apply_power V hV (dim F) F le_rfl]
  symm
  apply sum_subset (subset_univ _)
  intro G _ hG
  have he : (E^dim F) F G = 0 := by
    by_contra hn
    have hd := (h.power _ F G hn).2
    exact hG (mem_filter.mpr ⟨mem_univ _, by omega⟩)
  rw [he, Matrix.zero_mulVec]

/-- A common scale on every edge and on every vertex yields a single power
of that scale on the entire path sum. -/
theorem scaled_paths {R : Type*} [CommSemiring R] (r : R) {M : Transfer ι κ R}
    (h : Local M) (V : State ι → κ → R)
    (hV : ∀ F, 0 < dim F → V F = ∑ G, M F G *ᵥ V G) (F : State ι) :
    (∑ G ∈ univ.filter (fun G => dim G = 0), ((r • M)^dim F) F G *ᵥ (r • V G)) =
      r^(dim F+1) • V F := by
  rw [h.terminal V hV F, pow_succ', Finset.smul_sum, smul_pow]
  simp only [Matrix.smul_apply, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul]

end Paths

/-! ## Canonical restriction, independent of the path to a face -/

section Canonical

/-- Value of the fixed coordinate, with a zero placeholder for free positions. -/
def fixedValue (F : State ι) (i : ι) : K :=
  endpoint ((F i).getD false)

/-- Restriction to a face, viewed as a polynomial in its own free coordinates. -/
def slice (F : State ι) : MvPolynomial ι K →ₐ[K] MvPolynomial (Free F) K :=
  MvPolynomial.aeval fun i => if h : F i = none then X ⟨i,h⟩ else C (fixedValue F i)

omit [CharZero K] [DecidableEq ι] in
theorem cube_rename {κ : Type*} [Fintype κ] (e : ι ≃ κ) (p : MvPolynomial ι K) :
    cube (rename e p) = cube p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [rename_monomial, cube_monomial, cube_monomial]
    congr 1
    symm
    apply Fintype.prod_equiv e
    intro i
    rw [Finsupp.mapDomain_apply_of_injective e.injective]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]

omit [CharZero K] [Fintype ι] in
theorem slice_fixAt (F : State ι) (i : Free F) (t : Bool) (p : MvPolynomial ι K) :
    slice (fixAt F i t) p =
      rename (restEquiv F i t) (restrictFace i (endpoint t) (slice F p)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [slice, restrictFace, algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j ih =>
    simp only [map_mul, ih]
    congr 1
    simp only [slice, aeval_X]
    by_cases hj : j = i.val
    · subst j
      rw [dif_neg (by simp [fixAt]), dif_pos i.property]
      simp [fixedValue, fixAt, restrictFace]
      exact (rename_C _ _).symm
    · by_cases hf : F j = none
      · rw [dif_pos ((free_fixAt _ _ _ _).mpr ⟨hj,hf⟩), dif_pos hf]
        have hji : (⟨j,hf⟩ : Free F) ≠ i := fun h => hj (congrArg Subtype.val h)
        rw [restrictFace, aeval_X, dif_neg hji, rename_X]
        rfl
      · rw [dif_neg (by simp [free_fixAt, hf]), dif_neg hf]
        simp [fixedValue, fixAt, Function.update_of_ne hj, restrictFace, algebraMap_eq]
        exact (rename_C _ _).symm

omit [CharZero K] in
theorem cube_slice_child (F : State ι) (i : Free F) (t : Bool) (p : MvPolynomial ι K) :
    cube (slice (fixAt F i t) p) = face i (endpoint t) (slice F p) := by
  rw [slice_fixAt, cube_rename, face_eq_cube]

abbrev Fixed (F : State ι) := {i // ¬ F i = none}

/-- Fixed part of a linear polynomial. -/
def fixedPart (F : State ι) (u : ι → K) : K :=
  ∑ i : Fixed F, u i.val * fixedValue F i.val

def sliceA (F : State ι) : Matrix (Free F) (Free F) K :=
  Matrix.of fun i j => A i.val j.val

def sliceB (F : State ι) : Free F → K :=
  fun j => b j.val + fixedPart F (A j.val) +
    ∑ i : Fixed F, fixedValue F i.val * A i.val j.val

def sliceC (F : State ι) : K :=
  c + fixedPart F b + ∑ i : Fixed F, fixedValue F i.val * fixedPart F (A i.val)

omit [Fintype ι] [DecidableEq ι] [Field K] [CharZero K] in
theorem sliceA_symmetric (hs : ∀ i j, A i j = A j i) (F : State ι) :
    ∀ i j, sliceA A F i j = sliceA A F j i := fun i j => hs i.val j.val

omit [Fintype ι] [DecidableEq ι] [CharZero K] in
theorem slice_X_free (F : State ι) (i : Free F) :
    slice F (X i.val : MvPolynomial ι K) = X i := by
  rw [slice, aeval_X, dif_pos i.property]

omit [Fintype ι] [DecidableEq ι] [CharZero K] in
theorem slice_X_fixed (F : State ι) (i : Fixed F) :
    slice F (X i.val : MvPolynomial ι K) = C (fixedValue F i.val) := by
  rw [slice, aeval_X, dif_neg i.property]

omit [Fintype ι] [DecidableEq ι] [CharZero K] in
theorem slice_C (F : State ι) (a : K) : slice F (C a) = C a := by
  simp [slice, algebraMap_eq]

omit [DecidableEq ι] [CharZero K] in
theorem slice_lin (F : State ι) (u : ι → K) :
    slice F (lin u) = lin (fun i : Free F => u i.val) + C (fixedPart F u) := by
  rw [lin, map_sum, ← Fintype.sum_subtype_add_sum_subtype (fun i => F i = none)]
  simp only [map_mul, slice_C, slice_X_free, slice_X_fixed, lin, fixedPart, map_sum]

omit [DecidableEq ι] [CharZero K] in
theorem slice_quadratic (F : State ι) :
    slice F (quadratic A b c) = quadratic (sliceA A F) (sliceB A b F) (sliceC A b c F) := by
  have h : (∑ i : Fixed F, C (fixedValue F i.val) *
      lin (fun j : Free F => A i.val j.val)) =
      ∑ j : Free F, C (∑ i : Fixed F, fixedValue F i.val * A i.val j.val) * X j := by
    simp only [lin, mul_sum, map_sum, map_mul, sum_mul, mul_assoc]
    rw [sum_comm]
  rw [quadratic, map_add, map_add, map_sum,
    ← Fintype.sum_subtype_add_sum_subtype (fun i => F i = none)]
  simp only [map_mul, slice_C, slice_X_free, slice_X_fixed, slice_lin, mul_add, sum_add_distrib]
  rw [h]
  simp only [quadratic, sliceA, sliceB, sliceC, Matrix.of_apply, lin, map_sum, map_add,
    map_mul, add_mul, sum_add_distrib]
  simp_rw [mul_comm (X _) (C (fixedPart _ _))]
  ring_nf

omit [Fintype ι] [DecidableEq ι] [CharZero K] in
theorem slice_term (F : State ι) (p : MvPolynomial ι K) (j : ℕ) :
    slice F (term p j) = term (slice F p) j := by
  rw [term, map_mul, slice_C, map_pow, term]

end Canonical

/-! ## Assembling the local equations into a single path sum -/

section Assembly

variable {κ S : Type*} [Fintype κ] [Semiring S]

/-- Assemble rectangular blocks after padding to a common size. -/
def assemble (B : (F : State ι) → Free F → Bool → Matrix κ κ S) : Transfer ι κ S :=
  Matrix.of fun F G => ∑ i, ∑ t, if fixAt F i t = G then B F i t else 0

omit [Fintype κ] in
theorem assemble_local (B : (F : State ι) → Free F → Bool → Matrix κ κ S) :
    Local (assemble B) := by
  intro F G h
  rw [assemble, Matrix.of_apply] at h
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  by_cases he : fixAt F i t = G
  · subst G
    exact ⟨extends_fixAt F i t, dim_fixAt F i t⟩
  · simp [he] at ht

theorem assemble_apply (B : (F : State ι) → Free F → Bool → Matrix κ κ S)
    (V : State ι → κ → S) (F : State ι) :
    (∑ G, assemble B F G *ᵥ V G) = ∑ i, ∑ t, B F i t *ᵥ V (fixAt F i t) := by
  simp only [assemble, Matrix.of_apply, Matrix.sum_mulVec]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_eq_single (fixAt F i t)]
  · rw [if_pos rfl]
  · intro G _ hn
    rw [if_neg (Ne.symm hn), Matrix.zero_mulVec]
  · simp

/-- A single padded edge, retaining rows 0 through n and columns 0 through n+1. -/
def pad (T n : ℕ) (e : ℕ → ℕ → K) : Matrix (Fin T) (Fin T) K :=
  Matrix.of fun j k => if j.val ≤ n ∧ k.val ≤ n+1 then e j.val k.val else 0

/-- The padded vector of moments of orders 0 through n. -/
def cut (T n : ℕ) (v : ℕ → K) : Fin T → K :=
  fun j => if j.val ≤ n then v j.val else 0

omit [CharZero K] in
theorem pad_apply (T n : ℕ) (ht : n+2 ≤ T) (e : ℕ → ℕ → K) (v : ℕ → K)
    (j : Fin T) :
    (pad T n e *ᵥ cut T (n+1) v) j =
      if j.val ≤ n then ∑ k ∈ range (n+2), e j.val k * v k else 0 := by
  change (∑ k : Fin T, (if j.val ≤ n ∧ k.val ≤ n+1 then e j.val k.val else 0) *
    (if k.val ≤ n+1 then v k.val else 0)) = _
  by_cases hj : j.val ≤ n
  · rw [if_pos hj, Fin.sum_univ_eq_sum_range
      (fun k => (if j.val ≤ n ∧ k ≤ n+1 then e j.val k else 0) *
        (if k ≤ n+1 then v k else 0)) T]
    symm
    apply sum_subset_zero_on_sdiff (range_mono ht)
    · intro k hk
      have h := mem_sdiff.mp hk
      have hn : ¬ k ≤ n+1 := by
        intro hc
        exact h.2 (mem_range.mpr (by omega))
      simp [hn]
    · intro k hk
      have h : k ≤ n+1 := Nat.le_of_lt_succ (mem_range.mp hk)
      simp [hj,h]
  · simp [hj]

/-- Moment of the original polynomial on a path-independent face label. -/
def momentAt (F : State ι) (j : ℕ) : K :=
  cube (slice F (term (quadratic A b c) j))

omit [CharZero K] in
theorem momentAt_fixAt (F : State ι) (i : Free F) (t : Bool) (j : ℕ) :
    momentAt A b c (fixAt F i t) j =
      child (sliceA A F) (sliceB A b F) (sliceC A b c F) i (endpoint t) j := by
  rw [momentAt, cube_slice_child, slice_term, slice_quadratic, face_moment]
  rfl

omit [CharZero K] [DecidableEq ι] in
theorem momentAt_vertex (F : State ι) (hd : dim F = 0) (j : ℕ) :
    momentAt A b c F j = sliceC A b c F ^ j / (j.factorial:K) := by
  haveI : IsEmpty (Free F) := Fintype.card_eq_zero_iff.mp hd
  rw [momentAt, slice_term, slice_quadratic, vertex]

def entryAt (hs : ∀ i j, A i j = A j i) (F : State ι) (i : Free F) (t : Bool) :
    ℕ → ℕ → K :=
  edgeEntry (sliceA A F) (sliceB A b F) (sliceC A b c F) (sliceA_symmetric A hs F) i t

theorem momentAt_sum (hs : ∀ i j, A i j = A j i) (F : State ι) (hd : 0 < dim F)
    {n j : ℕ} (hj : j ≤ n) :
    momentAt A b c F j =
      ∑ i, ∑ t, ∑ k ∈ range (n+2),
        entryAt A b c hs F i t j k * momentAt A b c (fixAt F i t) k := by
  haveI : Nonempty (Free F) := Fintype.card_pos_iff.mp hd
  simp only [entryAt, momentAt_fixAt]
  rw [momentAt, slice_term, slice_quadratic, ← step_child _ _ _ (sliceA_symmetric A hs F),
    step_eq_sum _ _ _ _ _ hj]

/-- Largest required order on face F. -/
def orderAt (N : ℕ) (F : State ι) : ℕ := N + Fintype.card ι - dim F

/-- One extra slot includes order zero. -/
abbrev Slots (ι : Type*) [Fintype ι] (N : ℕ) := Fin (N + Fintype.card ι + 1)

omit [DecidableEq ι] in
theorem dim_le (F : State ι) : dim F ≤ Fintype.card ι :=
  Fintype.card_le_of_injective (Subtype.val : Free F → ι) Subtype.val_injective

theorem orderAt_fixAt (N : ℕ) (F : State ι) (i : Free F) (t : Bool) :
    orderAt N (fixAt F i t) = orderAt N F + 1 := by
  have := dim_fixAt F i t
  unfold orderAt
  have := dim_le F
  omega

/-- One block per ordered pair of faces. The zero blocks are implicit. -/
def edges (hs : ∀ i j, A i j = A j i) (N : ℕ) : Transfer ι (Slots ι N) K :=
  assemble fun F i t =>
    pad (N + Fintype.card ι + 1) (orderAt N F) (entryAt A b c hs F i t)

theorem edges_local (hs : ∀ i j, A i j = A j i) (N : ℕ) :
    Local (edges A b c hs N) := assemble_local _

def vector (N : ℕ) (F : State ι) : Slots ι N → K :=
  cut (N + Fintype.card ι + 1) (orderAt N F) (momentAt A b c F)

theorem vector_step (hs : ∀ i j, A i j = A j i) (N : ℕ) (F : State ι)
    (hd : 0 < dim F) :
    vector A b c N F = ∑ G, edges A b c hs N F G *ᵥ vector A b c N G := by
  rw [edges, assemble_apply]
  have ht : orderAt N F + 2 ≤ N + Fintype.card ι + 1 := by
    unfold orderAt
    have := dim_le F
    omega
  funext j
  simp only [Finset.sum_apply, vector, orderAt_fixAt, pad_apply _ _ ht]
  by_cases hj : j.val ≤ orderAt N F
  · simp only [cut, if_pos hj]
    exact momentAt_sum A b c hs F hd hj
  · simp [cut, hj]

/-- Formula at a vertex, extended to all slots for convenience. -/
def vertexVector (N : ℕ) (F : State ι) (j : Slots ι N) : K :=
  sliceC A b c F ^ j.val / (j.val.factorial : K)

omit [DecidableEq ι] [CharZero K] in
theorem vector_vertex (N : ℕ) (F : State ι) (hd : dim F = 0) :
    vector A b c N F = vertexVector A b c N F := by
  funext j
  have hj : j.val ≤ orderAt N F := by
    rw [orderAt, hd, Nat.sub_zero]
    exact Nat.le_of_lt_succ j.isLt
  rw [vector, cut, if_pos hj, momentAt_vertex A b c F hd, vertexVector]

/-- The entire cube. -/
def whole (ι : Type*) : State ι := fun _ => none

def wholeEquiv (ι : Type*) : ι ≃ Free (whole ι) where
  toFun i := ⟨i,rfl⟩
  invFun i := i.val
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq ι] in
theorem dim_whole : dim (whole ι) = Fintype.card ι :=
  (Fintype.card_congr (wholeEquiv ι)).symm

omit [Fintype ι] [DecidableEq ι] [CharZero K] in
theorem slice_whole (p : MvPolynomial ι K) :
    slice (whole ι) p = rename (wholeEquiv ι) p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [slice_C, rename_C]
  | add p q hp hq => rw [map_add, hp, hq, map_add]
  | mul_X p i ih =>
    rw [map_mul, ih, map_mul, rename_X, slice, aeval_X, dif_pos (by rfl)]
    rfl

omit [DecidableEq ι] [CharZero K] in
theorem vector_whole (N : ℕ) (j : Slots ι N) (hj : j.val ≤ N) :
    vector A b c N (whole ι) j = cube (term (quadratic A b c) j.val) := by
  rw [vector, cut, orderAt, dim_whole, Nat.add_sub_cancel, if_pos hj,
    momentAt, slice_whole, cube_rename]

/-- The actual moment vector is recovered from the path sums to vertices,
including a simultaneous scale r on all edges and vertex values. -/
theorem root_paths (hs : ∀ i j, A i j = A j i) (N : ℕ) (r : K) :
    (∑ G ∈ univ.filter (fun G => dim G = 0),
      ((r • edges A b c hs N)^Fintype.card ι) (whole ι) G *ᵥ
        (r • vertexVector A b c N G)) =
    r^(Fintype.card ι + 1) • vector A b c N (whole ι) := by
  have hp := scaled_paths r (edges_local A b c hs N) (vector A b c N)
    (vector_step A b c hs N) (whole ι)
  rw [dim_whole] at hp
  rw [← hp]
  apply sum_congr rfl
  intro G hG
  rw [vector_vertex A b c N G (mem_filter.mp hG).2]

end Assembly

/-! ## Reduction modulo a power of two

The ring below is the quotient of the Gaussian integers by 2^k. The
relation Compatible allows any odd denominator in a rational presentation.
It is used only for the scaled edge blocks and scaled vertex vectors, since
the unscaled entries can have even denominators. -/

section Modular

abbrev residueIdeal (k : ℕ) : Ideal GaussianInt :=
  Ideal.span {((2^k:ℕ) : GaussianInt)}

abbrev Residue (k : ℕ) := GaussianInt ⧸ residueIdeal k

def reduce (k : ℕ) : GaussianInt →+* Residue k := Ideal.Quotient.mk _

theorem reduce_eq_iff (k : ℕ) (x y : GaussianInt) :
    reduce k x = reduce k y ↔ ((2^k:ℕ) : GaussianInt) ∣ x-y := by
  rw [reduce, Ideal.Quotient.eq, residueIdeal, Ideal.mem_span_singleton]

theorem residue_zero (k : ℕ) : ((2^k:ℕ) : Residue k) = 0 := by
  rw [← map_natCast (reduce k), ← map_zero (reduce k), reduce_eq_iff, sub_zero]

theorem odd_unit (k : ℕ) {d : ℕ} (h : Odd d) : IsUnit (d : Residue k) := by
  have hc : Nat.Coprime d (2^k) := (Nat.coprime_two_right.mpr h).pow_right k
  exact isCoprime_zero_right.mp (by rw [← residue_zero k]; exact hc.cast)

/-- A Gaussian rational with an odd positive denominator and its image. -/
def Compatible (k : ℕ) (x : ℂ) (r : Residue k) : Prop :=
  ∃ (d : ℕ) (z : GaussianInt), Odd d ∧ (d:ℂ) * x = GaussianInt.toComplex z ∧
    (d : Residue k) * r = reduce k z

variable {k : ℕ} {x y : ℂ} {r s : Residue k}

theorem compatible_integer (z : GaussianInt) :
    Compatible k (GaussianInt.toComplex z) (reduce k z) :=
  ⟨1,z,odd_one,by simp,by simp⟩

theorem compatible_zero : Compatible k 0 0 := by
  simpa only [map_zero] using (compatible_integer (k := k) 0)

theorem compatible_one : Compatible k 1 1 := by
  simpa only [map_one] using (compatible_integer (k := k) 1)

theorem compatible_nat (n : ℕ) : Compatible k n n := by
  simpa only [map_natCast] using (compatible_integer (k := k) n)

theorem Compatible.add (h : Compatible k x r) (g : Compatible k y s) :
    Compatible k (x+y) (r+s) := by
  obtain ⟨d,z,hd,hz,hr⟩ := h
  obtain ⟨e,w,he,hw,hs⟩ := g
  refine ⟨d*e,e*z+d*w,hd.mul he,?_,?_⟩
  · simp only [map_add, map_mul, map_natCast, Nat.cast_mul, ← hz, ← hw]
    ring
  · simp only [map_add, map_mul, map_natCast, Nat.cast_mul, ← hr, ← hs]
    ring

theorem Compatible.mul (h : Compatible k x r) (g : Compatible k y s) :
    Compatible k (x*y) (r*s) := by
  obtain ⟨d,z,hd,hz,hr⟩ := h
  obtain ⟨e,w,he,hw,hs⟩ := g
  refine ⟨d*e,z*w,hd.mul he,?_,?_⟩
  · rw [map_mul, ← hz, ← hw, Nat.cast_mul]
    ring
  · rw [map_mul, ← hr, ← hs, Nat.cast_mul]
    ring

theorem Compatible.unique (h : Compatible k x r) (g : Compatible k x s) : r = s := by
  obtain ⟨d,z,hd,hz,hr⟩ := h
  obtain ⟨e,w,he,hw,hs⟩ := g
  have eq : (e : GaussianInt)*z = d*w := by
    apply GaussianInt.toComplex_injective
    simp only [map_mul, map_natCast, ← hz, ← hw]
    ring
  have heq := congrArg (reduce k) eq
  simp only [map_mul, map_natCast, ← hr, ← hs] at heq
  apply (odd_unit k (hd.mul he)).mul_right_inj.mp
  rw [Nat.cast_mul]
  linear_combination heq

theorem compatible_exists (k : ℕ) (x : ℂ) (d : ℕ) (hd : Odd d)
    (hx : (d:ℂ)*x ∈ GaussianInt.toComplex.range) :
    ∃ r : Residue k, Compatible k x r := by
  obtain ⟨z, hz⟩ := hx
  obtain ⟨u, hu⟩ := odd_unit k hd
  refine ⟨↑u⁻¹ * reduce k z,d,z,hd,hz.symm,?_⟩
  rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]

theorem compatible_sum {α : Type*} (S : Finset α) {x : α → ℂ} {y : α → Residue k}
    (h : ∀ i ∈ S, Compatible k (x i) (y i)) :
    Compatible k (∑ i ∈ S, x i) (∑ i ∈ S, y i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [sum_empty] using (compatible_zero (k := k))
  | @insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h _ (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

def Matching (M : Matrix κ κ ℂ) (L : Matrix κ κ (Residue k)) : Prop :=
  ∀ i j, Compatible k (M i j) (L i j)

omit [Fintype κ] [DecidableEq κ] in
theorem matching_zero : Matching (0 : Matrix κ κ ℂ) (0 : Matrix κ κ (Residue k)) :=
  fun _ _ => compatible_zero

omit [Fintype κ] in
theorem matching_one : Matching (1 : Matrix κ κ ℂ) (1 : Matrix κ κ (Residue k)) := by
  intro i j
  rw [Matrix.one_apply, Matrix.one_apply]
  by_cases h : i = j
  · rw [if_pos h, if_pos h]
    exact compatible_one
  · rw [if_neg h, if_neg h]
    exact compatible_zero

omit [DecidableEq κ] in
theorem Matching.mul {M M' : Matrix κ κ ℂ} {L L' : Matrix κ κ (Residue k)}
    (h : Matching M L) (h' : Matching M' L') : Matching (M * M') (L * L') := by
  intro i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact compatible_sum _ fun t _ => (h i t).mul (h' t j)

omit [Fintype κ] [DecidableEq κ] in
theorem matching_sum {α : Type*} (S : Finset α) {M : α → Matrix κ κ ℂ}
    {L : α → Matrix κ κ (Residue k)} (h : ∀ i ∈ S, Matching (M i) (L i)) :
    Matching (∑ i ∈ S, M i) (∑ i ∈ S, L i) := by
  intro i j
  rw [Matrix.sum_apply, Matrix.sum_apply]
  exact compatible_sum _ fun t ht => h t ht i j

theorem matching_power {M : Transfer ι κ ℂ} {L : Transfer ι κ (Residue k)}
    (h : ∀ F G, Matching (M F G) (L F G)) (a : ℕ) (F G : State ι) :
    Matching ((M^a) F G) ((L^a) F G) := by
  induction a generalizing G with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.one_apply, Matrix.one_apply]
    by_cases he : F = G
    · rw [if_pos he, if_pos he]
      exact matching_one
    · rw [if_neg he, if_neg he]
      exact matching_zero
  | succ a ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    exact matching_sum _ fun H _ => (ih H).mul (h H G)

/-- The slots needed at the root form an initial segment of the common vector. -/
def rootSlot (ι : Type*) [Fintype ι] (N : ℕ) (j : Fin (N+1)) : Slots ι N :=
  ⟨j.val, by omega⟩

/-- Sum the required root components of the path expression. -/
def pathTotal {S : Type*} [Semiring S] (N : ℕ)
    (E : Transfer ι (Slots ι N) S) (V : State ι → Slots ι N → S) : S :=
  ∑ j : Fin (N+1), (∑ G ∈ univ.filter (fun G => dim G = 0),
    (E^Fintype.card ι) (whole ι) G *ᵥ V G) (rootSlot ι N j)

theorem pathTotal_scaled (Q : Matrix ι ι K) (u : ι → K) (c : K)
    (hs : ∀ i j, Q i j = Q j i) (N : ℕ) (a : K) :
    pathTotal N (a • edges Q u c hs N) (fun F => a • vertexVector Q u c N F) =
      a^(Fintype.card ι + 1) * integrateTaylor Q u c hs N := by
  rw [pathTotal, root_paths, integrateTaylor_formula, map_sum,
    ← Fin.sum_univ_eq_sum_range, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [Pi.smul_apply, smul_eq_mul, vector_whole _ _ _ _ _
    (Nat.le_of_lt_succ j.isLt)]
  rfl

theorem compatible_paths {N : ℕ} {M : Transfer ι (Slots ι N) ℂ}
    {L : Transfer ι (Slots ι N) (Residue k)}
    {V : State ι → Slots ι N → ℂ} {W : State ι → Slots ι N → Residue k}
    (he : ∀ F G, Matching (M F G) (L F G))
    (hv : ∀ G, dim G = 0 → ∀ i, Compatible k (V G i) (W G i)) :
    Compatible k (pathTotal N M V) (pathTotal N L W) := by
  apply compatible_sum
  intro j _
  rw [Finset.sum_apply, Finset.sum_apply]
  apply compatible_sum
  intro G hG
  exact compatible_sum _ fun i _ =>
    (matching_power he _ _ _ _ i).mul (hv G (mem_filter.mp hG).2 i)

end Modular

/-! ## Centered recovery at the stated precision -/

section Recovery

/-- Number of modulus bits for common scaling factor 2^h and final denominator D. -/
def bits (s h D : ℕ) := h*(s+1) + Nat.clog 2 D + 4

/-- Total integer factor after scaling every edge and vertex and clearing D. -/
def amplitude (s h D : ℕ) := 2^(h*(s+1)) * D

theorem amplitude_bound (s h D : ℕ) : 2 * (amplitude s h D * 2) < 2 ^ bits s h D := by
  have hD := Nat.le_pow_clog (by decide : 1 < 2) D
  have hb : amplitude s h D ≤ 2 ^ (h*(s+1) + Nat.clog 2 D) := by
    rw [amplitude, pow_add]
    exact Nat.mul_le_mul_left _ hD
  rw [bits, pow_add, show 2^4 = (16:ℕ) by decide]
  have hp : 0 < 2 ^ (h*(s+1) + Nat.clog 2 D) := by positivity
  omega

/-- Strictly inside the signed range in both coordinates. -/
def Centered (k : ℕ) (z : GaussianInt) : Prop :=
  2 * z.re.natAbs < 2^k ∧ 2 * z.im.natAbs < 2^k

theorem centered_of_norm (s h D : ℕ) (I : ℂ) (z : GaussianInt)
    (hz : GaussianInt.toComplex z = (amplitude s h D : ℂ) * I) (hi : ‖I‖ ≤ 2) :
    Centered (bits s h D) z := by
  have hb : ‖GaussianInt.toComplex z‖ ≤ (amplitude s h D : ℝ) * 2 := by
    rw [hz, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hi (by positivity)
  have hcoord (a : ℤ) (ha : |(a:ℝ)| ≤ ‖GaussianInt.toComplex z‖) :
      2 * a.natAbs < 2 ^ bits s h D := by
    have hnat : a.natAbs ≤ amplitude s h D * 2 := by
      have hs := ha.trans hb
      rw [← Int.cast_abs, ← Nat.cast_natAbs] at hs
      exact_mod_cast hs
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hnat) (amplitude_bound s h D)
  exact ⟨hcoord _ (by rw [GaussianInt.intCast_re]; exact Complex.abs_re_le_norm _),
    hcoord _ (by rw [GaussianInt.intCast_im]; exact Complex.abs_im_le_norm _)⟩

theorem integer_centered_unique {x y : ℤ} {d : ℕ}
    (hx : 2 * x.natAbs < d) (hy : 2 * y.natAbs < d) (hd : (d:ℤ) ∣ x-y) : x = y :=
  sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega))

theorem Centered.unique {k : ℕ} {x y : GaussianInt} (hx : Centered k x)
    (hy : Centered k y) (he : reduce k x = reduce k y) : x = y := by
  obtain ⟨z,hz⟩ := (reduce_eq_iff k x y).mp he
  have h := congrArg GaussianInt.toComplex hz
  rw [map_sub, map_mul, map_natCast] at h
  have hre : x.re - y.re = ((2^k:ℕ):ℤ)*z.re := by
    have hr := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      zero_mul, sub_zero, ← GaussianInt.intCast_re] at hr
    exact_mod_cast hr
  have him : x.im - y.im = ((2^k:ℕ):ℤ)*z.im := by
    have hi := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
      zero_mul, add_zero, ← GaussianInt.intCast_im] at hi
    exact_mod_cast hi
  have h₁ := integer_centered_unique hx.1 hy.1 ⟨_,hre⟩
  have h₂ := integer_centered_unique hx.2 hy.2 ⟨_,him⟩
  exact Zsqrtd.ext h₁ h₂

open MeasureTheory in
/-- A pointwise bound of two on the Taylor polynomial gives the same
bound on its integral. -/
theorem norm_integrateTaylor_le (Q : Matrix ι ι ℂ) (u : ι → ℂ) (c : ℂ)
    (hs : ∀ i j, Q i j = Q j i) (N : ℕ)
    (h : ∀ x ∈ Set.Icc (0:ι → ℝ) 1,
      let z := fun i => (x i:ℂ)
      ‖∑ j ∈ range (N+1), (z ⬝ᵥ Q *ᵥ z + u ⬝ᵥ z + c)^j / (j.factorial:ℂ)‖ ≤ 2) :
    ‖integrateTaylor Q u c hs N‖ ≤ 2 := by
  rw [integrateTaylor_eq_integral]
  have hv : volume (Set.Icc (0:ι → ℝ) 1) = 1 := by
    simp [Real.volume_Icc_pi]
  have hm := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (show volume (Set.Icc (0:ι → ℝ) 1) < ⊤ by rw [hv]; simp) h
  simpa only [Measure.real, hv, ENNReal.toReal_one, mul_one] using hm

/-- Exactness of the signed readout from a modular path sum. The local
reduction hypotheses mean that the scaled entries have odd denominators
and that their residue values are correct. No denominator bound on any
intermediate sum of path products is needed. -/
theorem recover_of_total (Q : Matrix ι ι ℂ) (u : ι → ℂ) (c : ℂ)
    (hs : ∀ i j, Q i j = Q j i) (N d h k : ℕ)
    (hk : k = bits (Fintype.card ι) h (denominator (Fintype.card ι) d N))
    (hcoeff : ∀ e, (d:ℂ) * (quadratic Q u c).coeff e ∈ GaussianInt.toComplex.range)
    (hi : ‖integrateTaylor Q u c hs N‖ ≤ 2)
    (M : Transfer ι (Slots ι N) ℂ) (V : State ι → Slots ι N → ℂ)
    (ht : pathTotal N M V = ((2:ℂ)^h)^(Fintype.card ι+1) * integrateTaylor Q u c hs N)
    (L : Transfer ι (Slots ι N) (Residue k)) (W : State ι → Slots ι N → Residue k)
    (he : ∀ F G, Matching (M F G) (L F G))
    (hv : ∀ G, dim G = 0 → ∀ i, Compatible k (V G i) (W G i)) :
    ∃ z : GaussianInt,
      GaussianInt.toComplex z =
        (amplitude (Fintype.card ι) h (denominator (Fintype.card ι) d N) : ℂ) *
          integrateTaylor Q u c hs N ∧
      ∀ w : GaussianInt, (Centered k w ∧ reduce k w =
        (denominator (Fintype.card ι) d N : Residue k) * pathTotal N L W) ↔ w = z := by
  let s := Fintype.card ι
  let D := denominator s d N
  let I := integrateTaylor Q u c hs N
  obtain ⟨a,ha⟩ := denominator_of_coeff Q u c GaussianInt.toComplex.range hs d N hcoeff
  let z : GaussianInt := 2^(h*(s+1)) * a
  have hz : GaussianInt.toComplex z = (amplitude s h D : ℂ) * I := by
    change GaussianInt.toComplex ((2:GaussianInt)^(h*(s+1))*a) = _
    rw [map_mul, map_pow, map_ofNat, ha, amplitude, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, mul_assoc]
  have hcen : Centered k z := by
    rw [hk]
    exact centered_of_norm s h D I z hz hi
  have hm := compatible_paths he hv
  rw [ht] at hm
  have hp := (compatible_nat D).mul hm
  have hid : (D:ℂ) * (((2:ℂ)^h) ^ (s+1) * I) = GaussianInt.toComplex z := by
    rw [hz, amplitude, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_mul]
    ring
  change Compatible k ((D:ℂ) * (((2:ℂ)^h)^(s+1) * I)) _ at hp
  rw [show (D:ℂ) * (((2:ℂ)^h)^(s+1) * I) = GaussianInt.toComplex z from hid] at hp
  have hr := (compatible_integer z).unique hp
  refine ⟨z,hz,fun w => ⟨fun hw => hw.1.unique hcen (hw.2.trans hr.symm),?_⟩⟩
  rintro rfl
  exact ⟨hcen,hr⟩

theorem amplitude_pos (s h d N : ℕ) (hd : 0 < d) :
    0 < amplitude s h (denominator s d N) := by
  unfold amplitude denominator
  have h₁ := Nat.factorial_pos N
  have h₂ := Nat.factorial_pos (2*N+1)
  positivity

theorem divide_readout (s h d N : ℕ) (hd : 0 < d) (z : GaussianInt) (I : ℂ)
    (hz : GaussianInt.toComplex z = (amplitude s h (denominator s d N):ℂ)*I) :
    GaussianInt.toComplex z / (amplitude s h (denominator s d N):ℂ) = I := by
  have hp : (amplitude s h (denominator s d N):ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (amplitude_pos _ _ _ _ hd).ne'
  rw [div_eq_iff hp, hz, mul_comm]

end Recovery

/-! ## Rational input data and the existence of a common scale

The linear systems are solved inside the field of Gaussian rationals.
This avoids an implicit rationality assumption about a solution selected
over the complex numbers when a system is singular. -/

section Rational

/-- Complex numbers with a positive integral common denominator. -/
def gaussianRationals : Subfield ℂ where
  carrier := {x | ∃ (d : ℕ), 0 < d ∧ (d:ℂ) * x ∈ GaussianInt.toComplex.range}
  zero_mem' := ⟨1,by decide,0,by simp⟩
  one_mem' := ⟨1,by decide,1,by simp⟩
  add_mem' := by
    rintro x y ⟨d,hd,z,hz⟩ ⟨e,he,w,hw⟩
    refine ⟨d*e,Nat.mul_pos hd he,e*z+d*w,?_⟩
    simp only [map_add, map_mul, map_natCast, Nat.cast_mul, hz, hw]
    ring
  mul_mem' := by
    rintro x y ⟨d,hd,z,hz⟩ ⟨e,he,w,hw⟩
    refine ⟨d*e,Nat.mul_pos hd he,z*w,?_⟩
    rw [map_mul, hz, hw, Nat.cast_mul]
    ring
  neg_mem' := by
    rintro x ⟨d,hd,z,hz⟩
    exact ⟨d,hd,-z,by rw [map_neg, hz, mul_neg]⟩
  inv_mem' := by
    rintro x ⟨d,hd,z,hz⟩
    by_cases hx : x = 0
    · exact ⟨1,by decide,0,by simp [hx]⟩
    have hn : z ≠ 0 := by
      intro h
      have hz0 := mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne' : (d:ℂ) ≠ 0) hx
      exact hz0 (hz.symm.trans (by rw [h, map_zero]))
    have hp : 0 < (Zsqrtd.norm z).natAbs :=
      Int.natAbs_pos.mpr (GaussianInt.norm_pos.mpr hn).ne'
    refine ⟨(Zsqrtd.norm z).natAbs,hp,d*star z,?_⟩
    rw [map_mul, map_natCast, GaussianInt.toComplex_star, GaussianInt.natCast_natAbs_norm,
      GaussianInt.intCast_complex_norm, ← Complex.mul_conj, hz]
    field_simp

abbrev GaussianQ := ↥gaussianRationals

/-- The specified inclusion of the Gaussian rationals in the complex field. -/
def embed : GaussianQ →+* ℂ := gaussianRationals.subtype

def OddDen (x : ℂ) : Prop :=
  ∃ d : ℕ, Odd d ∧ (d:ℂ) * x ∈ GaussianInt.toComplex.range

theorem oddDen_exists (x : GaussianQ) : ∃ h : ℕ, OddDen ((2:ℂ)^h * embed x) := by
  obtain ⟨d,hd,hx⟩ := x.property
  obtain ⟨h,m,hm,he⟩ := Nat.exists_eq_two_pow_mul_odd hd.ne'
  refine ⟨h,m,hm,?_⟩
  change (d:ℂ) * embed x ∈ GaussianInt.toComplex.range at hx
  rw [he, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hx
  rw [← mul_assoc, mul_comm (m:ℂ)]
  exact hx

open scoped Classical in
/-- Minimal binary scaling exponent for an entry. -/
def height (x : GaussianQ) := Nat.find (oddDen_exists x)

theorem oddDen_of_height (x : GaussianQ) (h : ℕ) (hh : height x ≤ h) :
    OddDen ((2:ℂ)^h * embed x) := by
  classical
  have he : OddDen ((2:ℂ)^height x * embed x) := Nat.find_spec (oddDen_exists x)
  obtain ⟨d,hd,z,hz⟩ := he
  refine ⟨d,hd,2^(h-height x)*z,?_⟩
  rw [map_mul, map_pow, map_ofNat, hz]
  rw [show (2:ℂ)^h = (2:ℂ)^(h-height x) * 2^height x from
    by rw [← pow_add, Nat.sub_add_cancel hh]]
  ring

variable {L : Type*} [Field L] [CharZero L]

omit [DecidableEq ι] [CharZero K] [CharZero L] in
theorem cube_map (φ : K →+* L) (p : MvPolynomial ι K) :
    cube (MvPolynomial.map φ p) = φ (cube p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [MvPolynomial.map_monomial, cube_monomial, cube_monomial, map_mul, map_prod]
    simp only [beta, map_inv₀, map_add, map_natCast, map_one]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]

omit [Fintype ι] [DecidableEq ι] [CharZero K] [CharZero L] in
theorem map_symmetric (φ : K →+* L) (Q : Matrix ι ι K) (hs : ∀ i j, Q i j = Q j i) :
    ∀ i j, Q.map φ i j = Q.map φ j i := fun i j => congrArg φ (hs i j)

theorem integrateTaylor_map (φ : K →+* L) (Q : Matrix ι ι K) (u : ι → K) (c : K)
    (hs : ∀ i j, Q i j = Q j i) (N : ℕ) :
    integrateTaylor (Q.map φ) (φ ∘ u) (φ c) (map_symmetric φ Q hs) N =
      φ (integrateTaylor Q u c hs N) := by
  rw [integrateTaylor_formula, integrateTaylor_formula, ← cube_map]
  simp only [map_sum, term, quadratic, lin, map_mul, map_pow, map_add,
    MvPolynomial.map_C, MvPolynomial.map_X, map_inv₀, map_natCast,
    Function.comp_apply, Matrix.map_apply]

omit [CharZero K] [CharZero L] in
theorem pathTotal_map (φ : K →+* L) (N : ℕ) (M : Transfer ι (Slots ι N) K)
    (V : State ι → Slots ι N → K) :
    pathTotal N (M.map φ.mapMatrix) (fun F i => φ (V F i)) = φ (pathTotal N M V) := by
  simp only [pathTotal, Finset.sum_apply, mulVec, dotProduct, ← Matrix.map_pow,
    Matrix.map_apply, RingHom.mapMatrix_apply, map_sum, map_mul]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Largest required binary denominator exponent in the local data. -/
def commonScale (M : Transfer ι κ GaussianQ) (V : State ι → κ → GaussianQ) : ℕ :=
  max (univ.sup fun F => univ.sup fun G =>
      univ.sup fun i => univ.sup fun j => height (M F G i j))
    ((univ.filter (fun G => dim G = 0)).sup fun G => univ.sup fun i => height (V G i))

omit [DecidableEq κ] in
theorem height_edge (M : Transfer ι κ GaussianQ) (V : State ι → κ → GaussianQ)
    (F G : State ι) (i j : κ) : height (M F G i j) ≤ commonScale M V := by
  rw [commonScale]
  apply le_max_of_le_left
  apply le_trans _ (Finset.le_sup (mem_univ F))
  apply le_trans _ (Finset.le_sup (mem_univ G))
  apply le_trans _ (Finset.le_sup (mem_univ i))
  exact Finset.le_sup (f := fun k => height (M F G i k)) (mem_univ j)

omit [DecidableEq κ] in
theorem height_vertex (M : Transfer ι κ GaussianQ) (V : State ι → κ → GaussianQ)
    (G : State ι) (hG : dim G = 0) (i : κ) : height (V G i) ≤ commonScale M V := by
  rw [commonScale]
  apply le_max_of_le_right
  apply le_trans (Finset.le_sup (f := fun j => height (V G j)) (mem_univ i))
  exact Finset.le_sup (f := fun G => univ.sup fun i => height (V G i))
    (mem_filter.mpr ⟨mem_univ _,hG⟩)

open scoped Classical in
/-- On the odd-denominator subring this selects the unique compatible
residue. The default value outside that subring is immaterial. -/
def readMod (k : ℕ) (x : ℂ) : Residue k :=
  if h : ∃ r, Compatible k x r then h.choose else 0

theorem readMod_spec (k : ℕ) (x : ℂ) (hx : OddDen x) : Compatible k x (readMod k x) := by
  obtain ⟨d,hd,hx⟩ := hx
  have he := compatible_exists k x d hd hx
  rw [readMod, dif_pos he]
  exact he.choose_spec

theorem readMod_zero (k : ℕ) : readMod k 0 = 0 :=
  (readMod_spec k 0 ⟨1,odd_one,0,by simp⟩).unique compatible_zero

def residueBlocks (k h : ℕ) (M : Transfer ι κ GaussianQ) : Transfer ι κ (Residue k) :=
  M.map fun B => B.map fun x => readMod k ((2:ℂ)^h * embed x)

def residueVector (k h : ℕ) (V : State ι → κ → GaussianQ) : State ι → κ → Residue k :=
  fun F i => readMod k ((2:ℂ)^h * embed (V F i))

omit [Fintype κ] [DecidableEq κ] [DecidableEq ι] in
theorem residueBlocks_local (k h : ℕ) {M : Transfer ι κ GaussianQ} (hm : Local M) :
    Local (residueBlocks k h M) := by
  intro F G hG
  apply hm
  intro he
  apply hG
  ext i j
  simp only [residueBlocks, Matrix.map_apply, he, Matrix.zero_apply, map_zero,
    mul_zero, readMod_zero]

theorem residueBlocks_spec (k : ℕ) (M : Transfer ι κ GaussianQ)
    (V : State ι → κ → GaussianQ) (F G : State ι) :
    Matching ((((2:GaussianQ)^commonScale M V • M).map embed.mapMatrix) F G)
      (residueBlocks k (commonScale M V) M F G) := by
  intro i j
  simp only [residueBlocks, Matrix.map_apply, RingHom.mapMatrix_apply, Matrix.smul_apply,
    smul_eq_mul, map_mul, map_pow, map_ofNat]
  exact readMod_spec _ _ (oddDen_of_height _ _ (height_edge M V F G i j))

omit [DecidableEq κ] in
theorem residueVector_spec (k : ℕ) (M : Transfer ι κ GaussianQ)
    (V : State ι → κ → GaussianQ) (G : State ι) (hG : dim G = 0) (i : κ) :
    Compatible k (embed (((2:GaussianQ)^commonScale M V • V G) i))
      (residueVector k (commonScale M V) V G i) := by
  rw [Pi.smul_apply, smul_eq_mul, map_mul, map_pow, map_ofNat]
  exact readMod_spec _ _ (oddDen_of_height _ _ (height_vertex M V G hG i))

omit [Fintype ι] [DecidableEq ι] in
/-- Existence of a common polynomial denominator for Gaussian rational data. -/
theorem polynomial_denominator (p : MvPolynomial ι GaussianQ) :
    ∃ d : ℕ, 0 < d ∧ ∀ e, (d:ℂ) * (MvPolynomial.map embed p).coeff e ∈
      GaussianInt.toComplex.range := by
  classical
  have he (e : ι →₀ ℕ) : ∃ d : ℕ, 0 < d ∧ (d:ℂ) * embed (p.coeff e) ∈
      GaussianInt.toComplex.range := (p.coeff e).property
  choose d hd hmem using he
  refine ⟨∏ e ∈ p.support, d e, Finset.prod_pos fun i _ => hd i,?_⟩
  intro e
  rw [MvPolynomial.coeff_map]
  by_cases hi : e ∈ p.support
  · obtain ⟨m,hm⟩ := Finset.dvd_prod_of_mem d hi
    rw [hm, Nat.cast_mul, mul_comm (d e : ℂ), mul_assoc]
    exact GaussianInt.toComplex.range.mul_mem (natCast_mem _ m) (hmem e)
  · rw [MvPolynomial.notMem_support_iff.mp hi, map_zero, mul_zero]
    exact GaussianInt.toComplex.range.zero_mem

end Rational

section RationalReadout

variable (Q : Matrix ι ι GaussianQ) (u : ι → GaussianQ) (c : GaussianQ)
    (hs : ∀ i j, Q i j = Q j i)

omit [DecidableEq ι] in
theorem denominator_exists :
    ∃ d : ℕ, 0 < d ∧ ∀ e, (d:ℂ) *
      (quadratic (Q.map embed) (embed ∘ u) (embed c)).coeff e ∈
        GaussianInt.toComplex.range := by
  have h := polynomial_denominator (quadratic Q u c)
  simpa only [quadratic, lin, map_add, map_sum, map_mul, MvPolynomial.map_X,
    MvPolynomial.map_C, Matrix.map_apply, Function.comp_apply] using h

theorem scaled_rational_paths (N h : ℕ) :
    pathTotal N (((2:GaussianQ)^h • edges Q u c hs N).map embed.mapMatrix)
        (fun F i => embed (((2:GaussianQ)^h • vertexVector Q u c N F) i)) =
      ((2:ℂ)^h)^(Fintype.card ι + 1) *
        integrateTaylor (Q.map embed) (embed ∘ u) (embed c) (map_symmetric embed Q hs) N := by
  rw [pathTotal_map embed N _ (fun F => (2:GaussianQ)^h • vertexVector Q u c N F),
    pathTotal_scaled, integrateTaylor_map, map_mul, map_pow, map_pow, map_ofNat]

/-- End-to-end exact modular readout for Gaussian rational data.
For any common positive denominator d and a Taylor integral of norm at
most two, the local data determine a sparse modular transfer and a unique
centered representative. Dividing it by the total scale gives the integral. -/
theorem recover (N d : ℕ) (hd : 0 < d)
    (hcoeff : ∀ e, (d:ℂ) *
      (quadratic (Q.map embed) (embed ∘ u) (embed c)).coeff e ∈
        GaussianInt.toComplex.range)
    (hi : ‖integrateTaylor (Q.map embed) (embed ∘ u) (embed c)
        (map_symmetric embed Q hs) N‖ ≤ 2) :
    let s := Fintype.card ι
    let M := edges Q u c hs N
    let V := vertexVector Q u c N
    let h := commonScale M V
    let D := denominator s d N
    let k := bits s h D
    let L := residueBlocks k h M
    let W := residueVector k h V
    Local L ∧ ∃ z : GaussianInt,
      GaussianInt.toComplex z / (amplitude s h D : ℂ) =
        integrateTaylor (Q.map embed) (embed ∘ u) (embed c) (map_symmetric embed Q hs) N ∧
      ∀ w : GaussianInt, (Centered k w ∧ reduce k w = (D:Residue k) * pathTotal N L W) ↔ w = z := by
  let s := Fintype.card ι
  let M := edges Q u c hs N
  let V := vertexVector Q u c N
  let h := commonScale M V
  let D := denominator s d N
  let k := bits s h D
  refine ⟨residueBlocks_local k h (edges_local Q u c hs N),?_⟩
  obtain ⟨z,hz,hu⟩ := recover_of_total (Q.map embed) (embed ∘ u) (embed c)
    (map_symmetric embed Q hs) N d h k rfl hcoeff hi _ _ (scaled_rational_paths Q u c hs N h)
    (residueBlocks k h M) (residueVector k h V)
    (residueBlocks_spec k M V) (residueVector_spec k M V)
  exact ⟨z,divide_readout s h d N hd z _ hz,hu⟩

end RationalReadout

/-! ## A direct tail bound for the Taylor truncation -/

section Error

/-- Comparing the tail at z to the full exponential series at twice its
norm avoids a factorial asymptotic. -/
theorem exp_tail (z : ℂ) (n : ℕ) :
    ‖Complex.exp z - ∑ j ∈ range n, z^j / (j.factorial:ℂ)‖ ≤
      Real.exp (2 * ‖z‖) / 2^n := by
  rw [← CauSeq.lim_const (abv := norm) (∑ j ∈ range n, _),
    Complex.exp, sub_eq_add_neg, ← CauSeq.lim_neg, CauSeq.lim_add, ← Complex.lim_norm]
  refine CauSeq.lim_le (CauSeq.le_of_exists ⟨n, fun m hm => ?_⟩)
  change ‖(∑ j ∈ range m, z^j / (j.factorial:ℂ)) +
    -(∑ j ∈ range n, z^j / (j.factorial:ℂ))‖ ≤ _
  rw [← sub_eq_add_neg, sum_range_sub_sum_range hm]
  change _ ≤ Real.exp (2 * ‖z‖) / 2^n
  apply (le_div_iff₀ (by positivity : (0:ℝ) < 2^n)).mpr
  apply le_trans (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity))
  rw [Finset.sum_mul]
  apply le_trans _ (Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 2 * ‖z‖) m)
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset (fun j => n ≤ j) (range m)) (by intros; positivity))
  apply Finset.sum_le_sum
  intro j hj
  rw [norm_div, norm_pow, Complex.norm_natCast, mul_pow, mul_comm ((2:ℝ)^j),
    div_mul_eq_mul_div]
  gcongr
  · norm_num
  · exact (mem_filter.mp hj).2

private theorem exp_one_le_four : Real.exp 1 ≤ (2:ℝ)^2 := by
  have he : Real.exp (1/2) ≤ 2 := by
    apply le_trans (Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num))
    norm_num
  rw [show (1:ℝ) = 1/2 + 1/2 from by norm_num, Real.exp_add, ← sq]
  exact pow_le_pow_left₀ (Real.exp_pos _).le he 2

/-- The prescribed truncation order suffices for error less than 2^(-20P).
The argument holds for every complex value in the stated norm ball. -/
theorem exp_tail_small {P N : ℕ} (hN : 2^22 * P ≤ N) (z : ℂ)
    (hz : ‖z‖ ≤ 80000 * (P:ℝ)) :
    ‖Complex.exp z - ∑ j ∈ range (N+1), z^j / (j.factorial:ℂ)‖ <
      1 / (2:ℝ)^(20*P) := by
  have he : Real.exp (2 * ‖z‖) ≤ (2:ℝ)^(320000*P) := by
    calc
      _ ≤ Real.exp ((↑(160000*P:ℕ):ℝ)*1) := by
        apply Real.exp_le_exp.mpr
        rw [Nat.cast_mul, Nat.cast_ofNat]
        linarith
      _ = Real.exp 1 ^ (160000*P) := Real.exp_nat_mul 1 _
      _ ≤ ((2:ℝ)^2)^(160000*P) :=
        pow_le_pow_left₀ (Real.exp_pos _).le exp_one_le_four _
      _ = _ := by rw [← pow_mul, show 2*(160000*P) = 320000*P by omega]
  apply lt_of_le_of_lt (exp_tail z (N+1))
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right he (by positivity))
  rw [← pow_add]
  exact pow_lt_pow_right₀ (by norm_num) (by norm_num at hN; omega)

theorem taylor_norm_two {P N : ℕ} (hN : 2^22 * P ≤ N) (z : ℂ)
    (hr : z.re ≤ 0) (hz : ‖z‖ ≤ 80000 * (P:ℝ)) :
    ‖∑ j ∈ range (N+1), z^j / (j.factorial:ℂ)‖ ≤ 2 := by
  have he : ‖Complex.exp z‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    exact hr
  have ht := (exp_tail_small hN z hz).le
  have h_one : 1 / (2:ℝ)^(20*P) ≤ 1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    exact one_le_pow₀ (by norm_num)
  have htriangle := norm_sub_norm_le (∑ j ∈ range (N+1), z^j / (j.factorial:ℂ))
    (Complex.exp z)
  rw [norm_sub_rev] at htriangle
  linarith

/-- Evaluate a complex polynomial at the real point of the unit cube. -/
def atReal (p : MvPolynomial ι ℂ) (x : ι → ℝ) : ℂ :=
  eval (fun i => (x i:ℂ)) p

/-- The integral with the supplied exponent, before Taylor truncation. -/
def expIntegral (p : MvPolynomial ι ℂ) : ℂ :=
  ∫ x in Set.Icc (0:ι → ℝ) 1, Complex.exp (atReal p x)

omit [DecidableEq ι] in
theorem expIntegral_error {P N : ℕ} (hN : 2^22 * P ≤ N) (p : MvPolynomial ι ℂ)
    (hz : ∀ x ∈ Set.Icc (0:ι → ℝ) 1, ‖atReal p x‖ ≤ 80000 * (P:ℝ)) :
    ‖expIntegral p - cube (∑ j ∈ range (N+1), term p j)‖ ≤
      1 / (2:ℝ)^(20*P) := by
  have hc : Continuous (fun x : ι → ℝ => fun i => (x i:ℂ)) :=
    continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  let q := ∑ j ∈ range (N+1), term p j
  have he : IntegrableOn (fun x => Complex.exp (atReal p x)) (Set.Icc (0:ι → ℝ) 1) :=
    (Complex.continuous_exp.comp ((continuous_eval p).comp hc)).integrableOn_Icc
  have hq : IntegrableOn (atReal q) (Set.Icc (0:ι → ℝ) 1) :=
    ((continuous_eval q).comp hc).integrableOn_Icc
  rw [expIntegral, cube_eq_integral]
  change ‖_ - ∫ x in Set.Icc (0:ι → ℝ) 1, atReal q x‖ ≤ _
  rw [← integral_sub he hq]
  have hv : volume (Set.Icc (0:ι → ℝ) 1) = 1 := by simp [Real.volume_Icc_pi]
  have hm : volume (Set.Icc (0:ι → ℝ) 1) < ⊤ := by simp [hv]
  have hb (x : ι → ℝ) (hx : x ∈ Set.Icc 0 1) :
      ‖Complex.exp (atReal p x) - atReal q x‖ ≤ 1 / (2:ℝ)^(20*P) := by
    have h := (exp_tail_small hN (atReal p x) (hz x hx)).le
    simpa only [q, atReal, map_sum, eval_term] using h
  simpa only [Measure.real, hv, ENNReal.toReal_one, mul_one] using
    norm_setIntegral_le_of_norm_le_const hm hb

end Error

/-! ## Combined statement -/

/-- The complete mathematical statement for one normalized cube.

The exponent is already the Gaussian rational approximation p₀. The only
analytic assumptions are the pointwise size and real-part conditions.
The modular expression uses the common denominator D, all local entries
scaled by 2^h, and the midpoint identity Local.half for each path block. -/
theorem certified_cube (Q : Matrix ι ι GaussianQ) (u : ι → GaussianQ) (c : GaussianQ)
    (hs : ∀ i j, Q i j = Q j i) {P N : ℕ} (hN : 2^22 * P ≤ N)
    (hb : ∀ x ∈ Set.Icc (0:ι → ℝ) 1,
      let v := atReal (quadratic (Q.map embed) (embed ∘ u) (embed c)) x
      v.re ≤ 0 ∧ ‖v‖ ≤ 80000 * (P:ℝ)) :
    let p := quadratic (Q.map embed) (embed ∘ u) (embed c)
    ∃ d : ℕ, 0 < d ∧ (∀ e, (d:ℂ) * p.coeff e ∈ GaussianInt.toComplex.range) ∧
      let s := Fintype.card ι
      let M := edges Q u c hs N
      let V := vertexVector Q u c N
      let h := commonScale M V
      let D := denominator s d N
      let k := bits s h D
      let L := residueBlocks k h M
      let W := residueVector k h V
      Local L ∧ ∃ z : GaussianInt,
        (∀ w : GaussianInt, (Centered k w ∧ reduce k w =
          (D:Residue k) * pathTotal N L W) ↔ w = z) ∧
        let y := GaussianInt.toComplex z / (amplitude s h D : ℂ)
        y = cube (∑ j ∈ range (N+1), term p j) ∧
        ‖expIntegral p - y‖ ≤ 1 / (2:ℝ)^(20*P) := by
  let p := quadratic (Q.map embed) (embed ∘ u) (embed c)
  obtain ⟨d,hd,hcoeff⟩ := denominator_exists Q u c
  have hi : ‖integrateTaylor (Q.map embed) (embed ∘ u) (embed c)
      (map_symmetric embed Q hs) N‖ ≤ 2 := by
    apply norm_integrateTaylor_le
    intro x hx
    have ht := taylor_norm_two hN (atReal p x) (hb x hx).1 (hb x hx).2
    simpa only [p, atReal, eval_quadratic] using ht
  obtain ⟨hL,z,hz,hu⟩ := recover Q u c hs N d hd hcoeff hi
  rw [integrateTaylor_formula] at hz
  refine ⟨d,hd,hcoeff,hL,z,hu,hz,?_⟩
  exact hz.symm ▸ expIntegral_error hN p (fun x hx => (hb x hx).2)

/-! ## Number of recursive calls in the midpoint formula

The quantity counted here is the number of calls for one path block,
including its root call. A call can also require a scan of the faces, a
linear system, or arithmetic with matrices. -/

section CallCount

variable {κ R : Type*} [Fintype κ] [DecidableEq κ] [Semiring R]

/-- Evaluate one block and count all recursive calls. -/
def blockData (M : Transfer ι κ R) (a : ℕ) (F G : State ι) : Matrix κ κ R × ℕ :=
  if a ≤ 1 then
    (if a = 0 then (if F = G then 1 else 0) else M F G, 1)
  else
    (0,1) + ∑ H ∈ middles F G (a/2),
      let l := blockData M (a/2) F H
      let r := blockData M (a-a/2) H G
      (l.1 * r.1, l.2 + r.2)
termination_by a
decreasing_by all_goals omega

theorem Local.blockData_eq {M : Transfer ι κ R} (hm : Local M) (a : ℕ) (F G : State ι) :
    (blockData M a F G).1 = (M^a) F G := by
  induction a using Nat.strong_induction_on generalizing F G with
  | ind a ih =>
    rw [blockData]
    split
    · rename_i ha
      rcases Nat.eq_zero_or_pos a with h|h
      · subst a
        rw [pow_zero, Matrix.one_apply]
        simp
      · have he : a = 1 := by omega
        subst a
        simp
    · rename_i ha
      simp only [Prod.fst_add, Prod.fst_sum, zero_add]
      rw [hm.half a F G]
      apply sum_congr rfl
      intro H _
      rw [ih (a/2) (by omega), ih (a-a/2) (by omega)]

private theorem call_estimate {a m : ℕ} (ha : 1 < a) (hm : m ≤ 2^a) :
    1 + m * (2 * 2^(6*(a-a/2))) ≤ 2^(6*a) := by
  let b := a-a/2
  calc
    _ ≤ 1 + 2^a * (2 * 2^(6*b)) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hm) _
    _ = 1 + 2^(a+1+6*b) := by rw [pow_add, pow_succ, mul_assoc]
    _ ≤ 2 * 2^(a+1+6*b) := by
      have h : 1 ≤ 2^(a+1+6*b) := one_le_pow₀ (by decide)
      omega
    _ = 2^(a+1+6*b+1) := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by decide) (by unfold b; omega)

/-- The recursion tree for an interval of codimension a has at most 2^(6a)
nodes. This counts calls over arbitrary coefficient semirings. -/
theorem blockData_calls (M : Transfer ι κ R) (a : ℕ) (F G : State ι)
    (he : extendsFace F G) (hd : dim G + a = dim F) :
    (blockData M a F G).2 ≤ 2^(6*a) := by
  induction a using Nat.strong_induction_on generalizing F G with
  | ind a ih =>
    rw [blockData]
    split
    · exact one_le_pow₀ (by decide)
    · rename_i ha
      simp only [Prod.snd_add, Prod.snd_sum]
      have hm : (middles F G (a/2)).card ≤ 2^a := by
        simpa only [show dim F - dim G = a by omega] using card_middles he (a/2)
      apply le_trans _ (call_estimate (by omega : 1 < a) hm)
      apply Nat.add_le_add_left
      rw [← smul_eq_mul, ← Finset.sum_const]
      apply sum_le_sum
      intro H hH
      obtain ⟨hf,hg,hh⟩ := mem_middles.mp hH
      have hl := ih (a/2) (by omega) F H hf hh
      have hr := ih (a-a/2) (by omega) H G hg (by omega)
      rw [two_mul]
      exact Nat.add_le_add (hl.trans (pow_le_pow_right₀ (by decide) (by omega))) hr

/-- Substituting the recursive block computation in the modular readout
preserves its value. -/
theorem Local.pathTotal_blocks {N : ℕ} {M : Transfer ι (Slots ι N) R} (hm : Local M)
    (V : State ι → Slots ι N → R) :
    pathTotal N M V =
      ∑ j : Fin (N+1), (∑ G ∈ univ.filter (fun G => dim G = 0),
        (blockData M (Fintype.card ι) (whole ι) G).1 *ᵥ V G) (rootSlot ι N j) := by
  simp only [pathTotal, hm.blockData_eq]

/-- Summing the costs for all vertices still gives a singly exponential
call count in the dimension s. Each block contains all root orders. -/
theorem root_calls (M : Transfer ι κ R) :
    (∑ G ∈ univ.filter (fun G => dim G = 0),
      (blockData M (Fintype.card ι) (whole ι) G).2) ≤ 2^(8 * Fintype.card ι) := by
  let s := Fintype.card ι
  let T := univ.filter (fun G : State ι => dim G = 0)
  have hc : T.card ≤ 3^s := by
    have ht : T.card ≤ Fintype.card (State ι) := card_le_univ T
    rw [card_faces] at ht
    exact ht
  calc
    _ ≤ T.card * 2^(6*s) := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      apply sum_le_sum
      intro G hG
      apply blockData_calls
      · intro i t h
        simp [whole] at h
      · rw [(mem_filter.mp hG).2, zero_add, dim_whole]
    _ ≤ 3^s * 2^(6*s) := Nat.mul_le_mul_right _ hc
    _ ≤ ((2:ℕ)^2)^s * 2^(6*s) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by
      rw [← pow_mul, ← pow_add, show 2*s + 6*s = 8*s by omega]

end CallCount

end BinaryEC.Moment
