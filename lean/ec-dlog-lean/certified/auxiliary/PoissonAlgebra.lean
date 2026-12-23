import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Finite algebra for one-coordinate Poisson reduction

The distinguished coordinate is the left summand of `Unit ⊕ ι`. The type
`ι` may be empty. The lemmas compare phases and matrices after writing the
scalar Fourier transform of one Gaussian mode. That transform, analytic
Poisson summation, lattice reduction and bit complexity are outside the file.

* `poisson_phase`, `row_change`, `skew_poisson`, `poisson_gram` and
  `poisson_dual` check the block update and its direction. The frequency
  convention is `wᵀ (x-a)` and the mode index is j.
* `poisson_minimum` proves the 3/4 estimate assuming a shortest first
  axis. `initial_step_count` bounds the number of pivots for an arbitrary
  finite chain of the three matrix operations with the stated pivot tests.
* `Control.start`, `Control.basis`, `Control.shift`, `Control.poisson`
  transport a pair of scalar identities for a finite segment of centers.
  `Control.bounds` yields the radii and phase bounds given those identities
  at real endpoints. `endpoint_geometry` checks the final Gram assumptions.
* `Amplitude.bound` uses columnwise denominators and a fourth-power
  identity independent of the choice of square-root branch.
-/

noncomputable section

open Matrix
open scoped ComplexConjugate

namespace BinaryEC.Poisson

variable {ι : Type*}

abbrev Axis (ι : Type*) := Unit ⊕ ι

def pair {K : Type*} (x : K) (v : ι → K) : Axis ι → K := Sum.elim (fun _ ↦ x) v

def period {K : Type*} (z : K) (t : ι → K) (W : Matrix ι ι K) :
    Matrix (Axis ι) (Axis ι) K :=
  fromBlocks (of fun _ _ ↦ z) (of fun _ j ↦ t j) (of fun i _ ↦ t i) W

def schur {K : Type*} [Field K] (z : K) (t : ι → K) (W : Matrix ι ι K) :
    Matrix ι ι K := of fun i j ↦ W i j - t i * t j / z

/-- The claimed period after a single Poisson step. -/
def after (z : ℂ) (t : ι → ℂ) (W : Matrix ι ι ℂ) : Matrix (Axis ι) (Axis ι) ℂ :=
  period (-1/z) (fun i ↦ t i / z) (schur z t W)

/-- The matrix E. It acts on the denominator by left multiplication. -/
def upper [DecidableEq ι] (z : ℂ) (t : ι → ℂ) : Matrix (Axis ι) (Axis ι) ℂ :=
  fromBlocks (of fun _ _ ↦ z) (of fun _ j ↦ t j) 0 1

def reflected (t : ι → ℂ) (W : Matrix ι ι ℂ) : Matrix (Axis ι) (Axis ι) ℂ :=
  fromBlocks (of fun _ _ ↦ -1) 0 (of fun i _ ↦ t i) W

section Blocks

variable {K : Type*} [Field K]

lemma pair_dot [Fintype ι] (x y : K) (v w : ι → K) :
    pair x v ⬝ᵥ pair y w = x*y + v ⬝ᵥ w := by
  simp [pair, dotProduct, Fintype.sum_sum_type]

lemma pair_sub (x y : K) (v w : ι → K) :
    pair x v - pair y w = pair (x-y) (v-w) := by
  funext i
  cases i <;> rfl

omit [Field K] in
lemma period_symmetric (z : K) (t : ι → K) {W : Matrix ι ι K} (hw : Wᵀ = W) :
    (period z t W)ᵀ = period z t W := by
  rw [period, fromBlocks_transpose, hw]
  rfl

lemma after_symmetric (z : ℂ) (t : ι → ℂ) {W : Matrix ι ι ℂ} (hw : Wᵀ = W) :
    (after z t W)ᵀ = after z t W := by
  apply period_symmetric
  ext i j
  change W j i - t j * t i / z = W i j - t i * t j / z
  rw [show W j i = W i j from congrArg (fun A : Matrix ι ι ℂ ↦ A i j) hw, mul_comm (t j)]

lemma period_mul [Fintype ι] (z x : K) (t v : ι → K) (W : Matrix ι ι K) :
    period z t W *ᵥ pair x v = pair (z*x + t ⬝ᵥ v) (x • t + W *ᵥ v) := by
  funext i
  cases i <;> simp [pair, period, mulVec, dotProduct, Fintype.sum_sum_type, mul_comm]

lemma schur_mul [Fintype ι] (z : K) (t v : ι → K) (W : Matrix ι ι K) :
    schur z t W *ᵥ v = W *ᵥ v - (t ⬝ᵥ v / z) • t := by
  funext i
  simp only [schur, mulVec, dotProduct, of_apply, sub_mul, Finset.sum_sub_distrib,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

end Blocks

variable [Fintype ι]

lemma after_mul (z x : ℂ) (t v : ι → ℂ) (W : Matrix ι ι ℂ) :
    after z t W *ᵥ pair x v =
      pair ((t ⬝ᵥ v - x) / z) (W *ᵥ v - ((t ⬝ᵥ v - x) / z) • t) := by
  rw [after, period_mul, schur_mul]
  have hdot : (fun i ↦ t i / z) ⬝ᵥ v = (t ⬝ᵥ v) / z := by
    simp only [dotProduct, div_mul_eq_mul_div]
    simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [hdot]
  congr 1
  · ring
  · funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

section RowChange

variable [DecidableEq ι]

lemma upper_det (z : ℂ) (t : ι → ℂ) : (upper z t).det = z := by
  rw [upper, det_fromBlocks_zero₂₁, det_unique, det_one, mul_one]
  rfl

lemma upper_transpose_mul (z x : ℂ) (t v : ι → ℂ) :
    (upper z t)ᵀ *ᵥ pair x v = pair (z*x) (x • t + v) := by
  rw [upper, fromBlocks_transpose, pair, fromBlocks_mulVec]
  simp only [transpose_zero, transpose_one, zero_mulVec, add_zero, one_mulVec]
  funext i
  cases i <;> simp [pair, mulVec, dotProduct, mul_comm]

/-- The fractional-linear matrix update, with no inverse of a large
matrix in its definition. -/
theorem after_mul_upper {z : ℂ} (hz : z ≠ 0) (t : ι → ℂ) (W : Matrix ι ι ℂ) :
    after z t W * upper z t = reflected t W := by
  rw [after, period, upper, reflected, fromBlocks_multiply, fromBlocks_inj]
  simp only [Matrix.mul_zero, Matrix.mul_one, add_zero]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;>
    simp [Matrix.mul_apply, schur] <;> field_simp <;> ring


/-- Select the first row of M and all other rows of N. -/
def splice (M N : Matrix (Axis ι) (Axis ι) ℂ) : Matrix (Axis ι) (Axis ι) ℂ :=
  of fun i j ↦ Sum.elim (fun _ ↦ M (.inl ()) j) (fun k ↦ N (.inr k) j) i

lemma upper_mul (z : ℂ) (t : ι → ℂ) (W : Matrix ι ι ℂ)
    (N : Matrix (Axis ι) (Axis ι) ℂ) :
    upper z t * N = splice (period z t W * N) N := by
  ext i j
  cases i <;> simp [upper, period, splice, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

omit [DecidableEq ι] in
lemma reflected_mul (z : ℂ) (t : ι → ℂ) (W : Matrix ι ι ℂ)
    (N : Matrix (Axis ι) (Axis ι) ℂ) :
    reflected t W * N = splice (-N) (period z t W * N) := by
  ext i j
  cases i <;> simp [reflected, period, splice, Matrix.mul_apply, Fintype.sum_sum_type]

/-- The new numerator and denominator are obtained by a signed
interchange of their first rows. The determinant multiplier is z. -/
theorem row_change {z : ℂ} (hz : z ≠ 0) (t : ι → ℂ) (W : Matrix ι ι ℂ)
    (M N : Matrix (Axis ι) (Axis ι) ℂ) (h : period z t W * N = M) :
    upper z t * N = splice M N ∧
    after z t W * splice M N = splice (-N) M ∧
    (splice M N).det = z * N.det := by
  have hn := upper_mul z t W N
  rw [h] at hn
  refine ⟨hn, ?_, ?_⟩
  · rw [← hn, ← Matrix.mul_assoc, after_mul_upper hz, reflected_mul z, h]
  · rw [← hn, det_mul, upper_det]

/-- The tangent vector v = dw - τ da transforms by E to the inverse
transpose power. This form avoids inversion. -/
theorem tangent_update {z : ℂ} (hz : z ≠ 0) (t : ι → ℂ) (W : Matrix ι ι ℂ)
    (a w : ℂ) (da dw : ι → ℂ) :
    (upper z t)ᵀ *ᵥ (pair (-a) dw - after z t W *ᵥ pair w da) =
      pair w dw - period z t W *ᵥ pair a da := by
  rw [after_mul, period_mul, pair_sub, pair_sub, upper_transpose_mul]
  congr 1
  · field_simp
    ring
  · funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring

end RowChange

section Phase

/-- Quadratic and frequency parts of a single theta summand.
The argument x is already centered. -/
def phase {K : Type*} [Field K] (A : Matrix ι ι K) (w x : ι → K) : K :=
  (x ⬝ᵥ A *ᵥ x) / 2 + w ⬝ᵥ x

/-- Re-center the j-th Fourier mode. The first frequency changes
to -a, the new center is w, and the scalar phase changes by -a w. -/
theorem poisson_phase (z a w j φ : ℂ) (t u v : ι → ℂ) (W : Matrix ι ι ℂ) :
    φ - a*w + phase (after z t W) (pair (-a) u) (pair (j-w) v) =
      φ + phase W u v - j*a - (t ⬝ᵥ v + w - j)^2 / (2*z) := by
  rw [phase, after_mul, pair_dot, pair_dot, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, dotProduct_comm v t, phase]
  ring

/-- The contact identity dφ = wᵀ da is preserved by the scalar phase update. -/
theorem poisson_contact (a w da dw dφ : ℂ) (u h : ι → ℂ)
    (hφ : dφ = pair w u ⬝ᵥ pair da h) :
    dφ - da*w - a*dw = pair (-a) u ⬝ᵥ pair dw h := by
  rw [hφ, pair_dot, pair_dot]
  ring

/-- Differentiate the summand polynomial at fixed lattice index.
Both halves of the derivative of the symmetric quadratic are retained. -/
theorem phase_differential (A : Matrix ι ι ℂ) (ha : Aᵀ = A)
    (v w da dw : ι → ℂ) (dφ : ℂ) (hφ : dφ = w ⬝ᵥ da) :
    dφ - (da ⬝ᵥ A *ᵥ v + v ⬝ᵥ A *ᵥ da)/2 + dw ⬝ᵥ v - w ⬝ᵥ da =
      v ⬝ᵥ (dw - A *ᵥ da) := by
  rw [hφ, dotProduct_sub, dotProduct_comm dw v, dotProduct_mulVec da,
    ← mulVec_transpose, ha, dotProduct_comm (A *ᵥ da) v]
  ring

end Phase

/-- Fixed symplectic pairing of the numerator and denominator. -/
def skew (M N : Matrix ι ι ℂ) := Nᴴ * M - Mᴴ * N

theorem skew_poisson (M N : Matrix (Axis ι) (Axis ι) ℂ) :
    skew (splice (-N) M) (splice M N) = skew M N := by
  ext i j
  simp [skew, splice, Matrix.mul_apply, Fintype.sum_sum_type]
  ring

theorem skew_shift (M N H : Matrix ι ι ℂ) (hh : Hᴴ = H) :
    skew (M - H*N) N = skew M N := by
  rw [skew, skew, Matrix.mul_sub, conjTranspose_sub, Matrix.sub_mul, conjTranspose_mul,
    hh, Matrix.mul_assoc, sub_sub_sub_cancel_right]

theorem skew_basis [DecidableEq ι] (M N U : Matrix ι ι ℂ)
    (hu : IsUnit U.det) (hr : Uᴴ = Uᵀ) :
    skew (Uᵀ*M) (U⁻¹*N) = skew M N := by
  rw [← hr, skew, skew, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc (U⁻¹)ᴴ,
    ← conjTranspose_mul, mul_nonsing_inv _ hu, conjTranspose_one, Matrix.one_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc U, mul_nonsing_inv _ hu, Matrix.one_mul]

section Pullback

/-- For complex symmetric T, this is the matrix of entrywise imaginary
parts, considered over the complex numbers. -/
def imagGram (T : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (2 * Complex.I)⁻¹ • (T - Tᴴ)

omit [Fintype ι] in
lemma imagGram_entry {T : Matrix ι ι ℂ} (hs : Tᵀ = T) (i j : ι) :
    imagGram T i j = ((T i j).im : ℂ) := by
  rw [imagGram, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, conjTranspose_apply,
    show T j i = T i j from congrArg (fun A : Matrix ι ι ℂ ↦ A i j) hs,
    Complex.star_def, Complex.im_eq_sub_conj, div_eq_inv_mul]

omit [Fintype ι] in
lemma imagGram_symmetric {T : Matrix ι ι ℂ} (hs : Tᵀ = T) :
    (imagGram T)ᵀ = imagGram T := by
  ext i j
  rw [Matrix.transpose_apply, imagGram_entry hs, imagGram_entry hs,
    show T j i = T i j from congrArg (fun A : Matrix ι ι ℂ ↦ A i j) hs]

lemma gram_pullback (T N : Matrix ι ι ℂ) :
    Nᴴ * imagGram T * N = (2 * Complex.I)⁻¹ • skew (T*N) N := by
  rw [imagGram, Matrix.mul_smul, Matrix.smul_mul, skew, conjTranspose_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

variable [DecidableEq ι]

/-- Nondegeneracy of the initial pairing implies invertibility of every
denominator matrix. Positive definiteness implies the stated hypothesis. -/
theorem denominator_unit (M N : Matrix ι ι ℂ)
    (h : ∀ v : ι → ℂ, v ≠ 0 → star v ⬝ᵥ (skew M N *ᵥ v) ≠ 0) :
    IsUnit N.det := by
  have hnull (v : ι → ℂ) (hv : N *ᵥ v = 0) : v = 0 := by
    by_contra hne
    apply h v hne
    rw [skew, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hv, mulVec_zero,
      sub_zero, dotProduct_mulVec, ← star_mulVec, hv, star_zero, zero_dotProduct]
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro x y he
  exact sub_eq_zero.mp (hnull (x-y) (by rw [mulVec_sub, he, sub_self]))

theorem gram_invariant (T T₀ M N : Matrix ι ι ℂ)
    (h : T*N = M) (hi : skew M N = skew T₀ 1) :
    Nᴴ * imagGram T * N = imagGram T₀ := by
  rw [gram_pullback, h, hi, skew, conjTranspose_one, Matrix.one_mul,
    Matrix.mul_one, imagGram]

theorem gram_determinant (T T₀ M N : Matrix ι ι ℂ)
    (h : T*N = M) (hi : skew M N = skew T₀ 1) :
    (imagGram T₀).det = (Complex.normSq N.det : ℂ) * (imagGram T).det := by
  rw [← gram_invariant T T₀ M N h hi, det_mul, det_mul, det_conjTranspose,
    Complex.normSq_eq_conj_mul_self, Complex.star_def]
  ring

/-- Congruence of the imaginary Gram matrices before and after Poisson. -/
theorem poisson_gram {z : ℂ} (hz : z ≠ 0) (t : ι → ℂ) (W : Matrix ι ι ℂ) :
    (upper z t)ᴴ * imagGram (after z t W) * upper z t =
      imagGram (period z t W) := by
  obtain ⟨hn,hm,_⟩ := row_change hz t W (period z t W) 1 (Matrix.mul_one _)
  rw [Matrix.mul_one] at hn
  rw [hn]
  exact gram_invariant _ _ _ _ hm (skew_poisson _ _)

theorem poisson_determinant {z : ℂ} (hz : z ≠ 0) (t : ι → ℂ) (W : Matrix ι ι ℂ) :
    (imagGram (period z t W)).det =
      (Complex.normSq z : ℂ) * (imagGram (after z t W)).det := by
  rw [← poisson_gram hz, det_mul, det_mul, det_conjTranspose, upper_det,
    Complex.normSq_eq_conj_mul_self, Complex.star_def]
  ring

/-- Dual quadratic form on complex tangent vectors. -/
def dual (V : Matrix ι ι ℂ) (v : ι → ℂ) := star v ⬝ᵥ V⁻¹ *ᵥ v

lemma dual_congruence (R V : Matrix ι ι ℂ) (v : ι → ℂ) (hr : IsUnit R.det) :
    dual (R * V * Rᴴ) (R *ᵥ v) = dual V v := by
  have hstar : IsUnit Rᴴ.det := by rwa [det_conjTranspose, isUnit_star]
  have hundo : Rᴴ * ((R * V * Rᴴ)⁻¹ * R) = V⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc _ (V⁻¹*R⁻¹),
      Matrix.mul_assoc V⁻¹, nonsing_inv_mul _ hr, Matrix.mul_one, ← Matrix.mul_assoc,
      mul_nonsing_inv _ hstar, Matrix.one_mul]
  rw [dual, dual, star_mulVec, mulVec_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hundo]

/-- The simultaneous transformation of the complex tangent and the Gram
matrix preserves the dual norm. Symmetry is used to transpose the congruence. -/
theorem poisson_dual {z : ℂ} (hz : z ≠ 0) (t : ι → ℂ) (W : Matrix ι ι ℂ)
    (hw : Wᵀ = W) (a w : ℂ) (da dw : ι → ℂ) :
    dual (imagGram (period z t W)) (pair w dw - period z t W *ᵥ pair a da) =
      dual (imagGram (after z t W)) (pair (-a) dw - after z t W *ᵥ pair w da) := by
  have h := congrArg Matrix.transpose (poisson_gram hz t W)
  rw [transpose_mul, transpose_mul, imagGram_symmetric (after_symmetric z t hw),
    imagGram_symmetric (period_symmetric z t hw), conjTranspose_transpose,
    ← transpose_conjTranspose, ← Matrix.mul_assoc] at h
  rw [← tangent_update hz, ← h]
  exact dual_congruence _ _ _ (by rw [det_transpose, upper_det, isUnit_iff_ne_zero]; exact hz)

end Pullback

section Schur

/-- The real matrix used to measure lattice lengths. -/
def imPart (T : Matrix ι ι ℂ) : Matrix ι ι ℝ := T.map Complex.im

omit [Fintype ι] in
lemma im_period (z : ℂ) (t : ι → ℂ) (W : Matrix ι ι ℂ) :
    imPart (period z t W) = period z.im (fun i ↦ (t i).im) (imPart W) := by
  ext i j
  cases i <;> cases j <;> rfl

lemma positive_im_ne_zero {z : ℂ} (hy : 0 < z.im) : z ≠ 0 := by
  intro hz
  rw [hz, Complex.zero_im] at hy
  exact lt_irrefl _ hy

lemma new_pivot (z : ℂ) : (-1/z).im = z.im / Complex.normSq z := by
  simp [neg_div]

lemma schur_entry {z : ℂ} (hy : 0 < z.im) (a b c : ℂ) :
    (c - a*b/z).im - (a/z).im * (b/z).im / (-1/z).im =
      c.im - a.im * b.im / z.im := by
  have hn := Complex.normSq_pos.mpr (positive_im_ne_zero hy)
  rw [new_pivot]
  simp only [Complex.sub_im, Complex.div_im, Complex.mul_re, Complex.mul_im]
  field_simp
  rw [Complex.normSq_apply]
  ring

omit [Fintype ι] in
theorem schur_invariant {z : ℂ} (hy : 0 < z.im) (t : ι → ℂ) (W : Matrix ι ι ℂ) :
    schur (-1/z).im (fun i ↦ (t i / z).im) (imPart (schur z t W)) =
      schur z.im (fun i ↦ (t i).im) (imPart W) := by
  ext i j
  exact schur_entry hy _ _ _

/-- Completion of squares with a scalar first block. -/
lemma schur_square {y : ℝ} (hy : 0 < y) (u : ι → ℝ) (V : Matrix ι ι ℝ)
    (a : ℝ) (x : ι → ℝ) :
    pair a x ⬝ᵥ period y u V *ᵥ pair a x =
      y * (a + u ⬝ᵥ x / y)^2 + x ⬝ᵥ schur y u V *ᵥ x := by
  rw [period_mul, pair_dot, dotProduct_add, dotProduct_smul, smul_eq_mul, schur_mul,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm x u]
  field_simp
  ring

def lengthSq (V : Matrix ι ι ℝ) (x : ι → ℤ) : ℝ :=
  (fun i ↦ (x i : ℝ)) ⬝ᵥ V *ᵥ (fun i ↦ (x i : ℝ))

def LowerBound (V : Matrix ι ι ℝ) (y : ℝ) : Prop :=
  ∀ x : ι → ℤ, x ≠ 0 → y ≤ lengthSq V x

lemma length_pair {y : ℝ} (hy : 0 < y) (u : ι → ℝ) (V : Matrix ι ι ℝ)
    (k : ℤ) (x : ι → ℤ) :
    lengthSq (period y u V) (pair k x) =
      y * ((k : ℝ) + u ⬝ᵥ (fun i ↦ (x i : ℝ)) / y)^2 + lengthSq (schur y u V) x := by
  have hcast : (fun i ↦ ((pair k x) i : ℝ)) = pair (k : ℝ) (fun i ↦ (x i : ℝ)) := by
    funext i
    cases i <;> rfl
  rw [lengthSq, hcast, schur_square hy, lengthSq]

/-- Rounding the missing coordinate shows that projecting away a
shortest first axis loses a factor of at most 3/4 in the lower bound. -/
theorem projected_lower_bound {y : ℝ} (hy : 0 < y) (u : ι → ℝ)
    (V : Matrix ι ι ℝ) (hmin : LowerBound (period y u V) y) :
    LowerBound (schur y u V) (3*y/4) := by
  intro x hx
  let c := u ⬝ᵥ (fun i ↦ (x i : ℝ)) / y
  let k : ℤ := round (-c)
  have hdist : |(k : ℝ) + c| ≤ 1/2 := by
    have hr := abs_sub_round (-c)
    rw [show -c - ↑(round (-c)) = -((k : ℝ) + c) by dsimp [k]; ring, abs_neg] at hr
    exact hr
  have hsq : ((k : ℝ) + c)^2 ≤ (1/2 : ℝ)^2 :=
    sq_le_sq.mpr (by rwa [abs_of_pos (by norm_num : (0:ℝ) < 1/2)])
  have hne : pair k x ≠ 0 := fun he ↦ hx (funext fun i ↦ congrFun he (.inr i))
  have hm := hmin _ hne
  rw [length_pair hy] at hm
  change y ≤ y * ((k : ℝ) + c)^2 + lengthSq _ x at hm
  linarith only [hm, mul_le_mul_of_nonneg_left hsq hy.le]

lemma lower_bound_of_schur {y b : ℝ} (hy : 0 < y) (hb : b ≤ y) (u : ι → ℝ)
    (V : Matrix ι ι ℝ) (hs : LowerBound (schur y u V) b) :
    LowerBound (period y u V) b := by
  intro x hx
  let k := x (.inl ())
  let v := fun i ↦ x (.inr i)
  have he : x = pair k v := by
    funext i
    cases i <;> rfl
  rw [he, length_pair hy]
  by_cases hv : v = 0
  · have hk : k ≠ 0 := by
      intro hk
      apply hx
      rw [he, hk, hv]
      funext i
      cases i <;> rfl
    have hk1 : (1 : ℝ) ≤ (k : ℝ)^2 := by
      have hpos : 0 < k^2 := sq_pos_of_ne_zero hk
      have h : (1 : ℤ) ≤ k^2 := by omega
      exact_mod_cast h
    rw [hv]
    simp only [lengthSq, Pi.zero_apply, Int.cast_zero]
    change b ≤ y * ((k : ℝ) + u ⬝ᵥ (0 : ι → ℝ) / y)^2 +
      (0 : ι → ℝ) ⬝ᵥ schur y u V *ᵥ (0 : ι → ℝ)
    rw [dotProduct_zero, zero_div, add_zero, zero_dotProduct, add_zero]
    exact hb.trans (le_mul_of_one_le_right hy.le hk1)
  · exact (hs _ hv).trans (le_add_of_nonneg_left (mul_nonneg hy.le (sq_nonneg _)))

lemma small_pivot {z : ℂ} (hy : 0 < z.im) (hsmall : z.im < 1/2)
    (hreal : |z.re| ≤ 1/2) : 0 < Complex.normSq z ∧ Complex.normSq z < 1/2 := by
  refine ⟨Complex.normSq_pos.mpr (positive_im_ne_zero hy), ?_⟩
  rw [Complex.normSq_apply]
  have hsq : z.re^2 ≤ (1/2 : ℝ)^2 :=
    sq_le_sq.mpr (by rwa [abs_of_pos (by norm_num : (0:ℝ) < 1/2)])
  nlinarith

/-- Every nonzero integer vector retains squared length at least 3/4
of the old minimum. The input assumption is precisely that the first axis
is shortest, with length squared y in (0,1/2). -/
theorem poisson_minimum {z : ℂ} (t : ι → ℂ) (W : Matrix ι ι ℂ)
    (hy : 0 < z.im) (hsmall : z.im < 1/2) (hreal : |z.re| ≤ 1/2)
    (hmin : LowerBound (imPart (period z t W)) z.im) :
    LowerBound (imPart (after z t W)) (3*z.im/4) := by
  obtain ⟨hn,hn'⟩ := small_pivot hy hsmall hreal
  rw [im_period] at hmin
  rw [after, im_period]
  have hp : 0 < (-1/z).im := by rw [new_pivot]; exact div_pos hy hn
  have hb : 3*z.im/4 ≤ (-1/z).im := by
    rw [new_pivot, le_div_iff₀ hn]
    nlinarith
  apply lower_bound_of_schur hp hb
  rw [schur_invariant hy]
  exact projected_lower_bound hy _ _ hmin

lemma imPart_det [DecidableEq ι] {T : Matrix ι ι ℂ} (hs : Tᵀ = T) :
    (imagGram T).det = ((imPart T).det : ℂ) := by
  have he : imagGram T = Complex.ofRealHom.mapMatrix (imPart T) := by
    ext i j
    rw [imagGram_entry hs]
    rfl
  rw [he, ← RingHom.map_det]
  rfl

theorem determinant_growth [DecidableEq ι] {z : ℂ} (t : ι → ℂ) (W : Matrix ι ι ℂ)
    (hw : Wᵀ = W) (hy : 0 < z.im) (hsmall : z.im < 1/2) (hreal : |z.re| ≤ 1/2)
    (hd : 0 < (imPart (period z t W)).det) :
    2 * (imPart (period z t W)).det < (imPart (after z t W)).det := by
  obtain ⟨hn,hn'⟩ := small_pivot hy hsmall hreal
  have he := poisson_determinant (positive_im_ne_zero hy) t W
  rw [imPart_det (period_symmetric z t hw), imPart_det (after_symmetric z t hw),
    ← Complex.ofReal_mul, Complex.ofReal_inj] at he
  rw [he] at hd ⊢
  have hp := pos_of_mul_pos_right hd hn.le
  nlinarith only [mul_lt_mul_of_pos_right hn' hp]

end Schur

section RealMetric

def realGram (T : Matrix ι ι ℂ) : Matrix ι ι ℂ := T - Complex.I • imagGram T

omit [Fintype ι] in
lemma realGram_entry {T : Matrix ι ι ℂ} (hs : Tᵀ = T) (i j : ι) :
    realGram T i j = ((T i j).re : ℂ) := by
  rw [realGram, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, imagGram_entry hs,
    sub_eq_iff_eq_add, mul_comm]
  exact (Complex.re_add_im _).symm

omit [Fintype ι] in
lemma realGram_real {T : Matrix ι ι ℂ} (hs : Tᵀ = T) :
    (realGram T)ᴴ = (realGram T)ᵀ := by
  ext i j
  rw [conjTranspose_apply, Matrix.transpose_apply, realGram_entry hs, Complex.star_def,
    Complex.conj_ofReal]

omit [Fintype ι] in
lemma imagGram_real {T : Matrix ι ι ℂ} (hs : Tᵀ = T) :
    (imagGram T)ᴴ = (imagGram T)ᵀ := by
  ext i j
  rw [conjTranspose_apply, Matrix.transpose_apply, imagGram_entry hs, Complex.star_def,
    Complex.conj_ofReal]

lemma real_mul {R : Matrix ι ι ℂ} (hr : Rᴴ = Rᵀ) {v : ι → ℂ} (hv : star v = v) :
    star (R *ᵥ v) = R *ᵥ v := by
  rw [star_mulVec, hr, hv, vecMul_transpose]

variable [DecidableEq ι]

lemma dual_split (V : Matrix ι ι ℂ) (hV : Vᵀ = V) (hr : Vᴴ = Vᵀ)
    (hn : IsUnit V.det) (h d : ι → ℂ) (hh : star h = h) (hd : star d = d) :
    dual V (d - Complex.I • (V *ᵥ h)) =
      h ⬝ᵥ V *ᵥ h + d ⬝ᵥ V⁻¹ *ᵥ d := by
  have hc : (V *ᵥ h) ⬝ᵥ (V⁻¹ *ᵥ d) = d ⬝ᵥ h := by
    rw [dotProduct_mulVec, vecMul_mulVec, hV, Matrix.mul_nonsing_inv _ hn, vecMul_one,
      dotProduct_comm]
  rw [dual, star_sub, hd, star_smul, real_mul hr hh,
    show star Complex.I = -Complex.I from Complex.conj_I,
    mulVec_sub, mulVec_smul, mulVec_mulVec, Matrix.nonsing_inv_mul _ hn, one_mulVec]
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    hc, dotProduct_comm (V *ᵥ h) h]
  linear_combination -(h ⬝ᵥ V *ᵥ h) * Complex.I_sq

def metric (T : Matrix ι ι ℂ) (da dw : ι → ℂ) :=
  dual (imagGram T) (dw - T *ᵥ da)

/-- For real variations the complex dual form is exactly the two-term
expression in the manuscript. No derivatives of inverse matrices occur. -/
theorem metric_split (T : Matrix ι ι ℂ) (hs : Tᵀ = T) (hn : IsUnit (imagGram T).det)
    (da dw : ι → ℂ) (ha : star da = da) (hw : star dw = dw) :
    metric T da dw =
      da ⬝ᵥ imagGram T *ᵥ da +
      (dw - realGram T *ᵥ da) ⬝ᵥ (imagGram T)⁻¹ *ᵥ (dw - realGram T *ᵥ da) := by
  have hd : star (dw - realGram T *ᵥ da) = dw - realGram T *ᵥ da := by
    rw [star_sub, hw, real_mul (realGram_real hs) ha]
  have he : dw - T *ᵥ da =
      dw - realGram T *ᵥ da - Complex.I • (imagGram T *ᵥ da) := by
    rw [realGram, sub_mulVec, smul_mulVec]
    abel
  rw [metric, he]
  exact dual_split _ (imagGram_symmetric hs) (imagGram_real hs) hn _ _ ha hd

end RealMetric

section Basis

variable [DecidableEq ι]

lemma basis_dot (U : Matrix ι ι ℂ) (hu : IsUnit U.det) (w v : ι → ℂ) :
    (Uᵀ *ᵥ w) ⬝ᵥ U⁻¹ *ᵥ v = w ⬝ᵥ v := by
  rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]

lemma basis_period_mul (U T : Matrix ι ι ℂ) (hu : IsUnit U.det) (v : ι → ℂ) :
    (Uᵀ * T * U) *ᵥ U⁻¹ *ᵥ v = Uᵀ *ᵥ (T *ᵥ v) := by
  rw [← mulVec_mulVec, mulVec_mulVec v U, mul_nonsing_inv _ hu, one_mulVec, mulVec_mulVec]

theorem basis_phase (U T : Matrix ι ι ℂ) (hu : IsUnit U.det) (w v : ι → ℂ) :
    phase (Uᵀ*T*U) (Uᵀ *ᵥ w) (U⁻¹ *ᵥ v) = phase T w v := by
  rw [phase, phase, basis_period_mul _ _ hu, dotProduct_comm (U⁻¹ *ᵥ v),
    basis_dot _ hu, basis_dot _ hu, dotProduct_comm]

theorem basis_contact (U : Matrix ι ι ℂ) (hu : IsUnit U.det) (w da : ι → ℂ)
    (dφ : ℂ) (hφ : dφ = w ⬝ᵥ da) : dφ = (Uᵀ *ᵥ w) ⬝ᵥ U⁻¹ *ᵥ da := by
  rw [basis_dot _ hu, hφ]

theorem basis_metric (U T : Matrix ι ι ℂ) (hu : IsUnit U.det) (hr : Uᴴ = Uᵀ)
    (da dw : ι → ℂ) :
    metric (Uᵀ*T*U) (U⁻¹ *ᵥ da) (Uᵀ *ᵥ dw) = metric T da dw := by
  have hg : imagGram (Uᵀ*T*U) = Uᵀ * imagGram T * Uᵀᴴ := by
    rw [← hr, imagGram, imagGram, conjTranspose_conjTranspose, conjTranspose_mul,
      conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc Uᴴ Tᴴ]
  rw [metric, metric, basis_period_mul _ _ hu, ← mulVec_sub, hg]
  exact dual_congruence _ _ _ (by rwa [det_transpose])

end Basis

section Translation

def shiftFreq (H : Matrix ι ι ℂ) (w a d : ι → ℂ) :=
  w + (2 : ℂ)⁻¹ • d - H *ᵥ a

lemma symm_dot {K : Type*} [CommRing K] (H : Matrix ι ι K) (hh : Hᵀ = H)
    (a b : ι → K) : a ⬝ᵥ H *ᵥ b = (H *ᵥ a) ⬝ᵥ b := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hh]

theorem shift_phase (H T : Matrix ι ι ℂ) (hh : Hᵀ = H) (d a w x : ι → ℂ) :
    (d ⬝ᵥ a - a ⬝ᵥ H *ᵥ a)/2 + phase (T-H) (shiftFreq H w a d) (x-a) =
      phase T w (x-a) - (x ⬝ᵥ H *ᵥ x - d ⬝ᵥ x)/2 := by
  simp only [phase, shiftFreq, sub_mulVec, mulVec_sub, sub_dotProduct, add_dotProduct,
    smul_dotProduct, smul_eq_mul, dotProduct_sub]
  rw [symm_dot H hh a x, dotProduct_comm x (H *ᵥ a), dotProduct_comm a (H *ᵥ a)]
  ring

theorem shift_contact (H : Matrix ι ι ℂ) (hh : Hᵀ = H) (d a w da : ι → ℂ)
    (dφ : ℂ) (hφ : dφ = w ⬝ᵥ da) :
    dφ + (d ⬝ᵥ da - da ⬝ᵥ H *ᵥ a - a ⬝ᵥ H *ᵥ da)/2 =
      shiftFreq H w a d ⬝ᵥ da := by
  rw [hφ, symm_dot H hh a da, dotProduct_comm da (H *ᵥ a), shiftFreq, sub_dotProduct,
    add_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

theorem shift_metric [DecidableEq ι] (H T : Matrix ι ι ℂ) (hh : Hᴴ = H)
    (da dw : ι → ℂ) :
    metric (T-H) da (dw - H *ᵥ da) = metric T da dw := by
  have hg : imagGram (T-H) = imagGram T := by
    rw [imagGram, imagGram, conjTranspose_sub, hh, sub_sub_sub_cancel_right]
  rw [metric, metric, hg, sub_mulVec, sub_sub_sub_cancel_right]

end Translation

section IntegerPhase

/-- The integer defect in translating by H. -/
def defect (H : Matrix ι ι ℤ) (x : ι → ℤ) := x ⬝ᵥ H *ᵥ x - H.diag ⬝ᵥ x

lemma defect_add (H : Matrix ι ι ℤ) (hh : Hᵀ = H) (x y : ι → ℤ) :
    defect H (x+y) = defect H x + defect H y + 2 * (x ⬝ᵥ H *ᵥ y) := by
  simp only [defect, mulVec_add, add_dotProduct, dotProduct_add]
  rw [symm_dot H hh y x, dotProduct_comm (H *ᵥ y) x]
  ring

lemma defect_single [DecidableEq ι] (H : Matrix ι ι ℤ) (i : ι) (a : ℤ) :
    Even (defect H (Pi.single i a)) := by
  rw [defect, single_dotProduct, dotProduct_single, diag_apply]
  change Even (a * (H i ⬝ᵥ Pi.single i a) - H i i * a)
  rw [dotProduct_single, show a * (H i i * a) - H i i * a =
      H i i * (a * (a-1)) by ring]
  exact (Int.even_mul_pred_self a).mul_left _

/-- Parity includes all off-diagonal terms, with no restriction on
the diagonal of the integer symmetric matrix. -/
theorem defect_even (H : Matrix ι ι ℤ) (hh : Hᵀ = H) (x : ι → ℤ) :
    Even (defect H x) := by
  classical
  have he (s : Finset ι) : Even (defect H (∑ i ∈ s, Pi.single i (x i))) := by
    induction s using Finset.induction with
    | empty => simp [defect]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, defect_add _ hh]
      exact ((defect_single _ _ _).add ih).add (even_two_mul _)
  have hx : ∑ i, Pi.single i (x i) = x := by
    funext i
    rw [Finset.sum_apply, Fintype.sum_pi_single]
  exact hx ▸ he Finset.univ

/-- The full phase change is integral on every lattice point. -/
theorem translation_integral (H : Matrix ι ι ℤ) (hh : Hᵀ = H)
    (T : Matrix ι ι ℂ) (a w : ι → ℂ) (x : ι → ℤ) :
    let R := H.map (fun z ↦ (z : ℂ))
    let y := fun i ↦ (x i : ℂ)
    ∃ k : ℤ, (R.diag ⬝ᵥ a - a ⬝ᵥ R *ᵥ a)/2 +
      phase (T-R) (shiftFreq R w a R.diag) (y-a) = phase T w (y-a) - k := by
  let R := H.map (fun z ↦ (z : ℂ))
  let y := fun i ↦ (x i : ℂ)
  obtain ⟨k,hk⟩ := defect_even H hh x
  have hs : Rᵀ = R := by
    ext i j
    change (H j i : ℂ) = (H i j : ℂ)
    rw [show H j i = H i j from congrArg (fun A : Matrix ι ι ℤ ↦ A i j) hh]
  have hd : y ⬝ᵥ R *ᵥ y - R.diag ⬝ᵥ y = (k : ℂ) + k := by
    simpa only [defect, y, R, mulVec, dotProduct, Int.cast_sub, Int.cast_sum,
      Int.cast_add, Int.cast_mul, diag_apply, Matrix.map_apply] using
      congrArg (fun m : ℤ ↦ (m : ℂ)) hk
  refine ⟨k, ?_⟩
  rw [shift_phase R T hs, hd]
  ring

end IntegerPhase

section StartingPoint

variable [DecidableEq ι]

lemma diagonal_energy (d : ι → ℝ) (v : ι → ℂ) :
    star v ⬝ᵥ diagonal (fun j ↦ (d j : ℂ)) *ᵥ v =
      ((∑ j, d j * Complex.normSq (v j) : ℝ) : ℂ) := by
  rw [dotProduct, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Pi.star_apply, mulVec_diagonal, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self,
    Complex.star_def, mul_left_comm]

theorem positive_diagonal_nondegenerate (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (v : ι → ℂ) (hv : v ≠ 0) :
    star v ⬝ᵥ diagonal (fun i ↦ (d i : ℂ)) *ᵥ v ≠ 0 := by
  have hne : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨i,hi⟩ := hne
  have hpos : 0 < ∑ j, d j * Complex.normSq (v j) := by
    apply Finset.sum_pos'
    · intro j _
      exact mul_nonneg (hd j).le (Complex.normSq_nonneg _)
    · exact ⟨i, Finset.mem_univ _, mul_pos (hd i) (Complex.normSq_pos.mpr hi)⟩
  rw [diagonal_energy]
  exact fun h ↦ hpos.ne' (Complex.ofReal_eq_zero.mp h)

/-- A positive diagonal initial imaginary part suffices throughout a
sequence of updates preserving skew. No inverse of N is presumed. -/
theorem denominator_of_initial (M N T₀ : Matrix ι ι ℂ)
    (hi : skew M N = skew T₀ 1) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (h0 : imagGram T₀ = diagonal (fun i ↦ (d i : ℂ))) :
    IsUnit N.det := by
  apply denominator_unit
  intro v hv he
  apply positive_diagonal_nondegenerate d hd v hv
  rw [← h0, imagGram]
  rw [hi, skew, conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at he
  rw [Matrix.smul_mulVec, dotProduct_smul, he, smul_zero]

end StartingPoint

section Columns

/-- A complex number whose two coordinates are integers. -/
def Gaussian (z : ℂ) : Prop := ∃ a b : ℤ, z.re = a ∧ z.im = b

lemma Gaussian.intCast (k : ℤ) : Gaussian k := ⟨k, 0, by simp⟩

lemma Gaussian.zero : Gaussian 0 := ⟨0, 0, by simp⟩

lemma Gaussian.one : Gaussian 1 := ⟨1, 0, by simp⟩

lemma Gaussian.add {z t : ℂ} (hz : Gaussian z) (ht : Gaussian t) : Gaussian (z+t) := by
  obtain ⟨a,b,ha,hb⟩ := hz
  obtain ⟨c,d,hc,hd⟩ := ht
  exact ⟨a+c,b+d,by simp [ha,hb,hc,hd]⟩

lemma Gaussian.neg {z : ℂ} (hz : Gaussian z) : Gaussian (-z) := by
  obtain ⟨a,b,ha,hb⟩ := hz
  exact ⟨-a,-b,by simp [ha,hb]⟩

lemma Gaussian.mul {z t : ℂ} (hz : Gaussian z) (ht : Gaussian t) : Gaussian (z*t) := by
  obtain ⟨a,b,ha,hb⟩ := hz
  obtain ⟨c,d,hc,hd⟩ := ht
  exact ⟨a*c-b*d,a*d+b*c,by simp [Complex.mul_re, Complex.mul_im, ha,hb,hc,hd]⟩

lemma Gaussian.sum {α : Type*} (s : Finset α) (f : α → ℂ) (h : ∀ i, Gaussian (f i)) :
    Gaussian (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact .zero
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact (h a).add ih

lemma Gaussian.prod {α : Type*} (s : Finset α) (f : α → ℂ) (h : ∀ i, Gaussian (f i)) :
    Gaussian (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.prod_empty]; exact .one
  | insert a s ha ih => rw [Finset.prod_insert ha]; exact (h a).mul ih

lemma Gaussian.det [DecidableEq ι] {A : Matrix ι ι ℂ} (ha : ∀ i j, Gaussian (A i j)) :
    Gaussian A.det := by
  rw [det_apply']
  apply Gaussian.sum
  intro σ
  apply (Gaussian.intCast _).mul
  exact Gaussian.prod _ _ (fun i ↦ ha _ _)

lemma Gaussian.normSq_ge_one {z : ℂ} (hg : Gaussian z) (hne : z ≠ 0) :
    1 ≤ Complex.normSq z := by
  obtain ⟨a,b,ha,hb⟩ := hg
  have h : Complex.normSq z = ((a*a + b*b : ℤ) : ℝ) := by
    rw [Complex.normSq_apply, ha, hb, Int.cast_add, Int.cast_mul, Int.cast_mul]
  have hp := Complex.normSq_pos.mpr hne
  rw [h] at hp ⊢
  have hint : 0 < a*a+b*b := by exact_mod_cast hp
  have h1 : (1 : ℤ) ≤ a*a+b*b := by omega
  exact_mod_cast h1

/-- A fixed denominator for each column, allowing independent columns
to have different scales. -/
def Cleared (d : ι → ℕ) (N : Matrix ι ι ℂ) : Prop :=
  ∀ i j, Gaussian (N i j * (d j : ℂ))

omit [Fintype ι] in
lemma Cleared.one [DecidableEq ι] (d : ι → ℕ) : Cleared d 1 := by
  intro i j
  rw [Matrix.one_apply]
  split
  · rw [one_mul]
    simpa using Gaussian.intCast (d j)
  · rw [zero_mul]
    exact Gaussian.zero

theorem Cleared.left {d : ι → ℕ} {N U : Matrix ι ι ℂ} (hn : Cleared d N)
    (hu : ∀ i j, Gaussian (U i j)) : Cleared d (U * N) := by
  intro i j
  rw [Matrix.mul_apply, Finset.sum_mul]
  apply Gaussian.sum
  intro k
  rw [mul_assoc]
  exact (hu i k).mul (hn k j)

omit [Fintype ι] in
lemma Cleared.neg {d : ι → ℕ} {N : Matrix ι ι ℂ} (hn : Cleared d N) :
    Cleared d (-N) := by
  intro i j
  rw [Matrix.neg_apply, neg_mul]
  exact (hn i j).neg

theorem Cleared.shift {d : ι → ℕ} {M N H : Matrix ι ι ℂ} (hm : Cleared d M)
    (hn : Cleared d N) (hh : ∀ i j, Gaussian (H i j)) : Cleared d (M - H*N) := by
  intro i j
  rw [Matrix.sub_apply, sub_mul, sub_eq_add_neg]
  exact (hm i j).add ((hn.left hh i j).neg)

omit [Fintype ι] in
lemma Cleared.splice {d : Axis ι → ℕ} {M N : Matrix (Axis ι) (Axis ι) ℂ}
    (hm : Cleared d M) (hn : Cleared d N) :
    Cleared d (BinaryEC.Poisson.splice M N) := by
  intro i j
  cases i with
  | inl => exact hm (.inl ()) j
  | inr k => exact hn (.inr k) j

/-- Squared form of the denominator bound. -/
theorem cleared_det_lower [DecidableEq ι] (d : ι → ℕ) (hd : ∀ j, 0 < d j)
    (N : Matrix ι ι ℂ) (hc : Cleared d N) (hn : N.det ≠ 0) :
    1 ≤ Complex.normSq N.det * ((∏ j, d j : ℕ) : ℝ)^2 := by
  let D : Matrix ι ι ℂ := diagonal (fun j ↦ (d j : ℂ))
  have hint : Gaussian (N * D).det := by
    apply Gaussian.det
    intro i j
    rw [show D = diagonal (fun j ↦ (d j : ℂ)) from rfl, mul_diagonal]
    exact hc i j
  rw [det_mul, show D = diagonal (fun j ↦ (d j : ℂ)) from rfl,
    det_diagonal, ← Nat.cast_prod] at hint
  have hprod : 0 < ∏ j, d j := Finset.prod_pos fun i _ ↦ hd i
  have hne : ((∏ j, d j : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hprod.ne'
  have hnorm := hint.normSq_ge_one (mul_ne_zero hn hne)
  rw [Complex.normSq_mul, Complex.normSq_natCast, ← sq] at hnorm
  exact hnorm

/-- If k steps doubled the determinant, then 2^k ≤ (∏ d_i)^2.
The starting imaginary part is assumed to have positive determinant.
This cap uses exact integer powers, without logarithmic estimates. -/
theorem step_count_cap [DecidableEq ι] (d : ι → ℕ) (hd : ∀ j, 0 < d j)
    (T T₀ M N : Matrix ι ι ℂ) (hs : Tᵀ = T) (hs₀ : T₀ᵀ = T₀)
    (h : T*N = M) (hi : skew M N = skew T₀ 1) (hc : Cleared d N)
    (hpos : 0 < (imPart T₀).det) (k : ℕ)
    (hg : (2:ℝ)^k * (imPart T₀).det ≤ (imPart T).det) :
    2^k ≤ (∏ j, d j)^2 := by
  have he := gram_determinant T T₀ M N h hi
  rw [imPart_det hs₀, imPart_det hs, ← Complex.ofReal_mul, Complex.ofReal_inj] at he
  have hn : N.det ≠ 0 := by
    intro hz
    rw [hz, map_zero, zero_mul] at he
    exact hpos.ne' he
  have hp : 0 < (imPart T).det := lt_of_lt_of_le (mul_pos (by positivity) hpos) hg
  have hb := cleared_det_lower d hd N hc hn
  have hrate : (2:ℝ)^k ≤ ((∏ j, d j : ℕ) : ℝ)^2 := by
    apply le_of_mul_le_mul_right _ hpos
    refine hg.trans ?_
    calc
      _ = 1 * (imPart T).det := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hb hp.le
      _ = _ := by rw [he]; ring
  exact_mod_cast hrate

end Columns

section Steps

variable [DecidableEq ι]

lemma unimodular_norm (U : Matrix ι ι ℂ) (hu : IsUnit U.det)
    (hc : ∀ i j, Gaussian (U i j)) (hi : ∀ i j, Gaussian (U⁻¹ i j)) :
    Complex.normSq U.det = 1 := by
  have he : U.det * U⁻¹.det = 1 := by rw [← det_mul, mul_nonsing_inv _ hu, det_one]
  have hn := left_ne_zero_of_mul_eq_one he
  have hn' := right_ne_zero_of_mul_eq_one he
  have hm : Complex.normSq U.det * Complex.normSq U⁻¹.det = 1 := by
    rw [← Complex.normSq_mul, he, map_one]
  have hl := (Gaussian.det hc).normSq_ge_one hn
  have hr := (Gaussian.det hi).normSq_ge_one hn'
  exact le_antisymm
    ((le_mul_of_one_le_right (Complex.normSq_nonneg _) hr).trans hm.le) hl

omit [DecidableEq ι] in
lemma basis_symm (T U : Matrix ι ι ℂ) (hs : Tᵀ = T) :
    (Uᵀ*T*U)ᵀ = Uᵀ*T*U := by
  rw [transpose_mul, transpose_mul, transpose_transpose, hs, Matrix.mul_assoc]

theorem basis_im_det (T U : Matrix ι ι ℂ) (hs : Tᵀ = T)
    (hr : Uᴴ = Uᵀ) (hn : Complex.normSq U.det = 1) :
    (imPart (Uᵀ*T*U)).det = (imPart T).det := by
  have hg : imagGram (Uᵀ*T*U) = Uᴴ * imagGram T * U := by
    rw [← hr, imagGram, imagGram, conjTranspose_mul,
      conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc Uᴴ Tᴴ]
  apply Complex.ofReal_injective
  rw [← imPart_det (basis_symm T U hs), ← imPart_det hs, hg, det_mul, det_mul,
    det_conjTranspose, Complex.star_def, mul_right_comm, ← Complex.normSq_eq_conj_mul_self,
    hn, Complex.ofReal_one, one_mul]

theorem shift_im_det (T H : Matrix ι ι ℂ) (hs : Tᵀ = T)
    (hh : Hᵀ = H) (hr : Hᴴ = H) :
    (imPart (T-H)).det = (imPart T).det := by
  have hg : imagGram (T-H) = imagGram T := by
    rw [imagGram, imagGram, conjTranspose_sub, hr, sub_sub_sub_cancel_right]
  have hs' : (T-H)ᵀ = T-H := by rw [transpose_sub, hs, hh]
  apply Complex.ofReal_injective
  rw [← imPart_det hs', ← imPart_det hs, hg]

abbrev Full (ι : Type*) := Matrix (Axis ι) (Axis ι) ℂ

/-- Finite chains of the three allowed updates. Only a Poisson step
increments k. The basis and inverse basis have integral real entries,
the translation is real symmetric and integral, and Poisson pivots
have their real part centered and small positive imaginary part.
No assumption that a pivot is shortest is needed for this count. -/
inductive Chain (T₀ : Full ι) : ℕ → Full ι → Full ι → Full ι → Prop
  | start : Chain T₀ 0 T₀ T₀ 1
  | basis {k : ℕ} {T M N : Full ι} (U : Full ι) (prev : Chain T₀ k T M N)
      (hu : IsUnit U.det) (hr : Uᴴ = Uᵀ) (hc : ∀ i j, Gaussian (U i j))
      (hi : ∀ i j, Gaussian (U⁻¹ i j)) :
      Chain T₀ k (Uᵀ*T*U) (Uᵀ*M) (U⁻¹*N)
  | shift {k : ℕ} {T M N : Full ι} (H : Full ι) (prev : Chain T₀ k T M N)
      (hh : Hᵀ = H) (hr : Hᴴ = H) (hc : ∀ i j, Gaussian (H i j)) :
      Chain T₀ k (T-H) (M-H*N) N
  | poisson {k : ℕ} {M N : Full ι} (z : ℂ) (t : ι → ℂ) (W : Matrix ι ι ℂ)
      (prev : Chain T₀ k (period z t W) M N)
      (hy : 0 < z.im) (hsmall : z.im < 1/2) (hreal : |z.re| ≤ 1/2) :
      Chain T₀ (k+1) (after z t W) (splice (-N) M) (splice M N)

structure Valid (T₀ : Full ι) (d : Axis ι → ℕ) (k : ℕ) (T M N : Full ι) : Prop where
  symm : Tᵀ = T
  represented : T*N = M
  skew_eq : skew M N = skew T₀ 1
  num : Cleared d M
  den : Cleared d N
  growth : (2 : ℝ)^k * (imPart T₀).det ≤ (imPart T).det

/-- All three matrix updates preserve their shared invariants, even
when they are interleaved in an arbitrary finite order. -/
theorem Chain.valid {T₀ T M N : Full ι} {k : ℕ} {d : Axis ι → ℕ}
    (p : Chain T₀ k T M N) (hs : T₀ᵀ = T₀) (hc : Cleared d T₀)
    (hp : 0 < (imPart T₀).det) : Valid T₀ d k T M N := by
  induction p with
  | start =>
    exact ⟨hs, Matrix.mul_one _, rfl, hc, Cleared.one _, by simp⟩
  | @basis k T M N U _ hu hr hU hI ih =>
    refine ⟨basis_symm _ _ ih.symm, ?_, ?_, ih.num.left (fun i j ↦ hU j i),
      ih.den.left hI, ?_⟩
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, mul_nonsing_inv _ hu, Matrix.one_mul,
        Matrix.mul_assoc, ih.represented]
    · rw [skew_basis _ _ _ hu hr, ih.skew_eq]
    · rw [basis_im_det T U ih.symm hr (unimodular_norm U hu hU hI)]
      exact ih.growth
  | @shift k T M N H _ hh hr hH ih =>
    refine ⟨?_, ?_, ?_, ih.num.shift ih.den hH, ih.den, ?_⟩
    · rw [transpose_sub, ih.symm, hh]
    · rw [Matrix.sub_mul, ih.represented]
    · rw [skew_shift _ _ _ hr, ih.skew_eq]
    · rw [shift_im_det T H ih.symm hh hr]
      exact ih.growth
  | @poisson k M N z t W _ hy hsmall hreal ih =>
    have hw : Wᵀ = W := by
      ext i j
      exact congrArg (fun B : Full ι ↦ B (.inr i) (.inr j)) ih.symm
    have hden := row_change (positive_im_ne_zero hy) t W M N ih.represented
    refine ⟨after_symmetric _ _ hw, hden.2.1, ?_, ih.den.neg.splice ih.num,
      ih.num.splice ih.den, ?_⟩
    · rw [skew_poisson, ih.skew_eq]
    · have hold := lt_of_lt_of_le (mul_pos (by positivity) hp) ih.growth
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih.growth (by norm_num : (0:ℝ) ≤ 2)).trans
        (determinant_growth t W hw hy hsmall hreal hold).le

theorem Chain.cap {T₀ T M N : Full ι} {k : ℕ} {d : Axis ι → ℕ}
    (p : Chain T₀ k T M N) (hs : T₀ᵀ = T₀) (hc : Cleared d T₀)
    (hd : ∀ j, 0 < d j) (hp : 0 < (imPart T₀).det) :
    2^k ≤ (∏ j, d j)^2 := by
  have h := p.valid hs hc hp
  exact step_count_cap d hd T T₀ M N h.symm hs h.represented h.skew_eq h.den hp k h.growth

end Steps

section InitialColumns

variable [DecidableEq ι]

/-- Real part A/m with an integral numerator matrix. For a width b_j/u_j,
the j-th diagonal entry of the imaginary part is (u_j/b_j)^2. -/
def initial (A : Matrix ι ι ℤ) (m : ℕ) (b u : ι → ℕ) : Matrix ι ι ℂ :=
  of fun i j ↦ (((A i j : ℝ)/m : ℝ) : ℂ) +
    (((if i = j then ((u j : ℝ)/b j)^2 else 0) : ℝ) : ℂ) * Complex.I

omit [Fintype ι] in
lemma initial_symm (A : Matrix ι ι ℤ) (ha : Aᵀ = A) (m : ℕ) (b u : ι → ℕ) :
    (initial A m b u)ᵀ = initial A m b u := by
  ext i j
  have h : A j i = A i j := congrArg (fun B : Matrix ι ι ℤ ↦ B i j) ha
  by_cases hij : i = j
  · subst j
    rfl
  · simp [initial, hij, Ne.symm hij, h]

omit [Fintype ι] in
lemma initial_entry (A : Matrix ι ι ℤ) (m : ℕ) (b u : ι → ℕ) (i j : ι) :
    (initial A m b u i j).re = (A i j : ℝ)/m ∧
    (initial A m b u i j).im = if i = j then ((u j : ℝ)/b j)^2 else 0 := by
  simp only [initial, of_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im, neg_zero, zero_add, add_zero,
    and_self]

omit [Fintype ι] in
lemma initial_im (A : Matrix ι ι ℤ) (m : ℕ) (b u : ι → ℕ) :
    imPart (initial A m b u) = diagonal (fun j ↦ ((u j : ℝ)/b j)^2) := by
  ext i j
  rw [imPart, Matrix.map_apply, (initial_entry _ _ _ _ _ _).2, diagonal_apply]
  split
  next h => rw [h]
  next => rfl

omit [Fintype ι] in
lemma initial_cleared (A : Matrix ι ι ℤ) (m : ℕ) (b u : ι → ℕ)
    (hm : 0 < m) (hb : ∀ i, 0 < b i) :
    Cleared (fun j ↦ m * b j ^ 2) (initial A m b u) := by
  intro i j
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hb' : (b j : ℝ) ≠ 0 := by exact_mod_cast (hb j).ne'
  refine ⟨A i j * (b j : ℤ)^2, if i = j then (m : ℤ) * (u j : ℤ)^2 else 0, ?_, ?_⟩
  · rw [Complex.mul_re, (initial_entry _ _ _ _ _ _).1, Complex.natCast_re,
      Complex.natCast_im, mul_zero, sub_zero]
    push_cast
    field_simp
  · rw [Complex.mul_im, (initial_entry _ _ _ _ _ _).2, Complex.natCast_im,
      Complex.natCast_re, mul_zero, zero_add]
    by_cases h : i = j
    · rw [if_pos h, if_pos h]
      push_cast
      field_simp
    · rw [if_neg h, if_neg h, zero_mul, Int.cast_zero]

/-- Exact count bound specialized to the denominators in the interval
decomposition. This holds for every finite prefix of a reduction. -/
theorem initial_step_count (A : Matrix (Axis ι) (Axis ι) ℤ) (ha : Aᵀ = A)
    (m : ℕ) (b u : Axis ι → ℕ) (hm : 0 < m)
    (hb : ∀ j, 0 < b j) (hu : ∀ j, 0 < u j)
    {k : ℕ} {T M N : Full ι} (p : Chain (initial A m b u) k T M N) :
    2^k ≤ (∏ j, m * b j^2)^2 := by
  apply p.cap (initial_symm _ ha _ _ _) (initial_cleared _ _ _ _ hm hb)
  · intro j
    exact Nat.mul_pos hm (pow_pos (hb j) _)
  · rw [initial_im, det_diagonal]
    exact Finset.prod_pos (fun i _ ↦ pow_pos (div_pos (by exact_mod_cast hu i)
      (by exact_mod_cast hb i)) _)

end InitialColumns

section Midpoint

/-- Finite displacement counterpart of dφ = wᵀ da along a line. -/
def mid {K : Type*} [Field K] (w da dw : ι → K) : K := w ⬝ᵥ da + dw ⬝ᵥ da / 2

lemma mid_poisson (a w da dw : ℂ) (u h k : ι → ℂ) :
    mid (pair w u) (pair da h) (pair dw k) - ((a+da)*(w+dw) - a*w) =
      mid (pair (-a) u) (pair dw h) (pair (-da) k) := by
  simp only [mid, pair_dot]
  ring

lemma mid_basis [DecidableEq ι] (U : Matrix ι ι ℂ) (hu : IsUnit U.det)
    (w da dw : ι → ℂ) :
    mid (Uᵀ *ᵥ w) (U⁻¹ *ᵥ da) (Uᵀ *ᵥ dw) = mid w da dw := by
  rw [mid, mid, basis_dot _ hu, basis_dot _ hu]

lemma mid_shift (H : Matrix ι ι ℂ) (hh : Hᵀ = H) (d a w da dw : ι → ℂ) :
    mid w da dw + ((d ⬝ᵥ (a+da) - (a+da) ⬝ᵥ H *ᵥ (a+da)) -
      (d ⬝ᵥ a - a ⬝ᵥ H *ᵥ a))/2 = mid (shiftFreq H w a d) da (dw-H*ᵥda) := by
  simp only [mid, shiftFreq, mulVec_add, dotProduct_add, add_dotProduct,
    sub_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [symm_dot H hh a da, dotProduct_comm da (H *ᵥ a), dotProduct_comm da (H *ᵥ da)]
  ring

lemma mid_initial {K : Type*} [Field K] [CharZero K] (A : Matrix ι ι K)
    (hs : Aᵀ = A) (a l da : ι → K) :
    phase A l (a+da) - phase A l a = mid (l + A *ᵥ a) da (A *ᵥ da) := by
  simp only [phase, mid, mulVec_add, dotProduct_add, add_dotProduct]
  rw [symm_dot A hs a da, dotProduct_comm da (A *ᵥ a), dotProduct_comm da (A *ᵥ da)]
  ring

/-- Exact phase variation at a fixed lattice point. With v = x-a, only
the midpoint displacement and the residual frequency enter this formula. -/
theorem midpoint_phase {K : Type*} [Field K] [CharZero K]
    (A : Matrix ι ι K) (hs : Aᵀ = A) (v w da dw : ι → K) :
    mid w da dw + phase A (w+dw) (v-da) - phase A w v =
      (v - (2 : K)⁻¹ • da) ⬝ᵥ (dw - A *ᵥ da) := by
  simp only [phase, mid, mulVec_sub, dotProduct_sub, add_dotProduct,
    sub_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [symm_dot A hs da v, dotProduct_comm (A *ᵥ da) v, dotProduct_comm dw v,
    dotProduct_comm dw da]
  ring

end Midpoint

section PhaseBound

/-- Squared length of a real vector, without the integrality restriction. -/
def qform (V : Matrix ι ι ℝ) (x : ι → ℝ) := x ⬝ᵥ V *ᵥ x

lemma qform_linear (V : Matrix ι ι ℝ) (hs : Vᵀ = V) (a b : ℝ) (x y : ι → ℝ) :
    qform V (a • x + b • y) = a^2 * qform V x +
      2*a*b * (x ⬝ᵥ V *ᵥ y) + b^2 * qform V y := by
  simp only [qform, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [symm_dot V hs y x, dotProduct_comm (V *ᵥ y) x]
  ring

lemma midpoint_length (V : Matrix ι ι ℝ) (hs : Vᵀ = V)
    (hp : ∀ x, 0 ≤ qform V x) (v h : ι → ℝ) (P : ℝ) (hP : 0 ≤ P)
    (hv : qform V v ≤ 70^2 * P) (hh : qform V h ≤ 33^2 * P) :
    qform V (v - (2:ℝ)⁻¹ • h) ≤ 103^2 * P := by
  have hplus := hp ((1:ℝ) • v + (2:ℝ)⁻¹ • h)
  have he : v - (2:ℝ)⁻¹ • h = (1:ℝ) • v + (-(2:ℝ)⁻¹) • h := by
    rw [one_smul, neg_smul, sub_eq_add_neg]
  rw [he, qform_linear _ hs]
  rw [qform_linear _ hs] at hplus
  linarith only [hv, hh, hplus, hP]

variable [DecidableEq ι]

lemma qform_inverse (V : Matrix ι ι ℝ) (hu : IsUnit V.det) (d : ι → ℝ) :
    qform V (V⁻¹ *ᵥ d) = qform V⁻¹ d := by
  rw [qform, qform, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec, dotProduct_comm]

lemma weighted_pairing (V : Matrix ι ι ℝ) (hs : Vᵀ = V)
    (hp : ∀ x, 0 ≤ qform V x) (hu : IsUnit V.det)
    (v d : ι → ℝ) (P : ℝ)
    (hv : qform V v ≤ 103^2 * P) (hd : qform V⁻¹ d ≤ 33^2 * P) :
    |v ⬝ᵥ d| ≤ 103*33*P := by
  have hplus := hp ((33:ℝ) • v + (103:ℝ) • (V⁻¹ *ᵥ d))
  have hminus := hp ((33:ℝ) • v + (-103:ℝ) • (V⁻¹ *ᵥ d))
  rw [qform_linear _ hs, qform_inverse _ hu, mulVec_mulVec, mul_nonsing_inv _ hu,
    one_mulVec] at hplus hminus
  rw [abs_le]
  constructor <;> linarith only [hv, hd, hplus, hminus]

/-- A retained point at the reference center cannot acquire a large
phase difference. The proof uses the finite midpoint identity and two
nonnegative quadratic forms in place of a line integral. -/
theorem phase_bound (A V : Matrix ι ι ℝ) (ha : Aᵀ = A) (hs : Vᵀ = V)
    (hp : ∀ x, 0 ≤ qform V x) (hu : IsUnit V.det)
    (v w h k : ι → ℝ) (φ₀ φ₁ P : ℝ) (hP : 0 ≤ P)
    (hφ : φ₁ - φ₀ = mid w h k) (hv : qform V v ≤ 70^2 * P)
    (hn : qform V h + qform V⁻¹ (k - A *ᵥ h) ≤ 33^2 * P) :
    |(φ₁ + phase A (w+k) (v-h)) - (φ₀ + phase A w v)| ≤ 103*33*P := by
  have hdual := hp (V⁻¹ *ᵥ (k - A *ᵥ h))
  rw [qform_inverse _ hu] at hdual
  have hh : qform V h ≤ 33^2 * P := by linarith only [hdual, hn]
  have hd : qform V⁻¹ (k - A *ᵥ h) ≤ 33^2 * P := by linarith only [hp h, hn]
  have he : (φ₁ + phase A (w+k) (v-h)) - (φ₀ + phase A w v) =
      (φ₁ - φ₀) + phase A (w+k) (v-h) - phase A w v := by ring
  rw [he, hφ, midpoint_phase A ha]
  exact weighted_pairing V hs hp hu _ _ _ (midpoint_length V hs hp v h P hP hv hh) hd

end PhaseBound

section RealVectors

def liftVec (x : ι → ℝ) : ι → ℂ := fun i ↦ x i

omit [Fintype ι] in
lemma star_lift (x : ι → ℝ) : star (liftVec x) = liftVec x := by
  funext i
  change star (x i : ℂ) = x i
  rw [Complex.star_def, Complex.conj_ofReal]

omit [Fintype ι] in
lemma lift_sub (x y : ι → ℝ) : liftVec (x-y) = liftVec x - liftVec y := by
  funext i
  exact Complex.ofReal_sub _ _

variable [DecidableEq ι]

def liftMat (V : Matrix ι ι ℝ) : Matrix ι ι ℂ := Complex.ofRealHom.mapMatrix V

lemma lift_mul (V : Matrix ι ι ℝ) (x : ι → ℝ) :
    liftVec (V *ᵥ x) = liftMat V *ᵥ liftVec x :=
  funext (RingHom.map_mulVec Complex.ofRealHom V x)

lemma lift_quad (V : Matrix ι ι ℝ) (x : ι → ℝ) :
    (qform V x : ℂ) = liftVec x ⬝ᵥ liftMat V *ᵥ liftVec x := by
  rw [← lift_mul]
  exact RingHom.map_dotProduct Complex.ofRealHom x (V *ᵥ x)

lemma lift_inverse (V : Matrix ι ι ℝ) (hv : IsUnit V.det) :
    liftMat V⁻¹ = (liftMat V)⁻¹ := by
  have hl : IsUnit (liftMat V).det := by
    rw [liftMat, ← RingHom.map_det]
    exact hv.map Complex.ofRealHom
  have hprod : liftMat V⁻¹ * liftMat V = 1 := by
    rw [liftMat, liftMat, ← map_mul, nonsing_inv_mul _ hv, map_one]
  calc
    liftMat V⁻¹ = liftMat V⁻¹ * (liftMat V * (liftMat V)⁻¹) := by
      rw [mul_nonsing_inv _ hl, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, hprod, Matrix.one_mul]

lemma lift_im {T : Matrix ι ι ℂ} (hs : Tᵀ = T) : liftMat (imPart T) = imagGram T := by
  ext i j
  rw [imagGram_entry hs]
  rfl

lemma lift_re {T : Matrix ι ι ℂ} (hs : Tᵀ = T) :
    liftMat (T.map Complex.re) = realGram T := by
  ext i j
  rw [realGram_entry hs]
  rfl

/-- The exact real expression appearing in the displacement estimate. -/
def realMetric (T : Matrix ι ι ℂ) (h k : ι → ℝ) :=
  qform (imPart T) h + qform (imPart T)⁻¹ (k - T.map Complex.re *ᵥ h)

/-- The complex metric agrees with the real one before or after a block
operation. In particular the Gram matrix in this identity is the same
real matrix as in the determinant and shortest-vector bounds. -/
theorem metric_real {T : Matrix ι ι ℂ} (hs : Tᵀ = T) (hv : IsUnit (imPart T).det)
    (h k : ι → ℝ) :
    metric T (liftVec h) (liftVec k) = (realMetric T h k : ℂ) := by
  have hi : IsUnit (imagGram T).det := by
    rw [← lift_im hs, liftMat, ← RingHom.map_det]
    exact hv.map Complex.ofRealHom
  rw [metric_split T hs hi _ _ (star_lift _) (star_lift _), realMetric, Complex.ofReal_add,
    lift_quad, lift_quad, lift_inverse _ hv, lift_im hs, lift_sub, lift_mul, lift_re hs]

lemma real_nonneg_of_pullback (T N : Matrix ι ι ℂ) (hs : Tᵀ = T)
    (hn : IsUnit N.det) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (hgram : Nᴴ * imagGram T * N = diagonal (fun i ↦ (d i : ℂ))) (v : ι → ℝ) :
    0 ≤ qform (imPart T) v := by
  obtain ⟨x,hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr hn) (liftVec v)
  have he : (qform (imPart T) v : ℂ) = ((∑ j, d j * Complex.normSq (x j) : ℝ) : ℂ) := by
    rw [lift_quad, lift_im hs, ← diagonal_energy, ← hgram]
    conv_lhs =>
      lhs
      rw [← star_lift v]
    rw [← hx, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_assoc]
  rw [Complex.ofReal_inj.mp he]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hd j).le (Complex.normSq_nonneg _)

end RealVectors

section Endpoints

variable [DecidableEq ι]

theorem endpoint_geometry (A : Matrix (Axis ι) (Axis ι) ℤ) (ha : Aᵀ = A)
    (m : ℕ) (b u : Axis ι → ℕ) (hm : 0 < m)
    (hb : ∀ j, 0 < b j) (hu : ∀ j, 0 < u j)
    {k : ℕ} {T M N : Full ι} (p : Chain (initial A m b u) k T M N) :
    Tᵀ = T ∧ IsUnit N.det ∧ IsUnit (imPart T).det ∧ ∀ v, 0 ≤ qform (imPart T) v := by
  let T₀ := initial A m b u
  let d : Axis ι → ℝ := fun i ↦ ((u i : ℝ)/b i)^2
  have hd (i : Axis ι) : 0 < d i :=
    pow_pos (div_pos (by exact_mod_cast hu i) (by exact_mod_cast hb i)) _
  have h0 : T₀ᵀ = T₀ := initial_symm _ ha _ _ _
  have hp : 0 < (imPart T₀).det := by
    rw [initial_im, det_diagonal]
    exact Finset.prod_pos (fun i _ ↦ hd i)
  have hg : imagGram T₀ = diagonal (fun i ↦ (d i : ℂ)) := by
    rw [← lift_im h0, initial_im]
    ext i j
    change ((diagonal d i j : ℝ) : ℂ) = _
    rw [diagonal_apply, diagonal_apply]
    split <;> simp
  have hv := p.valid h0 (initial_cleared A m b u hm hb) hp
  have hn := denominator_of_initial M N T₀ hv.skew_eq d hd hg
  have ht : 0 < (imPart T).det := lt_of_lt_of_le (mul_pos (by positivity) hp) hv.growth
  refine ⟨hv.symm, hn, isUnit_iff_ne_zero.mpr ht.ne', ?_⟩
  exact real_nonneg_of_pullback T N hv.symm hn d hd
    ((gram_invariant T T₀ M N hv.represented hv.skew_eq).trans hg)

omit [DecidableEq ι] in
lemma qform_triangle (V : Matrix ι ι ℝ) (hs : Vᵀ = V) (hp : ∀ x, 0 ≤ qform V x)
    (x y : ι → ℝ) (a b P : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hx : qform V x ≤ a^2*P) (hy : qform V y ≤ b^2*P) :
    qform V (x+y) ≤ (a+b)^2*P := by
  have h := hp (b • x + (-a) • y)
  have hx' := mul_le_mul_of_nonneg_left hx (mul_pos hb (add_pos ha hb)).le
  have hy' := mul_le_mul_of_nonneg_left hy (mul_pos ha (add_pos ha hb)).le
  apply le_of_mul_le_mul_left _ (mul_pos ha hb)
  rw [show x+y = (1:ℝ) • x + (1:ℝ) • y by simp, qform_linear _ hs]
  rw [qform_linear _ hs] at h
  linarith only [h,hx',hy']

omit [DecidableEq ι] in
lemma qform_neg (V : Matrix ι ι ℝ) (h : ι → ℝ) :
    qform V (-h) = qform V h := by
  rw [qform, qform, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]

omit [DecidableEq ι] in
theorem shared_ellipsoid (V : Matrix ι ι ℝ) (hs : Vᵀ = V)
    (hp : ∀ x, 0 ≤ qform V x) (v h : ι → ℝ) (P : ℝ)
    (hh : qform V h ≤ 33^2*P) :
    (qform V v ≤ 70^2 * P → qform V (v-h) ≤ 103^2 * P) ∧
    (70^2 * P < qform V v → 37^2 * P < qform V (v-h)) := by
  constructor
  · intro hv
    rw [sub_eq_add_neg]
    have ht := qform_triangle V hs hp v (-h) 70 33 P (by norm_num) (by norm_num) hv
      (by rwa [qform_neg])
    norm_num at ht ⊢
    exact ht
  · intro hv
    by_contra! hf
    have ht := qform_triangle V hs hp (v-h) h 37 33 P (by norm_num) (by norm_num) hf hh
    rw [sub_add_cancel] at ht
    norm_num at ht hv
    exact hv.not_ge ht

end Endpoints

section Control

variable [DecidableEq ι]

/-- The two quantities transported along the segment of centers.
δ is the scalar phase difference between the two endpoints.
C₀ is the initial squared displacement in the metric. -/
def Control (T : Matrix ι ι ℂ) (w h k : ι → ℂ) (δ C₀ : ℂ) : Prop :=
  δ = mid w h k ∧ metric T h k = C₀

omit [DecidableEq ι] in
lemma mid_cast (w h k : ι → ℝ) :
    ((mid w h k : ℝ) : ℂ) = mid (liftVec w) (liftVec h) (liftVec k) := by
  simp [mid, liftVec, dotProduct]

theorem Control.start {T : Matrix ι ι ℂ} (hs : Tᵀ = T) (hv : IsUnit (imPart T).det)
    (a l h : ι → ℝ) :
    let A := T.map Complex.re
    Control T (liftVec (l + A *ᵥ a)) (liftVec h) (liftVec (A *ᵥ h))
      (↑(phase A l (a+h) - phase A l a : ℝ)) (qform (imPart T) h) := by
  have ha : (T.map Complex.re)ᵀ = T.map Complex.re := by
    ext i j
    rw [Matrix.transpose_apply, Matrix.map_apply, Matrix.map_apply,
      show T j i = T i j from congrArg (fun B : Matrix ι ι ℂ ↦ B i j) hs]
  refine ⟨?_, ?_⟩
  · rw [mid_initial _ ha, mid_cast]
  · rw [metric_real hs hv, realMetric, sub_self]
    simp [qform]

theorem Control.basis {T U : Matrix ι ι ℂ} {w h k : ι → ℂ} {δ C₀ : ℂ}
    (p : Control T w h k δ C₀) (hu : IsUnit U.det) (hr : Uᴴ = Uᵀ) :
    Control (Uᵀ*T*U) (Uᵀ *ᵥ w) (U⁻¹ *ᵥ h) (Uᵀ *ᵥ k) δ C₀ := by
  exact ⟨by rw [mid_basis _ hu, p.1], by rw [basis_metric _ _ hu hr, p.2]⟩

theorem Control.shift {T H : Matrix ι ι ℂ} {w h k : ι → ℂ} {δ C₀ : ℂ}
    (p : Control T w h k δ C₀) (hh : Hᵀ = H) (hr : Hᴴ = H) (a d : ι → ℂ) :
    Control (T-H) (shiftFreq H w a d) h (k-H*ᵥh)
      (δ + ((d ⬝ᵥ (a+h) - (a+h) ⬝ᵥ H *ᵥ (a+h)) -
        (d ⬝ᵥ a - a ⬝ᵥ H *ᵥ a))/2) C₀ := by
  exact ⟨by rw [p.1, mid_shift H hh], by rw [shift_metric H T hr, p.2]⟩

theorem Control.poisson {z : ℂ} {t : ι → ℂ} {W : Matrix ι ι ℂ}
    {w da dw δ C₀ : ℂ} {u h k : ι → ℂ}
    (p : Control (period z t W) (pair w u) (pair da h) (pair dw k) δ C₀)
    (hz : z ≠ 0) (hw : Wᵀ = W) (a : ℂ) :
    Control (after z t W) (pair (-a) u) (pair dw h) (pair (-da) k)
      (δ - ((a+da)*(w+dw)-a*w)) C₀ := by
  refine ⟨by rw [p.1, mid_poisson], ?_⟩
  exact (poisson_dual hz t W hw da dw h k).symm.trans p.2

theorem Control.bounds {T : Matrix ι ι ℂ} {w h k : ι → ℝ} {φ₀ φ₁ C₀ P : ℝ}
    (p : Control T (liftVec w) (liftVec h) (liftVec k) (↑(φ₁-φ₀ : ℝ)) C₀)
    (hs : Tᵀ = T) (hu : IsUnit (imPart T).det)
    (hp : ∀ x, 0 ≤ qform (imPart T) x) (hP : 0 ≤ P) (hc : C₀ ≤ 33^2*P)
    (v : ι → ℝ) :
    let V := imPart T
    let A := T.map Complex.re
    qform V h ≤ 33^2*P ∧
    (qform V v ≤ 70^2*P →
      qform V (v-h) ≤ 103^2*P ∧
      |(φ₁ + phase A (w+k) (v-h)) - (φ₀ + phase A w v)| ≤ 103*33*P) ∧
    (70^2*P < qform V v → 37^2*P < qform V (v-h)) := by
  have hh := p.1
  rw [← mid_cast, Complex.ofReal_inj] at hh
  have hn := p.2
  rw [metric_real hs hu, Complex.ofReal_inj] at hn
  have hsum := hn.le.trans hc
  unfold realMetric at hsum
  have ha : (T.map Complex.re)ᵀ = T.map Complex.re := by
    ext i j
    rw [Matrix.transpose_apply, Matrix.map_apply, Matrix.map_apply,
      show T j i = T i j from congrArg (fun B : Matrix ι ι ℂ ↦ B i j) hs]
  have hv : (imPart T)ᵀ = imPart T := by
    ext i j
    rw [imPart, Matrix.transpose_apply, Matrix.map_apply, Matrix.map_apply,
      show T j i = T i j from congrArg (fun B : Matrix ι ι ℂ ↦ B i j) hs]
  have hdual := hp ((imPart T)⁻¹ *ᵥ (k - T.map Complex.re *ᵥ h))
  rw [qform_inverse _ hu] at hdual
  have hlen : qform (imPart T) h ≤ 33^2*P := by linarith only [hdual, hsum]
  obtain ⟨hin,hout⟩ := shared_ellipsoid _ hv hp v h P hlen
  refine ⟨hlen, ?_, hout⟩
  intro hkeep
  exact ⟨hin hkeep, phase_bound _ _ ha hv hp hu v w h k φ₀ φ₁ P hP hh hkeep hsum⟩

end Control

section Amplitudes

variable [DecidableEq ι]

/-- Fourth-power form of |C| = |det N|^(-1/2). Translations keep
both C and N unchanged. -/
def Amplitude (C : ℂ) (N : Matrix ι ι ℂ) : Prop :=
  Complex.normSq C ^ 2 * Complex.normSq N.det = 1

lemma Amplitude.start : Amplitude 1 (1 : Matrix ι ι ℂ) := by
  simp [Amplitude]

theorem Amplitude.basis {C : ℂ} {N U : Matrix ι ι ℂ}
    (h : Amplitude C N) (hu : IsUnit U.det)
    (hc : ∀ i j, Gaussian (U i j)) (hi : ∀ i j, Gaussian (U⁻¹ i j)) :
    Amplitude C (U⁻¹*N) := by
  have hu' : Complex.normSq U⁻¹.det = 1 := by
    have hx : Complex.normSq (U.det * U⁻¹.det) = 1 := by
      rw [← Matrix.det_mul, mul_nonsing_inv _ hu, det_one, map_one]
    rwa [Complex.normSq_mul, unimodular_norm U hu hc hi, one_mul] at hx
  rw [Amplitude, det_mul, Complex.normSq_mul, hu', one_mul]
  exact h

theorem Amplitude.poisson {C z r : ℂ} {M N : Full ι}
    (h : Amplitude C N) (hz : z ≠ 0) (t : ι → ℂ) (W : Matrix ι ι ℂ)
    (hperiod : period z t W * N = M) (hr : r^2 = -Complex.I*z) :
    Amplitude (C/r) (splice M N) := by
  have hsq : Complex.normSq r ^ 2 = Complex.normSq z := by
    rw [← map_pow, hr, Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_I, one_mul]
  have hn := (Complex.normSq_pos.mpr hz).ne'
  have hdet := (row_change hz t W M N hperiod).2.2
  rw [Amplitude, hdet, Complex.normSq_mul, Complex.normSq_div, div_pow, hsq,
    ← mul_assoc, div_mul_cancel₀ _ hn]
  exact h

theorem Amplitude.bound {C : ℂ} {N : Matrix ι ι ℂ} {d : ι → ℕ}
    (h : Amplitude C N) (hd : ∀ i, 0 < d i) (hc : Cleared d N) :
    ‖C‖ ≤ Real.sqrt ((∏ i, d i : ℕ) : ℝ) := by
  have hn : N.det ≠ 0 := by
    intro h0
    rw [Amplitude, h0, map_zero, mul_zero] at h
    exact zero_ne_one h
  rw [Real.le_sqrt (norm_nonneg C) (by positivity), Complex.sq_norm,
    ← sq_le_sq₀ (Complex.normSq_nonneg _) (by positivity)]
  apply le_of_mul_le_mul_right _ (Complex.normSq_pos.mpr hn)
  rw [show Complex.normSq C ^ 2 * Complex.normSq N.det = 1 from h, mul_comm]
  exact cleared_det_lower d hd N hc hn

end Amplitudes

end BinaryEC.Poisson
