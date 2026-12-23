import PoissonAlgebra
import Duplication
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Poisson transformations for the complete complex theta series

This file checks the three transformations of `paper/analytic.tex` and
connects the matrix steps in `PoissonAlgebra` to absolutely convergent
complex series. The index type can be any finite type. For a distinguished
coordinate the type is `Axis ι = Unit ⊕ ι`, including the one-dimensional
case when `ι` is empty.

* `fourier_mode`, `one_dimensional`, and `centered_poisson_integral` prove
  the shifted Gaussian transform and Poisson identity for an arbitrary
  complex linear coefficient. `root_positive` and `root_unique` check the
  branch of the square root of -i z for Im z > 0.
* `Pos.absolute` proves absolute convergence from positive definiteness.
  `poisson_full`, `basis`, and `shift_full` check the phase updates, with
  integral unimodular change of basis and integral symmetric translation.
* `transport` proves simultaneous validity for every state and every pair
  of states along a supplied chain, assuming symmetry and positive
  imaginary part at the entrance. `initial_transport` includes denominator
  and amplitude estimates for rational phases and diagonal Gaussian data.
  In `initialSum` the phase is xᵀAx/2+lᵀx. A separate constant phase
  multiplies the entire result by its additive exponential.
* `Transport.to_full` and `Transport.pivot` connect to `Duplication`.
  `Transport.window` controls the common reference ellipsoid.
  `Transport.quadratics`, `Family.exponent`, and `Linked.exponent_bound`
  certify the rational quadratic dependence and the bound 20000 P at
  each retained lattice point under the displayed displacement and
  fine-coordinate bounds.

A reduction chain is input. Construction of a reduced basis, heights of
the rational coefficients, and costs of evaluating elementary functions
are separate from these exact analytic identities.
-/

noncomputable section

namespace BinaryEC.ThetaPoisson

open Matrix Complex BinaryEC.Poisson
open scoped BigOperators Real

/-- Additive exponential with the positive 2πi convention. -/
def E (x : ℂ) := Complex.exp (2 * (π : ℂ) * I * x)

lemma E_add (x y : ℂ) : E (x+y) = E x * E y := by
  rw [E, E, E, mul_add, Complex.exp_add]

lemma E_int (k : ℤ) : E k = 1 := by
  rw [E,mul_comm,Complex.exp_int_mul_two_pi_mul_I]

lemma E_sub_int (x : ℂ) (k : ℤ) : E (x-k) = E x := by
  rw [sub_eq_add_neg, ← Int.cast_neg, E_add,E_int,mul_one]

lemma E_ne_zero (x : ℂ) : E x ≠ 0 := Complex.exp_ne_zero _

lemma E_real (x : ℝ) : E x = Duplication.wave x := by
  rw [E,Duplication.wave]
  congr 1
  push_cast
  ring

/-- Principal square root of -i z. -/
def root (z : ℂ) : ℂ := (-I*z) ^ (1/2:ℂ)

lemma root_sq (z : ℂ) : root z ^ 2 = -I*z := by
  rw [root,one_div,Complex.cpow_ofNat_inv_pow]

lemma rotated_pos {z : ℂ} (hz : 0 < z.im) : 0 < (-I*z).re := by
  simpa [Complex.mul_re] using hz

lemma root_positive {z : ℂ} (hz : 0 < z.im) : 0 < (root z).re := by
  let b := -I*z
  have hb : 0 < b.re := rotated_pos hz
  have hb' : b ≠ 0 := fun he => by rw [he,Complex.zero_re] at hb; exact lt_irrefl _ hb
  have hl := Complex.neg_pi_lt_arg b
  have hu : b.arg < π := Complex.arg_lt_pi_iff.mpr (.inl hb.le)
  change 0 < (b ^ (1/2:ℂ)).re
  rw [Complex.cpow_def_of_ne_zero hb',Complex.exp_re]
  apply mul_pos (Real.exp_pos _)
  apply Real.cos_pos_of_mem_Ioo
  rw [← mul_div_assoc,mul_one,Complex.div_ofNat_im,Complex.log_im]
  constructor <;> linarith

lemma root_nonzero {z : ℂ} (hz : 0 < z.im) : root z ≠ 0 := by
  intro he
  have h := root_positive hz
  rw [he,Complex.zero_re] at h
  exact lt_irrefl _ h

theorem root_unique {z r : ℂ} (h : r^2 = -I*z) (hr : 0 < r.re) : r = root z := by
  rw [root,← h,one_div,Complex.sq_cpow_two_inv hr]

/-- x is the integer index before Poisson summation. -/
def gaussian (z a h : ℂ) (x : ℤ) : ℂ :=
  E (z * ((x:ℂ)-a)^2/2 + h*((x:ℂ)-a))

/-- j is the integer Fourier index. The prefactor 1/root z is kept outside. -/
def mode (z a h : ℂ) (j : ℤ) : ℂ :=
  E (-(j:ℂ)*a - (h-j)^2/(2*z))

lemma gaussian_summable {z : ℂ} (hz : 0 < z.im) (a h : ℂ) :
    Summable (fun n => ‖gaussian z a h n‖) := by
  apply summable_norm_iff.mpr
  have hh := (summable_jacobiTheta₂_term_iff (h-z*a) z).mpr hz
  apply (hh.mul_left (E (z*a^2/2-h*a))).congr
  intro n
  rw [gaussian,E,E,jacobiTheta₂_term,← Complex.exp_add]
  congr 1
  ring

lemma mode_summable {z : ℂ} (hz : 0 < z.im) (a h : ℂ) :
    Summable (fun n => ‖mode z a h n‖) := by
  have hz' : 0 < (-1/z).im := by
    rw [new_pivot]
    exact div_pos hz (Complex.normSq_pos.mpr (positive_im_ne_zero hz))
  apply summable_norm_iff.mpr
  have hh := (summable_jacobiTheta₂_term_iff (h/z-a) (-1/z)).mpr hz'
  apply (hh.mul_left (E (-h^2/(2*z)))).congr
  intro n
  rw [mode,E,E,jacobiTheta₂_term,← Complex.exp_add]
  congr 1
  have hn := positive_im_ne_zero hz
  field_simp
  ring

lemma gaussian_expansion (z a h : ℂ) (x : ℤ) :
    gaussian z a h x =
      E (z*a^2/2-h*a) * Complex.exp
        (-(π:ℂ) * (-I*z) * (x:ℂ)^2 + 2 * π * (I*(h-z*a)) * x) := by
  rw [gaussian,E,E,← Complex.exp_add]
  congr 1
  ring

lemma mode_expansion {z : ℂ} (hz : z ≠ 0) (a h : ℂ) (j : ℤ) :
    E (z*a^2/2-h*a) * Complex.exp
      (-(π:ℂ) / (-I*z) * ((j:ℂ) + I * (I*(h-z*a)))^2) = mode z a h j := by
  rw [mode,E,E,← Complex.exp_add,← mul_assoc I I,Complex.I_mul_I]
  congr 1
  have hI := Complex.I_ne_zero
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- The centered complex Gaussian Poisson formula, allowing arbitrary
complex linear coefficient h. This is needed when off-axis entries
of the period matrix are not real. Both sides converge absolutely. -/
theorem one_dimensional {z : ℂ} (hz : 0 < z.im) (a h : ℂ) :
    (∑' n : ℤ, gaussian z a h n) = (1 / root z) * ∑' j : ℤ, mode z a h j := by
  simp_rw [gaussian_expansion]
  rw [tsum_mul_left,Complex.tsum_exp_neg_quadratic (rotated_pos hz),mul_left_comm,
    ← tsum_mul_left]
  congr 1
  exact tsum_congr (mode_expansion (positive_im_ne_zero hz) a h)

end BinaryEC.ThetaPoisson

namespace BinaryEC.ThetaPoisson
open Matrix Complex BinaryEC.Poisson
open scoped BigOperators Real FourierTransform

/-! ## The displayed modes are the actual Fourier coefficients -/

def profile (z a h : ℂ) (x : ℝ) :=
  E (z*((x:ℂ)-a)^2/2+h*((x:ℂ)-a))

lemma profile_integer (z a h : ℂ) (n : ℤ) : profile z a h n = gaussian z a h n := by
  rw [profile,Complex.ofReal_intCast,gaussian]

lemma profile_expansion (z a h : ℂ) : profile z a h =
    E (z*a^2/2-h*a) •
      (fun x : ℝ => Complex.exp
        (-(π:ℂ) * (-I*z) * (x:ℂ)^2 + 2 * π * (I*(h-z*a)) * x)) := by
  funext x
  rw [profile,Pi.smul_apply,smul_eq_mul,E,E,← Complex.exp_add]
  congr 1
  ring

theorem profile_integrable {z : ℂ} (hz : 0 < z.im) (a h : ℂ) :
    MeasureTheory.Integrable (profile z a h) MeasureTheory.volume := by
  rw [profile_expansion]
  apply (MeasureTheory.integrable_smul_iff (E_ne_zero _) _).mpr
  have hb : 0 < ((π:ℂ)*(-I*z)).re := by
    rw [Complex.re_ofReal_mul]
    exact mul_pos Real.pi_pos (rotated_pos hz)
  simpa only [neg_mul,add_zero] using
    integrable_cexp_quadratic hb (2*π*(I*(h-z*a))) 0

lemma fourier_const (k : ℂ) (f : ℝ → ℂ) : 𝓕 (k • f) = k • 𝓕 f := by
  funext x
  simp only [Pi.smul_apply,Real.fourier_real_eq_integral_exp_smul,smul_eq_mul]
  simp_rw [mul_left_comm _ k (f _)]
  exact MeasureTheory.integral_const_mul k (fun v : ℝ =>
     Complex.exp (↑(-2*π*v*x) * I) * f v)

/-- Mathlib's real Fourier transform has the negative sign in the exponent. -/
theorem fourier_mode {z : ℂ} (hz : 0 < z.im) (a h : ℂ) (j : ℤ) :
    𝓕 (profile z a h) (j:ℝ) = (1/root z) * mode z a h j := by
  rw [profile_expansion,fourier_const,
    fourier_gaussian_pi' (rotated_pos hz) (I*(h-z*a)),Pi.smul_apply,smul_eq_mul]
  rw [Complex.ofReal_intCast,mul_left_comm,mode_expansion (positive_im_ne_zero hz)]
  rfl

theorem centered_poisson_integral {z : ℂ} (hz : 0 < z.im) (a h : ℂ) :
    (∑' n : ℤ, profile z a h n) =
      ∑' j : ℤ, ∫ x : ℝ, Complex.exp (↑(-2*π*x*(j:ℝ)) * I) * profile z a h x := by
  have ht (j : ℤ) : (∫ x : ℝ, Complex.exp (↑(-2*π*x*(j:ℝ)) * I) * profile z a h x) =
      (1/root z)*mode z a h j := by
    simpa only [Real.fourier_real_eq_integral_exp_smul,smul_eq_mul] using fourier_mode hz a h j
  simp_rw [profile_integer,ht]
  rw [tsum_mul_left,one_dimensional hz]

end BinaryEC.ThetaPoisson

namespace BinaryEC.ThetaPoisson
open Matrix Complex BinaryEC.Poisson
open scoped BigOperators Real

/-! ## The lattice sum and absolute convergence on an arbitrary finite index type -/

variable {ι κ : Type*}

/-- Complex coordinates of an integer lattice vector. -/
def ints (x : ι → ℤ) : ι → ℂ := fun i => (x i : ℂ)

variable [Fintype ι] [Fintype κ]

def summand (T : Matrix ι ι ℂ) (a w : ι → ℝ) (x : ι → ℤ) : ℂ :=
  E (phase T (liftVec w) (ints x - liftVec a))

def theta (T : Matrix ι ι ℂ) (a w : ι → ℝ) : ℂ :=
  ∑' x : ι → ℤ, summand T a w x

def Pos (T : Matrix ι ι ℂ) : Prop :=
  ∀ v : ι → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (imPart T) *ᵥ v

lemma dot_pull {K : Type*} [CommRing K] (e : κ ≃ ι) (u v : ι → K) :
    (u ∘ e) ⬝ᵥ (v ∘ e) = u ⬝ᵥ v :=
  e.sum_comp (fun i => u i * v i)

lemma mul_pull {K : Type*} [CommRing K] (e : κ ≃ ι) (T : Matrix ι ι K) (v : ι → K) :
    (T.submatrix e e) *ᵥ (v ∘ e) = (T *ᵥ v) ∘ e := by
  funext i
  exact dot_pull e (T (e i)) v

lemma phase_pull (e : κ ≃ ι) (T : Matrix ι ι ℂ) (w x : ι → ℂ) :
    phase (T.submatrix e e) (w ∘ e) (x ∘ e) = phase T w x := by
  rw [phase,mul_pull,dot_pull,dot_pull,phase]

lemma summand_pull (e : κ ≃ ι) (T : Matrix ι ι ℂ) (a w : ι → ℝ) (x : ι → ℤ) :
    summand (T.submatrix e e) (a ∘ e) (w ∘ e) (x ∘ e) = summand T a w x := by
  unfold summand
  exact congrArg E (phase_pull e T (liftVec w) (ints x-liftVec a))

def indexEquiv (e : κ ≃ ι) : (κ → ℤ) ≃ (ι → ℤ) :=
  e.arrowCongr (Equiv.refl ℤ)

lemma summand_reindex (e : κ ≃ ι) (T : Matrix ι ι ℂ) (a w : ι → ℝ) (y : κ → ℤ) :
    summand T a w (indexEquiv e y) = summand (T.submatrix e e) (a ∘ e) (w ∘ e) y := by
  rw [← summand_pull e]
  have h : indexEquiv e y ∘ e = y := by
    funext i
    simp [indexEquiv]
  rw [h]

theorem theta_reindex (e : κ ≃ ι) (T : Matrix ι ι ℂ) (a w : ι → ℝ) :
    theta T a w = theta (T.submatrix e e) (a ∘ e) (w ∘ e) := by
  rw [theta,← (indexEquiv e).tsum_eq,theta]
  exact tsum_congr (summand_reindex e T a w)

theorem Pos.pull {T : Matrix ι ι ℂ} (hT : Pos T) (e : κ ≃ ι) :
    Pos (T.submatrix e e) := by
  intro v hv
  let x := v ∘ e.symm
  have hx : x ∘ e = v := by funext i; simp [x]
  have hn : x ≠ 0 := by
    intro h
    apply hv
    rw [← hx,h]
    rfl
  rw [← hx]
  change 0 < (x ∘ e) ⬝ᵥ (imPart T).submatrix e e *ᵥ (x ∘ e)
  rw [mul_pull,dot_pull]
  exact hT x hn

section Finite

variable {d : ℕ}

def array (T : Matrix (Fin d) (Fin d) ℂ) : Duplication.Period d := fun i j => T i j

lemma finite_sqdist (T : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℝ) :
    v ⬝ᵥ imPart T *ᵥ v = Duplication.sqdist (array T) v := by
  simp only [dotProduct,mulVec,imPart,Matrix.map_apply,Finset.mul_sum,Duplication.sqdist,array]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma finite_phase (T : Matrix (Fin d) (Fin d) ℂ) (a w : Fin d → ℝ) (x : Fin d → ℤ) :
    phase T (liftVec w) (ints x-liftVec a) =
      Duplication.q (array T) (Duplication.embed x-a) +
      (Duplication.dot w (Duplication.embed x-a) : ℂ) := by
  unfold phase
  congr 1
  · simp only [dotProduct,mulVec,Finset.mul_sum,div_eq_mul_inv,Finset.sum_mul,
      Duplication.q,array,ints,liftVec,Pi.sub_apply,Duplication.embed]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    ring
  · simp [dotProduct,liftVec,ints,Duplication.dot,Duplication.embed]

theorem finite_summand (T : Matrix (Fin d) (Fin d) ℂ) (a w : Fin d → ℝ) (x : Fin d → ℤ) :
    summand T a w x = Duplication.term (array T) a w x := by
  rw [summand,finite_phase,Duplication.term_convention]
  rfl

/-- Compatibility with the series used for duplication and the Walsh transform. -/
theorem finite_theta (T : Matrix (Fin d) (Fin d) ℂ) (a w : Fin d → ℝ) :
    theta T a w = Duplication.theta (array T) a w :=
  tsum_congr (finite_summand T a w)

theorem Pos.to_array {T : Matrix (Fin d) (Fin d) ℂ} (hT : Pos T) :
    Duplication.PositiveImag (array T) := by
  intro v hv
  rw [← finite_sqdist]
  exact hT v hv

end Finite

/-- Summability follows from positivity, by reindexing to the finite tuples
in the absolute-convergence theorem of Duplication. -/
theorem Pos.absolute {T : Matrix ι ι ℂ} (hT : Pos T) (a w : ι → ℝ) :
    Summable (fun x => ‖summand T a w x‖) := by
  let e := (Fintype.equivFin ι).symm
  rw [← (indexEquiv e).summable_iff]
  have h := ((hT.pull e).to_array.absolute (a ∘ e)).terms (w ∘ e)
  apply h.congr
  intro y
  simp only [Function.comp_apply,summand_reindex,finite_summand]

/-- Split the first coordinate, keeping the remaining coordinates outermost. -/
def split (ι : Type*) : ((ι → ℤ) × ℤ) ≃ (Axis ι → ℤ) where
  toFun p := pair p.2 p.1
  invFun x := (fun i => x (.inr i), x (.inl ()))
  left_inv p := rfl
  right_inv x := by funext i; cases i <;> rfl

theorem Pos.slices {T : Matrix (Axis ι) (Axis ι) ℂ} (hT : Pos T)
    (a w : Axis ι → ℝ) :
    theta T a w = ∑' y : ι → ℤ, ∑' n : ℤ, summand T a w (pair n y) := by
  let f := summand T a w
  have h : Summable (f ∘ split ι) := (split ι).summable_iff.mpr (hT.absolute a w).of_norm
  calc
    _ = ∑' p, (f ∘ split ι) p := ((split ι).tsum_eq f).symm
    _ = _ := h.tsum_prod

end BinaryEC.ThetaPoisson

namespace BinaryEC.ThetaPoisson
open Matrix Complex BinaryEC.Poisson
open scoped BigOperators Real
variable {ι : Type*} [Fintype ι]

/-! ## Positivity is preserved without an analytic assumption on the child sum. -/

theorem pivot_positive {z : ℂ} {t : ι → ℂ} {W : Matrix ι ι ℂ}
    (hT : Pos (period z t W)) : 0 < z.im := by
  have hn : pair 1 (0 : ι → ℝ) ≠ 0 := by
    intro he
    have h := congrFun he (.inl ())
    exact one_ne_zero (α := ℝ) h
  have h := hT _ hn
  rw [im_period,period_mul,pair_dot] at h
  simpa using h

theorem schur_positive {z : ℂ} {t : ι → ℂ} {W : Matrix ι ι ℂ}
    (hT : Pos (period z t W)) (v : ι → ℝ) (hv : v ≠ 0) :
    0 < v ⬝ᵥ schur z.im (fun i => (t i).im) (imPart W) *ᵥ v := by
  let u := fun i => (t i).im
  let x := -(u ⬝ᵥ v / z.im)
  have hn : pair x v ≠ 0 := fun he => hv (funext (fun i => congrFun he (.inr i)))
  have h := hT _ hn
  rw [im_period,schur_square (pivot_positive hT)] at h
  simpa only [x,u,neg_add_cancel,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_add] using h

theorem Pos.after_step {z : ℂ} {t : ι → ℂ} {W : Matrix ι ι ℂ}
    (hT : Pos (period z t W)) : Pos (after z t W) := by
  have hz := pivot_positive hT
  have hy : 0 < (-1/z).im := by
    rw [new_pivot]
    exact div_pos hz (Complex.normSq_pos.mpr (positive_im_ne_zero hz))
  intro y hn
  let x := y (.inl ())
  let v := fun i => y (.inr i)
  have he : y = pair x v := by funext i; cases i <;> rfl
  rw [he,after,im_period,schur_square hy,schur_invariant hz]
  by_cases hv : v = 0
  · have hx : x ≠ 0 := by
      intro hx
      apply hn
      rw [he,hv,hx]
      funext i
      cases i <;> rfl
    rw [hv,dotProduct_zero,zero_div,add_zero,zero_dotProduct,add_zero]
    exact mul_pos hy (sq_pos_of_ne_zero hx)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hy.le (sq_nonneg _))
      (schur_positive hT v hv)

/-! ## Factoring the individual rows -/

omit [Fintype ι] in
lemma ints_pair (n : ℤ) (y : ι → ℤ) : ints (pair n y) = pair (n:ℂ) (ints y) := by
  funext i
  cases i <;> rfl

omit [Fintype ι] in
lemma lift_pair (a : ℝ) (c : ι → ℝ) : liftVec (pair a c) = pair (a:ℂ) (liftVec c) := by
  funext i
  cases i <;> rfl

theorem block_phase (z x w : ℂ) (t u v : ι → ℂ) (W : Matrix ι ι ℂ) :
    phase (period z t W) (pair w u) (pair x v) =
    phase W u v + (z*x^2/2 + (t ⬝ᵥ v + w)*x) := by
  rw [phase,period_mul,pair_dot,pair_dot,dotProduct_add,dotProduct_smul,
    smul_eq_mul,dotProduct_comm v t,phase]
  ring

theorem factor_original (z : ℂ) (t : ι → ℂ) (W : Matrix ι ι ℂ)
    (a w : ℝ) (c u : ι → ℝ) (y : ι → ℤ) (n : ℤ) :
    summand (period z t W) (pair a c) (pair w u) (pair n y) =
    summand W c u y * gaussian z a (t ⬝ᵥ (ints y-liftVec c)+w) n := by
  rw [summand,ints_pair,lift_pair,lift_pair,pair_sub,block_phase,E_add]
  rfl

theorem factor_mode (z : ℂ) (t : ι → ℂ) (W : Matrix ι ι ℂ)
    (a w : ℝ) (c u : ι → ℝ) (y : ι → ℤ) (j : ℤ) :
    summand W c u y * mode z a (t ⬝ᵥ (ints y-liftVec c)+w) j =
    E (-(a:ℂ)*w) * summand (after z t W) (pair w c) (pair (-a) u) (pair j y) := by
  rw [summand,mode,summand,ints_pair,lift_pair,lift_pair,Complex.ofReal_neg,
    pair_sub,← E_add,← E_add]
  congr 1
  have h := poisson_phase z a w j 0 t (liftVec u) (ints y-liftVec c) W
  rw [zero_add,zero_sub] at h
  linear_combination -h

theorem poisson_slice {z : ℂ} (hz : 0 < z.im) (t : ι → ℂ) (W : Matrix ι ι ℂ)
    (a w : ℝ) (c u : ι → ℝ) (y : ι → ℤ) :
    (∑' n, summand (period z t W) (pair a c) (pair w u) (pair n y)) =
    (1/root z) * (E (-(a:ℂ)*w) *
      ∑' j, summand (after z t W) (pair w c) (pair (-a) u) (pair j y)) := by
  simp_rw [factor_original]
  rw [tsum_mul_left,one_dimensional hz,mul_left_comm]
  refine congrArg (HMul.hMul _) ?_
  rw [← tsum_mul_left,← tsum_mul_left]
  exact tsum_congr (factor_mode z t W a w c u y)

/-- Full infinite-sum change on one axis. The dependence on the remaining
coordinates is a genuine complex linear term in the scalar Gaussian. -/
theorem poisson {z : ℂ} {t : ι → ℂ} {W : Matrix ι ι ℂ}
    (hT : Pos (period z t W)) (a w : ℝ) (c u : ι → ℝ) :
    theta (period z t W) (pair a c) (pair w u) =
    (1/root z) * (E (-(a:ℂ)*w) *
      theta (after z t W) (pair w c) (pair (-a) u)) := by
  rw [hT.slices,hT.after_step.slices]
  simp_rw [poisson_slice (pivot_positive hT) t W a w c u]
  rw [tsum_mul_left,tsum_mul_left]

/-- The equality in the manuscript with accumulated prefactor C and real phase φ. -/
theorem poisson_full {z : ℂ} {t : ι → ℂ} {W : Matrix ι ι ℂ}
    (hT : Pos (period z t W)) (C : ℂ) (φ a w : ℝ) (c u : ι → ℝ) :
    C * E φ * theta (period z t W) (pair a c) (pair w u) =
    (C / root z) * E ((φ-a*w : ℝ) : ℂ) *
      theta (after z t W) (pair w c) (pair (-a) u) := by
  rw [poisson hT,Complex.ofReal_sub,Complex.ofReal_mul,sub_eq_add_neg,
    E_add,neg_mul]
  ring

end BinaryEC.ThetaPoisson

namespace BinaryEC.ThetaPoisson
open Matrix Complex BinaryEC.Poisson
open scoped BigOperators Real

/-! ## Integer basis change -/

variable {ι : Type*}

def realMat (U : Matrix ι ι ℤ) : Matrix ι ι ℝ := U.map (Int.castRingHom ℝ)
def complexMat (U : Matrix ι ι ℤ) : Matrix ι ι ℂ := U.map (Int.castRingHom ℂ)

lemma complex_entry (U : Matrix ι ι ℤ) (i j : ι) : complexMat U i j = (U i j : ℂ) := rfl
lemma real_entry (U : Matrix ι ι ℤ) (i j : ι) : realMat U i j = (U i j : ℝ) := rfl

lemma matrix_cast (U : Matrix ι ι ℤ) : complexMat U = (realMat U).map Complex.ofRealHom := by
  ext i j
  change (U i j : ℂ) = ((U i j : ℝ) : ℂ)
  rw [Complex.ofReal_intCast]

variable [Fintype ι]

lemma int_action (U : Matrix ι ι ℤ) (x : ι → ℤ) :
    ints (U *ᵥ x) = complexMat U *ᵥ ints x :=
  funext (RingHom.map_mulVec (Int.castRingHom ℂ) U x)

lemma im_left (A : Matrix ι ι ℝ) (T : Matrix ι ι ℂ) :
    imPart (A.map Complex.ofRealHom * T) = A * imPart T := by
  ext i j
  simp only [imPart,Matrix.map_apply,Matrix.mul_apply,Complex.im_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact Complex.im_ofReal_mul _ _

lemma im_right (T : Matrix ι ι ℂ) (A : Matrix ι ι ℝ) :
    imPart (T * A.map Complex.ofRealHom) = imPart T * A := by
  ext i j
  simp only [imPart,Matrix.map_apply,Matrix.mul_apply,Complex.im_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact Complex.im_mul_ofReal _ _

lemma im_congruence (T : Matrix ι ι ℂ) (U : Matrix ι ι ℤ) :
    imPart ((complexMat U)ᵀ * T * complexMat U) = (realMat U)ᵀ * imPart T * realMat U := by
  rw [matrix_cast,← Matrix.transpose_map,im_right,im_left]

variable [DecidableEq ι]

lemma det_unit_real (U : Matrix ι ι ℤ) (hu : IsUnit U.det) :
    IsUnit (realMat U).det := by
  change IsUnit ((Int.castRingHom ℝ).mapMatrix U).det
  rw [← RingHom.map_det]
  exact hu.map _

lemma det_unit_complex (U : Matrix ι ι ℤ) (hu : IsUnit U.det) :
    IsUnit (complexMat U).det := by
  change IsUnit ((Int.castRingHom ℂ).mapMatrix U).det
  rw [← RingHom.map_det]
  exact hu.map _

def basisEquiv (U : Matrix ι ι ℤ) (hu : IsUnit U.det) :
    (ι → ℤ) ≃ (ι → ℤ) where
  toFun x := U *ᵥ x
  invFun x := U⁻¹ *ᵥ x
  left_inv x := by dsimp only; rw [mulVec_mulVec,nonsing_inv_mul _ hu,one_mulVec]
  right_inv x := by dsimp only; rw [mulVec_mulVec,mul_nonsing_inv _ hu,one_mulVec]

theorem Pos.basis {T : Matrix ι ι ℂ} (hT : Pos T)
    (U : Matrix ι ι ℤ) (hu : IsUnit U.det) : Pos ((complexMat U)ᵀ * T * complexMat U) := by
  intro v hv
  have h : realMat U *ᵥ v ≠ 0 := by
    intro he
    apply hv
    have h' := congrArg ((realMat U)⁻¹ *ᵥ ·) he
    rwa [mulVec_mulVec,nonsing_inv_mul _ (det_unit_real U hu),one_mulVec,mulVec_zero] at h'
  rw [im_congruence,← mulVec_mulVec,← mulVec_mulVec,
    dotProduct_mulVec,← mulVec_transpose,Matrix.transpose_transpose]
  exact hT _ h

lemma lift_realMat (U : Matrix ι ι ℤ) : liftMat (realMat U) = complexMat U := (matrix_cast U).symm

lemma lift_transpose (A : Matrix ι ι ℝ) : liftMat Aᵀ = (liftMat A)ᵀ := rfl

theorem basis_term (T : Matrix ι ι ℂ) (a w : ι → ℝ)
    (U : Matrix ι ι ℤ) (hu : IsUnit U.det) (x : ι → ℤ) :
    summand T a w (U *ᵥ x) =
    summand ((complexMat U)ᵀ*T*complexMat U)
      ((realMat U)⁻¹ *ᵥ a) ((realMat U)ᵀ *ᵥ w) x := by
  rw [summand,summand,int_action,lift_mul,lift_mul,lift_transpose,
    lift_inverse _ (det_unit_real U hu),lift_realMat]
  have hc := det_unit_complex U hu
  rw [← basis_phase (complexMat U) T hc, mulVec_sub,mulVec_mulVec,
    nonsing_inv_mul _ hc,one_mulVec]

theorem basis (T : Matrix ι ι ℂ) (a w : ι → ℝ)
    (U : Matrix ι ι ℤ) (hu : IsUnit U.det) :
    theta T a w =
    theta ((complexMat U)ᵀ*T*complexMat U)
      ((realMat U)⁻¹ *ᵥ a) ((realMat U)ᵀ *ᵥ w) := by
  rw [theta,theta,← (basisEquiv U hu).tsum_eq]
  exact tsum_congr (basis_term T a w U hu)

/-! ## Symmetric integral period translation -/

def offset (H : Matrix ι ι ℤ) (a : ι → ℝ) :=
  ((realMat H).diag ⬝ᵥ a - a ⬝ᵥ realMat H *ᵥ a)/2

def shifted (H : Matrix ι ι ℤ) (a w : ι → ℝ) :=
  w + (2:ℝ)⁻¹ • (realMat H).diag - realMat H *ᵥ a

omit [Fintype ι] [DecidableEq ι] in
lemma lift_diag (H : Matrix ι ι ℤ) :
    liftVec (realMat H).diag = (complexMat H).diag := by
  rw [matrix_cast]
  rfl

lemma lift_offset (H : Matrix ι ι ℤ) (a : ι → ℝ) :
    (offset H a : ℂ) =
    ((complexMat H).diag ⬝ᵥ liftVec a - liftVec a ⬝ᵥ complexMat H *ᵥ liftVec a)/2 := by
  have he : (((realMat H).diag ⬝ᵥ a : ℝ) : ℂ) =
      (complexMat H).diag ⬝ᵥ liftVec a := by
    rw [← lift_diag]
    exact RingHom.map_dotProduct Complex.ofRealHom _ _
  rw [offset,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_sub,he]
  have hq := lift_quad (realMat H) a
  rw [qform,lift_realMat] at hq
  rw [hq]

lemma lift_shifted (H : Matrix ι ι ℤ) (a w : ι → ℝ) :
    liftVec (shifted H a w) =
      shiftFreq (complexMat H) (liftVec w) (liftVec a) (complexMat H).diag := by
  rw [shifted,shiftFreq,lift_sub,lift_mul,lift_realMat,← lift_diag]
  congr 1
  funext i
  simp [liftVec]

omit [DecidableEq ι] in
theorem Pos.shift {T : Matrix ι ι ℂ} (hT : Pos T) (H : Matrix ι ι ℤ) :
    Pos (T - complexMat H) := by
  have he : imPart (T-complexMat H) = imPart T := by
    ext i j
    simp [imPart,complex_entry]
  unfold Pos
  rw [he]
  exact hT

theorem shift_term (T : Matrix ι ι ℂ) (a w : ι → ℝ)
    (H : Matrix ι ι ℤ) (hh : Hᵀ = H) (x : ι → ℤ) :
    summand T a w x =
      E (offset H a) * summand (T-complexMat H) a (shifted H a w) x := by
  obtain ⟨k,hk⟩ := translation_integral H hh T (liftVec a) (liftVec w) x
  rw [summand,summand,← E_add,lift_offset,lift_shifted]
  exact (E_sub_int _ k).symm.trans (congrArg E hk.symm)

theorem shift (T : Matrix ι ι ℂ) (a w : ι → ℝ) (H : Matrix ι ι ℤ) (hh : Hᵀ = H) :
    theta T a w = E (offset H a) * theta (T-complexMat H) a (shifted H a w) := by
  rw [theta,theta,← tsum_mul_left]
  exact tsum_congr (shift_term T a w H hh)

theorem shift_full (T : Matrix ι ι ℂ) (a w : ι → ℝ) (C : ℂ) (φ : ℝ)
    (H : Matrix ι ι ℤ) (hh : Hᵀ = H) :
    C * E φ * theta T a w =
      C * E ((φ + offset H a : ℝ):ℂ) * theta (T-complexMat H) a (shifted H a w) := by
  rw [shift T a w H hh,Complex.ofReal_add,E_add]
  ring

end BinaryEC.ThetaPoisson

namespace BinaryEC.ThetaPoisson
open Matrix Complex BinaryEC.Poisson
open scoped BigOperators Real

/-! ## Shared analytic state for a reduction chain -/

variable {ι : Type*}

structure State (ι : Type*) where
  a : ι → ℝ
  w : ι → ℝ
  φ : ℝ

def blockState (a w φ : ℝ) (c u : ι → ℝ) : State (Axis ι) :=
  ⟨pair a c,pair w u,φ⟩

def turn (p : State (Axis ι)) : State (Axis ι) :=
  let i : Axis ι := .inl ()
  blockState (p.w i) (-(p.a i)) (p.φ-p.a i*p.w i)
    (fun j => p.a (.inr j)) (fun j => p.w (.inr j))

lemma turn_block (a w φ : ℝ) (c u : ι → ℝ) :
    turn (blockState a w φ c u) = blockState w (-a) (φ-a*w) c u := rfl

lemma block_exists (p : State (Axis ι)) :
    ∃ a w φ c u, p = blockState a w φ c u := by
  rcases p with ⟨a,w,φ⟩
  refine ⟨a (.inl ()),w (.inl ()),φ,fun i => a (.inr i),fun i => w (.inr i),?_⟩
  unfold blockState
  congr 1 <;> funext i <;> cases i <;> rfl

lemma integer_entries (T : Matrix ι ι ℂ) (hr : Tᴴ = Tᵀ) (hi : ∀ i j, Gaussian (T i j)) :
    ∃ U : Matrix ι ι ℤ, complexMat U = T := by
  choose f g hf hg using hi
  refine ⟨Matrix.of f,?_⟩
  ext i j
  have h : star (T i j) = T i j := congrArg (fun A : Matrix ι ι ℂ => A j i) hr
  rw [Complex.star_def] at h
  apply Complex.ext
  · rw [complex_entry,Complex.intCast_re]
    exact (hf i j).symm
  · rw [complex_entry,Complex.intCast_im]
    exact (Complex.conj_eq_iff_im.mp h).symm

lemma complexMat_symmetric {H : Matrix ι ι ℤ} :
    (complexMat H)ᵀ = complexMat H ↔ Hᵀ = H := by
  constructor
  · intro h
    ext i j
    have hi : (H j i : ℂ) = (H i j : ℂ) :=
      congrArg (fun M : Matrix ι ι ℂ => M i j) h
    exact Int.cast_injective hi
  · intro h
    rw [complexMat,← Matrix.transpose_map,h]

lemma complexMat_real (H : Matrix ι ι ℤ) : (complexMat H)ᴴ = (complexMat H)ᵀ := by
  ext i j
  rw [conjTranspose_apply,transpose_apply,complex_entry,Complex.star_def,map_intCast]

variable [Fintype ι]

def eval (T : Matrix ι ι ℂ) (p : State ι) := E p.φ * theta T p.a p.w

def moveShift (H : Matrix ι ι ℤ) (p : State ι) : State ι :=
  ⟨p.a,shifted H p.a p.w,p.φ+offset H p.a⟩

lemma eval_poisson {z : ℂ} {t : ι → ℂ} {W : Matrix ι ι ℂ}
    (hT : Pos (period z t W)) (C : ℂ) (p : State (Axis ι)) :
    C * eval (period z t W) p = (C/root z) * eval (after z t W) (turn p) := by
  obtain ⟨a,w,φ,c,u,rfl⟩ := block_exists p
  rw [turn_block,eval,eval,← mul_assoc,← mul_assoc]
  exact poisson_full hT C φ a w c u

variable [DecidableEq ι]

def moveBasis (U : Matrix ι ι ℤ) (p : State ι) : State ι :=
  ⟨(realMat U)⁻¹ *ᵥ p.a,(realMat U)ᵀ *ᵥ p.w,p.φ⟩

lemma basis_integer (T : Matrix ι ι ℂ) (hu : IsUnit T.det)
    (hr : Tᴴ = Tᵀ) (hi : ∀ i j, Gaussian (T i j)) (hi' : ∀ i j, Gaussian (T⁻¹ i j)) :
    ∃ U : Matrix ι ι ℤ, IsUnit U.det ∧ complexMat U = T := by
  obtain ⟨U,hU⟩ := integer_entries T hr hi
  refine ⟨U,?_,hU⟩
  have hn := unimodular_norm T hu hi hi'
  rw [← hU] at hn
  change Complex.normSq ((Int.castRingHom ℂ).mapMatrix U).det = 1 at hn
  rw [← RingHom.map_det] at hn
  change Complex.normSq (U.det:ℂ) = 1 at hn
  rw [Complex.normSq_intCast] at hn
  apply IsUnit.of_mul_eq_one U.det
  exact_mod_cast hn

lemma eval_basis (T : Matrix ι ι ℂ) (U : Matrix ι ι ℤ) (hu : IsUnit U.det)
    (p : State ι) :
    eval T p = eval ((complexMat U)ᵀ*T*complexMat U) (moveBasis U p) := by
  rw [eval,basis T p.a p.w U hu]
  rfl

lemma eval_shift (T : Matrix ι ι ℂ) (H : Matrix ι ι ℤ) (hh : Hᵀ=H) (p : State ι) :
    eval T p = eval (T-complexMat H) (moveShift H p) := by
  simpa only [one_mul, eval, moveShift] using shift_full T p.a p.w 1 p.φ H hh

/-- Relation of two endpoints. D is the squared displacement in the
metric preserved by the reduction. -/
def Linked (T : Matrix ι ι ℂ) (p q : State ι) (D : ℝ) : Prop :=
  Control T (liftVec p.w) (liftVec (q.a-p.a)) (liftVec (q.w-p.w))
    (↑(q.φ-p.φ : ℝ)) D

lemma Linked.basis {T : Matrix ι ι ℂ} {p q : State ι} {D : ℝ} (h : Linked T p q D)
    (U : Matrix ι ι ℤ) (hu : IsUnit U.det) :
    Linked ((complexMat U)ᵀ*T*complexMat U) (moveBasis U p) (moveBasis U q) D := by
  unfold Linked at h ⊢
  simp only [moveBasis,← mulVec_sub,lift_mul,lift_transpose,
    lift_inverse _ (det_unit_real U hu),lift_realMat]
  exact h.basis (det_unit_complex U hu) (complexMat_real U)

lemma Linked.shift {T : Matrix ι ι ℂ} {p q : State ι} {D : ℝ} (h : Linked T p q D)
    (H : Matrix ι ι ℤ) (hh : Hᵀ=H) :
    Linked (T-complexMat H) (moveShift H p) (moveShift H q) D := by
  unfold Linked at h ⊢
  have hh₁ := complexMat_symmetric.mpr hh
  have hh₂ := (complexMat_real H).trans hh₁
  have hctrl := h.shift hh₁ hh₂ (liftVec p.a) (complexMat H).diag
  have he : liftVec p.a + liftVec (q.a-p.a) = liftVec q.a := by
    rw [lift_sub,add_sub_cancel]
  rw [he] at hctrl
  have hw : shifted H q.a q.w - shifted H p.a p.w =
      (q.w-p.w) - realMat H *ᵥ (q.a-p.a) := by
    rw [shifted,shifted,mulVec_sub]
    abel
  simp only [moveShift,hw,lift_shifted]
  rw [lift_sub (q.w-p.w),lift_mul,lift_realMat]
  convert hctrl using 1
  rw [Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_add,
    lift_offset,lift_offset,Complex.ofReal_sub]
  ring

lemma Linked.poisson {z : ℂ} {t : ι → ℂ} {W : Matrix ι ι ℂ} {p q : State (Axis ι)}
    {D : ℝ} (h : Linked (period z t W) p q D) (hz : z ≠ 0) (hw : Wᵀ = W) :
    Linked (after z t W) (turn p) (turn q) D := by
  obtain ⟨a,w,φ,c,u,rfl⟩ := block_exists p
  obtain ⟨b,x,ψ,f,v,rfl⟩ := block_exists q
  rw [turn_block,turn_block]
  simp only [Linked,blockState,pair_sub,lift_pair] at h ⊢
  have hh := h.poisson hz hw a
  rw [show -b - -a = -(b-a) by ring, Complex.ofReal_neg,Complex.ofReal_neg]
  convert hh using 1
  push_cast
  ring

end BinaryEC.ThetaPoisson

namespace BinaryEC.ThetaPoisson
open Matrix Complex BinaryEC.Poisson
open scoped BigOperators Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The parameter map is generated by exactly the three elementary
transformations, independently of the input centers and frequencies. -/
inductive Generated : (State (Axis ι) → State (Axis ι)) → Prop
  | start : Generated id
  | basis {F} (U : Matrix (Axis ι) (Axis ι) ℤ) (hu : IsUnit U.det)
      (prev : Generated F) : Generated (moveBasis U ∘ F)
  | shift {F} (H : Matrix (Axis ι) (Axis ι) ℤ) (hh : Hᵀ=H)
      (prev : Generated F) : Generated (moveShift H ∘ F)
  | poisson {F} (prev : Generated F) : Generated (turn ∘ F)

/-- The same scalar C and update F act on all states in the family.
They keep the complex sum, the amplitude certificate and the endpoint
metric identities simultaneously, so none of these statements needs a
different choice of transformations. -/
structure Transport (T₀ T M N : Full ι) (C : ℂ)
    (F : State (Axis ι) → State (Axis ι)) : Prop where
  symm : Tᵀ = T
  pos : Pos T
  represented : T*N=M
  amplitude : Amplitude C N
  generated : Generated F
  values : ∀ p, eval T₀ p = C * eval T (F p)
  linked : ∀ p q D, Linked T₀ p q D → Linked T (F p) (F q) D

/-- Full analytic semantics for every finite matrix chain from PoissonAlgebra. -/
theorem transport {T₀ T M N : Full ι} {k : ℕ}
    (chain : Chain T₀ k T M N) (hs : T₀ᵀ=T₀) (hp : Pos T₀) :
    ∃ C F, Transport T₀ T M N C F := by
  induction chain with
  | start =>
    exact ⟨1,id,hs,hp,Matrix.mul_one _,Amplitude.start,Generated.start,
      fun p => (one_mul _).symm,fun _ _ _ h => h⟩
  | @basis k T M N U _ hu hr hU hI ih =>
    obtain ⟨C,F,h⟩ := ih
    obtain ⟨B,hB,rfl⟩ := basis_integer U hu hr hU hI
    refine ⟨C,moveBasis B ∘ F,basis_symm _ _ h.symm,h.pos.basis B hB,?_,
      h.amplitude.basis hu hU hI,.basis B hB h.generated,?_,?_⟩
    · rw [Matrix.mul_assoc,← Matrix.mul_assoc (complexMat B),mul_nonsing_inv _ hu,
        Matrix.one_mul,Matrix.mul_assoc,h.represented]
    · intro p
      rw [h.values p,eval_basis T B hB]
      rfl
    · intro p q D h₀
      exact (h.linked p q D h₀).basis B hB
  | @shift k T M N H _ hh hr hH ih =>
    obtain ⟨C,F,h⟩ := ih
    obtain ⟨B,rfl⟩ := integer_entries H (hr.trans hh.symm) hH
    have hb := complexMat_symmetric.mp hh
    refine ⟨C,moveShift B ∘ F,?_,h.pos.shift B,?_,h.amplitude,.shift B hb h.generated,?_,?_⟩
    · rw [transpose_sub,h.symm,hh]
    · rw [Matrix.sub_mul,h.represented]
    · intro p
      rw [h.values p,eval_shift T B hb]
      rfl
    · intro p q D h₀
      exact (h.linked p q D h₀).shift B hb
  | @poisson k M N z t W _ hy _ _ ih =>
    obtain ⟨C,F,h⟩ := ih
    have hw : Wᵀ = W := by
      ext i j
      exact congrArg (fun A : Full ι => A (.inr i) (.inr j)) h.symm
    have hz := positive_im_ne_zero hy
    refine ⟨C/root z,turn ∘ F,after_symmetric z t hw,h.pos.after_step,
      (row_change hz t W M N h.represented).2.1,
      h.amplitude.poisson hz t W h.represented (root_sq z),.poisson h.generated,?_,?_⟩
    · intro p
      exact (h.values p).trans (eval_poisson h.pos C (F p))
    · intro p q D h₀
      exact (h.linked p q D h₀).poisson hz hw

theorem Pos.unit_det {T : Matrix ι ι ℂ} (h : Pos T) : IsUnit (imPart T).det := by
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  intro x y he
  by_contra hn
  have hp := h (x-y) (sub_ne_zero.mpr hn)
  rw [mulVec_sub,he,sub_self,dotProduct_zero] at hp
  exact (lt_irrefl _) hp

omit [DecidableEq ι] in
theorem Pos.nonneg {T : Matrix ι ι ℂ} (h : Pos T) (v : ι → ℝ) :
    0 ≤ qform (imPart T) v := by
  by_cases hv : v = 0
  · subst v
    simp [qform]
  · exact (h v hv).le

/-- The phase convention at the entrance to a reduction chain. -/
def startState (T : Matrix ι ι ℂ) (l a : ι → ℝ) : State ι :=
  ⟨a,l + (T.map Complex.re) *ᵥ a,phase (T.map Complex.re) l a⟩

theorem start_linked {T : Matrix ι ι ℂ} (hs : Tᵀ=T) (hp : Pos T) (l a h : ι → ℝ) :
    Linked T (startState T l a) (startState T l (a+h)) (qform (imPart T) h) := by
  have hc := Control.start hs hp.unit_det a l h
  unfold Linked
  simp only [startState,add_sub_cancel_left,mulVec_add,← add_assoc]
  exact hc

end BinaryEC.ThetaPoisson

namespace BinaryEC.ThetaPoisson
open Matrix Complex BinaryEC.Poisson
open scoped BigOperators Real

/-! ## Connecting the real Gaussian sum to the complex lattice formulas -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma reassemble (T : Matrix ι ι ℂ) :
    T = liftMat (T.map Complex.re) + I • liftMat (imPart T) := by
  ext i j
  change T i j = ((T i j).re:ℂ)+I*((T i j).im:ℂ)
  rw [mul_comm,Complex.re_add_im]

lemma complex_phase (T : Matrix ι ι ℂ) (w v : ι → ℝ) :
    phase T (liftVec w) (liftVec v) =
      ((phase (T.map Complex.re) w v : ℝ):ℂ) + I * (qform (imPart T) v : ℂ) / 2 := by
  conv_lhs => rw [reassemble T]
  rw [phase,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul,phase,
    Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_ofNat,lift_quad]
  have hd : ((w ⬝ᵥ v : ℝ):ℂ) = liftVec w ⬝ᵥ liftVec v :=
    RingHom.map_dotProduct Complex.ofRealHom w v
  have hq := lift_quad (T.map Complex.re) v
  rw [qform] at hq
  rw [hd,hq]
  ring

lemma E_imaginary (r : ℝ) : E (I*(r:ℂ)/2) = (Real.exp (-π*r) : ℂ) := by
  rw [E,Complex.ofReal_exp]
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

def realIndex (x : ι → ℤ) : ι → ℝ := fun i => x i

omit [Fintype ι] [DecidableEq ι] in
lemma lift_index (x : ι → ℤ) : liftVec (realIndex x) = ints x := by
  funext i
  exact Complex.ofReal_intCast _

/-- Real square length of a lattice site and phase before reduction modulo one. -/
def ell (T : Matrix ι ι ℂ) (p : State ι) (x : ι → ℤ) : ℝ :=
  qform (imPart T) (realIndex x-p.a)

def angle (T : Matrix ι ι ℂ) (p : State ι) (x : ι → ℤ) : ℝ :=
  p.φ + phase (T.map Complex.re) p.w (realIndex x-p.a)

def pointValue (T : Matrix ι ι ℂ) (p : State ι) (x : ι → ℤ) : ℂ :=
  E (angle T p x) * (Real.exp (-π * ell T p x):ℂ)

theorem eval_term (T : Matrix ι ι ℂ) (p : State ι) (x : ι → ℤ) :
    E p.φ * summand T p.a p.w x = pointValue T p x := by
  rw [summand,← lift_index,← lift_sub,complex_phase,E_add,E_imaginary,pointValue,
    angle,Complex.ofReal_add,E_add,mul_assoc]
  rfl

theorem eval_real (T : Matrix ι ι ℂ) (p : State ι) :
    eval T p = ∑' x, pointValue T p x := by
  rw [eval,theta,← tsum_mul_left]
  exact tsum_congr (eval_term T p)

omit [DecidableEq ι] in
theorem pointValue_norm (T : Matrix ι ι ℂ) (p : State ι) (x : ι → ℤ) :
    ‖pointValue T p x‖ = Real.exp (-π * ell T p x) := by
  rw [pointValue,norm_mul,E_real,Duplication.wave_norm,one_mul]
  exact Complex.norm_of_nonneg (Real.exp_nonneg _)

theorem Pos.point_abs {T : Matrix ι ι ℂ} (h : Pos T) (p : State ι) :
    Summable (fun x => ‖pointValue T p x‖) := by
  have hp := (h.absolute p.a p.w).of_norm.mul_left (E p.φ)
  exact summable_norm_iff.mpr (hp.congr (eval_term T p))

omit [DecidableEq ι] in
lemma phase_add_center (A : Matrix ι ι ℝ) (hA : Aᵀ=A) (l a x : ι → ℝ) :
    phase A l a + phase A (l+A *ᵥ a) (x-a) = phase A l x := by
  simp only [phase,mulVec_sub,dotProduct_sub,sub_dotProduct,add_dotProduct]
  rw [symm_dot A hA a x,dotProduct_comm x (A *ᵥ a),dotProduct_comm a (A *ᵥ a)]
  ring

omit [DecidableEq ι] in
lemma initial_angle {T : Matrix ι ι ℂ} (hs : Tᵀ=T) (l a : ι → ℝ) (x : ι → ℤ) :
    angle T (startState T l a) x = phase (T.map Complex.re) l (realIndex x) :=
  phase_add_center _ (by rw [← Matrix.transpose_map,hs]) l a _

/-- A complete, real-centered Gaussian sum at the entrance to the algorithm. -/
def initialSum (T : Matrix ι ι ℂ) (l a : ι → ℝ) : ℂ :=
  ∑' x : ι → ℤ, E ((phase (T.map Complex.re) l (realIndex x) : ℝ):ℂ) *
      (Real.exp (-π*qform (imPart T) (realIndex x-a)):ℂ)

lemma eval_start {T : Matrix ι ι ℂ} (hs : Tᵀ=T) (l a : ι → ℝ) :
    initialSum T l a = eval T (startState T l a) := by
  rw [initialSum,eval_real]
  apply tsum_congr
  intro x
  rw [pointValue,initial_angle hs]
  rfl

lemma initial_pos (A : Matrix ι ι ℤ) (m : ℕ) (b u : ι → ℕ)
    (hb : ∀ j, 0 < b j) (hu : ∀ j, 0 < u j) :
    Pos (initial A m b u) := by
  intro v hv
  have he : v ⬝ᵥ imPart (initial A m b u) *ᵥ v =
      ∑ i, ((u i:ℝ)/b i)^2 * v i^2 := by
    rw [initial_im,dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    rw [mulVec_diagonal]
    ring
  rw [he]
  have hn : ∃ i, v i ≠ 0 := by
    by_contra h
    exact hv (funext (fun i => not_not.mp fun h' => h ⟨i,h'⟩))
  obtain ⟨i,hi⟩ := hn
  have hp : 0 < (u i:ℝ)/b i :=
    div_pos (by exact_mod_cast hu i) (by exact_mod_cast hb i)
  exact Finset.sum_pos' (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    ⟨i,Finset.mem_univ _,mul_pos (pow_pos hp _) (sq_pos_of_ne_zero hi)⟩

/-- The endpoint inequalities now refer to precisely the same functions
as the infinite sum in eval_real. -/
theorem Linked.window {T : Matrix ι ι ℂ} {p q : State ι} {D P : ℝ}
    (h : Linked T p q D) (hs : Tᵀ=T) (ht : Pos T) (hp : 0 ≤ P) (hd : D ≤ 33^2*P)
    (x : ι → ℤ) :
    qform (imPart T) (q.a-p.a) ≤ 33^2*P ∧
    (ell T p x ≤ 70^2*P →
      ell T q x ≤ 103^2*P ∧ |angle T q x-angle T p x| ≤ 103*33*P) ∧
    (70^2*P < ell T p x → 37^2*P < ell T q x) := by
  unfold Linked at h
  have he := h.bounds hs ht.unit_det ht.nonneg hp hd (realIndex x-p.a)
  have hv : realIndex x-p.a-(q.a-p.a) = realIndex x-q.a := by abel
  rw [hv,add_sub_cancel] at he
  exact he

theorem Transport.series {T₀ T M N : Full ι} {C : ℂ} {F : State (Axis ι) → State (Axis ι)}
    (h : Transport T₀ T M N C F) (hs : T₀ᵀ=T₀) (l a : Axis ι → ℝ) :
    initialSum T₀ l a = C * ∑' x, pointValue T (F (startState T₀ l a)) x := by
  rw [eval_start hs,h.values,eval_real]

theorem Transport.window {T₀ T M N : Full ι} {C : ℂ} {F : State (Axis ι) → State (Axis ι)}
    (h : Transport T₀ T M N C F) (hs : T₀ᵀ=T₀) (ht : Pos T₀)
    (l a v : Axis ι → ℝ) {P : ℝ} (hp : 0 ≤ P) (hv : qform (imPart T₀) v ≤ 33^2*P)
    (x : Axis ι → ℤ) :
    let p := F (startState T₀ l a)
    let q := F (startState T₀ l (a+v))
    qform (imPart T) (q.a-p.a) ≤ 33^2*P ∧
    (ell T p x ≤ 70^2*P →
      ell T q x ≤ 103^2*P ∧ |angle T q x-angle T p x| ≤ 103*33*P) ∧
    (70^2*P < ell T p x → 37^2*P < ell T q x) :=
  (h.linked _ _ _ (start_linked hs ht l a v)).window h.symm h.pos hp hv x

theorem initial_transport (A : Matrix (Axis ι) (Axis ι) ℤ) (ha : Aᵀ=A)
    (m : ℕ) (b u : Axis ι → ℕ) (hm : 0 < m)
    (hb : ∀ j, 0 < b j) (hu : ∀ j, 0 < u j)
    {k : ℕ} {T M N : Full ι} (chain : Chain (initial A m b u) k T M N) :
    ∃ C F, Transport (initial A m b u) T M N C F ∧
      ‖C‖ ≤ Real.sqrt ((∏ j, m*b j^2 : ℕ) : ℝ) ∧
      2^k ≤ (∏ j, m*b j^2)^2 := by
  have hs := initial_symm A ha m b u
  have ht := initial_pos A m b u hb hu
  obtain ⟨C,F,h⟩ := transport chain hs ht
  have hd : 0 < (imPart (initial A m b u)).det := by
    rw [initial_im,det_diagonal]
    exact Finset.prod_pos (fun j _ => pow_pos (div_pos (by exact_mod_cast hu j)
      (by exact_mod_cast hb j)) _)
  have hcert := chain.valid hs (initial_cleared A m b u hm hb) hd
  exact ⟨C,F,h,h.amplitude.bound (fun j => Nat.mul_pos hm (pow_pos (hb j) _)) hcert.den,
    initial_step_count A ha m b u hm hb hu chain⟩

end BinaryEC.ThetaPoisson

namespace BinaryEC.ThetaPoisson
open Matrix Complex BinaryEC.Poisson
open scoped BigOperators Real

/-! ## Transfer to the full-theta estimates on Fin d -/

variable {ι : Type*} [Fintype ι] {d : ℕ}

def coords (e : Fin d ≃ ι) (T : Matrix ι ι ℂ) : Duplication.Period d :=
  array (T.submatrix e e)

theorem Pos.coords_positive {T : Matrix ι ι ℂ} (h : Pos T) (e : Fin d ≃ ι) :
    Duplication.PositiveImag (coords e T) := (h.pull e).to_array

theorem coords_separated (e : Fin d ≃ ι) {T : Matrix ι ι ℂ}
    (h : LowerBound (imPart T) (1/2)) : Duplication.Separated (coords e T) := by
  intro x hx
  have hn : x ∘ e.symm ≠ 0 := by
    intro he
    apply hx
    funext i
    have h₀ := congrFun he (e i)
    simpa only [Function.comp_apply,Equiv.symm_apply_apply,Pi.zero_apply] using h₀
  have hh := h _ hn
  let v := realIndex (x ∘ e.symm)
  have he : v ∘ e = Duplication.embed x := by
    funext i
    simp [v,realIndex,Duplication.embed]
  rw [coords,← finite_sqdist,← he]
  change 1/2 ≤ (v ∘ e) ⬝ᵥ (imPart T).submatrix e e *ᵥ (v ∘ e)
  rw [mul_pull,dot_pull]
  exact hh

theorem theta_coords (e : Fin d ≃ ι) (T : Matrix ι ι ℂ) (a w : ι → ℝ) :
    theta T a w = Duplication.theta (coords e T) (a ∘ e) (w ∘ e) := by
  rw [theta_reindex e,finite_theta]
  rfl

variable [DecidableEq ι]

theorem Transport.to_full {T₀ T M N : Full ι} {C : ℂ} {F : State (Axis ι) → State (Axis ι)}
    (h : Transport T₀ T M N C F) (hs : T₀ᵀ=T₀) (l a : Axis ι → ℝ)
    (e : Fin d ≃ Axis ι) :
    let p := F (startState T₀ l a)
    initialSum T₀ l a = C * E p.φ *
      Duplication.theta (coords e T) (p.a ∘ e) (p.w ∘ e) := by
  dsimp only
  rw [eval_start hs,h.values,eval,theta_coords e,mul_assoc]

theorem Transport.pivot {T₀ T M N : Full ι} {C : ℂ} {F : State (Axis ι) → State (Axis ι)}
    (h : Transport T₀ T M N C F) (e : Fin d ≃ Axis ι) (hmin : LowerBound (imPart T) (1/2))
    (p : State (Axis ι)) :
    let A := coords e T
    let a := p.a ∘ e
    let w := p.w ∘ e
    ∃ x : Duplication.Lattice d, Duplication.Nearest A a x ∧
      ∃ η : Duplication.Bits d, (2:ℝ)^(-(Duplication.L₁ d : ℤ)) ≤
        ‖Duplication.T A a (w + Duplication.half (Duplication.bits η)) x‖ :=
  Duplication.nonvanishing (h.pos.coords_positive e) (coords_separated e hmin) _ _

end BinaryEC.ThetaPoisson

namespace BinaryEC.ThetaPoisson
open Matrix Complex BinaryEC.Poisson
open scoped BigOperators Real

/-! ## Rationality of all period entries -/

def QReal (x : ℝ) : Prop := ∃ q : ℚ, (q:ℝ) = x

lemma QReal.int (n : ℤ) : QReal (n:ℝ) := ⟨n,Rat.cast_intCast _⟩
lemma QReal.nat (n : ℕ) : QReal (n:ℝ) := ⟨n,Rat.cast_natCast _⟩

lemma QReal.add {x y : ℝ} (hx : QReal x) (hy : QReal y) : QReal (x+y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a+b,Rat.cast_add _ _⟩

lemma QReal.sub {x y : ℝ} (hx : QReal x) (hy : QReal y) : QReal (x-y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a-b,Rat.cast_sub _ _⟩

lemma QReal.mul {x y : ℝ} (hx : QReal x) (hy : QReal y) : QReal (x*y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a*b,Rat.cast_mul _ _⟩

lemma QReal.div {x y : ℝ} (hx : QReal x) (hy : QReal y) : QReal (x/y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a/b,Rat.cast_div _ _⟩

lemma QReal.zero : QReal 0 := ⟨0,Rat.cast_zero⟩

def QComplex (z : ℂ) : Prop := QReal z.re ∧ QReal z.im

lemma QComplex.int (n : ℤ) : QComplex (n:ℂ) := by
  rw [QComplex,Complex.intCast_re,Complex.intCast_im]
  exact ⟨QReal.int _,QReal.zero⟩

lemma QComplex.gaussian {z : ℂ} (hz : Gaussian z) : QComplex z := by
  obtain ⟨x,y,hx,hy⟩ := hz
  exact ⟨hx.symm ▸ QReal.int x,hy.symm ▸ QReal.int y⟩

lemma QComplex.add {x y : ℂ} (hx : QComplex x) (hy : QComplex y) : QComplex (x+y) :=
  ⟨hx.1.add hy.1,hx.2.add hy.2⟩

lemma QComplex.sub {x y : ℂ} (hx : QComplex x) (hy : QComplex y) : QComplex (x-y) :=
  ⟨hx.1.sub hy.1,hx.2.sub hy.2⟩

lemma QComplex.mul {x y : ℂ} (hx : QComplex x) (hy : QComplex y) : QComplex (x*y) :=
  ⟨(hx.1.mul hy.1).sub (hx.2.mul hy.2),(hx.1.mul hy.2).add (hx.2.mul hy.1)⟩

lemma QComplex.div {x y : ℂ} (hx : QComplex x) (hy : QComplex y) : QComplex (x/y) := by
  have hs : QReal (Complex.normSq y) := by
    rw [Complex.normSq_apply]
    exact (hy.1.mul hy.1).add (hy.2.mul hy.2)
  rw [QComplex,Complex.div_re,Complex.div_im]
  exact ⟨((hx.1.mul hy.1).div hs).add ((hx.2.mul hy.2).div hs),
    ((hx.2.mul hy.1).div hs).sub ((hx.1.mul hy.2).div hs)⟩

lemma QComplex.sum {ι : Type*} [Fintype ι] {f : ι → ℂ} (h : ∀ i, QComplex (f i)) :
    QComplex (∑ i, f i) :=
  Finset.sum_induction _ _ (fun _ _ => QComplex.add) ⟨QReal.zero,QReal.zero⟩ (fun i _ => h i)

variable {ι : Type*}

def QPeriod (T : Matrix ι ι ℂ) : Prop := ∀ i j, QComplex (T i j)

theorem QPeriod.gaussian {T : Matrix ι ι ℂ} (h : ∀ i j, Gaussian (T i j)) : QPeriod T :=
  fun i j => QComplex.gaussian (h i j)

lemma QPeriod.sub {T S : Matrix ι ι ℂ} (hT : QPeriod T) (hS : QPeriod S) :
    QPeriod (T-S) := fun i j => (hT i j).sub (hS i j)

lemma QPeriod.transpose {T : Matrix ι ι ℂ} (h : QPeriod T) : QPeriod Tᵀ :=
  fun i j => h j i

lemma QPeriod.after {z : ℂ} {t : ι → ℂ} {W : Matrix ι ι ℂ}
    (h : QPeriod (period z t W)) : QPeriod (Poisson.after z t W) := by
  have hz : QComplex z := h (.inl ()) (.inl ())
  have ht : ∀ i, QComplex (t i) := fun i => h (.inl ()) (.inr i)
  have hw : QPeriod W := fun i j => h (.inr i) (.inr j)
  have hn : QComplex (-1:ℂ) := by simpa using QComplex.int (-1)
  intro i j
  cases i with
  | inl i =>
    cases j with
    | inl j => exact hn.div hz
    | inr j => exact (ht j).div hz
  | inr i =>
    cases j with
    | inl j => exact (ht i).div hz
    | inr j => exact (hw i j).sub (((ht i).mul (ht j)).div hz)

variable [Fintype ι]

lemma QPeriod.mul {T S : Matrix ι ι ℂ} (hT : QPeriod T) (hS : QPeriod S) :
    QPeriod (T*S) := by
  intro i j
  rw [Matrix.mul_apply]
  exact QComplex.sum (fun k => (hT i k).mul (hS k j))

variable [DecidableEq ι]

theorem rational_periods {T₀ T M N : Full ι} {k : ℕ}
    (chain : Chain T₀ k T M N) (h : QPeriod T₀) : QPeriod T := by
  induction chain with
  | start => exact h
  | @basis _ _ _ _ U _ _ _ hu _ ih =>
    have hU : QPeriod U := QPeriod.gaussian hu
    exact (hU.transpose.mul ih).mul hU
  | @shift _ _ _ _ H _ _ _ hh ih => exact ih.sub (QPeriod.gaussian hh)
  | poisson _ _ _ _ _ _ _ ih => exact ih.after

omit [Fintype ι] in
lemma initial_rational (A : Matrix ι ι ℤ) (m : ℕ) (b u : ι → ℕ) :
    QPeriod (initial A m b u) := by
  intro i j
  rw [QComplex,(initial_entry A m b u i j).1,(initial_entry A m b u i j).2]
  refine ⟨(QReal.int _).div (QReal.nat _),?_⟩
  split
  · rw [pow_two]
    exact QReal.mul ((QReal.nat _).div (QReal.nat _)) ((QReal.nat _).div (QReal.nat _))
  · exact QReal.zero

lemma real_inverse (U : Matrix ι ι ℤ) (hu : IsUnit U.det) :
    (realMat U)⁻¹ = realMat U⁻¹ := by
  have h : realMat U * realMat U⁻¹ = 1 := by
    change ((Int.castRingHom ℝ).mapMatrix U) * ((Int.castRingHom ℝ).mapMatrix U⁻¹) = 1
    rw [← map_mul,mul_nonsing_inv _ hu,map_one]
  calc
    _ = (realMat U)⁻¹ * (realMat U * realMat U⁻¹) := by rw [h,Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,nonsing_inv_mul _ (det_unit_real U hu),Matrix.one_mul]

end BinaryEC.ThetaPoisson

namespace BinaryEC.ThetaPoisson
open Matrix Complex BinaryEC.Poisson
open scoped BigOperators Real

/-! ## Uniform families of rational polynomials in arbitrary real parameters -/

variable {α ι : Type*}

/-- The function has an actual rational multivariate polynomial representative
of total degree at most n, evaluated on arbitrary real inputs. -/
def QFn (n : ℕ) (f : (α → ℝ) → ℝ) : Prop :=
  ∃ P : MvPolynomial α ℚ, P.totalDegree ≤ n ∧
    ∀ x : α → ℝ, MvPolynomial.aeval x P = f x

def QVec (n : ℕ) (f : (α → ℝ) → ι → ℝ) : Prop := ∀ i, QFn n (fun x => f x i)

namespace QFn

variable {f g : (α → ℝ) → ℝ} {n m : ℕ}

theorem const {c : ℝ} (hc : QReal c) : QFn n (fun _ : α → ℝ => c) := by
  obtain ⟨q,rfl⟩ := hc
  exact ⟨MvPolynomial.C q,by simp,fun x => by rw [MvPolynomial.aeval_C]; rfl⟩

theorem coord (i : α) : QFn 1 (fun x : α → ℝ => x i) :=
  ⟨MvPolynomial.X i,by simp,fun _ => MvPolynomial.aeval_X _ _⟩

theorem add (hf : QFn n f) (hg : QFn n g) :
    QFn n (fun x => f x + g x) := by
  obtain ⟨P,hP,eP⟩ := hf
  obtain ⟨Q,hQ,eQ⟩ := hg
  exact ⟨P+Q,(MvPolynomial.totalDegree_add _ _).trans (max_le hP hQ),
    fun x => by rw [map_add,eP,eQ]⟩

theorem sub (hf : QFn n f) (hg : QFn n g) :
    QFn n (fun x => f x - g x) := by
  obtain ⟨P,hP,eP⟩ := hf
  obtain ⟨Q,hQ,eQ⟩ := hg
  exact ⟨P-Q,(MvPolynomial.totalDegree_sub _ _).trans (max_le hP hQ),
    fun x => by rw [map_sub,eP,eQ]⟩

theorem neg (hf : QFn n f) : QFn n (fun x => -f x) := by
  obtain ⟨P,hP,eP⟩ := hf
  exact ⟨-P,by rw [MvPolynomial.totalDegree_neg]; exact hP,fun x => by rw [map_neg,eP]⟩

theorem mul (hf : QFn n f) (hg : QFn m g) :
    QFn (n+m) (fun x => f x * g x) := by
  obtain ⟨P,hP,eP⟩ := hf
  obtain ⟨Q,hQ,eQ⟩ := hg
  exact ⟨P*Q,(MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hP hQ),
    fun x => by rw [map_mul,eP,eQ]⟩

theorem mul_const (hf : QFn n f) {c : ℝ} (hc : QReal c) :
    QFn n (fun x => f x * c) := hf.mul (const (n:=0) hc)

theorem const_mul {c : ℝ} (hc : QReal c) (hf : QFn n f) :
    QFn n (fun x => c * f x) := by
  simp_rw [mul_comm c]
  exact hf.mul_const hc

theorem halve (hf : QFn n f) : QFn n (fun x => f x / 2) := by
  simp_rw [div_eq_mul_inv]
  exact hf.mul_const ⟨(2:ℚ)⁻¹,by norm_num⟩

theorem finite_sum {s : Finset ι} {u : ι → (α → ℝ) → ℝ} (hu : ∀ i, QFn n (u i)) :
    QFn n (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact const QReal.zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hu i).add ih

end QFn

namespace QVec

variable {f g : (α → ℝ) → ι → ℝ} {n m : ℕ}

lemma const {v : ι → ℝ} (hv : ∀ i, QReal (v i)) : QVec n (fun _ : α → ℝ => v) :=
  fun i => QFn.const (hv i)

lemma add (hf : QVec n f) (hg : QVec n g) : QVec n (fun x => f x + g x) :=
  fun i => (hf i).add (hg i)

lemma sub (hf : QVec n f) (hg : QVec n g) : QVec n (fun x => f x - g x) :=
  fun i => (hf i).sub (hg i)

variable [Fintype ι]

lemma dot (hf : QVec n f) (hg : QVec m g) :
    QFn (n+m) (fun x => f x ⬝ᵥ g x) := by
  unfold dotProduct
  exact QFn.finite_sum (u:=fun i x => f x i * g x i) (fun i => (hf i).mul (hg i))

lemma action (hf : QVec n f) {A : Matrix ι ι ℝ} (hA : ∀ i j, QReal (A i j)) :
    QVec n (fun x => A *ᵥ f x) := by
  intro i
  exact QFn.finite_sum (u:=fun j x => A i j * f x j) (s:=Finset.univ)
    (fun j => QFn.const_mul (hA i j) (hf j))

lemma quadratic {A : Matrix ι ι ℝ} (hA : ∀ i j, QReal (A i j)) (hf : QVec 1 f) :
    QFn 2 (fun x => qform A (f x)) := hf.dot (hf.action hA)

lemma phase_fn {A : Matrix ι ι ℝ} (hA : ∀ i j, QReal (A i j)) (hf : QVec 1 f)
    (hg : QVec 1 g) : QFn 2 (fun x => phase A (f x) (g x)) :=
  (quadratic hA hg).halve.add (hf.dot hg)

end QVec

/-- The center and frequency are rational affine functions, while the
scalar phase has a rational representative of total degree at most two. -/
structure Family (p : (α → ℝ) → State ι) : Prop where
  center : QVec 1 (fun x => (p x).a)
  freq : QVec 1 (fun x => (p x).w)
  constant : QFn 2 (fun x => (p x).φ)

lemma Family.turn_step {p : (α → ℝ) → State (Axis ι)} (h : Family p) :
    Family (turn ∘ p) := by
  constructor
  · intro i
    cases i with
    | inl i => exact h.freq (.inl ())
    | inr i => exact h.center (.inr i)
  · intro i
    cases i with
    | inl i => exact (h.center (.inl ())).neg
    | inr i => exact h.freq (.inr i)
  · exact h.constant.sub ((h.center (.inl ())).mul (h.freq (.inl ())))

variable [Fintype ι]

lemma Family.shift_step {p : (α → ℝ) → State ι} (h : Family p) (H : Matrix ι ι ℤ) :
    Family (moveShift H ∘ p) := by
  have hH : ∀ i j, QReal (realMat H i j) := fun i j => QReal.int _
  have hd : ∀ i, QReal ((realMat H).diag i) := fun i => hH i i
  have hh : ∀ i, QReal (((2:ℝ)⁻¹ • (realMat H).diag) i) :=
    fun i => (show QReal ((2:ℝ)⁻¹) from ⟨(2:ℚ)⁻¹,by norm_num⟩).mul (hd i)
  constructor
  · exact h.center
  · exact (h.freq.add (QVec.const hh)).sub (h.center.action hH)
  · exact h.constant.add (((QVec.const (n:=1) hd).dot h.center).sub
      (h.center.dot (h.center.action hH))).halve

lemma Family.start {T : Matrix ι ι ℂ} (ht : QPeriod T) {l : ι → ℝ} (hl : ∀ i, QReal (l i))
    {a : (α → ℝ) → ι → ℝ} (ha : QVec 1 a) : Family (fun x => startState T l (a x)) := by
  have hA : ∀ i j, QReal (T.map Complex.re i j) := fun i j => (ht i j).1
  exact ⟨ha,(QVec.const hl).add (ha.action hA),QVec.phase_fn hA (QVec.const hl) ha⟩

omit [Fintype ι] in
lemma Family.centered {p : (α → ℝ) → State ι} (h : Family p) (y : ι → ℤ) :
    QVec 1 (fun x => realIndex y - (p x).a) :=
  (QVec.const (v:=realIndex y) (fun i => QReal.int (y i))).sub h.center

lemma Family.length {p : (α → ℝ) → State ι} (h : Family p)
    {T : Matrix ι ι ℂ} (ht : QPeriod T) (y : ι → ℤ) :
    QFn 2 (fun x => ell T (p x) y) :=
  QVec.quadratic (A:=imPart T) (fun i j => (ht i j).2) (h.centered y)

lemma Family.phase_at {p : (α → ℝ) → State ι} (h : Family p)
    {T : Matrix ι ι ℂ} (ht : QPeriod T) (y : ι → ℤ) :
    QFn 2 (fun x => angle T (p x) y) :=
  h.constant.add (QVec.phase_fn (A:=T.map Complex.re) (fun i j => (ht i j).1)
    h.freq (h.centered y))

variable [DecidableEq ι]

lemma Family.basis_step {p : (α → ℝ) → State ι} (h : Family p)
    (U : Matrix ι ι ℤ) (hu : IsUnit U.det) :
    Family (moveBasis U ∘ p) := by
  have hi : ∀ i j, QReal ((realMat U)⁻¹ i j) := by
    rw [real_inverse U hu]
    exact fun i j => QReal.int _
  have ht : ∀ i j, QReal ((realMat U)ᵀ i j) := fun i j => QReal.int _
  exact ⟨h.center.action hi,h.freq.action ht,h.constant⟩

theorem Generated.family {F : State (Axis ι) → State (Axis ι)} (hf : Generated F)
    {p : (α → ℝ) → State (Axis ι)} (h : Family p) : Family (F ∘ p) := by
  induction hf with
  | start => exact h
  | basis U hu _ ih => exact ih.basis_step U hu
  | shift H _ _ ih => exact ih.shift_step H
  | poisson _ ih => exact ih.turn_step

theorem Transport.quadratics {T₀ T M N : Full ι} {C : ℂ} {F : State (Axis ι) → State (Axis ι)}
    (h : Transport T₀ T M N C F) {k : ℕ} (chain : Chain T₀ k T M N)
    (ht : QPeriod T₀) {l : Axis ι → ℝ} (hl : ∀ i, QReal (l i))
    {a : (α → ℝ) → Axis ι → ℝ} (ha : QVec 1 a) (y : Axis ι → ℤ) :
    let p := fun u => F (startState T₀ l (a u))
    Family p ∧ QFn 2 (fun u => ell T (p u) y) ∧ QFn 2 (fun u => angle T (p u) y) := by
  have hf := h.generated.family (Family.start ht hl ha)
  have hT := rational_periods chain ht
  exact ⟨hf,hf.length hT y,hf.phase_at hT y⟩

end BinaryEC.ThetaPoisson

namespace BinaryEC.ThetaPoisson
open Matrix Complex BinaryEC.Poisson
open scoped BigOperators Real

/-! ## A retained term is a bounded rational quadratic exponential.
Fine-axis coordinates are arbitrary rational affine functions. -/

variable {ι α ξ : Type*} [Fintype ξ]

def fine (t u : ξ → ℝ) : ℝ := (∑ i, (t i + u i)^2) / 3

lemma fine_nonneg (t u : ξ → ℝ) : 0 ≤ fine t u :=
  div_nonneg (Finset.sum_nonneg (fun i _ => sq_nonneg _)) (by norm_num)

lemma fine_upper (t u : ξ → ℝ) {P : ℝ}
    (h : ∑ i, (t i ^ 2 + u i ^ 2) ≤ 1024*P) : fine t u ≤ 2048*P / 3 := by
  rw [fine]
  have h₁ : (∑ i, (t i+u i)^2) ≤ 2 * ∑ i, (t i ^ 2 + u i ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => by nlinarith [sq_nonneg (t i-u i)])
  linarith

lemma fine_quadratic {t u : (α → ℝ) → ξ → ℝ} (ht : QVec 1 t) (hu : QVec 1 u) :
    QFn 2 (fun x => fine (t x) (u x)) := by
  have he : QFn 2 (fun x => ∑ i, (t x i+u x i)^2) := by
    apply QFn.finite_sum (u:=fun i x => (t x i+u x i)^2)
    intro i
    simp only [pow_two]
    exact ((ht i).add (hu i)).mul ((ht i).add (hu i))
  simp only [fine,div_eq_mul_inv]
  exact he.mul_const ⟨(3:ℚ)⁻¹,by norm_num⟩

omit [Fintype ξ] in
lemma QFn.at_zero {n : ℕ} {f : (α → ℝ) → ℝ} (h : QFn n f) : QReal (f 0) := by
  obtain ⟨p,_,he⟩ := h
  refine ⟨MvPolynomial.constantCoeff p,?_⟩
  rw [← he,MvPolynomial.aeval_zero]
  rfl

variable [Fintype ι]

/-- q after factoring out the reference phase. The four inputs are a
reference state, the varied state, a fixed integer vector, and the
nonnegative extra fine-axis penalty. -/
def exponent (T : Matrix ι ι ℂ) (p₀ p : State ι) (y : ι → ℤ) (g : ℝ) : ℂ :=
  ((-ell T p y-g : ℝ) : ℂ) + ((2 * (angle T p y - angle T p₀ y) : ℝ) : ℂ) * I

omit [Fintype ξ] in
lemma exponent_re (T : Matrix ι ι ℂ) (p₀ p : State ι) (y : ι → ℤ) (g : ℝ) :
    (exponent T p₀ p y g).re = -ell T p y-g := by simp [exponent]

omit [Fintype ξ] in
lemma exponent_im (T : Matrix ι ι ℂ) (p₀ p : State ι) (y : ι → ℤ) (g : ℝ) :
    (exponent T p₀ p y g).im = 2*(angle T p y-angle T p₀ y) := by simp [exponent]

omit [Fintype ξ] in
theorem exponent_factor (T : Matrix ι ι ℂ) (p₀ p : State ι) (y : ι → ℤ) (g : ℝ) :
    (Real.exp (-π*g) : ℂ) * pointValue T p y =
      E (angle T p₀ y) * Complex.exp (π*exponent T p₀ p y g) := by
  rw [pointValue,E,E,exponent,Complex.ofReal_exp,Complex.ofReal_exp,
    ← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Pair of rational polynomials of total degree at most two. -/
def GaussianQuadratic (f : (α → ℝ) → ℂ) : Prop :=
  QFn 2 (fun x => (f x).re) ∧ QFn 2 (fun x => (f x).im)

omit [Fintype ι] [Fintype ξ] in
lemma GaussianQuadratic.mul_rat {f : (α → ℝ) → ℂ} (h : GaussianQuadratic f) (r : ℚ) :
    GaussianQuadratic (fun x => ((r:ℝ):ℂ) * f x) := by
  unfold GaussianQuadratic
  simp only [Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  exact ⟨QFn.const_mul ⟨r,rfl⟩ h.1,QFn.const_mul ⟨r,rfl⟩ h.2⟩

theorem Family.exponent {p : (α → ℝ) → State ι} (hp : Family p)
    {T : Matrix ι ι ℂ} (hT : QPeriod T) (y : ι → ℤ)
    {t u : (α → ℝ) → ξ → ℝ} (ht : QVec 1 t) (hu : QVec 1 u) :
    GaussianQuadratic (fun x => ThetaPoisson.exponent T (p 0) (p x) y (fine (t x) (u x))) := by
  have hr := hp.length hT y
  have hi := hp.phase_at hT y
  unfold GaussianQuadratic
  simp only [exponent_re,exponent_im]
  exact ⟨hr.neg.sub (fine_quadratic ht hu),QFn.const_mul ⟨2,by norm_num⟩
    (hi.sub (QFn.const hi.at_zero))⟩

omit [Fintype ι] [Fintype ξ] in
/-- The left half-plane is a domain on which the complex exponential
is 1-Lipschitz. -/
lemma exp_lipschitz {z w : ℂ} (hz : z.re ≤ 0) (hw : w.re ≤ 0) :
    ‖Complex.exp z - Complex.exp w‖ ≤ ‖z-w‖ := by
  have hd : ∀ x ∈ {x : ℂ | x.re ≤ 0}, ‖deriv Complex.exp x‖ ≤ 1 := by
    intro x hx
    rw [Complex.deriv_exp,Complex.norm_exp,Real.exp_le_one_iff]
    exact hx
  simpa only [one_mul] using
    (convex_halfSpace_re_le 0).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => Complex.differentiableAt_exp) hd (x:=w) (y:=z) hw hz

omit [Fintype ι] [Fintype ξ] in
theorem replace_pi {z : ℂ} {r P δ : ℝ} (hz : z.re ≤ 0) (hP : ‖z‖ ≤ 20000*P)
    (hr : 0 < r) (he : |π-r| ≤ δ) :
    ‖Complex.exp (π*z) - Complex.exp (r*z)‖ ≤ 20000*P*δ := by
  have hn (x : ℝ) (hx : 0 < x) : ((x:ℂ)*z).re ≤ 0 := by
    rw [Complex.re_ofReal_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hx.le hz
  apply le_trans (exp_lipschitz (hn π Real.pi_pos) (hn r hr))
  rw [← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul hP he (abs_nonneg _) ((norm_nonneg _).trans hP)

variable [DecidableEq ι]

theorem Linked.exponent_bound {T : Matrix ι ι ℂ} {p₀ p : State ι} {D P : ℝ}
    (h : Linked T p₀ p D) (hs : Tᵀ=T) (ht : Pos T) (hp : 0 ≤ P) (hd : D ≤ 33^2*P)
    {y : ι → ℤ} (hy : ell T p₀ y ≤ 70^2*P)
    {t u : ξ → ℝ} (hf : ∑ i, (t i ^ 2 + u i ^ 2) ≤ 1024*P) :
    let z := exponent T p₀ p y (fine t u)
    z.re ≤ 0 ∧ ‖z‖ ≤ 20000*P := by
  obtain ⟨hl,ha⟩ := (h.window hs ht hp hd y).2.1 hy
  have hn : 0 ≤ ell T p y := ht.nonneg _
  have h₀ : -ell T p y - fine t u ≤ 0 := by linarith [fine_nonneg t u]
  dsimp only
  constructor
  · rw [exponent_re]
    exact h₀
  · apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [exponent_re,exponent_im,abs_of_nonpos h₀,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [fine_upper t u hf]

end BinaryEC.ThetaPoisson
