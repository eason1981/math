import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp

/-!
# Interval smoothing by exact Gaussian integrals

This file proves the interval decomposition in `paper/analytic.tex`.
It works for arbitrary complex weights of norm at most one, on a box
with positive integer side lengths and half-integer endpoints.

* `coarse`, `gauss` and `dyadic` give the exact one-dimensional identities.
  The convolution is integrated by completing the square. Absolute
  integrability on the whole plane justifies the use of Fubini.
* `lattice_mass`, `terminal_l1` and `box_l1` prove the sampling bounds.
* `integrated_absolute` and `lattice_integral_swap` justify interchanging
  the full lattice sum with the product of the integration measures.
* `certified_box` proves the finite decomposition with both error terms.
  Coarse axes carry one ordinary variable and one fixed zero coordinate.
  Fine axes have two positive-half-line variables with nonnegative density.
* `box_precision` takes scalar budget inequalities and proves the strict
  error bound 2^(-p-5) and the numerical count bound 2^(P/5).
* `group_growth` gives an explicit threshold for the exponent (δ/2+ε)X
  of the number of retained integrals.

The last bound counts integrals. The work of evaluating a complete
Gaussian lattice sum and the bit cost of the outer algorithm are separate.
-/

noncomputable section
namespace BinaryEC.Smoothing

open Real MeasureTheory Set

/-- The unit Gaussian of integral one. -/
def g (t : ℝ) := exp (-π * t^2)

/-- An unnormalized translated Gaussian with positive width s. -/
def G (s a x : ℝ) := g ((x-a)/s)

/-- Cumulative distribution of the unit Gaussian. -/
def Phi (z : ℝ) := ∫ t in Iic z, g t

/-- Smoothing of the interval from a to b. -/
def E (s a b x : ℝ) := Phi ((x-a)/s) - Phi ((x-b)/s)

theorem G_formula (s a x : ℝ) : G s a x = exp (-π * (x-a)^2 / s^2) := by
  rw [G, g, div_pow, mul_div_assoc]

theorem g_even (t : ℝ) : g (-t) = g t := by rw [g, g, neg_sq]

theorem g_nonneg (t : ℝ) : 0 ≤ g t := exp_nonneg _

theorem g_le_one (t : ℝ) : g t ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pi_pos.le) (sq_nonneg _))

theorem g_integrable : Integrable g := integrable_exp_neg_mul_sq pi_pos

theorem g_integral : (∫ t : ℝ, g t) = 1 := by
  unfold g
  rw [integral_gaussian, div_self pi_pos.ne', sqrt_one]

theorem g_half : (∫ t in Ioi 0, g t) = 1/2 := by
  unfold g
  rw [integral_gaussian_Ioi, div_self pi_pos.ne', sqrt_one]

/-- Translate a half-line without a boundary atom. -/
theorem translate_Ioi (f : ℝ → ℝ) (c : ℝ) :
    (∫ t in Ioi 0, f (t+c)) = ∫ t in Ioi c, f t := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self ((Ioi c).indicator f) c]
  apply integral_congr_ae
  filter_upwards with t
  simp only [indicator, mem_Ioi, lt_add_iff_pos_left]

theorem Phi_reflect (z : ℝ) : Phi (-z) = ∫ t in Ioi z, g t := by
  rw [Phi, ← integral_comp_neg_Ioi]
  simp_rw [g_even]

theorem Phi_as_shift (z : ℝ) : Phi z = ∫ t in Ioi 0, g (t-z) := by
  simp only [sub_eq_add_neg]
  rw [translate_Ioi, ← Phi_reflect, neg_neg]

theorem Phi_complement (z : ℝ) : Phi z + Phi (-z) = 1 := by
  rw [Phi_reflect, Phi, intervalIntegral.integral_Iic_add_Ioi
    g_integrable.integrableOn g_integrable.integrableOn, g_integral]

theorem Phi_nonneg (z : ℝ) : 0 ≤ Phi z := integral_nonneg g_nonneg

theorem Phi_le_one (z : ℝ) : Phi z ≤ 1 :=
  (le_add_of_nonneg_right (Phi_nonneg (-z))).trans_eq (Phi_complement z)

theorem Phi_mono : Monotone Phi := by
  intro x y h
  exact setIntegral_mono_set g_integrable.integrableOn
    (ae_of_all _ g_nonneg) (Filter.Eventually.of_forall (fun _ hx => Iic_subset_Iic.mpr h hx))

theorem E_nonneg {s a b : ℝ} (hs : 0 < s) (hab : a ≤ b) (x : ℝ) : 0 ≤ E s a b x :=
  sub_nonneg.mpr (Phi_mono (div_le_div_of_nonneg_right (sub_le_sub_left hab _) hs.le))

theorem E_le_one (s a b x : ℝ) : E s a b x ≤ 1 :=
  (sub_le_self _ (Phi_nonneg _)).trans (Phi_le_one _)

/-- The coarse-scale integral of width b equals the smoothing on [a,a+b]. -/
theorem coarse (a x : ℝ) {b : ℝ} (hb : 0 < b) :
    E b a (a+b) x = ∫ t in Icc (0:ℝ) 1, G b (a+b*t) x := by
  have h (t : ℝ) : G b (a+b*t) x = g ((x-a)/b - t) := by
    rw [G]
    congr 1
    field_simp
    ring
  simp_rw [h]
  rw [E, Phi, Phi, intervalIntegral.integral_Iic_sub_Iic
    g_integrable.integrableOn g_integrable.integrableOn, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_comp_sub_left,
    sub_zero, show (x-(a+b))/b = (x-a)/b - 1 from by field_simp; ring]

/-! ## The normalized convolution and Fubini's theorem -/

/-- Auxiliary density of width √3. -/
def h (t : ℝ) := (√3)⁻¹ * exp (-(π/3)*t^2)

theorem h_even (t : ℝ) : h (-t) = h t := by rw [h, h, neg_sq]

theorem h_nonneg (t : ℝ) : 0 ≤ h t := by unfold h; positivity

theorem h_integrable : Integrable h :=
  (integrable_exp_neg_mul_sq (show 0 < π/3 by positivity)).const_mul _

theorem h_integral : (∫ t : ℝ, h t) = 1 := by
  unfold h
  rw [integral_const_mul, integral_gaussian, show π / (π/3) = 3 from by field_simp,
    inv_mul_cancel₀ (by positivity)]

/-- Completing the square gives combined width 2. -/
theorem convolution (z u : ℝ) :
    (∫ t : ℝ, g (t-z) * h (t-u)) = g ((u-z)/2) / 2 := by
  have e (t : ℝ) :
      g (t-z) * h (t-u) =
        (g ((u-z)/2) * (√3)⁻¹) * exp (-(4*π/3)*(t-(3*z+u)/4)^2) := by
    unfold g h
    rw [mul_left_comm, ← exp_add, mul_assoc, mul_left_comm (exp _) _ (exp _), ← exp_add]
    congr 2
    ring
  simp_rw [e]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun t : ℝ => exp (-(4*π/3)*t^2)) ((3*z+u)/4),
    integral_gaussian, show π / (4*π/3) = 3/4 from by field_simp,
    sqrt_div (by norm_num : (0:ℝ) ≤ 3), show √(4:ℝ) = 2 by
      rw [show (4:ℝ) = 2^2 by norm_num, sqrt_sq (by norm_num)]]
  field_simp

/-- Both factors are probability densities after the indicated shear.
This is absolute integrability on the whole plane. -/
theorem convolution_integrable (z : ℝ) :
    Integrable (Function.uncurry fun t u : ℝ => g (t-z) * h (t-u))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  have hc : Continuous (Function.uncurry fun t u : ℝ => g (t-z) * h (t-u)) := by
    unfold Function.uncurry h g
    fun_prop
  apply (integrable_prod_iff hc.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ fun t => (h_integrable.comp_sub_left t).const_mul (g (t-z)),?_⟩
  have e (t u : ℝ) : ‖g (t-z) * h (t-u)‖ = g (t-z) * h (t-u) :=
    Real.norm_of_nonneg (mul_nonneg (g_nonneg _) (h_nonneg _))
  simp only [Function.uncurry_apply_pair, e, integral_const_mul,
    integral_sub_left_eq_self h volume, h_integral, mul_one]
  exact g_integrable.comp_sub_right z

theorem convolution_half_integrable (z : ℝ) :
    Integrable (Function.uncurry fun t u : ℝ => g (t-z) * h (t-u))
      ((volume : Measure ℝ).prod (volume.restrict (Ioi 0) : Measure ℝ)) := by
  have he : (volume : Measure ℝ).prod (volume.restrict (Ioi 0) : Measure ℝ) =
      ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict (univ ×ˢ Ioi 0) := by
    simpa using Measure.prod_restrict (μ := volume) (ν := volume)
      (univ : Set ℝ) (Ioi (0:ℝ))
  rw [he]
  exact (convolution_integrable z).integrableOn

/-- Integrate the convolution over the positive half-line and exchange
the two integrations by the absolute-integrability result. -/
theorem Phi_double (z : ℝ) :
    Phi (z/2) = ∫ t : ℝ, ∫ u in Ioi 0, g (t-z) * h (t-u) := by
  rw [integral_integral_swap (convolution_half_integrable z)]
  simp_rw [convolution]
  have e (u : ℝ) : g ((u-z)/2) = (fun x => g (x-z/2)) (2⁻¹ * u) := by
    congr 1
    ring
  simp_rw [e]
  rw [integral_div, integral_comp_mul_left_Ioi (fun x => g (x-z/2)) 0
    (by norm_num : (0:ℝ) < 2⁻¹), inv_inv, mul_zero, smul_eq_mul, ← Phi_as_shift]
  ring

/-- Part of the density with the convolution variable positive. -/
def P (z t : ℝ) := ∫ u in Ioi 0, g (t-z) * h (t-u)

/-- Part of the density with the convolution variable reflected. -/
def R (z t : ℝ) := ∫ u in Ioi 0, g (t-z) * h (t+u)

theorem P_integrable (z : ℝ) : Integrable (P z) :=
  (convolution_half_integrable z).integral_prod_left

theorem P_reflect (z t : ℝ) : P z (-t) = R (-z) t := by
  unfold P R
  simp_rw [show -t-z = -(t-(-z)) by ring, show ∀ u : ℝ, -t-u = -(t+u) by intro; ring,
    g_even, h_even]

theorem R_add_P (z t : ℝ) : R z t + P z t = g (t-z) := by
  let f (u : ℝ) := g (t-z) * h (t-u)
  have hi : Integrable f := (h_integrable.comp_sub_left t).const_mul (g (t-z))
  have he : R z t = ∫ u in Iic 0, f u := by
    simpa only [R, f, neg_zero, sub_neg_eq_add] using integral_comp_neg_Ioi 0 f
  rw [he, show P z t = ∫ u in Ioi 0, f u from rfl,
    intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn]
  unfold f
  rw [integral_const_mul, integral_sub_left_eq_self h volume, h_integral, mul_one]

theorem R_integrable (z : ℝ) : Integrable (R z) := by
  have he : R z = fun t => g (t-z) - P z t :=
    funext fun t => eq_sub_of_add_eq (R_add_P z t)
  rw [he]
  exact (g_integrable.comp_sub_right z).sub (P_integrable z)

/-- The gain from halving a width is the difference of two quadrant integrals. -/
theorem Phi_step (z : ℝ) :
    Phi z - Phi (z/2) = (∫ t in Ioi 0, R z t) - ∫ t in Ioi 0, R (-z) t := by
  have h₁ : Phi z = (∫ t in Ioi 0, R z t) + ∫ t in Ioi 0, P z t := by
    rw [← integral_add (R_integrable z).integrableOn (P_integrable z).integrableOn]
    simp_rw [R_add_P]
    exact Phi_as_shift z
  have h₂ : Phi (z/2) = (∫ t in Ioi 0, R (-z) t) + ∫ t in Ioi 0, P z t := by
    have he : (∫ t in Ioi 0, R (-z) t) = ∫ t in Iic 0, P z t := by
      simpa only [P_reflect, neg_zero] using integral_comp_neg_Ioi 0 (P z)
    rw [he, intervalIntegral.integral_Iic_add_Ioi
      (P_integrable z).integrableOn (P_integrable z).integrableOn]
    exact Phi_double z
  rw [h₁, h₂]
  ring

/-- The unnormalized kernel in the fine-scale double integral. -/
def kernel (t u : ℝ) := exp (-π * (t+u)^2 / 3)

/-- A single signed displacement, with the sign coefficient kept outside. -/
def fine (s a σ x : ℝ) :=
  ∫ t in Ici 0, ∫ u in Ici 0, kernel t u * G s (a + σ*s*t) x

theorem R_as_fine {s : ℝ} (hs : 0 < s) (a x : ℝ) :
    (∫ t in Ioi 0, R ((x-a)/s) t) = (√3)⁻¹ * fine s a 1 x := by
  have e (t u : ℝ) : g (t-(x-a)/s) * h (t+u) =
      (√3)⁻¹ * (kernel t u * G s (a+1*s*t) x) := by
    rw [G, show (x-(a+1*s*t))/s = -(t-(x-a)/s) by field_simp; ring, g_even]
    unfold h kernel
    rw [show -(π/3)*(t+u)^2 = -π * (t+u)^2 / 3 by ring]
    ring
  unfold R fine
  simp_rw [integral_Ici_eq_integral_Ioi, e, integral_const_mul]

theorem R_as_fine_neg {s : ℝ} (hs : 0 < s) (a x : ℝ) :
    (∫ t in Ioi 0, R (-((x-a)/s)) t) = (√3)⁻¹ * fine s a (-1) x := by
  have e (t u : ℝ) : g (t-(-((x-a)/s))) * h (t+u) =
      (√3)⁻¹ * (kernel t u * G s (a+(-1)*s*t) x) := by
    rw [G, show (x-(a+(-1)*s*t))/s = t-(-((x-a)/s)) by field_simp; ring]
    unfold h kernel
    rw [show -(π/3)*(t+u)^2 = -π * (t+u)^2 / 3 by ring]
    ring
  unfold R fine
  simp_rw [integral_Ici_eq_integral_Ioi, e, integral_const_mul]

theorem Phi_fine {s : ℝ} (hs : 0 < s) (a x : ℝ) :
    Phi ((x-a)/s) - Phi ((x-a)/(2*s)) =
      (√3)⁻¹ * (fine s a 1 x - fine s a (-1) x) := by
  rw [show (x-a)/(2*s) = ((x-a)/s)/2 by ring, Phi_step, R_as_fine hs,
    R_as_fine_neg hs, mul_sub]

/-- True selects +1 and false selects -1. -/
def sign (i : Bool) : ℝ := if i then 1 else -1

/-- The sign of the left endpoint is +1. -/
def endpoint (a b : ℝ) (i : Bool) : ℝ := if i then a else b

/-- The four terms of equation (gauss) on the two closed half-lines. -/
theorem gauss {s : ℝ} (hs : 0 < s) (a b x : ℝ) :
    E s a b x - E (2*s) a b x =
      (√3)⁻¹ * ∑ i : Bool, ∑ j : Bool,
        sign i * sign j * fine s (endpoint a b i) (sign j) x := by
  rw [E, E, sub_sub_sub_comm, Phi_fine hs, Phi_fine hs]
  simp only [Fintype.sum_bool, sign, endpoint, Bool.false_eq_true, ↓reduceIte]
  ring

/-! ## Dyadic decomposition -/

def width (b : ℝ) (j : ℕ) := b / 2^j

theorem width_pos {b : ℝ} (hb : 0 < b) (j : ℕ) : 0 < width b j := by
  unfold width
  positivity

theorem double_width (b : ℝ) (j : ℕ) : 2 * width b (j+1) = width b j := by
  unfold width
  rw [pow_succ]
  field_simp

/-- The contribution of the next dyadic level. -/
def level (a b x : ℝ) (j : ℕ) :=
  (√3)⁻¹ * ∑ i : Bool, ∑ l : Bool,
    sign i * sign l * fine (width b (j+1)) (endpoint a (a+b) i) (sign l) x

theorem level_eq {b : ℝ} (hb : 0 < b) (a x : ℝ) (j : ℕ) :
    level a b x j = E (width b (j+1)) a (a+b) x - E (width b j) a (a+b) x := by
  rw [level, ← gauss (width_pos hb _), double_width]

/-- The full dyadic identity, including the case of no fine levels. -/
theorem dyadic {b : ℝ} (hb : 0 < b) (a x : ℝ) (J : ℕ) :
    E (width b J) a (a+b) x =
      (∫ t in Icc (0:ℝ) 1, G b (a+b*t) x) + ∑ j ∈ Finset.range J, level a b x j := by
  rw [← coarse a x hb]
  simp_rw [level_eq hb]
  rw [Finset.sum_range_sub (fun i => E (width b i) a (a+b) x) J]
  simp [width]

/-! ## One-dimensional error at half-integer endpoints -/

theorem Phi_tail {z : ℝ} (hz : 0 ≤ z) : Phi (-z) ≤ g z / 2 := by
  rw [Phi_reflect, ← translate_Ioi]
  have hm (t : ℝ) (ht : t ∈ Ioi 0) : g (t+z) ≤ g z * g t := by
    unfold g
    rw [← exp_add]
    apply exp_le_exp.mpr
    have htz := mul_nonneg (mem_Ioi.mp ht).le hz
    nlinarith [mul_nonneg pi_pos.le htz]
  apply le_trans (setIntegral_mono_on (g_integrable.comp_add_right z).integrableOn
    (g_integrable.const_mul (g z)).integrableOn measurableSet_Ioi hm)
  rw [integral_const_mul, g_half]
  exact le_of_eq (by ring)

def jump (a x : ℝ) : ℝ := if a < x then 1 else 0

theorem jump_error {s : ℝ} (hs : 0 < s) (a x : ℝ) :
    |Phi ((x-a)/s) - jump a x| ≤ G s a x / 2 := by
  unfold jump G
  split
  · rename_i h
    rw [abs_of_nonpos (sub_nonpos.mpr (Phi_le_one _)), neg_sub,
      ← eq_sub_of_add_eq' (Phi_complement ((x-a)/s))]
    exact Phi_tail (div_nonneg (sub_nonneg.mpr h.le) hs.le)
  · rename_i h
    rw [sub_zero, abs_of_nonneg (Phi_nonneg _)]
    have he := Phi_tail (neg_nonneg.mpr
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt h)) hs.le))
    rwa [neg_neg, g_even] at he

/-- The radius and terminal level used for an interval of integer length b. -/
def radius (P : ℕ) : ℕ := ⌈√(P:ℝ)⌉₊

def levels (P b : ℕ) : ℕ := Nat.clog 2 (4 * radius P * b)

def lastWidth (P b : ℕ) : ℝ := width b (levels P b)

theorem lastWidth_pos (P : ℕ) {b : ℕ} (hb : 0 < b) : 0 < lastWidth P b :=
  width_pos (by exact_mod_cast hb) _

theorem lastWidth_bound (P b : ℕ) : 16 * (P:ℝ) * lastWidth P b ^ 2 ≤ 1 := by
  have hr : (P:ℝ) ≤ (radius P:ℝ)^2 := (Real.sqrt_le_iff.mp (Nat.le_ceil _)).2
  have h : 4 * (radius P:ℝ) * b ≤ (2:ℝ)^(levels P b) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (4*radius P*b)
  have hw : 4 * (radius P:ℝ) * lastWidth P b ≤ 1 := by
    unfold lastWidth width
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
    exact h
  have hs : 0 ≤ lastWidth P b := by unfold lastWidth width; positivity
  have ht := pow_le_pow_left₀ (by positivity) hw 2
  nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg (lastWidth P b))]

theorem half_step_decay {P : ℕ} (hp : 0 < P) {s : ℝ} (hs : 0 < s)
    (hP : 16 * (P:ℝ) * s^2 ≤ 1) (j : ℕ) :
    g (((j:ℝ) + 1/2)/s) ≤ exp (-4*π*P) * (1/2:ℝ)^j := by
  have hp' : (1:ℝ) ≤ P := by exact_mod_cast hp
  have hs₁ : s^2 ≤ 1 := by
    have ht := mul_le_mul_of_nonneg_right hp' (sq_nonneg s)
    nlinarith
  have hsq : 4*(P:ℝ) + j ≤ (((j:ℝ) + 1/2)/s)^2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hs₁ (by positivity : (0:ℝ) ≤ j)]
  have he : exp (-π) ≤ 1/2 := by
    rw [exp_neg, one_div]
    exact (inv_le_inv₀ (exp_pos _) (by norm_num)).mpr
      (le_trans (by linarith [pi_gt_three] : (2:ℝ) ≤ π+1) (add_one_le_exp _))
  calc
    _ ≤ exp (-π * (4*(P:ℝ) + j)) :=
      exp_le_exp.mpr (mul_le_mul_of_nonpos_left hsq (by linarith [pi_pos]))
    _ = exp (-4*π*P) * exp (-π)^j := by
      rw [← exp_nat_mul, ← exp_add]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (exp_pos _).le he _) (exp_pos _).le

/-- Half-integer immediately after m. -/
def mid (m : ℤ) : ℝ := (m:ℝ) + 1/2

/-- Absolute error of approximating a single step on integer samples. -/
def stepError (s : ℝ) (m n : ℤ) :=
  |Phi (((n:ℝ)-mid m)/s) - jump (mid m) n|

theorem stepError_sum {P : ℕ} (hp : 0 < P) {s : ℝ} (hs : 0 < s)
    (hP : 16 * (P:ℝ) * s^2 ≤ 1) (m : ℤ) :
    Summable (stepError s m) ∧ (∑' n : ℤ, stepError s m n) ≤ 2 * exp (-4*π*P) := by
  let e := Equiv.addLeft (m+1)
  have heq (n : ℤ) : e n = m+1+n := rfl
  let f := stepError s m ∘ e
  let M (j : ℕ) := (exp (-4*π*P)/2) * (1/2:ℝ)^j
  have hm : HasSum M (exp (-4*π*P)) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_left (exp (-4*π*P)/2)
    convert h using 1
    ring
  have hb (j : ℕ) : g (((j:ℝ)+1/2)/s) / 2 ≤ M j := by
    apply le_trans (div_le_div_of_nonneg_right (half_step_decay hp hs hP j) (by norm_num))
    unfold M
    exact le_of_eq (by ring)
  have h₁ (j : ℕ) : f j ≤ M j := by
    apply le_trans (jump_error hs (mid m) (e j))
    have he : ((e j : ℤ):ℝ) - mid m = (j:ℝ) + 1/2 := by
      simp only [heq, mid, Int.cast_add, Int.cast_one, Int.cast_natCast]
      ring
    rw [G, he]
    exact hb j
  have h₂ (j : ℕ) : f (-(↑j+1)) ≤ M j := by
    apply le_trans (jump_error hs (mid m) (e (-(↑j+1))))
    have he : ((e (-(↑j+1)) : ℤ):ℝ) - mid m = -((j:ℝ) + 1/2) := by
      simp only [heq, mid, Int.cast_add, Int.cast_neg, Int.cast_one,
        Int.cast_natCast]
      ring
    rw [G, he, neg_div, g_even]
    exact hb j
  have ht : Summable (fun j : ℕ => f j) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) h₁ hm.summable
  have hu : Summable (fun j : ℕ => f (-(↑j+1))) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) h₂ hm.summable
  refine ⟨e.summable_iff.mp (Summable.of_nat_of_neg_add_one ht hu),?_⟩
  rw [← e.tsum_eq (stepError s m)]
  change (∑' n : ℤ, f n) ≤ _
  rw [tsum_of_nat_of_neg_add_one ht hu, two_mul, ← hm.tsum_eq]
  exact add_le_add (ht.tsum_le_tsum h₁ hm.summable) (hu.tsum_le_tsum h₂ hm.summable)

/-- The interval (m+1/2,m+b+1/2) on integers. -/
def sharp (m : ℤ) (b : ℕ) (n : ℤ) : ℝ :=
  if m < n ∧ n ≤ m+b then 1 else 0

/-- Smoothing sampled on the same lattice. -/
def smooth (s : ℝ) (m : ℤ) (b : ℕ) (n : ℤ) : ℝ :=
  E s (mid m) (mid m + b) n

theorem mid_lt (m n : ℤ) : mid m < (n:ℝ) ↔ m < n := by
  unfold mid
  constructor
  · intro h
    have hm : (m:ℝ) < n := by linarith
    exact_mod_cast hm
  · intro h
    have hm : (m:ℝ)+1 ≤ n := by exact_mod_cast (show m+1 ≤ n by omega)
    linarith

theorem lt_mid (m n : ℤ) : (n:ℝ) < mid m ↔ n ≤ m := by
  unfold mid
  constructor
  · intro h
    by_contra! h'
    have hm : (m:ℝ)+1 ≤ n := by exact_mod_cast (show m+1 ≤ n by omega)
    linarith
  · intro h
    have hm : (n:ℝ) ≤ m := by exact_mod_cast h
    linarith

theorem mid_add (m : ℤ) (b : ℕ) : mid (m+b) = mid m + b := by
  simp only [mid, Int.cast_add, Int.cast_natCast]
  ring

theorem sharp_eq_indicator (m : ℤ) (b : ℕ) (n : ℤ) :
    sharp m b n = (Ioo (mid m) (mid m + b)).indicator (fun _ => (1:ℝ)) n := by
  simp only [sharp, indicator, mem_Ioo, ← mid_add, mid_lt, lt_mid]

theorem sharp_eq_sub (m : ℤ) (b : ℕ) (n : ℤ) :
    sharp m b n = jump (mid m) n - jump (mid (m+b)) n := by
  simp only [sharp, jump, mid_lt]
  split_ifs <;> norm_num <;> omega

theorem sharp_nonneg (m : ℤ) (b : ℕ) (n : ℤ) : 0 ≤ sharp m b n := by
  unfold sharp
  split <;> norm_num

theorem smooth_nonneg {s : ℝ} (hs : 0 < s) (m : ℤ) (b : ℕ) (n : ℤ) :
    0 ≤ smooth s m b n :=
  E_nonneg hs (le_add_of_nonneg_right (Nat.cast_nonneg b)) _

theorem smooth_error (s : ℝ) (m : ℤ) (b : ℕ) (n : ℤ) :
    |smooth s m b n - sharp m b n| ≤ stepError s m n + stepError s (m+b) n := by
  rw [smooth, E, ← mid_add, sharp_eq_sub, sub_sub_sub_comm]
  exact abs_sub _ _

theorem interval_l1 {P : ℕ} (hp : 0 < P) {s : ℝ} (hs : 0 < s)
    (hP : 16 * (P:ℝ) * s^2 ≤ 1) (m : ℤ) (b : ℕ) :
    Summable (fun n => |smooth s m b n - sharp m b n|) ∧
      (∑' n : ℤ, |smooth s m b n - sharp m b n|) ≤ 4 * exp (-4*π*P) := by
  have h₁ := stepError_sum hp hs hP m
  have h₂ := stepError_sum hp hs hP (m+b)
  have h := h₁.1.add h₂.1
  have hi := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (smooth_error s m b) h
  refine ⟨hi,(hi.tsum_le_tsum (smooth_error s m b) h).trans ?_⟩
  rw [h₁.1.tsum_add h₂.1]
  linarith [h₁.2,h₂.2]

/-- The sharp interval contains exactly b integer samples. -/
theorem sharp_sum (m : ℤ) (b : ℕ) : HasSum (sharp m b) (b:ℝ) := by
  let S := Finset.Ioc m (m+(b:ℤ))
  have h : ∑ n ∈ S, sharp m b n = (b:ℝ) := by
    calc
      _ = ∑ _ ∈ S, (1:ℝ) := by
        apply Finset.sum_congr rfl
        intro n hn
        exact if_pos (Finset.mem_Ioc.mp hn)
      _ = _ := by simp [S, Int.card_Ioc]
  rw [← h]
  exact hasSum_sum_of_ne_finset_zero fun _ hn => if_neg fun he => hn (Finset.mem_Ioc.mpr he)

theorem error_lt_one {P : ℕ} (hp : 0 < P) : 4 * exp (-4*π*P) < 1 := by
  have hP : (1:ℝ) ≤ P := by exact_mod_cast hp
  have he : 4 < exp (4*π*P) :=
    lt_of_lt_of_le (by nlinarith [pi_gt_three]) (add_one_le_exp _)
  rw [show -4*π*P = -(4*π*P) by ring, exp_neg, ← div_eq_mul_inv,
    div_lt_one (exp_pos _)]
  exact he

theorem smooth_mass {P : ℕ} (hp : 0 < P) {s : ℝ} (hs : 0 < s)
    (hP : 16 * (P:ℝ) * s^2 ≤ 1) (m : ℤ) (b : ℕ) :
    Summable (smooth s m b) ∧ (∑' n : ℤ, smooth s m b n) ≤ (b:ℝ)+1 := by
  have hi := interval_l1 hp hs hP m b
  have hj := sharp_sum m b
  have h := hj.summable.add hi.1
  have he (n : ℤ) : smooth s m b n ≤ sharp m b n + |smooth s m b n - sharp m b n| := by
    linarith [le_abs_self (smooth s m b n - sharp m b n)]
  have ht := Summable.of_nonneg_of_le (smooth_nonneg hs m b) he h
  refine ⟨ht,(ht.tsum_le_tsum he h).trans ?_⟩
  rw [hj.summable.tsum_add hi.1, hj.tsum_eq]
  exact add_le_add le_rfl (hi.2.trans (error_lt_one hp).le)

/-- The terminal dyadic width achieves the announced ℓ¹ accuracy. -/
theorem terminal_l1 {P b : ℕ} (hp : 0 < P) (hb : 0 < b) (m : ℤ) :
    Summable (fun n => |smooth (lastWidth P b) m b n - sharp m b n|) ∧
      (∑' n : ℤ, |smooth (lastWidth P b) m b n - sharp m b n|) ≤ 4 * exp (-4*π*P) :=
  interval_l1 hp (lastWidth_pos P hb) (lastWidth_bound P b) m b

/-! ## Products over an arbitrary finite set of axes -/

section Products

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Product of one-dimensional sampled weights. -/
def weight (f : ι → ℤ → ℝ) (x : ι → ℤ) := ∏ i, f i (x i)

/-- Compare a finite selection to its Cartesian hull and factor exactly
on that hull. This avoids any interchange of infinite sums. -/
theorem product_finite_bound (f : ι → ℤ → ℝ) (B : ι → ℝ)
    (hp : ∀ i n, 0 ≤ f i n) (hf : ∀ i, Summable (f i))
    (hb : ∀ i, (∑' n, f i n) ≤ B i) (S : Finset (ι → ℤ)) :
    (∑ x ∈ S, weight f x) ≤ ∏ i, B i := by
  let axes (i : ι) := S.image (fun x => x i)
  have hsub : S ⊆ Fintype.piFinset axes := by
    intro x hx
    exact Fintype.mem_piFinset.mpr fun i => Finset.mem_image.mpr ⟨x,hx,rfl⟩
  calc
    _ ≤ ∑ x ∈ Fintype.piFinset axes, weight f x :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun _ _ _ => Finset.prod_nonneg fun _ _ => hp _ _
    _ = ∏ i, ∑ n ∈ axes i, f i n := (Finset.prod_univ_sum axes f).symm
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => hp _ _)
      fun i _ => ((hf i).sum_le_tsum _ fun _ _ => hp i _).trans (hb i)

theorem product_mass (f : ι → ℤ → ℝ) (B : ι → ℝ)
    (hp : ∀ i n, 0 ≤ f i n) (hf : ∀ i, Summable (f i))
    (hb : ∀ i, (∑' n, f i n) ≤ B i) :
    Summable (weight f) ∧ (∑' x, weight f x) ≤ ∏ i, B i := by
  have hn : 0 ≤ weight f := fun _ => Finset.prod_nonneg fun _ _ => hp _ _
  have h := product_finite_bound f B hp hf hb
  exact ⟨summable_of_sum_le hn h,Real.tsum_le_of_sum_le hn h⟩

/-- A nonnegative summable function, together with an upper bound on its sum. -/
structure Mass {α : Type*} (f : α → ℝ) (B : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  summable : Summable f
  le : (∑' x, f x) ≤ B

theorem Mass.add {α : Type*} {f g : α → ℝ} {A B : ℝ} (hf : Mass f A) (hg : Mass g B) :
    Mass (fun x => f x + g x) (A+B) :=
  ⟨fun x => add_nonneg (hf.nonneg x) (hg.nonneg x),hf.summable.add hg.summable,
    by rw [hf.summable.tsum_add hg.summable]; exact add_le_add hf.le hg.le⟩

theorem Mass.of_le {α : Type*} {f g : α → ℝ} {B : ℝ} (hg : Mass g B)
    (hf : ∀ x, 0 ≤ f x) (h : ∀ x, f x ≤ g x) : Mass f B := by
  have hi := Summable.of_nonneg_of_le hf h hg.summable
  exact ⟨hf,hi,(hi.tsum_le_tsum h hg.summable).trans hg.le⟩

theorem Mass.product {f : ι → ℤ → ℝ} {B : ι → ℝ} (h : ∀ i, Mass (f i) (B i)) :
    Mass (weight f) (∏ i, B i) := by
  have hp := product_mass f B (fun i => (h i).nonneg) (fun i => (h i).summable)
    (fun i => (h i).le)
  exact ⟨fun _ => Finset.prod_nonneg fun i _ => (h i).nonneg _,hp.1,hp.2⟩

variable (f q : ι → ℤ → ℝ)

/-- Replace q by f precisely on S. -/
def mix (S : Finset ι) (j : ι) : ℤ → ℝ := if j ∈ S then f j else q j

/-- The product error for one replacement has one error factor. -/
def delta (S : Finset ι) (i j : ι) : ℤ → ℝ :=
  if j = i then fun n => |f j n - q j n| else mix f q S j

theorem change_axis (hf : ∀ i n, 0 ≤ f i n) (hq : ∀ i n, 0 ≤ q i n)
    (S : Finset ι) (i : ι) (hi : i ∉ S) (x : ι → ℤ) :
    |weight (mix f q (insert i S)) x - weight (mix f q S) x| =
      weight (delta f q S i) x := by
  let T := Finset.univ.erase i
  have h₁ : (∏ j ∈ T, mix f q (insert i S) j (x j)) = ∏ j ∈ T, mix f q S j (x j) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [mix,(Finset.mem_erase.mp hj).1]
  have h₂ : (∏ j ∈ T, delta f q S i j (x j)) = ∏ j ∈ T, mix f q S j (x j) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [delta,(Finset.mem_erase.mp hj).1]
  have hp : 0 ≤ ∏ j ∈ T, mix f q S j (x j) := by
    apply Finset.prod_nonneg
    intro j _
    unfold mix
    split
    · exact hf _ _
    · exact hq _ _
  unfold weight
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), h₁,
    ← Finset.mul_prod_erase Finset.univ (fun j => mix f q S j (x j)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => delta f q S i j (x j)) (Finset.mem_univ i),
    h₂, ← sub_mul, abs_mul, abs_of_nonneg hp]
  simp [mix, delta, hi]

theorem delta_mass {B D : ℝ} (hf : ∀ i, Mass (f i) B) (hq : ∀ i, Mass (q i) B)
    (hd : ∀ i, Mass (fun n => |f i n - q i n|) D) (S : Finset ι) (i : ι) :
    Mass (weight (delta f q S i)) (D * B^(Fintype.card ι-1)) := by
  let bound (j : ι) := if j = i then D else B
  have hb (j : ι) : Mass (delta f q S i j) (bound j) := by
    unfold delta bound mix
    split
    · exact hd _
    · split
      · exact hf _
      · exact hq _
  have he : (∏ j, bound j) = D * B^(Fintype.card ι-1) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have ht : (∏ j ∈ Finset.univ.erase i, bound j) =
        ∏ _ ∈ Finset.univ.erase i, B :=
      Finset.prod_congr rfl fun _ hj => if_neg (Finset.mem_erase.mp hj).1
    rw [ht, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    simp [bound]
  rw [← he]
  exact Mass.product hb

/-- Telescoping product estimate with all sums over the full integer lattice. -/
theorem telescope {B D : ℝ} (hf : ∀ i, Mass (f i) B) (hq : ∀ i, Mass (q i) B)
    (hd : ∀ i, Mass (fun n => |f i n - q i n|) D) :
    Mass (fun x => |weight f x - weight q x|)
      ((Fintype.card ι:ℝ) * D * B^(Fintype.card ι-1)) := by
  have h (S : Finset ι) :
      Mass (fun x => |weight (mix f q S) x - weight q x|)
        ((S.card:ℝ)*D*B^(Fintype.card ι-1)) := by
    induction S using Finset.induction_on with
    | empty =>
      have he : mix f q ∅ = q := by funext j; simp [mix]
      simp only [he, sub_self, abs_zero, Finset.card_empty, Nat.cast_zero, zero_mul]
      exact ⟨fun _ => le_rfl, summable_zero, by simp⟩
    | @insert i S hi ih =>
      have hΔ := delta_mass f q hf hq hd S i
      rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
        show ((S.card:ℝ)+1)*D*B^(Fintype.card ι-1) =
          D*B^(Fintype.card ι-1) + (S.card:ℝ)*D*B^(Fintype.card ι-1) by ring]
      apply (hΔ.add ih).of_le (fun _ => abs_nonneg _)
      intro x
      rw [← change_axis f q (fun i => (hf i).nonneg) (fun i => (hq i).nonneg) S i hi x]
      exact abs_sub_le _ _ _
  have hu : mix f q Finset.univ = f := by funext j; simp [mix]
  simpa only [hu, Finset.card_univ] using h Finset.univ

/-- The integer box with half-integer boundary coordinates. -/
def box (m : ι → ℤ) (b : ι → ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun i => Finset.Ioc (m i) (m i + b i)

def original (m : ι → ℤ) (b : ι → ℕ) : ι → ℤ → ℝ := fun i => sharp (m i) (b i)

def blurred (P : ℕ) (m : ι → ℤ) (b : ι → ℕ) : ι → ℤ → ℝ :=
  fun i => smooth (lastWidth P (b i)) (m i) (b i)

theorem original_weight (m : ι → ℤ) (b : ι → ℕ) (x : ι → ℤ) :
    weight (original m b) x = if x ∈ box m b then 1 else 0 := by
  by_cases hx : x ∈ box m b
  · rw [if_pos hx]
    exact Finset.prod_eq_one fun i _ =>
      if_pos (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hx i))
  · rw [if_neg hx]
    have hn := not_forall.mp (mt Fintype.mem_piFinset.mpr hx)
    obtain ⟨i,hi⟩ := hn
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact if_neg fun h => hi (Finset.mem_Ioc.mpr h)

variable (m : ι → ℤ) (b : ι → ℕ) {B : ℝ} {P : ℕ}

omit [Fintype ι] [DecidableEq ι] in
theorem original_mass (hB : ∀ i, (b i:ℝ) ≤ B) (i : ι) :
    Mass (original m b i) (B+1) :=
  ⟨sharp_nonneg _ _,(sharp_sum _ _).summable,by
    rw [original, (sharp_sum _ _).tsum_eq]
    linarith [hB i]⟩

omit [Fintype ι] [DecidableEq ι] in
theorem blurred_mass (hp : 0 < P) (hb : ∀ i, 0 < b i)
    (hB : ∀ i, (b i:ℝ) ≤ B) (i : ι) : Mass (blurred P m b i) (B+1) := by
  have hs := lastWidth_pos P (hb i)
  have hm := smooth_mass hp hs (lastWidth_bound P (b i)) (m i) (b i)
  exact ⟨smooth_nonneg hs _ _,hm.1,hm.2.trans (add_le_add_left (hB i) _)⟩

/-- Full lattice ℓ¹ estimate with the factor 4r(B+1)^(r-1). -/
theorem box_l1 (hp : 0 < P) (hb : ∀ i, 0 < b i) (hB : ∀ i, (b i:ℝ) ≤ B) :
    Mass (fun x => |weight (blurred P m b) x - weight (original m b) x|)
      (4 * (Fintype.card ι:ℝ) * (B+1)^(Fintype.card ι-1) * exp (-4*π*P)) := by
  have he (i : ι) : Mass
      (fun n => |blurred P m b i n - original m b i n|) (4 * exp (-4*π*P)) := by
    have hi := terminal_l1 hp (hb i) (m i)
    exact ⟨fun _ => abs_nonneg _,hi.1,hi.2⟩
  convert telescope _ _ (blurred_mass m b hp hb hB) (original_mass m b hB) he using 1
  ring

theorem original_sum (χ : (ι → ℤ) → ℂ) :
    HasSum (fun x => (weight (original m b) x : ℂ) * χ x) (∑ x ∈ box m b, χ x) := by
  have he : (∑ x ∈ box m b, (weight (original m b) x : ℂ) * χ x) =
      ∑ x ∈ box m b, χ x := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [original_weight, if_pos hx, Complex.ofReal_one, one_mul]
  rw [← he]
  apply hasSum_sum_of_ne_finset_zero
  intro x hx
  rw [original_weight, if_neg hx, Complex.ofReal_zero, zero_mul]

/-- The estimate remains valid for arbitrary complex weights in the closed
unit disk. This includes complex phases without any regularity condition. -/
theorem weighted_box_error (hp : 0 < P) (hb : ∀ i, 0 < b i) (hB : ∀ i, (b i:ℝ) ≤ B)
    (χ : (ι → ℤ) → ℂ) (hχ : ∀ x, ‖χ x‖ ≤ 1) :
    Summable (fun x => (weight (blurred P m b) x : ℂ) * χ x) ∧
    ‖(∑' x, (weight (blurred P m b) x : ℂ) * χ x) - ∑ x ∈ box m b, χ x‖ ≤
      4 * (Fintype.card ι:ℝ) * (B+1)^(Fintype.card ι-1) * exp (-4*π*P) := by
  let F (x : ι → ℤ) := (weight (blurred P m b) x : ℂ) * χ x
  let H (x : ι → ℤ) := (weight (original m b) x : ℂ) * χ x
  have h₀ := box_l1 m b hp hb hB
  have hd (x : ι → ℤ) : ‖F x - H x‖ ≤
      |weight (blurred P m b) x - weight (original m b) x| := by
    rw [show F x - H x = ((weight (blurred P m b) x - weight (original m b) x:ℝ):ℂ)
      * χ x by rw [Complex.ofReal_sub, sub_mul], norm_mul,
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hχ _)
  have hnorm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hd h₀.summable
  have hH : HasSum H (∑ x ∈ box m b, χ x) := original_sum m b χ
  have hF : Summable F := by
    have hi : Summable (fun x => (F x - H x) + H x) := hnorm.of_norm.add hH.summable
    simpa only [sub_add_cancel] using hi
  refine ⟨hF,?_⟩
  rw [← hH.tsum_eq, ← hF.tsum_sub hH.summable]
  exact (norm_tsum_le_tsum_norm hnorm).trans ((hnorm.tsum_le_tsum hd h₀.summable).trans h₀.le)

end Products

/-! ## Absolute convergence on the fine quadrant -/

abbrev Pair := ℝ × ℝ

/-- Product measure on the closed quadrant. -/
abbrev quadrant : Measure Pair :=
  (volume.restrict (Ici 0) : Measure ℝ).prod (volume.restrict (Ici 0) : Measure ℝ)

theorem quadrant_nonneg : ∀ᵐ p ∂quadrant, 0 ≤ p.1 ∧ 0 ≤ p.2 := by
  rw [quadrant, Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ici.prod measurableSet_Ici)

/-- Nonnegative coefficient of each fine-scale term. -/
def density (p : Pair) := (√3)⁻¹ * kernel p.1 p.2

/-- Squared radius in the two integration variables. -/
def radiusSq (p : Pair) := p.1^2 + p.2^2

/-- Exponentially tilted coefficient used to estimate discarded domains. -/
def tilted (p : Pair) := density p * exp (π * radiusSq p / 6)

theorem density_nonneg (p : Pair) : 0 ≤ density p := by unfold density kernel; positivity

theorem radiusSq_nonneg (p : Pair) : 0 ≤ radiusSq p := by unfold radiusSq; positivity

theorem density_le_tilted (p : Pair) : density p ≤ tilted p :=
  le_mul_of_one_le_right (density_nonneg p) (one_le_exp_iff.mpr
    (div_nonneg (mul_nonneg pi_pos.le (radiusSq_nonneg _)) (by norm_num)))

private def broad (t : ℝ) := exp (-(π/6)*t^2)

private theorem broad_integrable :
    Integrable broad (volume.restrict (Ici 0)) :=
  (integrable_exp_neg_mul_sq (show 0 < π/6 by positivity)).integrableOn

private theorem broad_integral : (∫ t in Ici 0, broad t) = √6/2 := by
  unfold broad
  rw [integral_Ici_eq_integral_Ioi, integral_gaussian_Ioi,
    show π / (π/6) = 6 by field_simp]

private theorem tilted_le (p : Pair) (h₁ : 0 ≤ p.1) (h₂ : 0 ≤ p.2) :
    tilted p ≤ (√3)⁻¹ * (broad p.1 * broad p.2) := by
  unfold tilted density kernel broad radiusSq
  rw [mul_assoc, ← exp_add, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  nlinarith [mul_nonneg pi_pos.le (mul_nonneg h₁ h₂)]

theorem tilted_integrable : Integrable tilted quadrant := by
  apply ((broad_integrable.mul_prod broad_integrable).const_mul ((√3)⁻¹)).mono'
  · have hc : Continuous tilted := by unfold tilted density kernel radiusSq; fun_prop
    exact hc.aestronglyMeasurable
  · filter_upwards [quadrant_nonneg] with p hp
    rw [Real.norm_of_nonneg ((density_nonneg p).trans (density_le_tilted p))]
    exact tilted_le p hp.1 hp.2

/-- Each tilted fine-scale coefficient has total mass at most √3/2. -/
theorem tilted_mass : (∫ p, tilted p ∂quadrant) ≤ √3/2 := by
  apply le_trans (integral_mono_ae tilted_integrable
    ((broad_integrable.mul_prod broad_integrable).const_mul ((√3)⁻¹))
    (quadrant_nonneg.mono fun p hp => tilted_le p hp.1 hp.2))
  rw [integral_const_mul, integral_prod_mul broad broad, broad_integral]
  rw [← sq, div_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
  apply le_of_eq
  field_simp
  nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem tilted_mass_lt_one : (∫ p, tilted p ∂quadrant) < 1 :=
  lt_of_le_of_lt tilted_mass (by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)])

theorem density_integrable : Integrable density quadrant := by
  apply tilted_integrable.mono'
  · have hc : Continuous density := by unfold density kernel; fun_prop
    exact hc.aestronglyMeasurable
  · exact ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (density_nonneg p)]
      exact density_le_tilted p

theorem density_mass : (∫ p, density p ∂quadrant) < 1 :=
  lt_of_le_of_lt (integral_mono density_integrable tilted_integrable density_le_tilted)
    tilted_mass_lt_one

def integrand (s a σ x : ℝ) (p : Pair) := density p * G s (a + σ*s*p.1) x

theorem integrand_integrable (s a σ x : ℝ) : Integrable (integrand s a σ x) quadrant := by
  apply density_integrable.mono'
  · have hc : Continuous (integrand s a σ x) := by
      unfold integrand density kernel G g
      fun_prop
    exact hc.aestronglyMeasurable
  · refine ae_of_all _ fun p => ?_
    rw [integrand, G, Real.norm_of_nonneg (mul_nonneg (density_nonneg _) (g_nonneg _))]
    exact mul_le_of_le_one_right (density_nonneg _) (g_le_one _)

theorem fine_product (s a σ x : ℝ) :
    (√3)⁻¹ * fine s a σ x = ∫ p, integrand s a σ x p ∂quadrant := by
  rw [integral_prod _ (integrand_integrable s a σ x)]
  simp only [fine, integrand, density, mul_assoc, integral_const_mul]

theorem fine_swap (s a σ x : ℝ) :
    (√3)⁻¹ * fine s a σ x =
      ∫ u in Ici 0, ∫ t in Ici 0, integrand s a σ x (t,u) := by
  rw [fine_product, integral_prod _ (integrand_integrable s a σ x)]
  exact integral_integral_swap (f := fun t u => integrand s a σ x (t,u))
    (integrand_integrable s a σ x)

/-! ## Mass on the integer lattice

The comparison uses the cumulative integral minus a decreasing envelope.
Across each unit interval its increment dominates the value at the left
endpoint. The total change is bounded by the integral plus one.
-/

theorem G_nonneg (s a x : ℝ) : 0 ≤ G s a x := g_nonneg _

theorem G_le_one (s a x : ℝ) : G s a x ≤ 1 := g_le_one _

theorem G_as_exp (s a : ℝ) : G s a = fun x => exp (-(π/s^2)*(x-a)^2) := by
  funext x
  rw [G_formula]
  congr 1
  ring

theorem G_integrable {s : ℝ} (hs : 0 < s) (a : ℝ) : Integrable (G s a) := by
  rw [G_as_exp]
  exact (integrable_exp_neg_mul_sq (show 0 < π/s^2 by positivity)).comp_sub_right a

theorem G_integral {s : ℝ} (hs : 0 < s) (a : ℝ) : (∫ x, G s a x) = s := by
  rw [G_as_exp, integral_sub_right_eq_self (fun x => exp (-(π/s^2)*x^2)) a,
    integral_gaussian, show π / (π/s^2) = s^2 by field_simp, sqrt_sq hs.le]

theorem G_distance {s a x y : ℝ} (hxy : (x-a)^2 ≤ (y-a)^2) :
    G s a y ≤ G s a x := by
  rw [G_formula, G_formula]
  exact exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonpos_left hxy (neg_nonpos.mpr pi_pos.le)) (sq_nonneg _))

private def envelope (s a x : ℝ) := G s a (max a x)

private theorem envelope_anti (s a : ℝ) : Antitone (envelope s a) := by
  intro x y hxy
  exact G_distance (pow_le_pow_left₀ (sub_nonneg.mpr (le_max_left _ _))
    (sub_le_sub_right (max_le_max le_rfl hxy) a) 2)

private theorem below_envelope (s a x : ℝ) : G s a x ≤ envelope s a x := by
  apply G_distance
  rcases le_total a x with h|h
  · rw [max_eq_right h]
  · rw [max_eq_left h, sub_self]
    simpa using sq_nonneg (x-a)

private theorem compare_unit (s a x t : ℝ) (ht : t ∈ Icc x (x+1)) :
    G s a x - envelope s a x + envelope s a (x+1) ≤ G s a t := by
  rcases le_total t a with h|h
  · have h₁ : G s a x ≤ G s a t := G_distance (by nlinarith [ht.1])
    linarith [envelope_anti s a (show x ≤ x+1 by linarith)]
  · have h₁ : envelope s a (x+1) ≤ G s a t := by
      rw [envelope, max_eq_right (h.trans ht.2)]
      exact G_distance (by nlinarith [ht.2])
    linarith [below_envelope s a x]

private def potential (s a x : ℝ) := (∫ t in Iic x, G s a t) - envelope s a x

private theorem potential_step {s : ℝ} (hs : 0 < s) (a x : ℝ) :
    G s a x ≤ potential s a (x+1) - potential s a x := by
  have hi := G_integrable hs a
  have hc := intervalIntegral.integral_mono_on (μ := volume)
    (by linarith : x ≤ x+1) intervalIntegrable_const hi.intervalIntegrable
    (compare_unit s a x)
  rw [intervalIntegral.integral_const, add_sub_cancel_left, one_smul,
    ← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn] at hc
  unfold potential
  linarith

private theorem potential_range {s : ℝ} (hs : 0 < s) (a x y : ℝ) :
    potential s a x - potential s a y ≤ 1+s := by
  have hu : (∫ t in Iic x, G s a t) ≤ s :=
    (setIntegral_le_integral (G_integrable hs a)
      (ae_of_all _ (G_nonneg _ _))).trans_eq (G_integral hs a)
  have hl : 0 ≤ ∫ t in Iic y, G s a t := integral_nonneg (G_nonneg _ _)
  have hp : 0 ≤ envelope s a x := G_nonneg _ _ _
  have hb : envelope s a y ≤ 1 := G_le_one _ _ _
  unfold potential
  linarith

theorem lattice_segment {s : ℝ} (hs : 0 < s) (a x : ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range N, G s a (x+j)) ≤ 1+s := by
  let f (j : ℕ) := potential s a (x+j)
  calc
    _ ≤ ∑ j ∈ Finset.range N, (f (j+1)-f j) := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [f, Nat.cast_succ, ← add_assoc] using potential_step hs a (x+j)
    _ = _ := Finset.sum_range_sub f N
    _ ≤ _ := potential_range hs a _ _

theorem lattice_finite {s : ℝ} (hs : 0 < s) (a : ℝ) (S : Finset ℤ) :
    (∑ n ∈ S, G s a n) ≤ 1+s := by
  by_cases hS : S.Nonempty
  · let m := S.min' hS
    let M := S.max' hS
    let j (n : ℤ) := (n-m).toNat
    have he (n : ℤ) (hn : n ∈ S) : m + (j n : ℤ) = n := by
      have h : m ≤ n := S.min'_le _ hn
      unfold j
      omega
    have hinj : Set.InjOn j S := by
      intro n hn k hk h
      exact (he _ hn).symm.trans ((congrArg (fun r : ℕ => m + (r:ℤ)) h).trans (he _ hk))
    have hsub : S.image j ⊆ Finset.range (j M + 1) := by
      intro i hi
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hi
      have h : n ≤ M := S.le_max' _ hn
      rw [Finset.mem_range]
      unfold j
      omega
    calc
      _ = ∑ i ∈ S.image j, G s a ((m:ℝ)+i) := by
        rw [Finset.sum_image hinj]
        apply Finset.sum_congr rfl
        intro n hn
        have h : (m:ℝ) + j n = n := by exact_mod_cast he n hn
        rw [h]
      _ ≤ ∑ i ∈ Finset.range (j M + 1), G s a ((m:ℝ)+i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => G_nonneg _ _ _
      _ ≤ _ := lattice_segment hs _ _ _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
    positivity

/-- The complete mass estimate of equation (1d). -/
theorem lattice_mass {s : ℝ} (hs : 0 < s) (a : ℝ) :
    Mass (fun n : ℤ => G s a n) (1+s) :=
  ⟨fun _ => G_nonneg _ _ _,
    summable_of_sum_le (fun _ => G_nonneg _ _ _) (lattice_finite hs a),
    Real.tsum_le_of_sum_le (fun _ => G_nonneg _ _ _) (lattice_finite hs a)⟩

/-! ## A common form for a coarse term or a fine term

The second coordinate is fixed to zero by a Dirac measure in the coarse
case. It contributes neither an integration dimension nor a radius cost.
-/

/-- The single coarse term or a level with two independent signs. -/
abbrev Tag (J : ℕ) := Option (Fin J × Bool × Bool)

abbrev coarseMeasure : Measure Pair :=
  (volume.restrict (Icc 0 1) : Measure ℝ).prod (Measure.dirac (0:ℝ))

variable {J : ℕ}

def law : Tag J → Measure Pair
  | none => coarseMeasure
  | some _ => quadrant

instance law_sigmaFinite (c : Tag J) : SigmaFinite (law c) := by
  cases c <;> rw [law] <;> infer_instance

def amp : Tag J → Pair → ℝ
  | none => fun _ => 1
  | some _ => density

def cost : Tag J → Pair → ℝ
  | none => fun _ => 0
  | some _ => radiusSq

def polarity : Tag J → ℝ
  | none => 1
  | some (_,i,j) => sign i * sign j

def scale (b : ℝ) : Tag J → ℝ
  | none => b
  | some (k,_,_) => width b (k.val+1)

def centre (a b : ℝ) : Tag J → Pair → ℝ
  | none => fun p => a+b*p.1
  | some (k,i,j) => fun p => endpoint a (a+b) i + sign j * width b (k.val+1) * p.1

def factor (a b : ℝ) (c : Tag J) (x : ℝ) (p : Pair) :=
  amp c p * G (scale b c) (centre a b c p) x

def boost (c : Tag J) (p : Pair) := amp c p * exp (π * cost c p / 6)

theorem amp_nonneg (c : Tag J) (p : Pair) : 0 ≤ amp c p := by
  cases c
  · exact zero_le_one
  · exact density_nonneg _

theorem boost_nonneg (c : Tag J) (p : Pair) : 0 ≤ boost c p :=
  mul_nonneg (amp_nonneg _ _) (exp_pos _).le

theorem polarity_abs (c : Tag J) : |polarity c| = 1 := by
  rcases c with _|⟨k,i,j⟩
  · exact abs_one
  · cases i <;> cases j <;> simp [polarity, sign]

theorem scale_pos {b : ℝ} (hb : 0 < b) (c : Tag J) : 0 < scale b c := by
  cases c
  · exact hb
  · exact width_pos hb _

theorem scale_le {b : ℝ} (hb : 0 < b) (c : Tag J) : scale b c ≤ b := by
  rcases c with _|⟨k,i,j⟩
  · exact le_rfl
  · exact div_le_self hb.le (one_le_pow₀ (by norm_num))

theorem coarse_one : Integrable (fun _ : Pair => (1:ℝ)) coarseMeasure := by
  have h₁ : Integrable (fun _ : ℝ => (1:ℝ)) (volume.restrict (Icc 0 1)) :=
    integrableOn_const measure_Icc_lt_top.ne
  have h₂ : Integrable (fun _ : ℝ => (1:ℝ)) (Measure.dirac 0) := integrable_const _
  simpa only [mul_one] using h₁.mul_prod h₂

theorem coarse_mass : (∫ _ : Pair, (1:ℝ) ∂coarseMeasure) = 1 := by
  rw [integral_prod _ coarse_one]
  simp [integral_const, Measure.real, Real.volume_Icc]

theorem amp_integrable (c : Tag J) : Integrable (amp c) (law c) := by
  cases c
  · exact coarse_one
  · exact density_integrable

theorem amp_mass (c : Tag J) : (∫ p, amp c p ∂law c) ≤ 1 := by
  cases c
  · exact coarse_mass.le
  · exact density_mass.le

theorem boost_integrable (c : Tag J) : Integrable (boost c) (law c) := by
  cases c
  · unfold boost
    simp only [amp, cost, law, mul_zero, zero_div, exp_zero, one_mul]
    exact coarse_one
  · exact tilted_integrable

theorem boost_mass (c : Tag J) : (∫ p, boost c p ∂law c) ≤ 1 := by
  cases c
  · simpa [boost, amp, cost, law] using coarse_mass.le
  · exact tilted_mass_lt_one.le

theorem factor_nonneg (a b : ℝ) (c : Tag J) (x : ℝ) (p : Pair) : 0 ≤ factor a b c x p :=
  mul_nonneg (amp_nonneg c p) (G_nonneg _ _ _)

theorem factor_le (a b : ℝ) (c : Tag J) (x : ℝ) (p : Pair) :
    factor a b c x p ≤ amp c p :=
  mul_le_of_le_one_right (amp_nonneg _ _) (G_le_one _ _ _)

theorem factor_continuous (a b : ℝ) (c : Tag J) (x : ℝ) : Continuous (factor a b c x) := by
  unfold factor
  rcases c with _|⟨k,i,j⟩
  · simp only [amp, centre, G, g]
    fun_prop
  · simp only [amp, centre, density, kernel, G, g]
    fun_prop

theorem factor_integrable (a b : ℝ) (c : Tag J) (x : ℝ) :
    Integrable (factor a b c x) (law c) := by
  apply (amp_integrable c).mono' (factor_continuous a b c x).aestronglyMeasurable
  refine ae_of_all _ fun p => ?_
  rw [Real.norm_of_nonneg (factor_nonneg _ _ _ _ _)]
  exact factor_le _ _ _ _ _

theorem factor_coarse (a b x : ℝ) :
    (∫ p, factor a b (none : Tag J) x p ∂law (none : Tag J)) =
      ∫ t in Icc (0:ℝ) 1, G b (a+b*t) x := by
  rw [law, integral_prod _ (factor_integrable a b (none : Tag J) x)]
  simp [factor, amp, scale, centre]

theorem factor_fine (a b x : ℝ) (k : Fin J) (i j : Bool) :
    (∫ p, factor a b (some (k,i,j)) x p ∂law (some (k,i,j))) =
      (√3)⁻¹ * fine (width b (k.val+1)) (endpoint a (a+b) i) (sign j) x :=
  (fine_product _ _ _ _).symm

theorem tag_count (J : ℕ) : Fintype.card (Tag J) = 1 + 4*J := by
  simp [Tag]
  omega

theorem tagged_identity {b : ℝ} (hb : 0 < b) (a x : ℝ) (J : ℕ) :
    E (width b J) a (a+b) x =
      ∑ c : Tag J, polarity c * ∫ p, factor a b c x p ∂law c := by
  rw [dyadic hb, Fintype.sum_option, polarity, one_mul, factor_coarse,
    Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [level, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [factor_fine, polarity]
  ring

/-! ## Mixed products and lattice sums in a finite number of axes -/

section Groups

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ι → ℕ}

/-- Choose one term on each axis. -/
abbrev Plan (K : ι → ℕ) := ∀ i, Tag (K i)

theorem plan_count (K : ι → ℕ) : Fintype.card (Plan K) = ∏ i, (1+4*K i) := by
  rw [Fintype.card_pi]
  simp_rw [tag_count]

theorem plan_count_le {J : ℕ} (hJ : ∀ i, K i ≤ J) :
    Fintype.card (Plan K) ≤ (1+4*J)^(Fintype.card ι) := by
  rw [plan_count, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i _ => by
    have := hJ i
    omega

abbrev lawPi (c : Plan K) : Measure (ι → Pair) := Measure.pi fun i => law (c i)

def orientation (c : Plan K) := ∏ i, polarity (c i)

def amplitude (c : Plan K) (p : ι → Pair) := ∏ i, amp (c i) (p i)

def costSum (c : Plan K) (p : ι → Pair) := ∑ i, cost (c i) (p i)

def tiltProduct (c : Plan K) (p : ι → Pair) := ∏ i, boost (c i) (p i)

omit [DecidableEq ι] in
theorem orientation_abs (c : Plan K) : |orientation c| = 1 := by
  simp [orientation, Finset.abs_prod, polarity_abs]

omit [DecidableEq ι] in
theorem amplitude_nonneg (c : Plan K) (p : ι → Pair) : 0 ≤ amplitude c p :=
  Finset.prod_nonneg fun _ _ => amp_nonneg _ _

omit [DecidableEq ι] in
theorem tiltProduct_nonneg (c : Plan K) (p : ι → Pair) : 0 ≤ tiltProduct c p :=
  Finset.prod_nonneg fun _ _ => boost_nonneg _ _

omit [DecidableEq ι] in
theorem tiltProduct_eq (c : Plan K) (p : ι → Pair) :
    tiltProduct c p = amplitude c p * exp (π * costSum c p / 6) := by
  simp only [tiltProduct, amplitude, boost, costSum, Finset.prod_mul_distrib,
    Finset.mul_sum, Finset.sum_div, Real.exp_sum]

omit [DecidableEq ι] in
theorem amplitude_integrable (c : Plan K) : Integrable (amplitude c) (lawPi c) :=
  Integrable.fintype_prod (f := fun i => amp (c i)) (fun i => amp_integrable (c i))

omit [DecidableEq ι] in
theorem tiltProduct_integrable (c : Plan K) : Integrable (tiltProduct c) (lawPi c) :=
  Integrable.fintype_prod (f := fun i => boost (c i)) (fun i => boost_integrable (c i))

omit [DecidableEq ι] in
theorem amplitude_mass (c : Plan K) : (∫ p, amplitude c p ∂lawPi c) ≤ 1 := by
  unfold amplitude
  rw [integral_fintype_prod_eq_prod (E := fun _ => Pair) (fun i => amp (c i))]
  exact Finset.prod_le_one₀ (fun _ _ => integral_nonneg (amp_nonneg _)) (fun _ _ => amp_mass _)

omit [DecidableEq ι] in
theorem tiltProduct_mass (c : Plan K) : (∫ p, tiltProduct c p ∂lawPi c) ≤ 1 := by
  unfold tiltProduct
  rw [integral_fintype_prod_eq_prod (E := fun _ => Pair) (fun i => boost (c i))]
  exact Finset.prod_le_one₀ (fun _ _ => integral_nonneg (boost_nonneg _)) (fun _ _ => boost_mass _)

variable (a b : ι → ℝ) (c : Plan K) (χ : (ι → ℤ) → ℂ)

def sample (p : ι → Pair) (i : ι) (n : ℤ) :=
  G (scale (b i) (c i)) (centre (a i) (b i) (c i) (p i)) n

/-- The pointwise lattice term used before integration. -/
def summand (x : ι → ℤ) (p : ι → Pair) : ℂ :=
  ((∏ i, factor (a i) (b i) (c i) (x i) (p i) : ℝ) : ℂ) * χ x

/-- Complete Gaussian lattice sum at the moving center. -/
def theta (p : ι → Pair) : ℂ := ∑' x, (weight (sample a b c p) x:ℂ) * χ x

omit [DecidableEq ι] in
theorem summand_formula (x : ι → ℤ) (p : ι → Pair) :
    summand a b c χ x p = (amplitude c p:ℂ) * ((weight (sample a b c p) x:ℂ) * χ x) := by
  simp only [summand, amplitude, weight, sample, factor, Finset.prod_mul_distrib,
    Complex.ofReal_mul, mul_assoc]

omit [DecidableEq ι] in
theorem summand_tsum (p : ι → Pair) :
    (∑' x, summand a b c χ x p) = (amplitude c p:ℂ) * theta a b c χ p := by
  simp_rw [summand_formula]
  rw [tsum_mul_left, theta]

omit [DecidableEq ι] in
theorem summand_integrable (x : ι → ℤ) : Integrable (summand a b c χ x) (lawPi c) := by
  have hi := Integrable.fintype_prod (f := fun i => factor (a i) (b i) (c i) (x i))
    (fun i => factor_integrable (a i) (b i) (c i) (x i))
  exact (hi.ofReal (𝕜 := ℂ)).mul_const (χ x)

omit [DecidableEq ι] in
theorem integral_summand (x : ι → ℤ) :
    (∫ p, summand a b c χ x p ∂lawPi c) =
      ((∏ i, ∫ p, factor (a i) (b i) (c i) (x i) p ∂law (c i) : ℝ) : ℂ) * χ x := by
  unfold summand
  erw [integral_mul_const, integral_complex_ofReal,
    integral_fintype_prod_eq_prod (E := fun _ => Pair)
      (fun i => factor (a i) (b i) (c i) (x i))]

variable {B : ℝ} (hb : ∀ i, 0 < b i) (hB : ∀ i, b i ≤ B) (hχ : ∀ x, ‖χ x‖ ≤ 1)

include hb hB in
theorem sample_mass (p : ι → Pair) : Mass (weight (sample a b c p))
    ((B+1)^Fintype.card ι) := by
  have hm (i : ι) : Mass (sample a b c p i) (B+1) := by
    have h := lattice_mass (scale_pos (hb i) (c i)) (centre (a i) (b i) (c i) (p i))
    refine ⟨h.nonneg,h.summable,h.le.trans ?_⟩
    linarith [(scale_le (hb i) (c i)).trans (hB i)]
  simpa using Mass.product (B := fun _ => B+1) hm

include hb hB hχ in
theorem theta_absolute (p : ι → Pair) :
    Mass (fun x => ‖(weight (sample a b c p) x:ℂ) * χ x‖)
      ((B+1)^Fintype.card ι) := by
  have hm := sample_mass a b c hb hB p
  apply hm.of_le (fun _ => norm_nonneg _)
  intro x
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hm.nonneg x)]
  exact mul_le_of_le_one_right (hm.nonneg _) (hχ _)

include hb hB hχ in
theorem summand_absolute (p : ι → Pair) :
    Mass (fun x => ‖summand a b c χ x p‖) (amplitude c p * (B+1)^Fintype.card ι) := by
  have ht := theta_absolute a b c χ hb hB hχ p
  simp_rw [summand_formula, norm_mul (amplitude c p:ℂ), Complex.norm_real,
    Real.norm_of_nonneg (amplitude_nonneg c p)]
  refine ⟨fun _ => mul_nonneg (amplitude_nonneg c p) (norm_nonneg _),
    ht.summable.mul_left _,?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left ht.le (amplitude_nonneg _ _)

include hb hB hχ in
theorem theta_norm (p : ι → Pair) : ‖theta a b c χ p‖ ≤ (B+1)^Fintype.card ι := by
  have ht := theta_absolute a b c χ hb hB hχ p
  exact (norm_tsum_le_tsum_norm ht.summable).trans ht.le

include hb hB hχ in
/-- Absolute integrability of all lattice terms as a series of integrals. -/
theorem integrated_absolute (h₀ : 0 ≤ B) :
    Mass (fun x => ∫ p, ‖summand a b c χ x p‖ ∂lawPi c) ((B+1)^Fintype.card ι) := by
  have ht (S : Finset (ι → ℤ)) :
      (∑ x ∈ S, ∫ p, ‖summand a b c χ x p‖ ∂lawPi c) ≤ (B+1)^Fintype.card ι := by
    rw [← integral_finsetSum S (fun x _ => (summand_integrable a b c χ x).norm)]
    have he (p : ι → Pair) :
        (∑ x ∈ S, ‖summand a b c χ x p‖) ≤ amplitude c p * (B+1)^Fintype.card ι := by
      have h := summand_absolute a b c χ hb hB hχ p
      exact (h.summable.sum_le_tsum S (fun _ _ => h.nonneg _)).trans h.le
    apply le_trans (integral_mono
      (integrable_finsetSum S (fun x _ => (summand_integrable a b c χ x).norm))
      ((amplitude_integrable c).mul_const _) he)
    rw [integral_mul_const]
    exact mul_le_of_le_one_left (by positivity) (amplitude_mass _)
  have hn (x : ι → ℤ) : 0 ≤ ∫ p, ‖summand a b c χ x p‖ ∂lawPi c :=
    integral_nonneg fun _ => norm_nonneg _
  exact ⟨hn,summable_of_sum_le hn ht,Real.tsum_le_of_sum_le hn ht⟩

include hb hB hχ in
/-- Exchange a countable lattice sum with the full product integral.
The integrated series of norms is bounded by (B+1)^r. -/
theorem lattice_integral_swap (h₀ : 0 ≤ B) :
    HasSum (fun x => ∫ p, summand a b c χ x p ∂lawPi c)
      (∫ p, (amplitude c p:ℂ) * theta a b c χ p ∂lawPi c) := by
  have h := hasSum_integral_of_summable_integral_norm (summand_integrable a b c χ)
    (integrated_absolute a b c χ hb hB hχ h₀).summable
  simpa only [summand_tsum] using h

include hb hB hχ in
theorem theta_integrable :
    Integrable (fun p => (amplitude c p:ℂ) * theta a b c χ p) (lawPi c) := by
  apply ((amplitude_integrable c).mul_const ((B+1)^Fintype.card ι)).mono'
  · apply aestronglyMeasurable_of_tendsto_ae
      (f := fun (S : Finset (ι → ℤ)) p => ∑ x ∈ S, summand a b c χ x p) Filter.atTop
    · intro S
      exact (integrable_finsetSum S (fun x _ => summand_integrable a b c χ x)).1
    · apply ae_of_all
      intro p
      rw [← summand_tsum]
      exact (summand_absolute a b c χ hb hB hχ p).summable.of_norm.hasSum
  · apply ae_of_all
    intro p
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (amplitude_nonneg c p)]
    exact mul_le_mul_of_nonneg_left (theta_norm a b c χ hb hB hχ p) (amplitude_nonneg _ _)

/-- Signed contribution of one group integrated over its whole domain. -/
def whole (c : Plan K) : ℂ :=
  (orientation c:ℂ) * ∫ p, (amplitude c p:ℂ) * theta a b c χ p ∂lawPi c

/-- Exact factorization of the product of smoothed samples before lattice summation. -/
theorem product_identity (K : ι → ℕ) (hb : ∀ i, 0 < b i) (x : ι → ℤ) :
    (↑(∏ i, E (width (b i) (K i)) (a i) (a i+b i) (x i) : ℝ) : ℂ) * χ x =
      ∑ c : Plan K, (orientation c:ℂ) * ∫ p, summand a b c χ x p ∂lawPi c := by
  simp_rw [fun i => tagged_identity (hb i) (a i) (x i) (K i)]
  rw [Fintype.prod_sum, Complex.ofReal_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.prod_mul_distrib, Complex.ofReal_mul, integral_summand, mul_assoc]
  rfl

include hb hB hχ in
/-- The smoothed lattice sum equals a finite signed sum of complete
Gaussian lattice sums integrated over the varying centers. -/
theorem group_identity (K : ι → ℕ) (h₀ : 0 ≤ B) :
    HasSum (fun x : ι → ℤ =>
      (↑(∏ i, E (width (b i) (K i)) (a i) (a i+b i) (x i) : ℝ) : ℂ) * χ x)
        (∑ c : Plan K, whole a b χ c) := by
  have h := hasSum_sum (s := Finset.univ) (fun (c : Plan K) _ =>
    (lattice_integral_swap a b c χ hb hB hχ h₀).mul_left (orientation c:ℂ))
  exact h.congr_fun (product_identity a b χ K hb)

/-! ## Exponential tail after truncating the fine coordinates -/

omit [DecidableEq ι] in
theorem amplitude_tail {p : ι → Pair} {P : ℕ} (ht : 906 * (P:ℝ) ≤ costSum c p) :
    amplitude c p ≤ tiltProduct c p * exp (-151*π*P) := by
  rw [tiltProduct_eq, mul_assoc, ← exp_add]
  apply le_mul_of_one_le_right (amplitude_nonneg _ _)
  rw [one_le_exp_iff]
  nlinarith [mul_le_mul_of_nonneg_left ht pi_pos.le]

include hb hB hχ in
/-- Omitted contribution of one group. The majorant is integrable even
after multiplying by the exponential of π/6 times the fine radius squared. -/
theorem tail_integral (h₀ : 0 ≤ B) {P : ℕ} (T : Set (ι → Pair)) (hT : MeasurableSet T)
    (ht : ∀ p ∈ T, 906 * (P:ℝ) ≤ costSum c p) :
    ‖∫ p in T, (amplitude c p:ℂ) * theta a b c χ p ∂lawPi c‖ ≤
      (B+1)^Fintype.card ι * exp (-151*π*P) := by
  let C := (B+1)^Fintype.card ι * exp (-151*π*P)
  have hc : 0 ≤ C := by unfold C; positivity
  have hi := (tiltProduct_integrable c).mul_const C
  have hm (p : ι → Pair) (hp : p ∈ T) :
      ‖(amplitude c p:ℂ) * theta a b c χ p‖ ≤ tiltProduct c p * C := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (amplitude_nonneg c p)]
    apply le_trans (mul_le_mul (amplitude_tail c (ht p hp))
      (theta_norm a b c χ hb hB hχ p) (norm_nonneg _)
      (mul_nonneg (tiltProduct_nonneg c p) (exp_pos _).le))
    unfold C
    exact le_of_eq (by ring)
  apply le_trans (norm_integral_le_integral_norm _)
  apply le_trans (setIntegral_mono_on (theta_integrable a b c χ hb hB hχ).norm.integrableOn
    hi.integrableOn hT hm)
  apply le_trans (setIntegral_le_integral hi
    (ae_of_all _ fun p => mul_nonneg (tiltProduct_nonneg _ _) hc))
  rw [integral_mul_const]
  exact mul_le_of_le_one_left hc (tiltProduct_mass c)

/-- Restrict the moving-center integral to a chosen domain. -/
def kept (T : Set (ι → Pair)) :=
  (orientation c:ℂ) * ∫ p in T, (amplitude c p:ℂ) * theta a b c χ p ∂lawPi c

include hb hB hχ in
theorem one_group_omission (h₀ : 0 ≤ B) {P : ℕ} (T : Set (ι → Pair))
    (hT : MeasurableSet T) (ht : ∀ p ∉ T, 906 * (P:ℝ) ≤ costSum c p) :
    ‖whole a b χ c - kept a b c χ T‖ ≤ (B+1)^Fintype.card ι * exp (-151*π*P) := by
  rw [whole, kept, ← mul_sub, ← integral_add_compl hT (theta_integrable a b c χ hb hB hχ),
    add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, orientation_abs,
    one_mul]
  exact tail_integral a b c χ hb hB hχ h₀ Tᶜ hT.compl ht

include hb hB hχ in
/-- The total tail includes at most (1+4J)^r signed groups if all level
counts are bounded by J. -/
theorem groups_omission (h₀ : 0 ≤ B) {P J : ℕ} (hJ : ∀ i, K i ≤ J)
    (T : Plan K → Set (ι → Pair)) (hT : ∀ c, MeasurableSet (T c))
    (ht : ∀ c p, p ∉ T c → 906 * (P:ℝ) ≤ costSum c p) :
    ‖(∑ c : Plan K, whole a b χ c) - ∑ c : Plan K, kept a b c χ (T c)‖ ≤
      (B+1)^Fintype.card ι * (1+4*(J:ℝ))^Fintype.card ι * exp (-151*π*P) := by
  have hc : (Fintype.card (Plan K):ℝ) ≤ (1 + 4*(J:ℝ))^Fintype.card ι := by
    exact_mod_cast plan_count_le hJ
  rw [← Finset.sum_sub_distrib]
  apply le_trans (norm_sum_le _ _)
  apply le_trans (Finset.sum_le_sum (fun c _ =>
    one_group_omission a b c χ hb hB hχ h₀ (T c) (hT c) (ht c)))
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  apply le_trans (mul_le_mul_of_nonneg_right hc (by positivity))
  exact le_of_eq (by ring)

end Groups

section BoxReduction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Left and right endpoints are half-integers. -/
def left (m : ι → ℤ) (i : ι) : ℝ := mid (m i)

def lengthReal (b : ι → ℕ) (i : ι) : ℝ := (b i : ℝ)

def depth (P : ℕ) (b : ι → ℕ) (i : ι) := levels P (b i)

/-- Combine rounding at the half-integer endpoints with the tail of the
mixed integration domains. -/
theorem box_reduction {P J : ℕ} (hp : 0 < P) {B : ℝ} (h₀ : 0 ≤ B)
    (m : ι → ℤ) (b : ι → ℕ) (hb : ∀ i, 0 < b i) (hB : ∀ i, (b i:ℝ) ≤ B)
    (hJ : ∀ i, levels P (b i) ≤ J) (χ : (ι → ℤ) → ℂ) (hχ : ∀ x, ‖χ x‖ ≤ 1)
    (T : Plan (depth P b) → Set (ι → Pair)) (hT : ∀ c, MeasurableSet (T c))
    (ht : ∀ c p, p ∉ T c → 906 * (P:ℝ) ≤ costSum c p) :
    ‖(∑ x ∈ box m b, χ x) -
        ∑ c : Plan (depth P b), kept (left m) (lengthReal b) c χ (T c)‖ ≤
      4 * (Fintype.card ι:ℝ) * (B+1)^(Fintype.card ι-1) * exp (-4*π*P) +
      (B+1)^Fintype.card ι * (1+4*(J:ℝ))^Fintype.card ι * exp (-151*π*P) := by
  have hb' (i : ι) : 0 < lengthReal b i := by
    unfold lengthReal
    exact_mod_cast hb i
  have hsum := group_identity (left m) (lengthReal b) χ hb' hB hχ (depth P b) h₀
  have htail := groups_omission (left m) (lengthReal b) χ hb' hB hχ h₀
    (K := depth P b) (P := P) hJ T hT ht
  apply le_trans (norm_sub_le_norm_sub_add_norm_sub _ (∑ c : Plan (depth P b),
    whole (left m) (lengthReal b) χ c) _)
  apply add_le_add _ htail
  rw [norm_sub_rev, ← hsum.tsum_eq]
  exact (weighted_box_error m b hp hb hB χ hχ).2

end BoxReduction

/-! ## The finite rectangle cutoff -/

section Rectangles

/-- Grid spacing as in the analytic estimate. -/
def spacing (P r : ℕ) : ℝ := (⌊√((P:ℝ)/r)⌋₊ : ℝ)

theorem spacing_pos {P r : ℕ} (hr : 0 < r) (hP : r ≤ P) : 0 < spacing P r := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have he : 1 ≤ (P:ℝ)/r := (one_le_div hr').mpr (by exact_mod_cast hP)
  have h : 0 < ⌊√((P:ℝ)/r)⌋₊ :=
    Nat.floor_pos.mpr ((Real.le_sqrt (by norm_num) (by positivity)).mpr (by simpa using he))
  unfold spacing
  exact_mod_cast h

theorem spacing_upper (P : ℕ) {r : ℕ} (hr : 0 < r) :
    (r:ℝ) * spacing P r ^ 2 ≤ P := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le
    (Real.sqrt_nonneg ((P:ℝ)/r))) 2
  rw [Real.sq_sqrt (by positivity)] at h
  rw [mul_comm]
  exact (le_div_iff₀ hr').mp h

theorem spacing_lower {P r : ℕ} (hr : 0 < r) (hP : r ≤ P) :
    (P:ℝ) ≤ 4 * r * spacing P r ^ 2 := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hs : (1:ℝ) ≤ spacing P r := by
    have hp := spacing_pos hr hP
    unfold spacing at *
    exact_mod_cast (show 1 ≤ ⌊√((P:ℝ)/r)⌋₊ by exact_mod_cast hp)
  have hu : √((P:ℝ)/r) ≤ 2 * spacing P r := by
    have he : √((P:ℝ)/r) < spacing P r + 1 := Nat.lt_floor_add_one _
    linarith
  have h := (div_le_iff₀ hr').mp (Real.sqrt_le_iff.mp hu).2
  exact h.trans_eq (by ring)

/-- Each fine axis has two positive indices. Coarse axes use zeros. -/
abbrev Indices (ι : Type*) := ι × Bool → ℕ

def component (p : Pair) (j : Bool) := if j then p.1 else p.2

/-- Index j of the interval [(j-1)Δ,jΔ) on the positive half-line.
The absolute value extends the definition outside the support of the measure. -/
def bin (Δ t : ℝ) : ℕ := ⌊|t| / Δ⌋₊ + 1

theorem bin_Ico {Δ t : ℝ} (hΔ : 0 < Δ) (ht : 0 ≤ t) :
    t ∈ Ico (Δ * (bin Δ t - 1:ℝ)) (Δ * (bin Δ t:ℝ)) := by
  simp only [bin, abs_of_nonneg ht, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, mem_Ico]
  rw [mul_comm, mul_comm Δ]
  exact ⟨(le_div_iff₀ hΔ).mp (Nat.floor_le (by positivity)),
    (div_lt_iff₀ hΔ).mp (Nat.lt_floor_add_one _)⟩

theorem bin_upper {Δ : ℝ} (hΔ : 0 < Δ) (t : ℝ) :
    Δ * (bin Δ t:ℝ) ≤ |t| + Δ := by
  have h := (le_div_iff₀ hΔ).mp (Nat.floor_le (by positivity : 0 ≤ |t| / Δ))
  simp only [bin, Nat.cast_add, Nat.cast_one, add_mul, one_mul, mul_comm Δ]
  exact add_le_add h le_rfl

variable {ι : Type*} [Fintype ι] {K : ι → ℕ}

def active (c : Plan K) (j : ι × Bool) : Bool := (c j.1).isSome

def coord (c : Plan K) (p : ι → Pair) (j : ι × Bool) :=
  if active c j then component (p j.1) j.2 else 0

def indices (Δ : ℝ) (c : Plan K) (p : ι → Pair) : Indices ι :=
  fun j => if active c j then bin Δ (component (p j.1) j.2) else 0

def upperSq (Δ : ℝ) (v : Indices ι) : ℝ := ∑ j, (Δ * (v j:ℝ))^2

def retained (Δ : ℝ) (P : ℕ) (c : Plan K) : Set (ι → Pair) :=
  {p | upperSq Δ (indices Δ c p) ≤ 1024 * P}

def cell (Δ : ℝ) (c : Plan K) (v : Indices ι) : Set (ι → Pair) :=
  {p | indices Δ c p = v}

omit [Fintype ι] in
theorem indices_measurable (Δ : ℝ) (c : Plan K) : Measurable (indices Δ c) := by
  apply measurable_pi_lambda
  intro j
  unfold indices component bin
  split_ifs <;> fun_prop

theorem retained_measurable (Δ : ℝ) (P : ℕ) (c : Plan K) :
    MeasurableSet (retained Δ P c) := by
  have hm : Measurable (upperSq Δ : Indices ι → ℝ) := measurable_of_countable _
  exact measurableSet_le (hm.comp (indices_measurable Δ c)) measurable_const

theorem cell_measurable (Δ : ℝ) (c : Plan K) (v : Indices ι) :
    MeasurableSet (cell Δ c v) :=
  (indices_measurable Δ c) (measurableSet_singleton v)

theorem coord_sq_sum (c : Plan K) (p : ι → Pair) :
    costSum c p = ∑ j, coord c p j ^ 2 := by
  rw [costSum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  cases h : c i <;> simp [coord, active, h, cost, component, radiusSq]

omit [Fintype ι] in
private theorem index_bound {Δ : ℝ} (hΔ : 0 < Δ) (c : Plan K) (p : ι → Pair)
    (j : ι × Bool) :
    15 * (Δ * (indices Δ c p j:ℝ))^2 ≤ 16 * coord c p j ^ 2 + 240 * Δ^2 := by
  unfold indices coord
  split
  · let t := component (p j.1) j.2
    have hi := pow_le_pow_left₀ (by positivity) (bin_upper hΔ t) 2
    have h := sq_nonneg (|t| - 15*Δ)
    change 15 * (Δ * (bin Δ t:ℝ)) ^ 2 ≤ 16 * t^2 + 240 * Δ^2
    nlinarith [sq_abs t]
  · simp [sq_nonneg]

theorem upperSq_bound {Δ : ℝ} (hΔ : 0 < Δ) (c : Plan K) (p : ι → Pair) :
    15 * upperSq Δ (indices Δ c p) ≤
      16 * costSum c p + 480 * (Fintype.card ι:ℝ) * Δ^2 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => index_bound hΔ c p j)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
    Nat.cast_mul, Nat.cast_ofNat] at h
  rw [upperSq, coord_sq_sum]
  exact h.trans_eq (by ring)

/-- Cutting at upper endpoint radius 32√P leaves only points of fine
radius greater than 30√P outside the retained rectangles. -/
theorem omitted_radius_strong {P : ℕ} (hr : 0 < Fintype.card ι) (hP : Fintype.card ι ≤ P)
    (c : Plan K) (p : ι → Pair) (ht : p ∉ retained (spacing P (Fintype.card ι)) P c) :
    906 * (P:ℝ) < costSum c p := by
  have hh := upperSq_bound (spacing_pos hr hP) c p
  have hs := spacing_upper P hr
  change ¬ upperSq _ _ ≤ _ at ht
  linarith

theorem retained_squares {P : ℕ} (hr : 0 < Fintype.card ι) (hP : Fintype.card ι ≤ P)
    (v : Indices ι) (hv : upperSq (spacing P (Fintype.card ι)) v ≤ 1024 * P) :
    (∑ j, (v j)^2) ≤ 4096 * Fintype.card ι := by
  let Δ := spacing P (Fintype.card ι)
  have hΔ : 0 < Δ := spacing_pos hr hP
  have he : Δ^2 * (∑ j, (v j:ℝ)^2) ≤ 1024 * (P:ℝ) := by
    simpa only [upperSq, mul_pow, ← Finset.mul_sum] using hv
  have hl : (P:ℝ) ≤ 4 * Fintype.card ι * Δ^2 := spacing_lower hr hP
  have hs : (∑ j, (v j:ℝ)^2) ≤ 4096 * (Fintype.card ι:ℝ) := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hΔ)).mp
    nlinarith
  exact_mod_cast hs

theorem retained_sum {P : ℕ} (hr : 0 < Fintype.card ι) (hP : Fintype.card ι ≤ P)
    (v : Indices ι) (hv : upperSq (spacing P (Fintype.card ι)) v ≤ 1024 * P) :
    (∑ j, v j) ≤ 91 * Fintype.card ι := by
  have hs : (∑ j, (v j:ℝ)^2) ≤ 4096 * (Fintype.card ι:ℝ) := by
    exact_mod_cast retained_squares hr hP v hv
  have he : (∑ j, 90 * (v j:ℝ)) ≤ ∑ j, ((v j:ℝ)^2 + 2025) :=
    Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg ((v j:ℝ)-45)]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat] at he
  have h : (∑ j, (v j:ℝ)) ≤ 91 * (Fintype.card ι:ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  exact_mod_cast h

variable [DecidableEq ι]

/-- Positive indices on fine axes, with a single dummy index zero on
each coarse coordinate. -/
def choices (c : Plan K) (j : ι × Bool) : Finset ℕ :=
  if active c j then Finset.Icc 1 (91*Fintype.card ι) else {0}

/-- The finite set of retained rectangle indices. -/
def rectangles (P : ℕ) (c : Plan K) : Finset (Indices ι) :=
  (Fintype.piFinset (choices c)).filter fun v =>
    upperSq (spacing P (Fintype.card ι)) v ≤ 1024 * P

theorem mem_rectangles {P : ℕ} (hr : 0 < Fintype.card ι) (hP : Fintype.card ι ≤ P)
    (c : Plan K) (p : ι → Pair) :
    indices (spacing P (Fintype.card ι)) c p ∈ rectangles P c ↔
      p ∈ retained (spacing P (Fintype.card ι)) P c := by
  let Δ := spacing P (Fintype.card ι)
  rw [rectangles, Finset.mem_filter]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  have hu := retained_sum hr hP (indices Δ c p) h
  apply Fintype.mem_piFinset.mpr
  intro j
  have hj : indices Δ c p j ≤ 91 * Fintype.card ι :=
    (Finset.single_le_sum (f := indices Δ c p) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)).trans hu
  unfold choices
  split
  · rename_i ha
    exact Finset.mem_Icc.mpr ⟨by simp [indices,ha,bin],hj⟩
  · rename_i ha
    simp [indices,ha]

omit [DecidableEq ι] in
private theorem choices_sum (c : Plan K) (j : ι × Bool) :
    (∑ n ∈ choices c j, (1/2:ℝ)^n) ≤ 1 := by
  unfold choices
  split
  · have h := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    have he := h.summable.sum_le_tsum
      (insert 0 (Finset.Icc 1 (91*Fintype.card ι))) (by intros; positivity)
    rw [Finset.sum_insert (by simp), pow_zero, h.tsum_eq] at he
    linarith
  · simp

/-- Geometric weights prove the stated 2^(91r) bound. A positive index
j is charged 2^(-j) and the coarse dummy receives weight one. -/
theorem rectangle_count {P : ℕ} (hr : 0 < Fintype.card ι) (hP : Fintype.card ι ≤ P)
    (c : Plan K) : (rectangles P c).card ≤ 2^(91 * Fintype.card ι) := by
  let N := 91 * Fintype.card ι
  let T := Fintype.piFinset (choices c)
  let w (v : Indices ι) := ∏ j, (1/2:ℝ)^(v j)
  have hw : ∑ v ∈ T, w v ≤ 1 := by
    rw [show (∑ v ∈ T, w v) = ∏ j, ∑ n ∈ choices c j, (1/2:ℝ)^n from
      (Finset.prod_univ_sum (choices c) (fun _ n => (1/2:ℝ)^n)).symm]
    exact Finset.prod_le_one₀ (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
      (fun j _ => choices_sum c j)
  have hb (v : Indices ι) (hv : v ∈ rectangles P c) : 1 ≤ (2:ℝ)^N * w v := by
    have h : ∑ j, v j ≤ N := retained_sum hr hP v (Finset.mem_filter.mp hv).2
    unfold w
    rw [Finset.prod_pow_eq_pow_sum, one_div, inv_pow, ← div_eq_mul_inv,
      one_le_div (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) h
  have hc : ((rectangles P c).card:ℝ) ≤ (2:ℝ)^N := by
    calc
      _ = ∑ _ ∈ rectangles P c, (1:ℝ) := by simp
      _ ≤ ∑ v ∈ rectangles P c, (2:ℝ)^N * w v := Finset.sum_le_sum hb
      _ ≤ ∑ v ∈ T, (2:ℝ)^N * w v :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun v _ _ => mul_nonneg (by positivity)
            (Finset.prod_nonneg fun _ _ => by positivity))
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_of_le_one_right (by positivity) hw
  exact_mod_cast hc

/-- Each retained domain is the disjoint union of its finitely many cells. -/
theorem retained_union {P : ℕ} (hr : 0 < Fintype.card ι) (hP : Fintype.card ι ≤ P)
    (c : Plan K) :
    retained (spacing P (Fintype.card ι)) P c =
      ⋃ v ∈ rectangles P c, cell (spacing P (Fintype.card ι)) c v := by
  ext p
  simp only [Set.mem_iUnion, cell, mem_setOf_eq]
  exact ⟨fun hp => ⟨_,(mem_rectangles hr hP c p).mpr hp,rfl⟩,
    fun ⟨_,hv,he⟩ => (mem_rectangles hr hP c p).mp (he.symm ▸ hv)⟩

omit [Fintype ι] [DecidableEq ι] in
theorem cells_disjoint (Δ : ℝ) (c : Plan K) (S : Set (Indices ι)) :
    S.PairwiseDisjoint (cell Δ c) := by
  intro v _ w _ h
  apply Set.disjoint_left.mpr
  intro p hp hq
  exact h ((show indices Δ c p = v from hp).symm.trans hq)

theorem retained_integral {P : ℕ} (hr : 0 < Fintype.card ι) (hP : Fintype.card ι ≤ P)
    (c : Plan K) (f : (ι → Pair) → ℂ) (hf : Integrable f (lawPi c)) :
    (∫ p in retained (spacing P (Fintype.card ι)) P c, f p ∂lawPi c) =
      ∑ v ∈ rectangles P c, ∫ p in cell (spacing P (Fintype.card ι)) c v,
        f p ∂lawPi c := by
  rw [retained_union hr hP]
  exact integral_biUnion_finset _ (fun _ _ => cell_measurable _ _ _)
    (cells_disjoint _ _ _) (fun _ _ => hf.integrableOn)

/-- A tag remembers whether the second integration coordinate is a dummy. -/
def supported : {J : ℕ} → Tag J → Pair → Prop
  | _, none, p => p.1 ∈ Icc (0:ℝ) 1 ∧ p.2 = 0
  | _, some _, p => 0 ≤ p.1 ∧ 0 ≤ p.2

theorem supported_ae (c : Tag J) : ∀ᵐ p ∂law c, supported c p := by
  cases c
  · have hl : ∀ᵐ p ∂coarseMeasure, p.1 ∈ Icc (0:ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    have hr : ∀ᵐ p ∂coarseMeasure, p.2 = 0 :=
      Measure.quasiMeasurePreserving_snd.ae (show ∀ᵐ u ∂Measure.dirac (0:ℝ), u = 0 by simp)
    exact hl.and hr
  · exact quadrant_nonneg

omit [DecidableEq ι] in
theorem supported_pi (c : Plan K) :
    ∀ᵐ p ∂lawPi c, ∀ i, supported (c i) (p i) := by
  apply ae_all_iff.mpr
  intro i
  exact (Measure.quasiMeasurePreserving_eval (fun j => law (c j)) i).ae
    (supported_ae (c i))

theorem bin_eq_iff {Δ t : ℝ} (hΔ : 0 < Δ) (ht : 0 ≤ t) {k : ℕ} (hk : 0 < k) :
    bin Δ t = k ↔ t ∈ Ico (Δ * ((k:ℝ)-1)) (Δ * (k:ℝ)) := by
  cases k with
  | zero => omega
  | succ k =>
    simp only [bin, abs_of_nonneg ht, Nat.succ.injEq, Nat.cast_succ, add_sub_cancel_right,
      Set.mem_Ico]
    rw [Nat.floor_eq_iff (by positivity), le_div_iff₀ hΔ, div_lt_iff₀ hΔ,
      mul_comm Δ, mul_comm Δ]

/-- Cartesian intervals on the support of the mixed measure. -/
def rectangle (Δ : ℝ) (c : Plan K) (v : Indices ι) : Set (ι → Pair) :=
  {p | (∀ i, supported (c i) (p i)) ∧ ∀ j : ι × Bool, active c j →
    component (p j.1) j.2 ∈ Ico (Δ * ((v j:ℝ)-1)) (Δ * (v j:ℝ))}

theorem cell_ae_rectangle {P : ℕ} (hr : 0 < Fintype.card ι) (hP : Fintype.card ι ≤ P)
    (c : Plan K) (v : Indices ι) (hv : v ∈ rectangles P c) :
    cell (spacing P (Fintype.card ι)) c v =ᵐ[lawPi c]
      rectangle (spacing P (Fintype.card ι)) c v := by
  let Δ := spacing P (Fintype.card ι)
  have hΔ : 0 < Δ := spacing_pos hr hP
  have hi := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv).1
  filter_upwards [supported_pi c] with p hp
  have hn (j : ι × Bool) : 0 ≤ component (p j.1) j.2 := by
    have ht := hp j.1
    cases he : c j.1 <;> rw [he] at ht
    · unfold component
      split
      · exact ht.1.1
      · exact ht.2.ge
    · unfold component
      split
      · exact ht.1
      · exact ht.2
  change indices Δ c p = v ↔ (∀ i, supported (c i) (p i)) ∧ _
  constructor
  · rintro rfl
    refine ⟨hp,fun j hj => ?_⟩
    simp only [indices, if_pos hj]
    exact bin_Ico hΔ (hn j)
  · intro h
    funext j
    have hj := hi j
    by_cases hh : active c j
    · simp only [choices, if_pos hh, Finset.mem_Icc] at hj
      simp only [indices, if_pos hh]
      exact (bin_eq_iff hΔ (hn j) hj.1).mpr (h.2 j hh)
    · simp only [choices, if_neg hh, Finset.mem_singleton] at hj
      simp [indices,hh,hj]

omit [DecidableEq ι] in
theorem omitted_radius {P : ℕ} (hr : 0 < Fintype.card ι) (hP : Fintype.card ι ≤ P)
    (c : Plan K) (p : ι → Pair) (ht : p ∉ retained (spacing P (Fintype.card ι)) P c) :
    900 * (P:ℝ) < costSum c p := by
  linarith [omitted_radius_strong hr hP c p ht,Nat.cast_nonneg (α := ℝ) P]

theorem split_rectangles {P : ℕ} (hr : 0 < Fintype.card ι) (hP : Fintype.card ι ≤ P)
    (a b : ι → ℝ) (c : Plan K) (χ : (ι → ℤ) → ℂ)
    (hb : ∀ i, 0 < b i) {B : ℝ} (hB : ∀ i, b i ≤ B) (hχ : ∀ x, ‖χ x‖ ≤ 1) :
    kept a b c χ (retained (spacing P (Fintype.card ι)) P c) =
      ∑ v ∈ rectangles P c, kept a b c χ (rectangle (spacing P (Fintype.card ι)) c v) := by
  unfold kept
  rw [retained_integral hr hP c _ (theta_integrable a b c χ hb hB hχ), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  rw [setIntegral_congr_set (cell_ae_rectangle hr hP c v hv)]

/-- Count the pairs consisting of a choice of signed levels and a retained rectangle. -/
theorem group_count {P J : ℕ} (hr : 0 < Fintype.card ι) (hP : Fintype.card ι ≤ P)
    (hJ : ∀ i, K i ≤ J) :
    (∑ c : Plan K, (rectangles P c).card) ≤
      2^(91 * Fintype.card ι) * (1+4*J)^Fintype.card ι := by
  apply le_trans (Finset.sum_le_sum (fun c _ => rectangle_count hr hP c))
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, mul_comm]
  exact Nat.mul_le_mul_left _ (plan_count_le hJ)

def maxLevel (P : ℕ) (b : ι → ℕ) : ℕ := Finset.univ.sup (depth P b)

omit [DecidableEq ι] in
theorem levels_le_max (P : ℕ) (b : ι → ℕ) (i : ι) : levels P (b i) ≤ maxLevel P b :=
  Finset.le_sup (f := depth P b) (Finset.mem_univ i)

theorem levels_bound {P : ℕ} (hp : 0 < P) (b : ℕ) :
    levels P b ≤ 2 + Nat.clog 2 P + Nat.clog 2 b := by
  have hp' : (1:ℝ) ≤ P := by exact_mod_cast hp
  have hr : radius P ≤ P := by
    apply Nat.ceil_le.mpr
    exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,by nlinarith⟩
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [pow_add, pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _
    (hr.trans (Nat.le_pow_clog (by decide : 1 < 2) P)))
    (Nat.le_pow_clog (by decide : 1 < 2) b)

omit [DecidableEq ι] in
theorem maxLevel_bound {P B : ℕ} (hp : 0 < P) (b : ι → ℕ) (hB : ∀ i, b i ≤ B) :
    maxLevel P b ≤ 2 + Nat.clog 2 P + Nat.clog 2 B := by
  apply Finset.sup_le
  intro i _
  exact (levels_bound hp (b i)).trans (Nat.add_le_add_left (Nat.clog_mono_right 2 (hB i)) _)

/-- Explicit finite sum of signed Gaussian integrals over the chosen rectangles. -/
def approximation (P : ℕ) (m : ι → ℤ) (b : ι → ℕ) (χ : (ι → ℤ) → ℂ) : ℂ :=
  ∑ c : Plan (depth P b), ∑ v ∈ rectangles P c,
    kept (left m) (lengthReal b) c χ (rectangle (spacing P (Fintype.card ι)) c v)

/-- The full interval decomposition. Every integral is a genuine complex
Lebesgue integral. The probability-one dummy coordinates carry Dirac mass.
The internal tail bound has a spare factor exp(-πP). -/
theorem certified_box {P B : ℕ} (hr : 0 < Fintype.card ι) (hP : Fintype.card ι ≤ P)
    (m : ι → ℤ) (b : ι → ℕ) (hb : ∀ i, 0 < b i) (hB : ∀ i, b i ≤ B)
    (χ : (ι → ℤ) → ℂ) (hχ : ∀ x, ‖χ x‖ ≤ 1) :
    let r := Fintype.card ι
    let J := maxLevel P b
    (∑ c : Plan (depth P b), (rectangles P c).card) ≤ 2^(91*r) * (1+4*J)^r ∧
    ‖(∑ x ∈ box m b, χ x) - approximation P m b χ‖ <
      4 * (r:ℝ) * ((B:ℝ)+1)^(r-1) * exp (-4*π*P) +
      ((B:ℝ)+1)^r * (1+4*(J:ℝ))^r * exp (-150*π*P) := by
  have hp := hr.trans_le hP
  have hB' (i : ι) : lengthReal b i ≤ (B:ℝ) := by
    unfold lengthReal
    exact_mod_cast hB i
  have hb' (i : ι) : 0 < lengthReal b i := by
    unfold lengthReal
    exact_mod_cast hb i
  have hJ : ∀ i, depth P b i ≤ maxLevel P b := levels_le_max P b
  refine ⟨group_count hr hP hJ,?_⟩
  let Δ := spacing P (Fintype.card ι)
  have he := box_reduction hp (Nat.cast_nonneg B) m b hb hB' hJ χ hχ
    (retained Δ P) (retained_measurable _ _) (fun c p ht => (omitted_radius_strong hr hP c p ht).le)
  have hsum : approximation P m b χ =
      ∑ c : Plan (depth P b), kept (left m) (lengthReal b) c χ (retained Δ P c) := by
    apply Finset.sum_congr rfl
    intro c _
    exact (split_rectangles hr hP _ _ _ _ hb' hB' hχ).symm
  rw [hsum]
  apply lt_of_le_of_lt he
  apply add_lt_add_of_le_of_lt le_rfl
  apply mul_lt_mul_of_pos_left _ (by positivity)
  apply exp_lt_exp.mpr
  nlinarith [mul_pos pi_pos (show 0 < (P:ℝ) by exact_mod_cast hp)]

end Rectangles

/-! ## Precision and dimension bounds

The numerical hypotheses isolate the estimates on the scalar budget P
used throughout the analytic argument.
-/

section Precision

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem clog_upper {n : ℕ} (hn : 0 < n) :
    (Nat.clog 2 n:ℝ) ≤ logb 2 (n:ℝ) + 1 := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h := Nat.ceil_lt_add_one (logb_nonneg (by norm_num : (1:ℝ) < 2) hn')
  rw [← Real.natCeil_logb_natCast]
  push_cast
  exact h.le

omit [DecidableEq ι] in
theorem maxLevel_log {P B : ℕ} (hp : 0 < P) (hB : 0 < B)
    (b : ι → ℕ) (hb : ∀ i, b i ≤ B) :
    (maxLevel P b:ℝ) ≤ 4 + logb 2 (P:ℝ) + logb 2 (B:ℝ) := by
  have h : (maxLevel P b:ℝ) ≤ 2 + (Nat.clog 2 P:ℝ) + Nat.clog 2 B := by
    exact_mod_cast maxLevel_bound hp b hb
  linarith [clog_upper hp, clog_upper hB]

private theorem power_bound {x y : ℝ} {r : ℕ} (hx : 0 < x)
    (h : (r:ℝ) * logb 2 x ≤ y) : x^r ≤ (2:ℝ)^y := by
  apply (logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) (pow_pos hx _)).mp
  rwa [logb_pow]

private theorem plans_power_bound {P : ℝ} {r J : ℕ}
    (hP : 0 ≤ P) (hJ : (J:ℝ) ≤ P)
    (hl : (r:ℝ) * logb 2 (P+1) ≤ 3*P/100) :
    (1 + 4*(J:ℝ))^r ≤ (2:ℝ)^(2*(r:ℝ) + 3*P/100) := by
  have h₂ : (1:ℝ) < 2 := by norm_num
  have ht : 1 + 4*(J:ℝ) ≤ 2^2 * (P+1) := by linarith
  have hh := logb_le_logb_of_le h₂ (by positivity) ht
  rw [logb_mul (by norm_num) (by positivity), logb_pow, logb_self_eq_one h₂] at hh
  norm_num at hh
  apply power_bound (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg r)]

omit [DecidableEq ι] in
theorem maxLevel_le_precision {P B : ℕ} (hr : 0 < Fintype.card ι)
    (hP : 600 * (Fintype.card ι:ℝ) ≤ P) (hB : 0 < B)
    (hl : (Fintype.card ι:ℝ) * logb 2 ((P:ℝ)+1) ≤ 3*P/100)
    (hm : (Fintype.card ι:ℝ) * logb 2 ((B:ℝ)+2) ≤ P/100)
    (b : ι → ℕ) (hb : ∀ i, b i ≤ B) : maxLevel P b ≤ P := by
  have hr' : 1 ≤ (Fintype.card ι:ℝ) := by exact_mod_cast hr
  have hp : 0 < (P:ℝ) := by linarith
  have hp' : 0 < P := by exact_mod_cast hp
  have h₂ : (1:ℝ) < 2 := by norm_num
  have hl' : logb 2 (P:ℝ) ≤ 3*P/100 :=
    (logb_le_logb_of_le h₂ hp (show (P:ℝ) ≤ P+1 by linarith)).trans
      ((le_mul_of_one_le_left (logb_nonneg h₂ (by linarith)) hr').trans hl)
  have hm' : logb 2 (B:ℝ) ≤ (P:ℝ)/100 :=
    (logb_le_logb_of_le h₂ (by positivity) (show (B:ℝ) ≤ B+2 by linarith)).trans
      ((le_mul_of_one_le_left
        (logb_nonneg h₂ (by linarith [Nat.cast_nonneg (α := ℝ) B])) hr').trans hm)
  have hc : (maxLevel P b:ℝ) ≤ P := by linarith [maxLevel_log hp' hB b hb]
  exact_mod_cast hc

/-- With r log₂(P+1) ≤ 3P/100 and P ≥ 600r, the complete rectangular
group count has the numerical margin used in the tail estimates. -/
theorem groups_precision {P J : ℕ} {K : ι → ℕ} (hr : 0 < Fintype.card ι)
    (hP : 600 * (Fintype.card ι:ℝ) ≤ P)
    (hl : (Fintype.card ι:ℝ) * logb 2 ((P:ℝ)+1) ≤ 3*P/100)
    (hK : ∀ i, K i ≤ J) (hJ : J ≤ P) :
    (↑(∑ c : Plan K, (rectangles P c).card) : ℝ) < (2:ℝ)^((P:ℝ)/5) := by
  have hr' : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast hr
  have hp : Fintype.card ι ≤ P := by
    exact_mod_cast (show (Fintype.card ι:ℝ) ≤ P by linarith)
  have hc : (↑(∑ c : Plan K, (rectangles P c).card):ℝ) ≤
      2^(91 * Fintype.card ι) * (1 + 4*(J:ℝ))^Fintype.card ι := by
    exact_mod_cast group_count hr hp hK
  apply lt_of_le_of_lt (hc.trans (mul_le_mul_of_nonneg_left
    (plans_power_bound (Nat.cast_nonneg P) (by exact_mod_cast hJ) hl) (by positivity)))
  rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
  push_cast
  linarith

private theorem error_precision {P B p : ℝ} {r J : ℕ}
    (hp : 1 ≤ p) (hpp : 100*(p+1) ≤ P) (hP : 600*(r:ℝ) ≤ P)
    (hB : 0 ≤ B) (hl : (r:ℝ) * logb 2 (P+1) ≤ 3*P/100)
    (hm : (r:ℝ) * logb 2 (B+2) ≤ P/100) (hJ : (J:ℝ) ≤ P) :
    4 * (r:ℝ) * (B+1)^(r-1) * exp (-4*π*P) +
      (B+1)^r * (1+4*(J:ℝ))^r * exp (-150*π*P) < (2:ℝ)^(-p-5) := by
  have hpos : 0 < P := by linarith
  have ht : (0:ℝ) < 2 := by norm_num
  have h₁ : 4 * (r:ℝ) ≤ (2:ℝ)^(2+(r:ℝ)) := by
    have he : (r:ℝ) ≤ (2:ℝ)^r :=
      by exact_mod_cast (Nat.lt_two_pow_self (n := r)).le
    rw [rpow_add ht, rpow_natCast]
    norm_num
    linarith
  have h₂ : (B+1)^r ≤ (2:ℝ)^(P/100) := by
    apply power_bound (by positivity)
    exact (mul_le_mul_of_nonneg_left (logb_le_logb_of_le
      (by norm_num : (1:ℝ) < 2) (by positivity) (show B+1 ≤ B+2 by linarith))
      (Nat.cast_nonneg r)).trans hm
  have h₃ : (B+1)^(r-1) ≤ (2:ℝ)^(P/100) :=
    (pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)).trans h₂
  have hd : exp (-4*π*P) ≤ (2:ℝ)^(-2*P) := by
    rw [rpow_def_of_pos ht, exp_le_exp]
    have he : -4*π ≤ log 2 * (-2) := by linarith [pi_gt_three,log_two_lt_d9]
    linarith [mul_le_mul_of_nonneg_right he hpos.le]
  have he : exp (-150*π*P) ≤ (2:ℝ)^(-2*P) :=
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [pi_pos]) hpos.le)).trans hd
  have hb₁ : 4 * (r:ℝ) * (B+1)^(r-1) * exp (-4*π*P) ≤ (2:ℝ)^(-P) := by
    apply le_trans (mul_le_mul (mul_le_mul h₁ h₃ (by positivity) (by positivity)) hd
      (by positivity) (by positivity))
    rw [← rpow_add ht, ← rpow_add ht]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hb₂ : (B+1)^r * (1+4*(J:ℝ))^r * exp (-150*π*P) ≤ (2:ℝ)^(-P) := by
    apply le_trans (mul_le_mul (mul_le_mul h₂ (plans_power_bound hpos.le hJ hl)
      (by positivity) (by positivity)) he (by positivity) (by positivity))
    rw [← rpow_add ht, ← rpow_add ht]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  apply lt_of_le_of_lt (add_le_add hb₁ hb₂)
  rw [← two_mul, show 2 * (2:ℝ)^(-P) = (2:ℝ)^(1 + -P) by rw [rpow_add ht, rpow_one]]
  exact rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)

/-- The two errors together fit the specified precision allocation. -/
theorem box_precision {P B : ℕ} {p : ℝ}
    (hr : 0 < Fintype.card ι) (hp : 1 ≤ p) (hpp : 100*(p+1) ≤ P)
    (hP : 600 * (Fintype.card ι:ℝ) ≤ P) (hB : 0 < B)
    (hl : (Fintype.card ι:ℝ) * logb 2 ((P:ℝ)+1) ≤ 3*P/100)
    (hm : (Fintype.card ι:ℝ) * logb 2 ((B:ℝ)+2) ≤ P/100)
    (m : ι → ℤ) (b : ι → ℕ) (hb : ∀ i, 0 < b i) (hb' : ∀ i, b i ≤ B)
    (χ : (ι → ℤ) → ℂ) (hχ : ∀ x, ‖χ x‖ ≤ 1) :
    (↑(∑ c : Plan (depth P b), (rectangles P c).card) : ℝ) < (2:ℝ)^((P:ℝ)/5) ∧
    ‖(∑ x ∈ box m b, χ x) - approximation P m b χ‖ < (2:ℝ)^(-p-5) := by
  have hr' : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast hr
  have hc : Fintype.card ι ≤ P :=
    by exact_mod_cast (show (Fintype.card ι:ℝ) ≤ P by linarith)
  have hJ := maxLevel_le_precision hr hP hB hl hm b hb'
  exact ⟨groups_precision hr hP hl (levels_le_max P b) hJ,
    (certified_box hr hc m b hb hb' χ hχ).2.trans
      (error_precision hp hpp hP (Nat.cast_nonneg B) hl hm (by exact_mod_cast hJ))⟩

end Precision

/-! ## Leading constant in the number of groups -/

section Growth

/-- Constant bounding 1+4J by a multiple of √(n log₂(n+2)). -/
def growthFactor (a C : ℝ) : ℝ := 1 + 4*(a + 6 + logb 2 C)

private theorem log_upper {x : ℝ} (hx : 1 ≤ x) : logb 2 x ≤ 2*(x-1) := by
  rw [logb, div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))]
  nlinarith [log_le_sub_one_of_pos (show 0 < x by linarith), log_two_gt_d9]

private theorem log_dimension {n : ℝ} (hn : 1 ≤ n) :
    1 ≤ logb 2 (n+2) ∧ logb 2 (n+2) ≤ 2 * √(n * logb 2 (n+2)) := by
  have hl : 1 ≤ logb 2 (n+2) := by
    rw [le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) (by linarith), rpow_one]
    linarith
  have hu : logb 2 (n+2) ≤ 4*n := by linarith [log_upper (show 1 ≤ n+2 by linarith)]
  refine ⟨hl,?_⟩
  have hs := sq_sqrt (show 0 ≤ n*logb 2 (n+2) by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hu (show 0 ≤ logb 2 (n+2) by linarith),
    sqrt_nonneg (n * logb 2 (n+2))]

private theorem log_dimension_root {n : ℝ} (hn : 1 ≤ n) :
    let L := logb 2 (n+2)
    logb 2 (√(n*L)) ≤ L/2 + 2*√L := by
  let L := logb 2 (n+2)
  have hl : 1 ≤ L := (log_dimension hn).1
  have hL : 0 < L := by linarith
  have hn' : 0 < n := by linarith
  have h₁ : logb 2 n ≤ L := logb_le_logb_of_le (by norm_num) hn' (by linarith)
  have h₂ := log_upper (one_le_sqrt.mpr hl)
  have h₃ : logb 2 (√(n*L)) = logb 2 n / 2 + logb 2 (√L) := by
    unfold logb
    rw [log_sqrt (by positivity), log_mul hn'.ne' hL.ne', log_sqrt hL.le]
    ring
  change logb 2 (√(n*L)) ≤ L/2 + 2*√L
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Explicit ε-threshold for the exponent (δ/2+ε)X. For fixed positive ε
the threshold holds once √(log₂(n+2)) exceeds a constant. -/
theorem group_growth {P B : ℕ} {n a C δ ε : ℝ} (hr : 0 < Fintype.card ι)
    (hP : Fintype.card ι ≤ P) (hB : 0 < B)
    (hn : 1 ≤ n) (ha : 0 ≤ a) (hC : 1 ≤ C) (hδ : 0 ≤ δ)
    (hp' : (P:ℝ) ≤ C*n) (hB' : (B:ℝ) ≤ (2:ℝ)^(a*√(n*logb 2 (n+2))))
    (hr' : (Fintype.card ι:ℝ) ≤ δ*√(n/logb 2 (n+2)))
    (hε : δ*(93+logb 2 (growthFactor a C)) ≤ ε * √(logb 2 (n+2)))
    (b : ι → ℕ) (hb : ∀ i, b i ≤ B) :
    (↑(∑ c : Plan (depth P b), (rectangles P c).card) : ℝ) ≤
      (2:ℝ)^((δ/2+ε)*√(n*logb 2 (n+2))) := by
  let L := logb 2 (n+2)
  let X := √(n*L)
  let Y := √(n/L)
  let D := growthFactor a C
  let J := maxLevel P b
  let r := Fintype.card ι
  have h₂ : (1:ℝ) < 2 := by norm_num
  have hl : 1 ≤ L := (log_dimension hn).1
  have hL : 0 < L := by linarith
  have hn' : 0 < n := by linarith
  have hx : 1 ≤ X := one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hn hl)
  have hy : 0 ≤ Y := sqrt_nonneg _
  have he : Y*L = X := by
    unfold X Y
    calc
      _ = √(n/L) * √(L^2) := by rw [sqrt_sq hL.le]
      _ = _ := by rw [← sqrt_mul (by positivity), show n/L * L^2 = n*L by field_simp]
  have hp := hr.trans_le hP
  have hlogC := logb_nonneg h₂ hC
  have hD : 1 ≤ D := by unfold D growthFactor; linarith
  have hlogD := logb_nonneg h₂ hD
  have hlogP : logb 2 (P:ℝ) ≤ logb 2 C + L := by
    have h := logb_le_logb_of_le h₂ (by positivity) hp'
    rw [logb_mul (by linarith) hn'.ne'] at h
    exact h.trans (add_le_add le_rfl (logb_le_logb_of_le h₂ hn' (by linarith)))
  have hlogB : logb 2 (B:ℝ) ≤ a*X :=
    (logb_le_iff_le_rpow h₂ (by positivity)).mpr hB'
  have hJ : 1+4*(J:ℝ) ≤ D*X := by
    have hu : (J:ℝ) ≤ 4 + logb 2 (P:ℝ) + logb 2 (B:ℝ) := maxLevel_log hp hB b hb
    have hv : L ≤ 2*X := (log_dimension hn).2
    unfold D growthFactor
    nlinarith [mul_le_mul_of_nonneg_left hx hlogC]
  have hcost : logb 2 ((2:ℝ)^91 * (1+4*(J:ℝ))) ≤ 91 + logb 2 D + (L/2 + 2*√L) := by
    have ht := logb_le_logb_of_le h₂ (by positivity) hJ
    rw [logb_mul (by linarith) (by linarith)] at ht
    rw [logb_mul (by norm_num) (by positivity), logb_pow, logb_self_eq_one h₂]
    have hu : logb 2 X ≤ L/2 + 2*√L := log_dimension_root hn
    push_cast
    linarith
  have hc : δ * (91 + logb 2 D + 2*√L) ≤ ε * L := by
    have hb := mul_le_mul_of_nonneg_right hε (sqrt_nonneg L)
    change δ * (93 + logb 2 D) * √L ≤ ε * √L * √L at hb
    rw [mul_assoc ε, mul_self_sqrt hL.le] at hb
    have ht := mul_le_mul_of_nonneg_left (one_le_sqrt.mpr hl)
      (show 0 ≤ 91 + logb 2 D by linarith)
    linarith [mul_le_mul_of_nonneg_left ht hδ]
  have hm : (↑(∑ c : Plan (depth P b), (rectangles P c).card):ℝ) ≤
      2^(91*r) * (1+4*(J:ℝ))^r := by
    exact_mod_cast group_count hr hP (K := depth P b) (levels_le_max P b)
  apply le_trans hm
  rw [pow_mul, ← mul_pow]
  apply power_bound (by positivity)
  apply le_trans (mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg r))
  have hr'' : (r:ℝ) ≤ δ*Y := hr'
  apply le_trans (mul_le_mul_of_nonneg_right hr'' (by positivity))
  change _ ≤ (δ/2+ε)*X
  rw [← he]
  linarith [mul_le_mul_of_nonneg_right hc hy]

end Growth

end BinaryEC.Smoothing
