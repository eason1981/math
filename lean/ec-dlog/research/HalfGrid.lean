import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Finset
open scoped Topology Real

/-!
# Half-grid Fourier windows and two common extrapolations

For each signed odd frequency z, `half_grid` checks the geometric sum,
`quotient_limit` its punctured complex limit, and `kernel_analyticOn`
the filled-in analytic kernel. The argument works at every positive
integer mesh size, including one.

`half_poisson` and `window_integral` give the alternating Gaussian images
and the finite window integral in Section 5 of joint-windows.md.
`half_grid_error` bounds the damped error uniformly on the real axis.
`reciprocal_error` and `outer_remainder` apply the contour proof in
`cauchy_error` to the two node sets. The finite identity `product_grid`
and its absolutely convergent version `group_grid` share a single
reciprocal node across the axes.

The final theorem `gaussian_windows` bounds the absolute error for the
original integer restrictions. The hypotheses are summability, an outer
mass bound, positive interval lengths, the precision of the short-box
sums in `Accurate`, and a final rounding allowance. All intermediate
linear combinations are exact. The evaluation of the short-box sums
and the bit complexity of the method are outside this file.
-/

noncomputable section

namespace ECIdentity.HalfGrid

open Complex (I exp)

variable {z : ℤ} {M : ℕ} {x h : ℂ}

/-- Angular frequency πiz. -/
def angle (z : ℤ) : ℂ := (π : ℂ) * I * z

theorem index_odd (j : ℤ) : Odd (2 * j + 1) := ⟨j, rfl⟩

theorem odd_nonzero (hz : Odd z) : z ≠ 0 := by
  obtain ⟨j, hj⟩ := hz
  omega

theorem angle_nonzero (hz : Odd z) : angle z ≠ 0 :=
  mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne') Complex.I_ne_zero)
    (Int.cast_ne_zero.mpr (odd_nonzero hz))

theorem norm_angle (z : ℤ) : ‖angle z‖ = π * |(z : ℝ)| := by
  rw [angle, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_intCast]

theorem exp_angle (hz : Odd z) : exp (angle z) = -1 := by
  obtain ⟨j, rfl⟩ := hz
  have h : angle (2 * j + 1) = (j : ℂ) * (2 * π * I) + π * I := by
    unfold angle
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]

/-- The value at zero of this raw quotient is not used for the limit. -/
def quotient (z : ℤ) (h : ℂ) : ℂ := h / (exp (angle z * h) - 1)

def grid (z : ℤ) (M : ℕ) : ℂ :=
  -(1 / (2 * (M : ℂ))) * ∑ k ∈ range M, exp (angle z * k / M)

theorem grid_ratio_pow (hz : Odd z) (hM : 0 < M) :
    exp (angle z / M) ^ M = -1 := by
  have hm : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hm, exp_angle hz]

theorem grid_ratio_ne (hz : Odd z) (hM : 0 < M) :
    exp (angle z / M) ≠ 1 := by
  intro he
  have h := grid_ratio_pow hz hM
  rw [he, one_pow] at h
  norm_num at h

/-- The sign and the factor of two follow from r^M = -1, also for M = 1. -/
theorem grid_eq (hz : Odd z) (hM : 0 < M) : grid z M = quotient z (1 / M) := by
  have hterm (k : ℕ) : exp (angle z * k / M) = exp (angle z / M) ^ k := by
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  unfold grid quotient
  simp_rw [hterm]
  rw [geom_sum_eq (grid_ratio_ne hz hM), grid_ratio_pow hz hM,
    ← mul_div_assoc (angle z) 1 (M : ℂ), mul_one]
  ring

/-- Explicit signed indexing of the rule. -/
theorem half_grid (j : ℤ) (hM : 0 < M) :
    -(1 / (2 * (M : ℂ))) *
      (∑ k ∈ range M, exp ((π : ℂ) * I * (2 * (j : ℂ) + 1) * k / M)) =
    (1 / (M : ℂ)) /
      (exp ((π : ℂ) * I * (2 * (j : ℂ) + 1) * (1 / M)) - 1) := by
  simpa only [grid, quotient, angle, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
    using grid_eq (index_odd j) hM

/-- A signed half-grid average has a uniform norm bound at every mesh. -/
theorem grid_norm (z : ℤ) (hM : 0 < M) : ‖grid z M‖ ≤ 1 / 2 := by
  have hn (k : ℕ) : ‖exp (angle z * k / M)‖ ≤ 1 := by
    rw [Complex.norm_exp, Complex.div_natCast_re, angle]
    simp [Complex.mul_re, Complex.mul_im]
  rw [grid, norm_mul, norm_neg, norm_div, norm_one, norm_mul, Complex.norm_natCast,
    show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  have hs : ‖∑ k ∈ range M, exp (angle z * k / M)‖ ≤ (M : ℝ) := by
    apply (norm_sum_le_of_le _ (fun k _ => hn k)).trans
    rw [sum_const, nsmul_eq_mul, card_range, mul_one]
  apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1 / (2 * (M : ℝ)))).trans
  rw [div_mul_eq_mul_div, one_mul, mul_comm (2 : ℝ), ← mul_one (M : ℝ)]
  field_simp
  norm_num

/-! ## The removable singularity -/

/-- The derivative at zero fills in the divided difference. -/
def diffExp (x : ℂ) : ℂ := dslope exp 0 x

theorem diffExp_zero : diffExp 0 = 1 := by
  rw [diffExp, dslope_same, Complex.deriv_exp, Complex.exp_zero]

theorem diffExp_ne (hx : x ≠ 0) : diffExp x = (exp x - 1) / x := by
  rw [diffExp, dslope_of_ne _ hx, slope_def_field, Complex.exp_zero, sub_zero]

theorem diffExp_analytic (x : ℂ) : AnalyticAt ℂ diffExp x := by
  have he : Differentiable ℂ diffExp := by
    rw [← differentiableOn_univ, show diffExp = dslope exp 0 from rfl,
      Complex.differentiableOn_dslope (univ_mem : Set.univ ∈ 𝓝 (0 : ℂ))]
    exact (Complex.differentiable_exp (𝕜 := ℂ)).differentiableOn
  exact he.analyticAt x

theorem diffExp_error (hx : ‖x‖ ≤ 1) : ‖diffExp x - 1‖ ≤ ‖x‖ := by
  by_cases h0 : x = 0
  · simp [h0, diffExp_zero]
  rw [diffExp_ne h0, div_sub_one h0, norm_div, div_le_iff₀ (norm_pos_iff.mpr h0), ← sq]
  exact Complex.norm_exp_sub_one_sub_id_le hx

theorem diffExp_lower (hx : ‖x‖ ≤ 1 / 2) : 1 / 2 ≤ ‖diffExp x‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (diffExp x)
  rw [norm_one, norm_sub_rev] at h
  linarith [diffExp_error (by linarith : ‖x‖ ≤ 1)]

theorem diffExp_nonzero (hx : ‖x‖ ≤ 1 / 2) : diffExp x ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (diffExp_lower hx))

/-- Complex extension of h/(exp(πizh) - 1). -/
def kernel (z : ℤ) (h : ℂ) : ℂ := (angle z * diffExp (angle z * h))⁻¹

theorem kernel_zero (z : ℤ) : kernel z 0 = 1 / angle z := by
  rw [kernel, mul_zero, diffExp_zero, mul_one, one_div]

theorem kernel_eq (hz : Odd z) (hh : h ≠ 0) : kernel z h = quotient z h := by
  have ha := angle_nonzero hz
  rw [kernel, diffExp_ne (mul_ne_zero ha hh), ← mul_div_assoc,
    mul_div_mul_left _ _ ha, inv_div, quotient]

theorem kernel_analytic (hz : Odd z) (hh : ‖angle z * h‖ ≤ 1 / 2) :
    AnalyticAt ℂ (kernel z) h := by
  have ha : AnalyticAt ℂ (fun w => angle z * w) h :=
    analyticAt_const.mul analyticAt_id
  have hb : AnalyticAt ℂ (fun w => diffExp (angle z * w)) h :=
    (diffExp_analytic _).comp ha
  exact (analyticAt_const.mul hb).inv (mul_ne_zero (angle_nonzero hz) (diffExp_nonzero hh))

theorem kernel_analyticOn (hz : Odd z) :
    AnalyticOnNhd ℂ (kernel z) {h : ℂ | π * |(z : ℝ)| * ‖h‖ ≤ 1 / 2} := by
  intro h hh
  apply kernel_analytic hz
  rw [norm_mul, norm_angle]
  exact hh

theorem kernel_bound (hz : Odd z) (hh : π * |(z : ℝ)| * ‖h‖ ≤ 1 / 2) :
    ‖kernel z h‖ ≤ 2 / (π * |(z : ℝ)|) := by
  rw [← norm_angle, ← norm_mul] at hh
  have ha := norm_pos_iff.mpr (angle_nonzero hz)
  have hb := diffExp_lower hh
  have hp := norm_pos_iff.mpr (diffExp_nonzero hh)
  rw [kernel, norm_inv, norm_mul, ← norm_angle, ← one_div, div_le_div_iff₀ (by positivity) ha]
  nlinarith [mul_le_mul_of_nonneg_left hb ha.le]

theorem quotient_bound (hz : Odd z) (hh : π * |(z : ℝ)| * ‖h‖ ≤ 1 / 2) :
    ‖h / (exp ((π : ℂ) * I * z * h) - 1)‖ ≤ 2 / (π * |(z : ℝ)|) := by
  change ‖quotient z h‖ ≤ _
  by_cases h0 : h = 0
  · rw [h0, quotient, zero_div, norm_zero]
    positivity
  rw [← kernel_eq hz h0]
  exact kernel_bound hz hh

theorem quotient_limit (hz : Odd z) :
    Tendsto (quotient z) (𝓝[≠] (0 : ℂ)) (𝓝 (1 / ((π : ℂ) * I * z))) := by
  have h := (kernel_analytic (h := 0) hz (by simp)).continuousAt.tendsto
  rw [kernel_zero] at h
  apply (h.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact kernel_eq hz hw

theorem grid_limit (hz : Odd z) :
    Tendsto (grid z) atTop (𝓝 (1 / ((π : ℂ) * I * z))) := by
  have hm : Tendsto (fun n : ℕ => 1 / (n : ℂ)) atTop (𝓝 0) := by
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_zero, one_div] using h
  have hl := (kernel_analytic (h := 0) hz (by simp)).continuousAt.tendsto.comp hm
  rw [kernel_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  exact (kernel_eq hz (one_div_ne_zero hn')).trans (grid_eq hz hn).symm

theorem abs_odd (hz : Odd z) : (1 : ℝ) ≤ |(z : ℝ)| := by
  exact_mod_cast Int.one_le_abs (odd_nonzero hz)

theorem kernel_le_one (hz : Odd z) (hh : π * |(z : ℝ)| * ‖h‖ ≤ 1 / 2) :
    ‖kernel z h‖ ≤ 1 := by
  have hden : 2 ≤ π * |(z : ℝ)| :=
    Real.two_le_pi.trans (le_mul_of_one_le_right Real.pi_pos.le (abs_odd hz))
  exact (kernel_bound hz hh).trans ((div_le_one (by linarith)).mpr hden)

/-- A quantitative form of the removable limit. -/
theorem kernel_error (hz : Odd z) (hh : ‖angle z * h‖ ≤ 1 / 2) :
    ‖kernel z h - 1 / angle z‖ ≤ 2 * ‖h‖ := by
  have ha := angle_nonzero hz
  have hb := diffExp_nonzero hh
  have he : kernel z h - 1 / angle z =
      (1 - diffExp (angle z * h)) / (angle z * diffExp (angle z * h)) := by
    rw [kernel]
    field_simp
  rw [he, norm_div, norm_sub_rev, norm_mul, div_le_iff₀
    (mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb))]
  apply (diffExp_error (by linarith : ‖angle z * h‖ ≤ 1)).trans
  rw [norm_mul]
  have hl := mul_le_mul_of_nonneg_left (diffExp_lower hh)
    (mul_nonneg (norm_nonneg (angle z)) (norm_nonneg h))
  linarith

section Poisson

variable {D : ℝ}

/-- Fourier mode, written in terms of its odd numerator. -/
def wave (D : ℝ) (z : ℤ) (u : ℝ) : ℂ := exp (angle z * u / D)

def weight (D : ℝ) (j : ℤ) : ℝ := Real.exp (-π * ((j : ℝ) + 1 / 2) ^ 2 / D ^ 2)

def fourierTerm (D u : ℝ) (j : ℤ) : ℂ :=
  (weight D j : ℂ) * wave D (2 * j + 1) u

def imageTerm (D u : ℝ) (k : ℤ) : ℂ :=
  (-1 : ℂ) ^ k * (Real.exp (-π * (u - k * D) ^ 2) : ℂ)

theorem weight_odd (D : ℝ) (j : ℤ) :
    weight D j = Real.exp (-π * ((2 * j + 1 : ℤ) : ℝ) ^ 2 / (4 * D ^ 2)) := by
  unfold weight
  push_cast
  congr 1
  ring

theorem weight_pos (D : ℝ) (j : ℤ) : 0 < weight D j := Real.exp_pos _

theorem weight_le_one (D : ℝ) (j : ℤ) : weight D j ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _)) (sq_nonneg _)

theorem norm_wave (D : ℝ) (z : ℤ) (u : ℝ) : ‖wave D z u‖ = 1 := by
  rw [wave, Complex.norm_exp, Complex.div_ofReal_re, angle]
  simp [Complex.mul_re, Complex.mul_im]

theorem norm_fourierTerm (D u : ℝ) (j : ℤ) : ‖fourierTerm D u j‖ = weight D j := by
  rw [fourierTerm, norm_mul, norm_wave, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (weight_pos D j)]

theorem norm_imageTerm (D u : ℝ) (k : ℤ) :
    ‖imageTerm D u k‖ = Real.exp (-π * (u - k * D) ^ 2) := by
  rw [imageTerm, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

private theorem cpow_half (hD : 0 < D) :
    ((D : ℂ) ^ 2) ^ (1 / 2 : ℂ) = (D : ℂ) := by
  have hp := Complex.ofReal_cpow (sq_nonneg D) (1 / 2)
  rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hD.le] at hp
  push_cast at hp
  exact hp.symm

private theorem shift_image (D u : ℝ) (k : ℤ) :
    exp (-(π : ℂ) * (u : ℂ) ^ 2) *
      exp (-(π : ℂ) * (D : ℂ) ^ 2 * ((-k : ℤ) : ℂ) ^ 2 +
        2 * π * (-(D : ℂ) * u - I / 2) * ((-k : ℤ) : ℂ)) = imageTerm D u k := by
  rw [imageTerm, ← Complex.exp_pi_mul_I, ← Complex.exp_int_mul, Complex.ofReal_exp,
    ← Complex.exp_add, ← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem shift_frequency (hD : 0 < D) (u : ℝ) (j : ℤ) :
    exp (-(π : ℂ) * (u : ℂ) ^ 2) *
      exp (-(π : ℂ) / (D : ℂ) ^ 2 *
        ((j : ℂ) + I * (-(D : ℂ) * u - I / 2)) ^ 2) = fourierTerm D u j := by
  have hd : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
  have hb : I * (-(D : ℂ) * u - I / 2) = 1 / 2 - I * D * u := by
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [fourierTerm, weight, wave, angle, hb, Complex.ofReal_exp,
    ← Complex.exp_add, ← Complex.exp_add]
  push_cast
  congr 1
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Half-integer Poisson summation. The alternating image sum is
centered at u-kD, with no phase prefactor. -/
theorem half_poisson (hD : 0 < D) (u : ℝ) :
    (1 / (D : ℂ)) * (∑' j : ℤ, fourierTerm D u j) = ∑' k : ℤ, imageTerm D u k := by
  have ha : 0 < ((D : ℂ) ^ 2).re := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
    positivity
  have h := Complex.tsum_exp_neg_quadratic ha (-(D : ℂ) * u - I / 2)
  rw [cpow_half hD] at h
  calc
    _ = exp (-(π : ℂ) * (u : ℂ) ^ 2) *
        ((1 / (D : ℂ)) * ∑' j : ℤ, exp (-(π : ℂ) / (D : ℂ) ^ 2 *
          ((j : ℂ) + I * (-(D : ℂ) * u - I / 2)) ^ 2)) := by
      rw [mul_left_comm (exp _) (1 / (D : ℂ)), ← tsum_mul_left (a := exp _)]
      exact congrArg (fun z => (1 / (D : ℂ)) * z)
        (tsum_congr fun j => (shift_frequency hD u j).symm)
    _ = _ := by
      rw [← h, ← tsum_mul_left, ← (Equiv.neg ℤ).tsum_eq]
      exact tsum_congr (shift_image D u)

end Poisson

section Convergence

private theorem summable_exp_abs {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℤ => Real.exp (-c * |(n : ℝ)|) := by
  have h : Summable fun n : ℕ => Real.exp (-c * (n : ℝ)) := by
    have h' := summable_geometric_of_lt_one (Real.exp_pos (-c)).le
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))
    simpa only [← Real.exp_nat_mul, mul_comm (-c)] using h'
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa only [Int.cast_neg, Int.cast_natCast, abs_neg,
    Nat.abs_cast] using h

theorem gaussian_summable {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Summable fun n : ℤ => Real.exp (-π * (a * n + b) ^ 2) := by
  have hc : 0 < π * a ^ 2 / 2 := by positivity
  apply ((summable_exp_abs hc).mul_left (Real.exp (π * b ^ 2))).of_nonneg_of_le
    (fun _ => (Real.exp_pos _).le)
  intro n
  have hn : |(n : ℝ)| ≤ (n : ℝ) ^ 2 := by
    by_cases h : n = 0
    · simp [h]
    have h' : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h
    nlinarith [sq_abs (n : ℝ)]
  have hp : a ^ 2 * |(n : ℝ)| / 2 - b ^ 2 ≤ (a * n + b) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hn (sq_nonneg a), sq_nonneg (a * n + 2 * b)]
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hp Real.pi_pos.le]

theorem fourier_absolute {D : ℝ} (hD : 0 < D) (u : ℝ) :
    Summable fun j : ℤ => ‖fourierTerm D u j‖ := by
  have hs := gaussian_summable (inv_pos.mpr hD) (1 / 2 / D)
  have he (j : ℤ) : ‖fourierTerm D u j‖ =
      Real.exp (-π * (D⁻¹ * j + 1 / 2 / D) ^ 2) := by
    rw [norm_fourierTerm, weight]
    congr 1
    ring
  simp_rw [he]
  exact hs

theorem image_absolute {D : ℝ} (hD : 0 < D) (u : ℝ) :
    Summable fun k : ℤ => ‖imageTerm D u k‖ := by
  have he (k : ℤ) : ‖imageTerm D u k‖ = Real.exp (-π * (D * k + -u) ^ 2) := by
    rw [norm_imageTerm]
    congr 1
    ring
  simp_rw [he]
  exact gaussian_summable hD (-u)

end Convergence

section Integrals

/-- Exactly 2J frequencies. The involution j ↦ -j-1 negates the odd numerator. -/
def modes (J : ℕ) : Finset ℤ := Ico (-(J : ℤ)) J

theorem mode_count (J : ℕ) : (modes J).card = 2 * J := by
  rw [modes, Int.card_Ico]
  omega

theorem mode_bound {J : ℕ} {j : ℤ} (hj : j ∈ modes J) :
    |((2 * j + 1 : ℤ) : ℝ)| ≤ 2 * J := by
  rw [modes, mem_Ico] at hj
  have h : |2 * j + 1| ≤ 2 * (J : ℤ) := by rw [abs_le]; omega
  exact_mod_cast h

def partialSeries (D : ℝ) (J : ℕ) (u : ℝ) : ℂ :=
  (1 / (D : ℂ)) * ∑ j ∈ modes J, fourierTerm D u j

def window (D : ℝ) (J : ℕ) (x y : ℝ) (h : ℂ) : ℂ :=
  ∑ j ∈ modes J, (weight D j : ℂ) *
    (wave D (2 * j + 1) x - wave D (2 * j + 1) y) * kernel (2 * j + 1) h

theorem wave_continuous (D : ℝ) (z : ℤ) : Continuous (wave D z) :=
  Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).div_const _)

theorem fourierTerm_continuous (D : ℝ) (j : ℤ) :
    Continuous (fun u => fourierTerm D u j) :=
  continuous_const.mul (wave_continuous _ _)

theorem partial_continuous (D : ℝ) (J : ℕ) : Continuous (partialSeries D J) :=
  continuous_const.mul (continuous_finsetSum _ fun j _ => fourierTerm_continuous D j)

theorem wave_primitive (D : ℝ) (hz : Odd z) (u : ℝ) :
    HasDerivAt (fun v => wave D z v / angle z) ((1 / (D : ℂ)) * wave D z u) u := by
  have hu : HasDerivAt (fun v : ℝ => (v : ℂ)) 1 u := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, show (⇑Complex.ofRealCLM : ℝ → ℂ) = fun v : ℝ => (v : ℂ) from rfl] using
      (Complex.ofRealCLM.hasDerivAt (x := u))
  have hd := (((hu.const_mul (angle z)).div_const (D : ℂ)).cexp.div_const (angle z))
  rw [mul_one, mul_div_assoc, div_right_comm (angle z) (D : ℂ), div_self (angle_nonzero hz),
    mul_comm] at hd
  exact hd

theorem integrated_term (D x y : ℝ) (j : ℤ) :
    (∫ u in y..x, (1 / (D : ℂ)) * fourierTerm D u j) =
      (weight D j : ℂ) * (wave D (2 * j + 1) x - wave D (2 * j + 1) y) *
        kernel (2 * j + 1) 0 := by
  have hi : (∫ u in y..x, (1 / (D : ℂ)) * wave D (2 * j + 1) u) =
      wave D (2 * j + 1) x / angle (2 * j + 1) -
      wave D (2 * j + 1) y / angle (2 * j + 1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => wave_primitive D (index_odd j) u)
      ((continuous_const.mul (wave_continuous _ _)).intervalIntegrable _ _)
  unfold fourierTerm
  simp_rw [mul_left_comm (1 / (D : ℂ)) (weight D j : ℂ)]
  erw [intervalIntegral.integral_const_mul (μ := MeasureTheory.volume) (weight D j : ℂ)
    (fun u => (1 / (D : ℂ)) * wave D (2 * j + 1) u), hi, kernel_zero]
  ring

/-- Exact interval integral of the truncated Poisson expansion. Both
orientations of the integration interval are covered. -/
theorem window_integral (D : ℝ) (J : ℕ) (x y : ℝ) :
    (∫ u in y..x, partialSeries D J u) = window D J x y 0 := by
  simp_rw [partialSeries, Finset.mul_sum]
  have hi (j : ℤ) (_ : j ∈ modes J) : IntervalIntegrable
      (fun u => (1 / (D : ℂ)) * fourierTerm D u j) MeasureTheory.volume y x :=
    (continuous_const.mul (fourierTerm_continuous D j)).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum hi]
  exact sum_congr rfl fun j _ => integrated_term D x y j

end Integrals

section CommonGrid

variable {J : ℕ} {A : ℝ}

def Safe (J : ℕ) (h : ℂ) : Prop := π * (2 * J) * ‖h‖ ≤ 1 / 2

theorem safe_zero (J : ℕ) : Safe J 0 := by simp [Safe]

theorem Safe.mode (hh : Safe J h) {j : ℤ} (hj : j ∈ modes J) :
    π * |((2 * j + 1 : ℤ) : ℝ)| * ‖h‖ ≤ 1 / 2 :=
  (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mode_bound hj) Real.pi_pos.le) (norm_nonneg _)).trans hh

/-- A disk covering the extrapolation nodes and the target zero.
π ≤ 4 already suffices for the divided-difference estimate. -/
theorem safe_disk (hA : 0 < A) (hJ : 64 * (J : ℝ) ≤ A)
    (hh : h ∈ Metric.closedBall (1 / (A : ℂ)) (2 / A)) : Safe J h := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hh
  have hg : ‖(1 : ℂ) / A‖ = 1 / A := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA]
  have hn := norm_sub_norm_le h ((1 : ℂ) / A)
  have h3 : ‖h‖ ≤ 3 / A := by
    rw [hg] at hn
    rw [show (3 : ℝ) = 2 + 1 by norm_num, add_div]
    linarith
  unfold Safe
  apply (mul_le_mul (mul_le_mul_of_nonneg_right Real.pi_le_four
    (show (0 : ℝ) ≤ 2 * J by positivity)) h3 (norm_nonneg _) (by positivity)).trans
  rw [← mul_div_assoc, div_le_iff₀ hA]
  linarith

theorem window_analytic (D x y : ℝ) (hh : Safe J h) :
    AnalyticAt ℂ (window D J x y) h := by
  apply Finset.analyticAt_fun_sum
  intro j hj
  have hm := hh.mode hj
  rw [← norm_angle, ← norm_mul] at hm
  exact analyticAt_const.mul (kernel_analytic (index_odd j) hm)

theorem window_bound (D x y : ℝ) (hh : Safe J h) :
    ‖window D J x y h‖ ≤ 4 * (J : ℝ) := by
  unfold window
  calc
    _ ≤ ∑ _j ∈ modes J, (2 : ℝ) := by
      refine norm_sum_le_of_le _ fun j hj => ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (weight_pos D _)]
      apply (mul_le_of_le_one_right (by exact mul_nonneg (weight_pos D _).le (norm_nonneg _))
        (kernel_le_one (index_odd j) (hh.mode hj))).trans
      apply (mul_le_of_le_one_left (norm_nonneg _) (weight_le_one D j)).trans
      exact (norm_sub_le _ _).trans (by rw [norm_wave, norm_wave]; norm_num)
    _ = _ := by rw [sum_const, nsmul_eq_mul, mode_count]; push_cast; ring

theorem window_disk (D x y : ℝ) (hA : 0 < A) (hJ : 64 * (J : ℝ) ≤ A) :
    AnalyticOnNhd ℂ (window D J x y) (Metric.closedBall (1 / (A : ℂ)) (2 / A)) ∧
    ∀ w ∈ Metric.closedBall (1 / (A : ℂ)) (2 / A), ‖window D J x y w‖ ≤ 4 * (J : ℝ) :=
  ⟨fun _ hw => window_analytic D x y (safe_disk hA hJ hw),
    fun _ hw => window_bound D x y (safe_disk hA hJ hw)⟩

variable {ι : Type*} [Fintype ι]

theorem product_analytic (D : ℝ) (x y : ι → ℝ) (hh : Safe J h) :
    AnalyticAt ℂ (fun w => ∏ i, window D J (x i) (y i) w) h :=
  Finset.analyticAt_fun_prod univ fun i _ => window_analytic D (x i) (y i) hh

theorem product_bound (D : ℝ) (x y : ι → ℝ) (hh : Safe J h) :
    ‖∏ i, window D J (x i) (y i) h‖ ≤ (4 * (J : ℝ)) ^ Fintype.card ι := by
  rw [norm_prod]
  apply (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => window_bound D (x i) (y i) hh)).trans
  rw [prod_const, card_univ]

/-- One Boolean choice records the endpoint and its sign even when
the two numerical endpoint values happen to agree. -/
def atom (D x y : ℝ) (M : ℕ) (b : Bool) (j : ℤ) (k : ℕ) : ℂ :=
  (if b then (-1 : ℂ) else 1) * weight D j *
    exp (angle (2 * j + 1) * (↑(if b then y else x) : ℂ) / D +
      angle (2 * j + 1) * k / M)

theorem grid_atom (D x y : ℝ) (hM : 0 < M) (j : ℤ) :
    (weight D j : ℂ) * (wave D (2 * j + 1) x - wave D (2 * j + 1) y) *
      kernel (2 * j + 1) (1 / M) =
    -(1 / (2 * (M : ℂ))) * ∑ b : Bool, ∑ k : Fin M, atom D x y M b j k := by
  have hm : 1 / (M : ℂ) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hM.ne')
  rw [kernel_eq (index_odd j) hm, ← grid_eq (index_odd j) hM, grid, Fintype.sum_bool]
  rw [← sum_add_distrib, ← Fin.sum_univ_eq_sum_range, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [atom, wave, if_true, Bool.false_eq_true, if_false, Complex.exp_add]
  ring

theorem window_grid (D x y : ℝ) (J : ℕ) (hM : 0 < M) :
    window D J x y (1 / M) = -(1 / (2 * (M : ℂ))) *
      ∑ b : Bool, ∑ j : ↥(modes J), ∑ k : Fin M, atom D x y M b j k := by
  unfold window
  simp_rw [grid_atom D x y hM, ← mul_sum]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun b _ => by rw [← Finset.sum_attach]; rfl

/-- All axes share M. The right side displays the two new finite
coordinates per axis and the common scalar factor. -/
theorem product_grid [DecidableEq ι] (D : ℝ) (x y : ι → ℝ) (J : ℕ) (hM : 0 < M) :
    (∏ i, window D J (x i) (y i) (1 / M)) =
      (-(1 / (2 * (M : ℂ)))) ^ Fintype.card ι *
      ∑ b : ι → Bool, ∑ j : ι → ↥(modes J), ∑ k : ι → Fin M,
        ∏ i, atom D (x i) (y i) M (b i) (j i) (k i) := by
  simp_rw [window_grid D _ _ J hM, prod_mul_distrib, prod_const, card_univ,
    Fintype.prod_sum]

end CommonGrid

section Tails

variable {J : ℕ} {D R u : ℝ}

/-- A one-sided exponential majorant. The constant 1+1/c avoids any
rounding of the exponential when evaluating the geometric bound. -/
theorem exponential_tail {f : ℕ → ℂ} {a c : ℝ} (hc : 0 < c)
    (hf : ∀ n : ℕ, ‖f n‖ ≤ Real.exp (a - n * c)) :
    ‖∑' n : ℕ, f n‖ ≤ (1 + 1 / c) * Real.exp a := by
  have he : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)
  have hp : 0 < 1 - Real.exp (-c) := sub_pos.mpr he
  have hgeom := summable_geometric_of_lt_one (Real.exp_pos _).le he
  have hmajor (n : ℕ) : ‖f n‖ ≤ Real.exp a * Real.exp (-c) ^ n := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, mul_neg, ← sub_eq_add_neg]
    exact hf n
  have hg := hgeom.mul_left (Real.exp a)
  have hs := hg.of_nonneg_of_le (fun _ => norm_nonneg _) hmajor
  apply (norm_tsum_le_tsum_norm hs).trans
  apply (hs.tsum_le_tsum hmajor hg).trans
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le he, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have hbase : c / (1 + c) ≤ 1 - Real.exp (-c) := by
    rw [Real.exp_neg]
    have h := inv_anti₀ (by positivity : 0 < 1 + c)
      (show 1 + c ≤ Real.exp c by linarith [Real.add_one_le_exp c])
    calc
      _ = 1 - (1 + c)⁻¹ := by field_simp; ring
      _ ≤ _ := by linarith
  apply (inv_anti₀ (by positivity : 0 < c / (1 + c)) hbase).trans
  rw [inv_div]
  field_simp
  linarith

private theorem modes_split (J : ℕ) (f : ℤ → ℂ) :
    (∑ j ∈ modes J, f j) =
      (∑ n ∈ range J, f n) + ∑ n ∈ range J, f (-(↑n + 1)) := by
  have ha : modes J = Ico 0 (J : ℤ) ∪ Ico (-(J : ℤ)) 0 := by
    ext j
    simp only [modes, mem_union, mem_Ico]
    omega
  have hb : Disjoint (Ico 0 (J : ℤ)) (Ico (-(J : ℤ)) 0) := by
    rw [disjoint_left]
    intro j hj hk
    simp only [mem_Ico] at hj hk
    omega
  rw [ha, sum_union hb]
  congr 1
  · exact sum_bij' (fun a _ => a.toNat) (fun b _ => (b : ℤ))
      (by intro a ha; simp only [mem_Ico] at ha; rw [mem_range]; omega)
      (by intro b hb; simp only [mem_range] at hb; rw [mem_Ico]; omega)
      (by intro a ha; simp only [mem_Ico] at ha; omega)
      (by intro b hb; omega)
      (by intro a ha; simp only [mem_Ico] at ha; congr 1; omega)
  · exact sum_bij' (fun a _ => (-a - 1).toNat) (fun b _ => -((b : ℤ) + 1))
      (by intro a ha; simp only [mem_Ico] at ha; rw [mem_range]; omega)
      (by intro b hb; simp only [mem_range] at hb; rw [mem_Ico]; omega)
      (by intro a ha; simp only [mem_Ico] at ha; omega)
      (by intro b hb; omega)
      (by intro a ha; simp only [mem_Ico] at ha; congr 1; omega)

/-- Decomposition into the two tails beginning at J and -J-1. -/
theorem two_tails {f : ℤ → ℂ} (hf : Summable f) (J : ℕ) :
    (∑' j : ℤ, f j) - ∑ j ∈ modes J, f j =
      (∑' n : ℕ, f (↑(n + J))) + ∑' n : ℕ, f (-(↑(n + J) + 1)) := by
  have hp : Summable fun n : ℕ => f n :=
    hf.comp_injective (i := fun n : ℕ => (n : ℤ)) (by intro i j h; dsimp only at h; omega)
  have hn : Summable fun n : ℕ => f (-(↑n + 1)) :=
    hf.comp_injective (i := fun n : ℕ => -((n : ℤ) + 1)) (by intro i j h; dsimp only at h; omega)
  rw [tsum_of_nat_of_neg_add_one hp hn, ← hp.sum_add_tsum_nat_add J,
    ← hn.sum_add_tsum_nat_add J, modes_split]
  ring

theorem image_tails {f : ℤ → ℂ} (hf : Summable f) :
    (∑' j : ℤ, f j) - f 0 =
      (∑' n : ℕ, f (↑(n + 1))) + ∑' n : ℕ, f (-(↑n + 1)) := by
  have hp : Summable fun n : ℕ => f n :=
    hf.comp_injective (i := fun n : ℕ => (n : ℤ)) (by intro i j h; dsimp only at h; omega)
  have hn : Summable fun n : ℕ => f (-(↑n + 1)) :=
    hf.comp_injective (i := fun n : ℕ => -((n : ℤ) + 1)) (by intro i j h; dsimp only at h; omega)
  rw [tsum_of_nat_of_neg_add_one hp hn, hp.tsum_eq_zero_add, Nat.cast_zero]
  ring

theorem weight_symmetry (D : ℝ) (j : ℤ) : weight D (-(j + 1)) = weight D j := by
  unfold weight
  push_cast
  congr 1
  ring

/-- The specialization D=8R makes the Gaussian tails comparable
to a geometric series with constant ratio. -/
theorem weight_tail (hR : 1 ≤ R) (hD : D = 8 * R) (hJ : (J : ℝ) = D * R) (n : ℕ) :
    weight D (↑(n + J)) ≤ Real.exp (-π * R ^ 2 - n * (1 / 2)) := by
  have hRp : 0 < R := by linarith
  have hDp : 0 < D := by linarith
  have he : ((n : ℝ) + J + 1 / 2) / D = R + ((n : ℝ) + 1 / 2) / D := by
    rw [hJ]
    field_simp
    ring
  have hs : 2 * R * (((n : ℝ) + 1 / 2) / D) = ((n : ℝ) + 1 / 2) / 4 := by
    rw [hD]
    field_simp
    ring
  have hsq : R ^ 2 + (n : ℝ) / 4 ≤ (((n : ℝ) + J + 1 / 2) / D) ^ 2 := by
    rw [he]
    nlinarith [sq_nonneg (((n : ℝ) + 1 / 2) / D)]
  unfold weight
  push_cast
  rw [Real.exp_le_exp, mul_div_assoc, ← div_pow]
  linarith [mul_le_mul_of_nonneg_left hsq Real.pi_pos.le,
    mul_le_mul_of_nonneg_right Real.two_le_pi (Nat.cast_nonneg (α := ℝ) n)]

theorem fourier_tail (hR : 1 ≤ R) (hD : D = 8 * R) (hJ : (J : ℝ) = D * R) (u : ℝ) :
    ‖(1 / (D : ℂ)) * (∑' j : ℤ, fourierTerm D u j) - partialSeries D J u‖ ≤
      4 * Real.exp (-π * R ^ 2) := by
  have hDp : 0 < D := by linarith
  have hp : ‖∑' n : ℕ, fourierTerm D u (↑(n + J))‖ ≤
      (1 + 1 / (1 / 2)) * Real.exp (-π * R ^ 2) := by
    apply exponential_tail (by norm_num : (0 : ℝ) < 1 / 2)
    intro n
    rw [norm_fourierTerm]
    exact weight_tail hR hD hJ n
  have hn : ‖∑' n : ℕ, fourierTerm D u (-(↑(n + J) + 1))‖ ≤
      (1 + 1 / (1 / 2)) * Real.exp (-π * R ^ 2) := by
    apply exponential_tail (by norm_num : (0 : ℝ) < 1 / 2)
    intro n
    rw [norm_fourierTerm, weight_symmetry]
    exact weight_tail hR hD hJ n
  rw [partialSeries, ← mul_sub, two_tails (fourier_absolute hDp u).of_norm, norm_mul,
    norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hDp, one_div,
    inv_mul_le_iff₀ hDp]
  apply (norm_add_le _ _).trans
  have hD8 : 8 ≤ D := by linarith
  linarith [mul_le_mul_of_nonneg_right hD8 (Real.exp_pos (-π * R ^ 2)).le,
    Real.exp_pos (-π * R ^ 2)]

theorem image_tail_term (hR : 1 ≤ R) (hD : D = 8 * R) (hu : |u| ≤ 2 * R)
    (n : ℕ) (k : ℤ) (hk : k = ↑(n + 1) ∨ k = -(↑n + 1)) :
    ‖imageTerm D u k‖ ≤ Real.exp (-π * (D - 2 * R) ^ 2 - n * 1) := by
  have hD1 : 1 ≤ D := by linarith
  have hmul := mul_le_mul_of_nonneg_left hD1 (Nat.cast_nonneg (α := ℝ) n)
  obtain ⟨hlo, hhi⟩ := abs_le.mp hu
  have hdist : (D - 2 * R) + n ≤ |u - k * D| := by
    rcases hk with rfl | rfl
    · push_cast
      exact le_trans (by nlinarith) (neg_le_abs _)
    · push_cast
      exact le_trans (by nlinarith) (le_abs_self _)
  have hsq : (D - 2 * R) ^ 2 + n ≤ (u - k * D) ^ 2 := by
    have hp := pow_le_pow_left₀ (by linarith [Nat.cast_nonneg (α := ℝ) n] : 0 ≤ (D - 2 * R) + (n : ℝ)) hdist 2
    rw [sq_abs] at hp
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : 1 ≤ D - 2 * R)
      (Nat.cast_nonneg (α := ℝ) n)]
  rw [norm_imageTerm, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hsq Real.pi_pos.le,
    mul_le_mul_of_nonneg_right Real.two_le_pi (Nat.cast_nonneg (α := ℝ) n),
    Nat.cast_nonneg (α := ℝ) n]

theorem image_tail (hR : 1 ≤ R) (hD : D = 8 * R) (hu : |u| ≤ 2 * R) :
    ‖(∑' k : ℤ, imageTerm D u k) - (Real.exp (-π * u ^ 2) : ℂ)‖ ≤
      4 * Real.exp (-π * (D - 2 * R) ^ 2) := by
  have hp : ‖∑' n : ℕ, imageTerm D u (↑(n + 1))‖ ≤
      (1 + 1 / 1) * Real.exp (-π * (D - 2 * R) ^ 2) :=
    exponential_tail (by norm_num : (0 : ℝ) < 1)
      (fun n => image_tail_term hR hD hu n _ (Or.inl rfl))
  have hn : ‖∑' n : ℕ, imageTerm D u (-(↑n + 1))‖ ≤
      (1 + 1 / 1) * Real.exp (-π * (D - 2 * R) ^ 2) :=
    exponential_tail (by norm_num : (0 : ℝ) < 1)
      (fun n => image_tail_term hR hD hu n _ (Or.inr rfl))
  have hz : imageTerm D u 0 = (Real.exp (-π * u ^ 2) : ℂ) := by simp [imageTerm]
  rw [← hz, image_tails (image_absolute (by linarith : 0 < D) u).of_norm]
  exact (norm_add_le _ _).trans (by linarith)

end Tails

section WindowError

variable {J : ℕ} {D R u x y ε : ℝ}

/-- On the central interval both the spatial images and the discarded
Fourier coefficients have uniformly small total contribution. -/
theorem partial_error (hR : 1 ≤ R) (hD : D = 8 * R) (hJ : (J : ℝ) = D * R)
    (hu : |u| ≤ 2 * R) :
    ‖partialSeries D J u - (Real.exp (-π * u ^ 2) : ℂ)‖ ≤ 8 * Real.exp (-π * R ^ 2) := by
  have hf := fourier_tail hR hD hJ u
  rw [half_poisson (by linarith : 0 < D), norm_sub_rev] at hf
  have hi := image_tail hR hD hu
  have hexp : Real.exp (-π * (D - 2 * R) ^ 2) ≤ Real.exp (-π * R ^ 2) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (by linarith : 0 ≤ R)
      (by linarith : R ≤ D - 2 * R) 2) (neg_nonpos.mpr Real.pi_pos.le)
  rw [← sub_add_sub_cancel _ (∑' k : ℤ, imageTerm D u k) _]
  exact (norm_add_le _ _).trans (by linarith)

/-- The true endpoint difference F(x) - F(y). The additive normalization
of F cancels in this expression. -/
def trueWindow (x y : ℝ) : ℝ := ∫ u in y..x, Real.exp (-π * u ^ 2)

theorem trueWindow_bound (x y : ℝ) : |trueWindow x y| ≤ 1 := by
  unfold trueWindow
  rw [← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
  simp_rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply (MeasureTheory.setIntegral_le_integral (integrable_exp_neg_mul_sq Real.pi_pos)
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)).trans
  rw [integral_gaussian, div_self Real.pi_pos.ne', Real.sqrt_one]

theorem central_window_error (hR : 1 ≤ R) (hD : D = 8 * R)
    (hJ : (J : ℝ) = D * R) (hx : |x| ≤ 2 * R) (hy : |y| ≤ 2 * R) :
    ‖window D J x y 0 - (trueWindow x y : ℂ)‖ ≤ 32 * R * Real.exp (-π * R ^ 2) := by
  have hc : Continuous (fun v : ℝ => (Real.exp (-π * v ^ 2) : ℂ)) := by fun_prop
  rw [← window_integral, trueWindow, ← intervalIntegral.integral_ofReal,
    ← intervalIntegral.integral_sub ((partial_continuous D J).intervalIntegrable y x)
      (hc.intervalIntegrable y x)]
  have hbound (v : ℝ) (hv : v ∈ Set.uIoc y x) :
      ‖partialSeries D J v - (Real.exp (-π * v ^ 2) : ℂ)‖ ≤ 8 * Real.exp (-π * R ^ 2) := by
    apply partial_error hR hD hJ
    have hv' := Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hv)
    rw [abs_le] at hx hy ⊢
    rcases hv' with h | h <;> constructor <;> linarith
  apply (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans
  have hxy : |x - y| ≤ 4 * R := (abs_sub x y).trans (by linarith)
  linarith [mul_le_mul_of_nonneg_right hxy (Real.exp_pos (-π * R ^ 2)).le]

/-- A global bound allowing either type of endpoint pair. -/
theorem damped_error (hR : 1 ≤ R) (hD : D = 8 * R) (hJ : (J : ℝ) = D * R)
    (hε : 1 ≤ ε) (hy : y = x - 1 ∨ y = x / 2) :
    Real.exp (-π * ε * x ^ 2) * ‖window D J x y 0 - (trueWindow x y : ℂ)‖ ≤
      (32 * R ^ 2 + 1) * Real.exp (-π * R ^ 2) := by
  by_cases hx : |x| ≤ R
  · have hxy : |y| ≤ 2 * R := by
      rw [abs_le] at hx ⊢
      rcases hy with h | h <;> constructor <;> linarith
    have hle : Real.exp (-π * ε * x ^ 2) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      rw [mul_assoc]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le)
        (mul_nonneg (by linarith) (sq_nonneg _))
    apply (mul_le_of_le_one_left (norm_nonneg _) hle).trans
    apply (central_window_error hR hD hJ (hx.trans (by linarith)) hxy).trans
    exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
  · have hsq : R ^ 2 ≤ x ^ 2 := by
      have h := pow_le_pow_left₀ (by linarith : 0 ≤ R) (le_of_not_ge hx) 2
      rwa [sq_abs] at h
    have he : Real.exp (-π * ε * x ^ 2) ≤ Real.exp (-π * R ^ 2) := by
      rw [Real.exp_le_exp, mul_assoc]
      exact mul_le_mul_of_nonpos_left (hsq.trans (le_mul_of_one_le_left (sq_nonneg x) hε))
        (neg_nonpos.mpr Real.pi_pos.le)
    have hw : ‖window D J x y 0 - (trueWindow x y : ℂ)‖ ≤ 32 * R ^ 2 + 1 := by
      apply (norm_sub_le _ _).trans
      rw [Complex.norm_real, Real.norm_eq_abs]
      apply add_le_add _ (trueWindow_bound x y)
      apply (window_bound D x y (safe_zero J)).trans
      rw [hJ, hD]
      exact le_of_eq (by ring)
    rw [mul_comm (32 * R ^ 2 + 1)]
    exact mul_le_mul he hw (norm_nonneg _) (Real.exp_pos _).le

theorem gaussian_budget {r : ℕ} (hr : 16 ≤ r) :
    (32 * (r : ℝ) ^ 2 + 1) * Real.exp (-π * (r : ℝ) ^ 2) < 1 / 2 ^ (2 * r) := by
  have hr' : (16 : ℝ) ≤ r := by exact_mod_cast hr
  have hs : 128 ≤ (r : ℝ) ^ 2 := by nlinarith
  have hpoly : 32 * (r : ℝ) ^ 2 + 1 ≤ Real.exp ((r : ℝ) ^ 2) := by
    calc
      _ ≤ ((r : ℝ) ^ 2 / 2 + 1) ^ 2 := by
        nlinarith [mul_nonneg (sq_nonneg (r : ℝ)) (sub_nonneg.mpr hs)]
      _ ≤ Real.exp ((r : ℝ) ^ 2 / 2) ^ 2 := pow_le_pow_left₀ (by positivity)
        (Real.add_one_le_exp _) 2
      _ = _ := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hpow : (2 : ℝ) ^ (2 * r) ≤ Real.exp (2 * r) := by
    apply (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1] :
      (2 : ℝ) ≤ Real.exp 1) (2 * r)).trans
    rw [← Real.exp_nat_mul]
    push_cast
    rw [mul_one]
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_div_iff₀ (Real.exp_pos _) (by positivity),
    one_mul]
  apply (mul_le_mul hpoly hpow (by positivity) (Real.exp_pos _).le).trans_lt
  rw [← Real.exp_add, Real.exp_lt_exp]
  nlinarith [mul_le_mul_of_nonneg_right Real.two_le_pi (sq_nonneg (r : ℝ))]

/-- The two windows in the dyadic decomposition, uniformly on the real
axis. The proof needs only ε ≥ 1 and r ≥ 16. -/
theorem half_grid_error {r : ℕ} (hr : 16 ≤ r) (hε : 1 ≤ ε)
    (hy : y = x - 1 ∨ y = x / 2) :
    Real.exp (-π * ε * x ^ 2) *
        ‖window (8 * r) (8 * r * r) x y 0 - (trueWindow x y : ℂ)‖ < 1 / 2 ^ (2 * r) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  exact (damped_error hr' rfl (by push_cast; rfl) hε hy).trans_lt (gaussian_budget hr)

end WindowError

section Groups

variable {ι σ : Type*}

/-- Uniform perturbation of a finite product. -/
theorem product_error {s : Finset ι} {f g : ι → ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 2) (hg : ∀ i ∈ s, ‖g i‖ ≤ 2)
    (he : ∀ i ∈ s, ‖f i - g i‖ ≤ δ) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ (s.card : ℝ) * 2 ^ s.card * δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have ih' := ih (fun j hj => hf j (mem_insert_of_mem hj))
      (fun j hj => hg j (mem_insert_of_mem hj)) (fun j hj => he j (mem_insert_of_mem hj))
    have hprod : ‖∏ j ∈ s, g j‖ ≤ (2 : ℝ) ^ s.card := by
      rw [norm_prod]
      apply (prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun j hj => hg j (mem_insert_of_mem hj))).trans
      rw [prod_const]
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi,
      show f i * (∏ j ∈ s, f j) - g i * (∏ j ∈ s, g j) =
        f i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j) +
          (f i - g i) * (∏ j ∈ s, g j) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul]
    apply (add_le_add
      (mul_le_mul (hf i (mem_insert_self _ _)) ih' (norm_nonneg _) (by norm_num))
      (mul_le_mul (he i (mem_insert_self _ _)) hprod (norm_nonneg _) hδ)).trans
    rw [Nat.cast_add, Nat.cast_one, pow_succ]
    linarith [mul_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ s.card) hδ]

def damping (ε x : ℝ) : ℂ := Real.exp (-π * ε * x ^ 2)

theorem norm_damping (ε x : ℝ) : ‖damping ε x‖ = Real.exp (-π * ε * x ^ 2) := by
  rw [damping, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

theorem damping_le_one {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) : ‖damping ε x‖ ≤ 1 := by
  rw [norm_damping, Real.exp_le_one_iff, mul_assoc]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le)
    (mul_nonneg hε (sq_nonneg _))

variable [Fintype ι] {J P b r : ℕ} {D ε A : ℝ}
variable {w : σ → ℂ} {X Y : σ → ι → ℝ}

/-- The weights w may contain both the outer Gaussian and an arbitrary
unit phase. No independence or injectivity is imposed on the coordinates. -/
def group (w : σ → ℂ) (X Y : σ → ι → ℝ) (ε D : ℝ) (J : ℕ) (h : ℂ) : ℂ :=
  ∑' a, w a * ∏ i, damping ε (X a i) * window D J (X a i) (Y a i) h

def trueGroup (w : σ → ℂ) (X Y : σ → ι → ℝ) (ε : ℝ) : ℂ :=
  ∑' a, w a * ∏ i, damping ε (X a i) * (trueWindow (X a i) (Y a i) : ℂ)

theorem group_term_bound (hε : 0 ≤ ε) (hh : Safe J h) (D : ℝ)
    (w : ℂ) (x y : ι → ℝ) :
    ‖w * ∏ i, damping ε (x i) * window D J (x i) (y i) h‖ ≤
      ‖w‖ * (4 * (J : ℝ)) ^ Fintype.card ι := by
  rw [norm_mul, norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ∏ _i : ι, 4 * (J : ℝ) := by
      apply prod_le_prod₀ fun _ _ => norm_nonneg _
      intro i _
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (damping_le_one hε _)).trans
        (window_bound _ _ _ hh)
    _ = _ := by rw [prod_const, card_univ]

theorem group_summable (hw : Summable fun a => ‖w a‖) (hε : 0 ≤ ε)
    (hh : Safe J h) (D : ℝ) (X Y : σ → ι → ℝ) :
    Summable fun a => w a * ∏ i, damping ε (X a i) * window D J (X a i) (Y a i) h :=
  Summable.of_norm_bounded (hw.mul_right ((4 * (J : ℝ)) ^ Fintype.card ι))
    (fun a => group_term_bound hε hh D (w a) (X a) (Y a))

theorem true_term_bound (hε : 0 ≤ ε) (x y : ℝ) :
    ‖damping ε x * (trueWindow x y : ℂ)‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (abs_nonneg _) (damping_le_one hε _)).trans
    (trueWindow_bound x y)

theorem trueGroup_summable (hw : Summable fun a => ‖w a‖) (hε : 0 ≤ ε)
    (X Y : σ → ι → ℝ) :
    Summable fun a => w a * ∏ i, damping ε (X a i) * (trueWindow (X a i) (Y a i) : ℂ) := by
  refine Summable.of_norm_bounded hw fun a => ?_
  rw [norm_mul, norm_prod]
  exact mul_le_of_le_one_right (norm_nonneg _) (prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun _ _ => true_term_bound hε _ _))

theorem group_bound (hw : Summable fun a => ‖w a‖) (hb : ∑' a, ‖w a‖ ≤ 2 ^ b)
    (hε : 0 ≤ ε) (hh : Safe J h) (D : ℝ) (X Y : σ → ι → ℝ) :
    ‖group w X Y ε D J h‖ ≤ 2 ^ b * (4 * (J : ℝ)) ^ Fintype.card ι := by
  have hm := hw.mul_right ((4 * (J : ℝ)) ^ Fintype.card ι)
  have ht (a : σ) := group_term_bound hε hh D (w a) (X a) (Y a)
  have hs := hm.of_nonneg_of_le (fun _ => norm_nonneg _) ht
  apply (norm_tsum_le_tsum_norm hs).trans
  apply (hs.tsum_le_tsum ht hm).trans
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

/-- Uniform convergence on a strictly larger open disk proves
analyticity on a neighborhood of the closed interpolation disk. -/
theorem group_analytic (hw : Summable fun a => ‖w a‖) (hε : 0 ≤ ε)
    (hA : 0 < A) (hJ : 64 * (J : ℝ) ≤ A) (D : ℝ) (X Y : σ → ι → ℝ) :
    AnalyticOnNhd ℂ (group w X Y ε D J) (Metric.closedBall (1 / (A : ℂ)) (2 / A)) := by
  let U := Metric.ball (1 / (A : ℂ)) (3 / A)
  have hU : IsOpen U := Metric.isOpen_ball
  have hs (t : ℂ) (ht : t ∈ U) : Safe J t := by
    have hd : ‖t - 1 / (A : ℂ)‖ < 3 / A := by
      rw [← dist_eq_norm_sub]
      exact ht
    have hnorm := norm_sub_norm_le t ((1 : ℂ) / A)
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA] at hnorm
    have h4 : ‖t‖ ≤ 4 / A := by rw [show (4 : ℝ) = 3 + 1 by norm_num, add_div]; linarith
    unfold Safe
    apply (mul_le_mul (mul_le_mul_of_nonneg_right Real.pi_le_four
      (show (0 : ℝ) ≤ 2 * J by positivity)) h4 (norm_nonneg _) (by positivity)).trans
    rw [← mul_div_assoc, div_le_iff₀ hA]
    linarith
  let F (a : σ) (t : ℂ) := w a *
    ∏ i, damping ε (X a i) * window D J (X a i) (Y a i) t
  have hd (a : σ) : DifferentiableOn ℂ (F a) U := by
    intro t ht
    have ha : AnalyticAt ℂ (F a) t := by
      unfold F
      apply AnalyticAt.mul analyticAt_const
      refine Finset.analyticAt_fun_prod _ fun i _ => ?_
      exact analyticAt_const.mul (window_analytic _ _ _ (hs t ht))
    exact ha.differentiableAt.differentiableWithinAt
  have hdiff := Complex.differentiableOn_tsum_of_summable_norm
    (hw.mul_right ((4 * (J : ℝ)) ^ Fintype.card ι)) hd hU
    (fun a t ht => group_term_bound hε (hs t ht) D (w a) (X a) (Y a))
  have hsub : Metric.closedBall (1 / (A : ℂ)) (2 / A) ⊆ U :=
    Metric.closedBall_subset_ball (div_lt_div_of_pos_right (by norm_num) hA)
  exact fun t ht => hdiff.analyticAt (hU.mem_nhds (hsub ht))

theorem simultaneous_error (hw : Summable fun a => ‖w a‖) (hb : ∑' a, ‖w a‖ ≤ 2 ^ b)
    (hε : 1 ≤ ε) (hr : 16 ≤ r) (hy : ∀ a i, Y a i = X a i - 1 ∨ Y a i = X a i / 2) :
    ‖group w X Y ε (8 * r) (8 * r * r) 0 - trueGroup w X Y ε‖ ≤
      2 ^ b * (Fintype.card ι * (2 : ℝ) ^ Fintype.card ι * (1 / 2 ^ (2 * r))) := by
  let δ : ℝ := 1 / 2 ^ (2 * r)
  let f (a : σ) (i : ι) := damping ε (X a i) *
    window (8 * r) (8 * r * r) (X a i) (Y a i) 0
  let g (a : σ) (i : ι) := damping ε (X a i) * (trueWindow (X a i) (Y a i) : ℂ)
  have hd : 0 ≤ δ := by unfold δ; positivity
  have hd1 : δ ≤ 1 := one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ (by norm_num))
    |>.trans (by norm_num)
  have hε' := zero_le_one.trans hε
  have he (a : σ) (i : ι) : ‖f a i - g a i‖ ≤ δ := by
    unfold f g
    rw [← mul_sub, norm_mul, norm_damping]
    exact (half_grid_error hr hε (hy a i)).le
  have hg (a : σ) (i : ι) : ‖g a i‖ ≤ 1 := true_term_bound hε' _ _
  have hf (a : σ) (i : ι) : ‖f a i‖ ≤ 2 := by
    linarith [norm_sub_norm_le (f a i) (g a i), he a i, hg a i]
  let C : ℝ := Fintype.card ι * (2 : ℝ) ^ Fintype.card ι * δ
  have hp (a : σ) : ‖w a * (∏ i, f a i) - w a * (∏ i, g a i)‖ ≤ ‖w a‖ * C := by
    rw [← mul_sub, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa only [card_univ] using product_error (s := univ) (f := f a) (g := g a) hd
      (fun i _ => hf a i) (fun i _ => (hg a i).trans (by norm_num)) (fun i _ => he a i)
  have hm := hw.mul_right C
  have hs := hm.of_nonneg_of_le (fun _ => norm_nonneg _) hp
  unfold group trueGroup
  rw [← (group_summable hw hε' (safe_zero _) _ X Y).tsum_sub (trueGroup_summable hw hε' X Y)]
  apply (norm_tsum_le_tsum_norm hs).trans
  apply (hs.tsum_le_tsum hp hm).trans
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right hb (by unfold C; positivity)

theorem simultaneous_precision (hw : Summable fun a => ‖w a‖) (hb : ∑' a, ‖w a‖ ≤ 2 ^ b)
    (hε : 1 ≤ ε) (hr : P + b + 20 * Fintype.card ι + 32 ≤ r)
    (hy : ∀ a i, Y a i = X a i - 1 ∨ Y a i = X a i / 2) :
    ‖group w X Y ε (8 * r) (8 * r * r) 0 - trueGroup w X Y ε‖ <
      1 / 2 ^ (P + 6) := by
  apply (simultaneous_error hw hb hε (show 16 ≤ r by omega) hy).trans_lt
  have hd : (Fintype.card ι : ℝ) ≤ 2 ^ Fintype.card ι := by exact_mod_cast Nat.lt_two_pow_self.le
  calc
    _ ≤ (2 : ℝ) ^ b * (2 ^ Fintype.card ι * 2 ^ Fintype.card ι * (1 / 2 ^ (2 * r))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hd (by positivity)) (by positivity)) (by positivity)
    _ < _ := by
      rw [← mul_div_assoc, mul_one, ← mul_div_assoc, div_lt_div_iff₀ (by positivity)
        (by positivity), one_mul, ← pow_add, ← pow_add, ← pow_add]
      exact pow_lt_pow_right₀ (by norm_num) (by omega)

end Groups

section Interpolation

open Polynomial Metric
open scoped ComplexConjugate

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {v : ι → ℂ}

/-- Evaluation of a single cardinal basis polynomial. -/
def coeff (s : Finset ι) (v : ι → ℂ) (x : ℂ) (i : ι) : ℂ :=
  (Lagrange.basis s v i).eval x

def interpolate (s : Finset ι) (v : ι → ℂ) (x : ℂ) (r : ι → ℂ) : ℂ :=
  ∑ i ∈ s, coeff s v x i * r i

theorem coeff_sum (hs : s.Nonempty) (hv : Set.InjOn v s) (x : ℂ) :
    ∑ i ∈ s, coeff s v x i = 1 := by
  unfold coeff
  rw [← eval_finsetSum, Lagrange.sum_basis hv hs, eval_one]

/-- The Lagrange remainder for the resolvent, expressed as a product
of distance ratios. -/
theorem resolvent_identity (hs : s.Nonempty) (hv : Set.InjOn v s)
    {x z : ℂ} (hx : ∀ i ∈ s, x ≠ v i) (hz : ∀ i ∈ s, z ≠ v i) (hzx : z ≠ x) :
    (z - x)⁻¹ - (∑ i ∈ s, coeff s v x i * (z - v i)⁻¹) =
      (z - x)⁻¹ * ∏ i ∈ s, (x - v i) / (z - v i) := by
  have hp : (∑ i ∈ s, Lagrange.nodalWeight s v i * (z - v i)⁻¹) =
      ((Lagrange.nodal s v).eval z)⁻¹ := by
    have h := Lagrange.eval_interpolate_not_at_node (1 : ι → ℂ) hz
    simp only [Lagrange.interpolate_one hv hs, Pi.one_apply, mul_one, eval_one] at h
    exact eq_inv_of_mul_eq_one_right h.symm
  calc
    _ = ∑ i ∈ s, coeff s v x i * ((z - x)⁻¹ - (z - v i)⁻¹) := by
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, coeff_sum hs hv, one_mul]
    _ = ∑ i ∈ s, ((z - x)⁻¹ * (Lagrange.nodal s v).eval x) *
        (Lagrange.nodalWeight s v i * (z - v i)⁻¹) := by
      refine sum_congr rfl fun i hi => ?_
      rw [coeff, Lagrange.eval_basis_not_at_node hi (hx i hi)]
      have h₁ := sub_ne_zero.mpr hzx
      have h₂ := sub_ne_zero.mpr (hx i hi)
      have h₃ := sub_ne_zero.mpr (hz i hi)
      field_simp
      ring
    _ = _ := by
      rw [← mul_sum, hp, Lagrange.eval_nodal, Lagrange.eval_nodal, prod_div_distrib]
      ring

variable {f : ℂ → ℂ} {c x : ℂ} {R B τ : ℝ}

/-- Cauchy integrand for an evaluation at x. -/
def integrand (f : ℂ → ℂ) (x z : ℂ) : ℂ := (z - x)⁻¹ * f z

theorem integrand_continuous (hf : DifferentiableOn ℂ f (closedBall c R))
    (hx : x ∈ ball c R) : ContinuousOn (integrand f x) (sphere c R) := by
  have hi : ContinuousOn (fun z : ℂ => (z - x)⁻¹) (sphere c R) :=
    (continuousOn_id.sub continuousOn_const).inv₀ fun _ hz =>
      sub_ne_zero.mpr (sphere_disjoint_ball.ne_of_mem hz hx)
  exact hi.mul (hf.continuousOn.mono sphere_subset_closedBall)

theorem integrand_integral (hf : DifferentiableOn ℂ f (closedBall c R))
    (hx : x ∈ ball c R) :
    (∮ z in C(c, R), integrand f x z) = 2 * π * I * f x :=
  hf.circleIntegral_sub_inv_smul hx

def remainderIntegrand (s : Finset ι) (v : ι → ℂ) (f : ℂ → ℂ) (x z : ℂ) : ℂ :=
  integrand f x z - ∑ i ∈ s, coeff s v x i * integrand f (v i) z

/-- Exact contour integral for the error at x. -/
theorem remainder_integral (hf : DifferentiableOn ℂ f (closedBall c R))
    (hx : x ∈ ball c R) (hnode : ∀ i ∈ s, v i ∈ ball c R) :
    (∮ z in C(c, R), remainderIntegrand s v f x z) =
      2 * π * I * (f x - interpolate s v x (fun i => f (v i))) := by
  have hR := (dist_nonneg (x := x) (y := c)).trans (mem_ball.mp hx).le
  have hh (i : ι) (hi : i ∈ s) : CircleIntegrable
      (fun z => coeff s v x i * integrand f (v i) z) c R :=
    ContinuousOn.circleIntegrable hR
      (continuousOn_const.mul (integrand_continuous hf (hnode i hi)))
  unfold remainderIntegrand interpolate
  rw [circleIntegral.integral_sub
    ((integrand_continuous hf hx).circleIntegrable hR) (CircleIntegrable.fun_sum s hh),
    circleIntegral.integral_fun_sum hh, integrand_integral hf hx, mul_sub, mul_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [circleIntegral.integral_const_mul, integrand_integral hf (hnode i hi)]
  ring

theorem remainder_bound {z : ℂ} (hs : s.Nonempty) (hv : Set.InjOn v s)
    (hnode : ∀ i ∈ s, v i ∈ ball c R) (hx : x ∈ ball c R)
    (hne : ∀ i ∈ s, x ≠ v i) (hz : z ∈ sphere c R)
    (hf : ‖f z‖ ≤ B) (hτ : ∀ i ∈ s, ‖(x - v i) / (z - v i)‖ ≤ τ) :
    ‖remainderIntegrand s v f x z‖ ≤
      (R - dist x c)⁻¹ * τ ^ s.card * B := by
  have hn (i : ι) (hi : i ∈ s) : z ≠ v i :=
    sphere_disjoint_ball.ne_of_mem hz (hnode i hi)
  have hzx := sphere_disjoint_ball.ne_of_mem hz hx
  have hd : R - dist x c ≤ ‖z - x‖ := by
    rw [← dist_eq_norm_sub, sub_le_iff_le_add, ← mem_sphere.mp hz]
    exact dist_triangle z x c
  have hpos : 0 < R - dist x c := sub_pos.mpr (mem_ball.mp hx)
  have he : remainderIntegrand s v f x z =
      ((z - x)⁻¹ * ∏ i ∈ s, (x - v i) / (z - v i)) * f z := by
    rw [← resolvent_identity hs hv hne hn hzx, sub_mul, sum_mul]
    simp only [remainderIntegrand, integrand, mul_assoc]
  have hp : ‖∏ i ∈ s, (x - v i) / (z - v i)‖ ≤ τ ^ s.card := by
    rw [norm_prod]
    exact (prod_le_prod₀ (fun _ _ => norm_nonneg _) hτ).trans_eq (prod_const _)
  have hden := inv_anti₀ hpos hd
  rw [he, norm_mul, norm_mul, norm_inv]
  exact mul_le_mul (mul_le_mul hden hp (norm_nonneg _) (by positivity)) hf
    (norm_nonneg _) (mul_nonneg (by positivity) ((norm_nonneg _).trans hp))

/-- Cauchy's interpolation error with the explicit loss R/(R-dist(x,c)). -/
theorem cauchy_error (hs : s.Nonempty) (hv : Set.InjOn v s)
    (hnode : ∀ i ∈ s, v i ∈ ball c R) (hx : x ∈ ball c R)
    (hne : ∀ i ∈ s, x ≠ v i) (hf : DifferentiableOn ℂ f (closedBall c R))
    (hB : ∀ z ∈ sphere c R, ‖f z‖ ≤ B)
    (hτ : ∀ z ∈ sphere c R, ∀ i ∈ s, ‖(x - v i) / (z - v i)‖ ≤ τ) :
    ‖f x - interpolate s v x (fun i => f (v i))‖ ≤
      R / (R - dist x c) * B * τ ^ s.card := by
  have hR := (dist_nonneg (x := x) (y := c)).trans (mem_ball.mp hx).le
  have h := circleIntegral.norm_integral_le_of_norm_le_const (f := remainderIntegrand s v f x) hR
    (fun z hz => remainder_bound hs hv hnode hx hne hz (hB z hz) (hτ z hz))
  rw [remainder_integral hf hx hnode, norm_mul, norm_mul, norm_mul,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num] at h
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * π)).mp
  apply h.trans
  exact le_of_eq (by ring)

end Interpolation

section ReciprocalNodes

open Polynomial Metric

variable {A B : ℝ} {l j : ℕ}

def node (A : ℝ) (j : ℕ) : ℂ := 1 / ((A : ℂ) + j)

def omegaWeight (A : ℝ) (l j : ℕ) : ℂ :=
  coeff (range (l + 1)) (node A) 0 j

def extrapolate (A : ℝ) (l : ℕ) (r : ℕ → ℂ) : ℂ :=
  ∑ j ∈ range (l + 1), omegaWeight A l j * r j

theorem node_injective (A : ℝ) : Function.Injective (node A) := by
  intro i j h
  rw [node, node, one_div, one_div, inv_inj, add_right_inj] at h
  exact_mod_cast h

private theorem node_den_ne (hA : 0 < A) (j : ℕ) : (A : ℂ) + j ≠ 0 := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
  positivity

theorem node_nonzero (hA : 0 < A) (j : ℕ) : node A j ≠ 0 :=
  one_div_ne_zero (node_den_ne hA j)

theorem norm_node (hA : 0 < A) (j : ℕ) : ‖node A j‖ ≤ 1 / A := by
  rw [node, ← Complex.ofReal_natCast, ← Complex.ofReal_add, norm_div,
    norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact one_div_le_one_div_of_le hA (le_add_of_nonneg_right (by positivity))

theorem node_distance (hA : 0 < A) (hl : 4 * (l : ℝ) ≤ A) (hj : j ∈ range (l + 1)) :
    dist (node A j) (1 / (A : ℂ)) ≤ 1 / (5 * A) := by
  have hja : 4 * (j : ℝ) ≤ A := by
    exact (mul_le_mul_of_nonneg_left (show (j : ℝ) ≤ l by
      exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hj)) (by norm_num)).trans hl
  have ha := Complex.ofReal_ne_zero.mpr hA.ne'
  have hd := node_den_ne hA j
  have he : node A j - 1 / (A : ℂ) =
      -(((j : ℝ) / (A * (A + j)) : ℝ) : ℂ) := by
    unfold node
    push_cast
    field_simp
    ring
  rw [dist_eq_norm_sub, he, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hja hA.le]

theorem node_mem (hA : 0 < A) (hl : 4 * (l : ℝ) ≤ A) (hj : j ∈ range (l + 1)) :
    node A j ∈ ball (1 / (A : ℂ)) (2 / A) := by
  apply mem_ball.mpr
  apply (node_distance hA hl hj).trans_lt
  rw [div_lt_div_iff₀ (by positivity) hA]
  linarith

theorem node_ratio (hA : 0 < A) (hl : 4 * (l : ℝ) ≤ A) {z : ℂ}
    (hz : z ∈ sphere (1 / (A : ℂ)) (2 / A)) (hj : j ∈ range (l + 1)) :
    ‖(0 - node A j) / (z - node A j)‖ ≤ 5 / 9 := by
  have hd := dist_triangle z (node A j) (1 / (A : ℂ))
  rw [mem_sphere.mp hz, dist_eq_norm_sub z (node A j)] at hd
  have hlow : 9 / (5 * A) ≤ ‖z - node A j‖ := by
    rw [show 9 / (5 * A) = 2 / A - 1 / (5 * A) by ring]
    linarith [node_distance hA hl hj]
  rw [norm_div, zero_sub, norm_neg]
  apply (div_le_div₀ (by positivity) (norm_node hA j) (by positivity) hlow).trans
  exact le_of_eq (by field_simp)

theorem reciprocal_error {f : ℂ → ℂ} (hA : 0 < A) (hl : 4 * (l : ℝ) ≤ A)
    (hf : AnalyticOnNhd ℂ f (closedBall (1 / (A : ℂ)) (2 / A)))
    (hB : ∀ z ∈ closedBall (1 / (A : ℂ)) (2 / A), ‖f z‖ ≤ B) :
    ‖f 0 - extrapolate A l (fun j => f (node A j))‖ ≤
      2 * B * (5 / 9 : ℝ) ^ (l + 1) := by
  have hd : dist 0 (1 / (A : ℂ)) = 1 / A := by
    rw [dist_zero_left, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA]
  have hx : (0 : ℂ) ∈ ball (1 / (A : ℂ)) (2 / A) := by
    rw [mem_ball, hd]
    exact div_lt_div_of_pos_right (by norm_num) hA
  have hs : (range (l + 1)).Nonempty := ⟨0, mem_range.mpr (by omega)⟩
  have h := cauchy_error hs (node_injective A).injOn (fun _ hj => node_mem hA hl hj) hx
    (fun i _ => (node_nonzero hA i).symm) hf.differentiableOn
    (fun z hz => hB z (sphere_subset_closedBall hz))
    (fun _ hz _ hj => node_ratio hA hl hz hj)
  rw [hd, card_range, show 2 / A / (2 / A - 1 / A) = 2 by
    rw [← sub_div, show (2 : ℝ) - 1 = 1 by norm_num]
    field_simp] at h
  exact h

private theorem gaps_left (j : ℕ) :
    (∏ i ∈ range j, ((j : ℂ) - i)) = (j.factorial : ℂ) := by
  rw [← prod_range_reflect (fun i : ℕ => (j : ℂ) - i), ← prod_range_add_one_eq_factorial,
    Nat.cast_prod]
  refine prod_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  apply sub_eq_iff_eq_add.mpr
  exact_mod_cast (show j = i + 1 + (j - 1 - i) by omega)

private theorem gaps_right (l j : ℕ) :
    (∏ i ∈ Ico (j + 1) (l + 1), ((j : ℂ) - i)) =
      (-1 : ℂ) ^ (l - j) * ((l - j).factorial : ℂ) := by
  rw [prod_Ico_eq_prod_range, Nat.add_sub_add_right, ← prod_range_add_one_eq_factorial,
    Nat.cast_prod]
  calc
    _ = ∏ i ∈ range (l - j), (-1 : ℂ) * ((i + 1 : ℕ) : ℂ) := by
      refine prod_congr rfl fun i _ => ?_
      push_cast
      ring
    _ = _ := by rw [prod_mul_distrib, prod_const, card_range]

theorem gaps (hj : j ≤ l) :
    (∏ i ∈ (range (l + 1)).erase j, ((j : ℂ) - i)) =
      (-1 : ℂ) ^ (l - j) * ((j.factorial : ℂ) * (l - j).factorial) := by
  have he : (range (l + 1)).erase j = range j ∪ Ico (j + 1) (l + 1) := by
    ext i
    simp only [mem_erase, mem_range, mem_union, mem_Ico]
    omega
  have hd : Disjoint (range j) (Ico (j + 1) (l + 1)) := by
    rw [disjoint_left]
    intro i hi hi'
    simp only [mem_range, mem_Ico] at hi hi'
    omega
  rw [he, prod_union hd, gaps_left, gaps_right]
  ring

theorem basis_factor (hA : 0 < A) (j i : ℕ) (hij : i ≠ j) :
    (Lagrange.basisDivisor (node A j) (node A i)).eval 0 =
      ((A : ℂ) + j) / ((j : ℂ) - i) := by
  have ha := node_den_ne hA i
  have hb := node_den_ne hA j
  have hne : (j : ℂ) - i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hij.symm)
  have hnode : node A j - node A i ≠ 0 :=
    sub_ne_zero.mpr (fun h => hij (node_injective A h).symm)
  rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C,
    inv_mul_eq_div, div_eq_div_iff hnode hne]
  unfold node
  field_simp
  ring

/-- The exact signed weights on the reciprocal grid. -/
theorem omega_formula (hA : 0 < A) (hj : j ≤ l) :
    omegaWeight A l j = (-1 : ℂ) ^ (l - j) * ((A : ℂ) + j) ^ l /
      ((j.factorial : ℂ) * (l - j).factorial) := by
  rw [omegaWeight, coeff, Lagrange.basis, eval_prod]
  calc
    _ = ∏ i ∈ (range (l + 1)).erase j, ((A : ℂ) + j) / ((j : ℂ) - i) := by
      exact prod_congr rfl fun i hi => basis_factor hA j i (mem_erase.mp hi).1
    _ = _ := by
      rw [prod_div_distrib, prod_const, card_erase_of_mem (mem_range.mpr (by omega)),
        card_range, Nat.add_sub_cancel, gaps hj, div_eq_mul_inv, mul_inv_rev, ← inv_pow,
        inv_neg, inv_one]
      ring

theorem omega_norm (hA : 0 < A) (hj : j ≤ l) :
    ‖omegaWeight A l j‖ ≤ (A + l) ^ l := by
  rw [omega_formula hA hj, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, norm_pow, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
    ← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  have hjf : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hlf : (1 : ℝ) ≤ (l - j).factorial := by exact_mod_cast Nat.factorial_pos (l - j)
  apply (div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le hjf hlf)).trans
  exact pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (by exact_mod_cast hj)) _

theorem omega_mass (hA : 0 < A) (l : ℕ) :
    ∑ j ∈ range (l + 1), ‖omegaWeight A l j‖ ≤ (2 * (A + l)) ^ l := by
  calc
    _ ≤ ∑ _j ∈ range (l + 1), (A + l) ^ l :=
      sum_le_sum fun _ hj => omega_norm hA (Nat.lt_succ_iff.mp (mem_range.mp hj))
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast
        (show l + 1 ≤ 2 ^ l from Nat.lt_two_pow_self)) (by positivity)

/-- Exact moments for the common interpolation grid. -/
theorem omega_moment {q : ℕ} (hq : q ≤ l) :
    (∑ j ∈ range (l + 1), omegaWeight A l j * node A j ^ q) =
      if q = 0 then 1 else 0 := by
  have hpoly : (X : ℂ[X]) ^ q =
      Lagrange.interpolate (range (l + 1)) (node A) (fun j => node A j ^ q) := by
    refine Lagrange.eq_interpolate_of_eval_eq _ (node_injective A).injOn ?_ ?_
    · rw [degree_X_pow, card_range, Nat.cast_lt]
      omega
    · intro i _
      rw [eval_pow, eval_X]
  have he := congrArg (eval (0 : ℂ)) hpoly
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    zero_pow_eq] at he
  simpa only [omegaWeight, coeff, mul_comm] using he.symm

end ReciprocalNodes

section EndpointSums

variable {σ ι : Type*} [Fintype ι] {w : σ → ℂ} {ε : ℝ}

/-- Signed choice and phase part of a single endpoint contribution. -/
def endpointSign (b : ι → Bool) : ℂ :=
  ∏ i, if b i then (-1 : ℂ) else 1

def endpointMode (D x y : ℝ) (M : ℕ) (b : Bool) (j : ℤ) (k : ℕ) : ℂ :=
  (weight D j : ℂ) *
    exp (angle (2 * j + 1) * (↑(if b then y else x) : ℂ) / D +
      angle (2 * j + 1) * k / M)

theorem endpoint_phase (D x y : ℝ) (M : ℕ) (b : Bool) (j : ℤ) (k : ℕ) :
    endpointMode D x y M b j k =
      (Real.exp (-π * ((2 * j + 1 : ℤ) : ℝ) ^ 2 / (4 * D ^ 2)) : ℂ) *
      exp (2 * π * I * ((((2 * j + 1 : ℤ) : ℂ) * (↑(if b then y else x) : ℂ)) / (2 * D) +
        ((2 * j + 1 : ℤ) : ℂ) * k / (2 * M))) := by
  rw [endpointMode, weight_odd, angle]
  congr 2
  ring

theorem endpointMode_norm (D x y : ℝ) (M : ℕ) (b : Bool) (j : ℤ) (k : ℕ) :
    ‖endpointMode D x y M b j k‖ ≤ 1 := by
  rw [endpointMode, Complex.exp_add, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (weight_pos _ _)]
  have hu := norm_wave D (2 * j + 1) (if b then y else x)
  unfold wave at hu
  have hk := norm_wave (M : ℝ) (2 * j + 1) (k : ℝ)
  rw [wave, Complex.ofReal_natCast, Complex.ofReal_natCast] at hk
  rw [hu, hk, one_mul, mul_one]
  exact weight_le_one _ _

theorem endpointSign_norm (b : ι → Bool) : ‖endpointSign b‖ = 1 := by
  rw [endpointSign, norm_prod]
  exact prod_eq_one fun i _ => by split_ifs <;> simp

/-- The Gaussian weights and the two short integer coordinates per axis.
The first argument w contains the original Gaussian and phase. -/
def endpointTerm (w : σ → ℂ) (X Y : σ → ι → ℝ) (ε D : ℝ) (J M : ℕ)
    (b : ι → Bool) (j : ι → ↥(modes J)) (k : ι → Fin M) (a : σ) : ℂ :=
  w a * ∏ i, damping ε (X a i) * endpointMode D (X a i) (Y a i) M (b i) (j i) (k i)

def endpointSeries [DecidableEq ι] (w : σ → ℂ) (X Y : σ → ι → ℝ) (ε D : ℝ) (J M : ℕ)
    (b : ι → Bool) : ℂ :=
  ∑ j : ι → ↥(modes J), ∑ k : ι → Fin M, ∑' a, endpointTerm w X Y ε D J M b j k a

def combineEndpoints [DecidableEq ι] (M : ℕ) (r : (ι → Bool) → ℂ) : ℂ :=
  (-(1 / (2 * (M : ℂ)))) ^ Fintype.card ι * ∑ b, endpointSign b * r b

theorem endpoint_summable (hw : Summable fun a => ‖w a‖) (hε : 0 ≤ ε)
    (X Y : σ → ι → ℝ) (D : ℝ) (J M : ℕ) (b : ι → Bool)
    (j : ι → ↥(modes J)) (k : ι → Fin M) :
    Summable (endpointTerm w X Y ε D J M b j k) := by
  refine Summable.of_norm_bounded hw fun a => ?_
  rw [endpointTerm, norm_mul, norm_prod]
  apply mul_le_of_le_one_right (norm_nonneg _)
  refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (damping_le_one hε _)).trans
    (endpointMode_norm _ _ _ _ _ _ _)

theorem point_grid [DecidableEq ι] (w : σ → ℂ) (X Y : σ → ι → ℝ)
    (ε D : ℝ) (J : ℕ) (hM : 0 < M) (a : σ) :
    w a * (∏ i, damping ε (X a i) * window D J (X a i) (Y a i) (1 / M)) =
      (-(1 / (2 * (M : ℂ)))) ^ Fintype.card ι *
      ∑ b : ι → Bool, endpointSign b *
        ∑ j : ι → ↥(modes J), ∑ k : ι → Fin M, endpointTerm w X Y ε D J M b j k a := by
  rw [prod_mul_distrib, product_grid D _ _ J hM]
  simp_rw [mul_sum]
  refine sum_congr rfl fun b _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  simp only [endpointTerm, endpointSign, endpointMode, atom, prod_mul_distrib]
  ring

/-- Finite sums are interchanged with the original sum using a summable
majorant, without imposing any condition on the endpoint functions. -/
theorem group_grid [DecidableEq ι] (hw : Summable fun a => ‖w a‖) (hε : 0 ≤ ε)
    (X Y : σ → ι → ℝ) (D : ℝ) (J : ℕ) (hM : 0 < M) :
    group w X Y ε D J (1 / M) =
      combineEndpoints M (endpointSeries w X Y ε D J M) := by
  unfold group combineEndpoints endpointSeries
  simp_rw [point_grid w X Y ε D J hM]
  apply HasSum.tsum_eq
  apply HasSum.mul_left
  refine hasSum_sum fun b _ => ?_
  apply HasSum.mul_left
  refine hasSum_sum fun j _ => hasSum_sum fun k _ => ?_
  exact (endpoint_summable hw hε X Y D J M b j k).hasSum

/-- The total absolute endpoint coefficient is M to the power -d. -/
theorem endpoint_mass (ι : Type*) [Fintype ι] [DecidableEq ι] (hM : 0 < M) :
    ‖(-(1 / (2 * (M : ℂ)))) ^ Fintype.card ι‖ *
        (∑ b : ι → Bool, ‖endpointSign b‖) =
      (1 / (M : ℝ)) ^ Fintype.card ι := by
  simp_rw [endpointSign_norm, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun,
    Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, mul_one, norm_pow, norm_neg, norm_div,
    norm_one, norm_mul, Complex.norm_natCast, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  rw [← mul_pow]
  congr 1
  field_simp

theorem combine_error [DecidableEq ι] {r s : (ι → Bool) → ℂ} {δ : ℝ}
    (hM : 0 < M) (hδ : 0 ≤ δ) (he : ∀ b, ‖r b - s b‖ ≤ δ) :
    ‖combineEndpoints M r - combineEndpoints M s‖ ≤ δ := by
  rw [combineEndpoints, combineEndpoints, ← mul_sub, ← sum_sub_distrib, norm_mul]
  simp_rw [← mul_sub]
  calc
    _ ≤ ‖(-(1 / (2 * (M : ℂ)))) ^ Fintype.card ι‖ *
        ∑ b : ι → Bool, ‖endpointSign b‖ * δ := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine norm_sum_le_of_le _ fun b _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (he b) (norm_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul, ← mul_assoc, endpoint_mass ι hM]
      exact mul_le_of_le_one_left hδ (pow_le_one₀ (by positivity)
        ((div_le_one (by positivity)).mpr (by exact_mod_cast hM)))

end EndpointSums

section ReciprocalPrecision

variable {P b l A J r : ℕ} {B ε : ℝ}

/-- The logarithm is rounded upwards on the integer bound for the group. -/
def sizeBound (b J d : ℕ) := 2 ^ b * (8 * J) ^ d

def depth (P b J d : ℕ) := 8 * (P + Nat.clog 2 (sizeBound b J d) + 32)

def firstDenominator (J l : ℕ) := 64 * J + 4 * l

def guard (P A l : ℕ) := P + 12 + Nat.clog 2 ((2 * (A + l)) ^ l)

theorem reciprocal_budget (hB : B ≤ 2 ^ b) (hl : 8 * (P + b + 32) ≤ l) :
    2 * B * (5 / 9 : ℝ) ^ (l + 1) < 1 / 2 ^ (P + 6) := by
  have hpow : (5 / 9 : ℝ) ^ (l + 1) ≤ (1 / 2) ^ (P + b + 32) := by
    apply (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 5 / 9) (by norm_num)
      (show 8 * (P + b + 32) ≤ l + 1 by omega)).trans
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ 2))
    hpow (by positivity) (by positivity)).trans_lt
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one,
    div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
  rw [show (2 : ℝ) * 2 ^ b * 2 ^ (P + 6) = 2 ^ (b + 1 + (P + 6)) by
    rw [pow_add (2 : ℝ) (b + 1), pow_succ]; ring]
  exact pow_lt_pow_right₀ (by norm_num) (by omega)

theorem extrapolate_error {A : ℝ} {δ : ℝ} {f g : ℕ → ℂ}
    (hA : 0 < A) (hδ : 0 ≤ δ) (he : ∀ i ∈ range (l + 1), ‖f i - g i‖ ≤ δ) :
    ‖extrapolate A l f - extrapolate A l g‖ ≤ (2 * (A + l)) ^ l * δ := by
  unfold extrapolate
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    _ ≤ ∑ i ∈ range (l + 1), ‖omegaWeight A l i‖ * δ := by
      refine norm_sum_le_of_le _ fun i hi => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (he i hi) (norm_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (omega_mass hA l) hδ

theorem guard_bound (P A l : ℕ) :
    (2 * ((A : ℝ) + l)) ^ l * (1 / 2 ^ guard P A l) ≤ (1 : ℝ) / 2 ^ (P + 12) := by
  let W := (2 * (A + l)) ^ l
  have hW : (2 * ((A : ℝ) + l)) ^ l ≤ 2 ^ Nat.clog 2 W := by
    exact_mod_cast (show W ≤ 2 ^ Nat.clog 2 W from Nat.le_pow_clog (by decide : 1 < 2) W)
  apply (mul_le_mul_of_nonneg_right hW (by positivity : 0 ≤ (1 : ℝ) / 2 ^ guard P A l)).trans
  rw [guard, ← mul_div_assoc, mul_one, pow_add (2 : ℝ) (P + 12),
    div_le_div_iff₀ (by positivity) (by positivity)]
  unfold W
  exact le_of_eq (by ring)

theorem node_at_nat (A j : ℕ) : node A j = 1 / ((A + j : ℕ) : ℂ) := by
  rw [node, Complex.ofReal_natCast, Nat.cast_add]

variable {σ ι : Type*} [Fintype ι] {w : σ → ℂ} {X Y : σ → ι → ℝ}

theorem group_remainder (hw : Summable fun a => ‖w a‖) (hb : ∑' a, ‖w a‖ ≤ 2 ^ b)
    (hε : 0 ≤ ε) (hl : depth P b J (Fintype.card ι) ≤ l)
    (hA : firstDenominator J l ≤ A) (D : ℝ) (X Y : σ → ι → ℝ) :
    ‖group w X Y ε D J 0 -
      extrapolate A l (fun i => group w X Y ε D J (node A i))‖ < 1 / 2 ^ (P + 6) := by
  unfold depth at hl
  unfold firstDenominator at hA
  have hAp : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  have hJ : 64 * (J : ℝ) ≤ A := by exact_mod_cast (show 64 * J ≤ A by omega)
  have hL : 4 * (l : ℝ) ≤ A := by exact_mod_cast (show 4 * l ≤ A by omega)
  have hB : 2 ^ b * (4 * (J : ℝ)) ^ Fintype.card ι ≤
      2 ^ Nat.clog 2 (sizeBound b J (Fintype.card ι)) := by
    apply le_trans (b := ((sizeBound b J (Fintype.card ι) : ℕ) : ℝ))
    · unfold sizeBound
      push_cast
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) _) (by positivity)
    · exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (sizeBound b J (Fintype.card ι))
  exact (reciprocal_error hAp hL (group_analytic hw hε hAp hJ D X Y)
    (fun _ hz => group_bound hw hb hε (safe_disk hAp hJ hz) D X Y)).trans_lt
      (reciprocal_budget hB hl)

/-- Numerical errors for the endpoint sums are measured before the
common coefficient and the signed endpoint choices are combined. -/
theorem endpoint_extrapolation [DecidableEq ι]
    (hw : Summable fun a => ‖w a‖) (hε : 0 ≤ ε) (hA : 0 < A)
    {D : ℝ} {Z : ℕ → (ι → Bool) → ℂ}
    (hZ : ∀ i ∈ range (l + 1), ∀ e,
      ‖Z i e - endpointSeries w X Y ε D J (A + i) e‖ ≤ 1 / 2 ^ guard P A l) :
    ‖extrapolate A l (fun i => combineEndpoints (A + i) (Z i)) -
      extrapolate A l (fun i => group w X Y ε D J (node A i))‖ ≤ 1 / 2 ^ (P + 12) := by
  apply le_trans _ (guard_bound P A l)
  apply extrapolate_error (by positivity) (by positivity)
  intro i hi
  have hm : 0 < A + i := by omega
  rw [node_at_nat, group_grid hw hε X Y D J hm]
  exact combine_error hm (by positivity) (hZ i hi)

/-- End-to-end error for the second extrapolation with arbitrary
summable outer weights. The first extrapolation uses these values as
its samples. -/
theorem recovered_group [DecidableEq ι]
    (hw : Summable fun a => ‖w a‖) (hb : ∑' a, ‖w a‖ ≤ 2 ^ b)
    (hε : 1 ≤ ε) (hr : P + b + 20 * Fintype.card ι + 32 ≤ r)
    (hy : ∀ a i, Y a i = X a i - 1 ∨ Y a i = X a i / 2)
    (hl : depth P b (8 * r * r) (Fintype.card ι) ≤ l)
    (hA : firstDenominator (8 * r * r) l ≤ A) {Z : ℕ → (ι → Bool) → ℂ}
    (hZ : ∀ i ∈ range (l + 1), ∀ e,
      ‖Z i e - endpointSeries w X Y ε (8 * r) (8 * r * r) (A + i) e‖ ≤
        1 / 2 ^ guard P A l) :
    ‖extrapolate A l (fun i => combineEndpoints (A + i) (Z i)) -
      trueGroup w X Y ε‖ < 1 / 2 ^ (P + 4) := by
  have hAp : 0 < A := by unfold firstDenominator at hA; unfold depth at hl; omega
  have he := endpoint_extrapolation hw (zero_le_one.trans hε) hAp hZ
  have hrm := group_remainder hw hb (zero_le_one.trans hε) hl hA (8 * r) X Y
  rw [norm_sub_rev] at hrm
  have hs := simultaneous_precision hw hb hε hr hy
  let g := group w X Y ε (8 * r) (8 * r * r)
  rw [← sub_add_sub_cancel _ (extrapolate A l (fun i => g (node A i))) _,
    ← sub_add_sub_cancel (extrapolate A l (fun i => g (node A i))) (g 0) _]
  apply (norm_add_le _ _).trans_lt
  apply (add_lt_add_of_le_of_lt he ((norm_add_le _ _).trans_lt (add_lt_add hrm hs))).trans_le
  rw [pow_add (2 : ℝ) P 12, pow_add (2 : ℝ) P 6, pow_add (2 : ℝ) P 4]
  field_simp
  norm_num

end ReciprocalPrecision

section DampingAnalysis

open MeasureTheory Metric

private theorem exp_one_le_three : Real.exp 1 ≤ 3 := by
  have he := (abs_le.mp (Real.exp_bound (by norm_num : |(1 : ℝ)| ≤ 1)
    (by decide : 0 < 3))).2
  norm_num [sum_range_succ, Nat.factorial] at he
  linarith

/-- Unit-length window. -/
theorem coarse_decay (x : ℝ) :
    |trueWindow x (x - 1)| ≤ 32 * Real.exp (-π * x ^ 2 / 4) := by
  have he : Real.exp (π / 3) ≤ 32 := by
    calc
      _ ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith [Real.pi_le_four])
      _ = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      _ ≤ 3 * 3 := mul_le_mul exp_one_le_three exp_one_le_three (Real.exp_pos _).le (by norm_num)
      _ ≤ _ := by norm_num
  have h (t : ℝ) (ht : t ∈ Set.uIoc (x - 1) x) :
      ‖Real.exp (-π * t ^ 2)‖ ≤ 32 * Real.exp (-π * x ^ 2 / 4) := by
    have ht' : x - 1 ≤ t ∧ t ≤ x := by
      rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc ht) with h | h
      · exact h
      · exfalso; linarith
    have hs : x ^ 2 / 4 - 1 / 3 ≤ t ^ 2 := by
      have := pow_le_pow_left₀ (by linarith : 0 ≤ x - t) (by linarith : x - t ≤ 1) 2
      nlinarith [sq_nonneg (4 * t - x)]
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply le_trans _ (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hs Real.pi_pos.le]
  rw [trueWindow, ← Real.norm_eq_abs]
  simpa only [sub_sub_cancel, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const h

/-- Dyadic difference. The shift leaves a Gaussian with unit total mass. -/
theorem fine_decay (x : ℝ) :
    |trueWindow x (x / 2)| ≤ Real.exp (-π * x ^ 2 / 4) := by
  let g (t : ℝ) := Real.exp (-π * t ^ 2)
  let C := Real.exp (-π * x ^ 2 / 4)
  have hg : Integrable g := integrable_exp_neg_mul_sq Real.pi_pos
  have hs : Integrable (fun t => C * g (t - x / 2)) :=
    (hg.comp_sub_right (x / 2)).const_mul C
  have h (t : ℝ) (ht : t ∈ Set.uIoc (x / 2) x) : g t ≤ C * g (t - x / 2) := by
    have hp : 0 ≤ x * (t - x / 2) := by
      rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc ht) with h | h
      · exact mul_nonneg (by linarith) (by linarith)
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have hsq : x ^ 2 / 4 + (t - x / 2) ^ 2 ≤ t ^ 2 := by nlinarith
    unfold C g
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hsq Real.pi_pos.le]
  rw [trueWindow, ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
  simp_rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply (setIntegral_mono_on hg.integrableOn hs.integrableOn measurableSet_uIoc h).trans
  apply (setIntegral_le_integral hs (Eventually.of_forall
    (fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))).trans
  rw [integral_const_mul, integral_sub_right_eq_self g (x / 2)]
  unfold g C
  rw [integral_gaussian, div_self Real.pi_pos.ne', Real.sqrt_one, mul_one]

theorem window_decay {x y : ℝ} (hy : y = x - 1 ∨ y = x / 2) :
    |trueWindow x y| ≤ 32 * Real.exp (-π * x ^ 2 / 4) := by
  rcases hy with rfl | rfl
  · exact coarse_decay x
  · exact (fine_decay x).trans (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num))

def analyticDamping (x y : ℝ) (e : ℂ) : ℂ :=
  exp (-(π : ℂ) * e * (x : ℂ) ^ 2) * (trueWindow x y : ℂ)

theorem damping_analytic (x y : ℝ) (e : ℂ) : AnalyticAt ℂ (analyticDamping x y) e := by
  have ha : AnalyticAt ℂ (fun z : ℂ => -(π : ℂ) * z * (x : ℂ) ^ 2) e :=
    (analyticAt_const.mul analyticAt_id).mul analyticAt_const
  exact ha.cexp.mul analyticAt_const

theorem analyticDamping_bound {x y : ℝ} (hy : y = x - 1 ∨ y = x / 2)
    {e : ℂ} (he : -(1 / 8) < e.re) : ‖analyticDamping x y e‖ ≤ 32 := by
  rw [analyticDamping, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, mul_zero,
    sub_zero, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
    Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
  apply (mul_le_mul_of_nonneg_left (window_decay hy) (Real.exp_pos _).le).trans
  rw [mul_left_comm (Real.exp _) 32, ← Real.exp_add]
  apply mul_le_of_le_one_right (by norm_num)
  apply Real.exp_le_one_iff.mpr
  have h : 0 ≤ π * x ^ 2 * (e.re + 1 / 4) :=
    mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg _)) (by linarith)
  linarith

variable {σ ι : Type*} [Fintype ι] {w : σ → ℂ} {X Y : σ → ι → ℝ} {b : ℕ}

/-- Analytic family for the first extrapolation, after assembling the
two endpoints of every window. -/
def outer (w : σ → ℂ) (X Y : σ → ι → ℝ) (e : ℂ) : ℂ :=
  ∑' a, w a * ∏ i, analyticDamping (X a i) (Y a i) e

theorem outer_real (w : σ → ℂ) (X Y : σ → ι → ℝ) (ε : ℝ) :
    outer w X Y ε = trueGroup w X Y ε := by
  simp only [outer, analyticDamping, trueGroup, damping, Complex.ofReal_exp,
    Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]

theorem outer_zero (w : σ → ℂ) (X Y : σ → ι → ℝ) :
    outer w X Y 0 = ∑' a, w a * ∏ i, (trueWindow (X a i) (Y a i) : ℂ) := by
  simp [outer, analyticDamping]

theorem outer_disk_re {e : ℂ} (he : e ∈ closedBall 2 (2 + 1 / 16)) :
    -(1 / 8) < e.re := by
  rw [mem_closedBall, dist_eq_norm_sub] at he
  have h := (Complex.abs_re_le_norm _).trans he
  rw [Complex.sub_re, Complex.re_ofNat, abs_le] at h
  linarith

theorem outer_term_bound (w : ℂ) {x y : ι → ℝ} (hy : ∀ i, y i = x i - 1 ∨ y i = x i / 2)
    {e : ℂ} (he : -(1 / 8) < e.re) :
    ‖w * ∏ i, analyticDamping (x i) (y i) e‖ ≤ ‖w‖ * 32 ^ Fintype.card ι := by
  rw [norm_mul, norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => analyticDamping_bound (hy i) he)).trans_eq (by rw [prod_const, card_univ])

theorem outer_bound (hw : Summable fun a => ‖w a‖) (hb : ∑' a, ‖w a‖ ≤ 2 ^ b)
    (hy : ∀ a i, Y a i = X a i - 1 ∨ Y a i = X a i / 2)
    {e : ℂ} (he : e ∈ closedBall 2 (2 + 1 / 16)) :
    ‖outer w X Y e‖ ≤ (2 : ℝ) ^ (b + 5 * Fintype.card ι) := by
  have hm := hw.mul_right (32 ^ Fintype.card ι)
  have hp (a : σ) := outer_term_bound (w a) (hy a) (outer_disk_re he)
  have hs := hm.of_nonneg_of_le (fun _ => norm_nonneg _) hp
  apply (norm_tsum_le_tsum_norm hs).trans
  apply (hs.tsum_le_tsum hp hm).trans
  rw [tsum_mul_right, pow_add, pow_mul, show (2 : ℝ) ^ 5 = 32 by norm_num]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

theorem outer_analytic (hw : Summable fun a => ‖w a‖)
    (hy : ∀ a i, Y a i = X a i - 1 ∨ Y a i = X a i / 2) :
    AnalyticOnNhd ℂ (outer w X Y) (closedBall 2 (2 + 1 / 16)) := by
  let U := {e : ℂ | -(1 / 8) < e.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  let F (a : σ) (e : ℂ) := w a * ∏ i, analyticDamping (X a i) (Y a i) e
  have hd (a : σ) : DifferentiableOn ℂ (F a) U := by
    intro e _
    have ha : AnalyticAt ℂ (F a) e :=
      analyticAt_const.mul (Finset.analyticAt_fun_prod univ
        (f := fun i => analyticDamping (X a i) (Y a i))
        (fun i _ => damping_analytic _ _ e))
    exact ha.differentiableAt.differentiableWithinAt
  have h := Complex.differentiableOn_tsum_of_summable_norm
    (hw.mul_right (32 ^ Fintype.card ι)) hd hU
    (fun a _ he => outer_term_bound (w a) (hy a) he)
  exact fun _ he => h.analyticAt (hU.mem_nhds (outer_disk_re he))

end DampingAnalysis

section DampingNodes

open Polynomial Metric

variable {l i j : ℕ}

/-- The first extrapolation nodes are real and equally spaced. -/
def offset (l i : ℕ) : ℝ := 2 + (i : ℝ) / (64 * l)

def outerNode (l i : ℕ) : ℂ := offset l i

def outerWeight (l i : ℕ) := coeff (range (l + 1)) (outerNode l) 0 i

def outerExtrapolate (l : ℕ) (r : ℕ → ℂ) : ℂ :=
  ∑ i ∈ range (l + 1), outerWeight l i * r i

theorem offset_ge (l i : ℕ) : 2 ≤ offset l i :=
  le_add_of_nonneg_right (by positivity)

theorem offset_le (hl : 0 < l) (hi : i ∈ range (l + 1)) : offset l i ≤ 2 + 1 / 64 := by
  have hi' : (i : ℝ) ≤ l := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hi)
  apply add_le_add le_rfl
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem outerNode_injective (hl : 0 < l) : Function.Injective (outerNode l) := by
  intro i j h
  have hden : (64 : ℝ) * l ≠ 0 := by positivity
  rw [outerNode, outerNode, Complex.ofReal_inj, offset, offset,
    add_right_inj, div_left_inj' hden] at h
  exact_mod_cast h

theorem outerNode_ne (l i : ℕ) : 0 ≠ outerNode l i := by
  have h : 0 < offset l i := by linarith [offset_ge l i]
  exact (Complex.ofReal_ne_zero.mpr h.ne').symm

theorem outerNode_dist (hl : 0 < l) (hi : i ∈ range (l + 1)) :
    dist (outerNode l i) 2 ≤ 1 / 64 := by
  rw [outerNode, dist_eq_norm_sub, ← Complex.ofReal_ofNat, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (offset_ge l i))]
  linarith [offset_le hl hi]

theorem outerNode_mem (hl : 0 < l) (hi : i ∈ range (l + 1)) :
    outerNode l i ∈ ball 2 (2 + 1 / 16) :=
  mem_ball.mpr ((outerNode_dist hl hi).trans_lt (by norm_num))

theorem outerNode_ratio (hl : 0 < l) (hi : i ∈ range (l + 1)) {z : ℂ}
    (hz : z ∈ sphere 2 (2 + 1 / 16)) :
    ‖(0 - outerNode l i) / (z - outerNode l i)‖ ≤ 129 / 131 := by
  have ht := dist_triangle z (outerNode l i) 2
  rw [mem_sphere.mp hz, dist_eq_norm_sub z] at ht
  have hd : 2 + 1 / 16 - 1 / 64 ≤ ‖z - outerNode l i‖ := by
    linarith [outerNode_dist hl hi]
  have hn : ‖outerNode l i‖ ≤ 2 + 1 / 64 := by
    rw [outerNode, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [offset_ge l i])]
    exact offset_le hl hi
  rw [norm_div, zero_sub, norm_neg]
  exact (div_le_div₀ (by norm_num) hn (by norm_num) hd).trans (by norm_num)

theorem outer_basis_factor (hl : 0 < l) (hij : i ≠ j) :
    (Lagrange.basisDivisor (outerNode l j) (outerNode l i)).eval 0 =
      -(128 * (l : ℂ) + i) / ((j : ℂ) - i) := by
  have hden : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  have hne : (j : ℂ) - i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hij.symm)
  have hnode : outerNode l j - outerNode l i ≠ 0 :=
    sub_ne_zero.mpr (fun h => hij (outerNode_injective hl h).symm)
  rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C,
    inv_mul_eq_div, div_eq_div_iff hnode hne]
  unfold outerNode offset
  push_cast
  field_simp
  ring

theorem outerWeight_formula (hl : 0 < l) (hj : j ≤ l) :
    outerWeight l j =
      (∏ i ∈ (range (l + 1)).erase j, -(128 * (l : ℂ) + i)) /
        ((-1 : ℂ) ^ (l - j) * ((j.factorial : ℂ) * (l - j).factorial)) := by
  rw [outerWeight, coeff, Lagrange.basis, eval_prod]
  calc
    _ = ∏ i ∈ (range (l + 1)).erase j, -(128 * (l : ℂ) + i) / ((j : ℂ) - i) :=
      prod_congr rfl fun i hi => outer_basis_factor hl (mem_erase.mp hi).1
    _ = _ := by rw [prod_div_distrib, gaps hj]

theorem outerWeight_bound (hl : 0 < l) (hj : j ≤ l) :
    ‖outerWeight l j‖ ≤ (129 * (l : ℝ)) ^ l / l.factorial * l.choose j := by
  have hfac : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos l).ne'
  have hm : ‖∏ i ∈ (range (l + 1)).erase j, -(128 * (l : ℂ) + i)‖ ≤
      (129 * (l : ℝ)) ^ l := by
    rw [norm_prod]
    calc
      _ ≤ ∏ _i ∈ (range (l + 1)).erase j, 129 * (l : ℝ) := by
        refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i hi => ?_
        have hi' : (i : ℝ) ≤ l := by
          exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp (mem_erase.mp hi).2)
        rw [norm_neg]
        apply (norm_add_le _ _).trans
        rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast,
          show ‖(128 : ℂ)‖ = (128 : ℝ) by norm_num]
        linarith
      _ = _ := by
        rw [prod_const, card_erase_of_mem (mem_range.mpr (by omega)), card_range,
          Nat.add_sub_cancel]
  rw [outerWeight_formula hl hj, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, Nat.cast_choose ℝ hj]
  apply (div_le_div_of_nonneg_right hm (by positivity)).trans
  rw [← mul_div_assoc, div_mul_cancel₀ _ hfac]

theorem outerWeight_mass (hl : 0 < l) :
    (∑ j ∈ range (l + 1), ‖outerWeight l j‖) ≤ (2 : ℝ) ^ (10 * l) := by
  calc
    _ ≤ ∑ j ∈ range (l + 1), (129 * (l : ℝ)) ^ l / l.factorial * l.choose j :=
      sum_le_sum fun _ hj => outerWeight_bound hl (Nat.lt_succ_iff.mp (mem_range.mp hj))
    _ = (258 * (l : ℝ)) ^ l / l.factorial := by
      rw [← mul_sum, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat,
        div_mul_eq_mul_div, ← mul_pow]
      congr 2
      ring
    _ ≤ (258 : ℝ) ^ l * Real.exp l := by
      rw [mul_pow, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ (by positivity) l)
        (by positivity)
    _ ≤ _ := by
      rw [show Real.exp (l : ℝ) = Real.exp 1 ^ l by rw [← Real.exp_nat_mul, mul_one],
        ← mul_pow, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [exp_one_le_three]) _

theorem outerWeight_error {f g : ℕ → ℂ} {δ : ℝ} (hl : 0 < l) (hδ : 0 ≤ δ)
    (he : ∀ i ∈ range (l + 1), ‖f i - g i‖ ≤ δ) :
    ‖outerExtrapolate l f - outerExtrapolate l g‖ ≤ (2 : ℝ) ^ (10 * l) * δ := by
  unfold outerExtrapolate
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    _ ≤ ∑ i ∈ range (l + 1), ‖outerWeight l i‖ * δ := by
      refine norm_sum_le_of_le _ fun i hi => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (he i hi) (norm_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (outerWeight_mass hl) hδ

theorem outer_remainder {f : ℂ → ℂ} {B : ℝ} (hl : 0 < l)
    (hf : AnalyticOnNhd ℂ f (closedBall 2 (2 + 1 / 16)))
    (hB : ∀ z ∈ closedBall 2 (2 + 1 / 16), ‖f z‖ ≤ B) :
    ‖f 0 - outerExtrapolate l (fun i => f (outerNode l i))‖ ≤
      33 * B * (129 / 131 : ℝ) ^ (l + 1) := by
  have hx : (0 : ℂ) ∈ ball 2 (2 + 1 / 16) := by rw [mem_ball, dist_zero_left]; norm_num
  have h := cauchy_error (s := range (l + 1)) (v := outerNode l)
    ⟨0, mem_range.mpr (by omega)⟩ (outerNode_injective hl).injOn
    (fun _ hi => outerNode_mem hl hi) hx (fun _ _ => outerNode_ne _ _)
    hf.differentiableOn (fun z hz => hB z (sphere_subset_closedBall hz))
    (fun _ hz _ hi => outerNode_ratio hl hi hz)
  rw [dist_zero_left, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num,
    show ((2 + 1 / 16 : ℝ) / (2 + 1 / 16 - 2)) = 33 by norm_num, card_range] at h
  exact h

theorem outer_budget {c Λ : ℕ} (hΛ : c + 32 ≤ Λ) (hl : 1024 * Λ ≤ l) :
    33 * (2 : ℝ) ^ c * (129 / 131) ^ (l + 1) < 1 / 2 ^ (10 * Λ) := by
  have hr : (129 / 131 : ℝ) ^ 64 ≤ 1 / 2 := by norm_num
  have hpow : (129 / 131 : ℝ) ^ (l + 1) ≤ (1 / 2) ^ (16 * Λ) := by
    apply (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 129 / 131) (by norm_num)
      (show 64 * (16 * Λ) ≤ l + 1 by omega)).trans
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hr _
  apply (mul_le_mul (mul_le_mul_of_nonneg_right
    (by norm_num : (33 : ℝ) ≤ 2 ^ 6) (by positivity)) hpow (by positivity) (by positivity)).trans_lt
  rw [← pow_add, div_pow, one_pow, ← mul_div_assoc, mul_one,
    div_lt_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_lt_pow_right₀ (by norm_num) (by omega)

end DampingNodes

section DoubleExtrapolation

variable {σ ι : Type*} [Fintype ι] {w : σ → ℂ} {X Y : σ → ι → ℝ}
variable {Λ b l₀ l₁ r A : ℕ}

theorem first_extrapolation (hw : Summable fun a => ‖w a‖) (hb : ∑' a, ‖w a‖ ≤ 2 ^ b)
    (hy : ∀ a i, Y a i = X a i - 1 ∨ Y a i = X a i / 2)
    (hΛ : b + 5 * Fintype.card ι + 32 ≤ Λ) (hl₀ : 1024 * Λ ≤ l₀)
    {Z : ℕ → ℂ}
    (hZ : ∀ j ∈ range (l₀ + 1), ‖Z j - trueGroup w X Y (offset l₀ j)‖ ≤ 1 / 2 ^ (16 * l₀)) :
    ‖outerExtrapolate l₀ Z - outer w X Y 0‖ <
      1 / 2 ^ (10 * Λ) + 1 / 2 ^ (6 * l₀) := by
  have hlp : 0 < l₀ := by omega
  have hrem := (outer_remainder hlp (outer_analytic hw hy)
    (fun _ he => outer_bound hw hb hy he)).trans_lt (outer_budget hΛ hl₀)
  have hn : ‖outerExtrapolate l₀ Z -
      outerExtrapolate l₀ (fun j => outer w X Y (outerNode l₀ j))‖ ≤ 1 / 2 ^ (6 * l₀) := by
    have he (j : ℕ) (hj : j ∈ range (l₀ + 1)) :
        ‖Z j - outer w X Y (outerNode l₀ j)‖ ≤ 1 / 2 ^ (16 * l₀) := by
      rw [outerNode, outer_real]
      exact hZ j hj
    apply (outerWeight_error hlp (by positivity) he).trans
    rw [show 16 * l₀ = 10 * l₀ + 6 * l₀ by omega, pow_add (2 : ℝ),
      ← mul_div_assoc, mul_one, div_mul_eq_div_div, div_self (by positivity)]
  rw [norm_sub_rev] at hrem
  rw [← sub_add_sub_cancel _ (outerExtrapolate l₀ (fun i => outer w X Y (outerNode l₀ i))) _,
    add_comm (1 / (2 : ℝ) ^ (10 * Λ))]
  exact (norm_add_le _ _).trans_lt (add_lt_add_of_le_of_lt hn hrem)

variable [DecidableEq ι]

/-- Z has only the two common node indices and a vector of endpoint
choices. Its entries are numerical evaluations of endpointSeries. -/
def doubleExtrapolate (l₀ l₁ A : ℕ) (Z : ℕ → ℕ → (ι → Bool) → ℂ) : ℂ :=
  outerExtrapolate l₀ (fun j => extrapolate A l₁
    (fun i => combineEndpoints (A + i) (Z j i)))

def Samples (w : σ → ℂ) (X Y : σ → ι → ℝ) (r l₀ l₁ A : ℕ)
    (Z : ℕ → ℕ → (ι → Bool) → ℂ) : Prop :=
  ∀ j ∈ range (l₀ + 1), ∀ i ∈ range (l₁ + 1), ∀ e,
    ‖Z j i e - endpointSeries w X Y (offset l₀ j) (8 * r) (8 * r * r) (A + i) e‖ ≤
      1 / 2 ^ guard (16 * l₀) A l₁

/-- Full error at one choice of scales and signs. No approximation of
the extrapolation weights is charged since the linear combinations here
are exact. -/
theorem double_error (hw : Summable fun a => ‖w a‖) (hb : ∑' a, ‖w a‖ ≤ 2 ^ b)
    (hy : ∀ a i, Y a i = X a i - 1 ∨ Y a i = X a i / 2)
    (hΛ : b + 5 * Fintype.card ι + 32 ≤ Λ) (hl₀ : 1024 * Λ ≤ l₀)
    (hr : 16 * l₀ + b + 20 * Fintype.card ι + 32 ≤ r)
    (hl₁ : depth (16 * l₀) b (8 * r * r) (Fintype.card ι) ≤ l₁)
    (hA : firstDenominator (8 * r * r) l₁ ≤ A)
    {Z : ℕ → ℕ → (ι → Bool) → ℂ} (hZ : Samples w X Y r l₀ l₁ A Z) :
    ‖doubleExtrapolate l₀ l₁ A Z -
      ∑' a, w a * ∏ i, (trueWindow (X a i) (Y a i) : ℂ)‖ <
      1 / 2 ^ (10 * Λ) + 1 / 2 ^ (6 * l₀) := by
  rw [← outer_zero]
  unfold doubleExtrapolate
  apply first_extrapolation hw hb hy hΛ hl₀
  intro j hj
  have hε : 1 ≤ offset l₀ j := by linarith [offset_ge l₀ j]
  apply (recovered_group hw hb hε hr hy hl₁ hA (hZ j hj)).le.trans
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

end DoubleExtrapolation

section IntegerWindows

open MeasureTheory

def gaussian (x : ℝ) := Real.exp (-π * x ^ 2)

def cdf (x : ℝ) := ∫ v in Set.Iic x, gaussian v

def tail (x : ℝ) := ∫ v in Set.Ioi x, gaussian v

theorem gaussian_integrable : Integrable gaussian := integrable_exp_neg_mul_sq Real.pi_pos

theorem cdf_difference (x y : ℝ) : trueWindow x y = cdf x - cdf y :=
  (intervalIntegral.integral_Iic_sub_Iic
    gaussian_integrable.integrableOn gaussian_integrable.integrableOn).symm

theorem cdf_tail (x : ℝ) : cdf x + tail x = 1 := by
  have h := integral_add_compl (measurableSet_Iic (a := x)) gaussian_integrable
  rw [Set.compl_Iic] at h
  exact h.trans (by unfold gaussian; rw [integral_gaussian, div_self Real.pi_pos.ne', Real.sqrt_one])

theorem cdf_neg (x : ℝ) : cdf (-x) = tail x := by
  have he : (fun t => (Set.Iic (-x)).indicator gaussian (-t)) =
      (Set.Ici x).indicator gaussian := by
    funext t
    simp only [Set.indicator_apply, Set.mem_Iic, Set.mem_Ici, neg_le_neg_iff,
      gaussian, neg_sq]
  rw [cdf, ← integral_indicator measurableSet_Iic, ← integral_neg_eq_self _ volume, he,
    integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  rfl

theorem tail_shift (x : ℝ) :
    tail x = ∫ t in Set.Ioi 0, gaussian (t + x) := by
  have he : (fun t => (Set.Ioi x).indicator gaussian (t + x)) =
      (Set.Ioi 0).indicator (fun t => gaussian (t + x)) := by
    funext t
    simp only [Set.indicator_apply, Set.mem_Ioi, lt_add_iff_pos_left]
  rw [tail, ← integral_indicator measurableSet_Ioi, ← integral_add_right_eq_self _ x, he,
    integral_indicator measurableSet_Ioi]

theorem tail_nonneg (x : ℝ) : 0 ≤ tail x :=
  integral_nonneg fun _ => (Real.exp_pos _).le

theorem tail_decay {x : ℝ} (hx : 0 ≤ x) : tail x ≤ gaussian x / 2 := by
  rw [tail_shift]
  have h (t : ℝ) (ht : t ∈ Set.Ioi (0 : ℝ)) : gaussian (t + x) ≤ gaussian x * gaussian t := by
    unfold gaussian
    rw [← Real.exp_add, Real.exp_le_exp]
    have htx := mul_nonneg (Set.mem_Ioi.mp ht).le hx
    linarith [mul_nonneg Real.pi_pos.le htx]
  apply (setIntegral_mono_on (gaussian_integrable.comp_add_right x).integrableOn
    (gaussian_integrable.const_mul (gaussian x)).integrableOn measurableSet_Ioi h).trans
  rw [integral_const_mul]
  have hi : (∫ t in Set.Ioi (0 : ℝ), gaussian t) = 1 / 2 := by
    unfold gaussian
    rw [integral_gaussian_Ioi, div_self Real.pi_pos.ne', Real.sqrt_one]
  rw [hi]
  exact le_of_eq (by ring)

theorem tail_uniform {x A : ℝ} (hA : 0 ≤ A) (hx : A ≤ x) :
    tail x ≤ gaussian A / 2 := by
  apply (tail_decay (hA.trans hx)).trans
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (pow_le_pow_left₀ hA hx 2) (neg_nonpos.mpr Real.pi_pos.le))

/-- q is the integer value of a coordinate. The first endpoint is
a-1/2, so q-a+1/2 never vanishes. -/
def coordinate (q a : ℤ) (L : ℕ) : ℝ := ((q : ℝ) - a + 1 / 2) / L

def hit (q a : ℤ) (L : ℕ) : ℝ :=
  if a ≤ q ∧ q < a + L then 1 else 0

def smoothed (q a : ℤ) (L J : ℕ) : ℝ :=
  trueWindow (2 ^ J * coordinate q a L) (2 ^ J * (coordinate q a L - 1))

variable {L J T A : ℕ}

theorem shift_coordinate (q a : ℤ) (hL : 0 < L) :
    coordinate q (a + L) L = coordinate q a L - 1 := by
  unfold coordinate
  push_cast
  field_simp
  ring

theorem half_integer_gap (q a : ℤ) (hL : 0 < L) (hJ : 2 * A * L ≤ 2 ^ J) :
    |cdf (2 ^ J * coordinate q a L) - (if a ≤ q then 1 else 0)| ≤ gaussian A / 2 := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hJ' : 2 * (A : ℝ) * L ≤ 2 ^ J := by exact_mod_cast hJ
  let y := 2 ^ J * coordinate q a L
  by_cases hq : a ≤ q
  · have hq' : (a : ℝ) ≤ q := by exact_mod_cast hq
    have hy : (A : ℝ) ≤ y := by
      unfold y coordinate
      rw [← mul_div_assoc, le_div_iff₀ hL']
      linarith [mul_le_mul_of_nonneg_left hq' (by positivity : 0 ≤ (2 : ℝ) ^ J)]
    rw [if_pos hq, show cdf y - 1 = -tail y by linarith [cdf_tail y],
      abs_neg, abs_of_nonneg (tail_nonneg _)]
    exact tail_uniform (by positivity) hy
  · have hq' : (q : ℝ) + 1 ≤ a := by exact_mod_cast (show q + 1 ≤ a by omega)
    have hy : (A : ℝ) ≤ -y := by
      unfold y coordinate
      rw [← mul_div_assoc, ← neg_div, le_div_iff₀ hL']
      linarith [mul_le_mul_of_nonneg_left hq' (by positivity : 0 ≤ (2 : ℝ) ^ J)]
    rw [if_neg hq, sub_zero, show cdf y = tail (-y) by simpa only [neg_neg] using cdf_neg (-y),
      abs_of_nonneg (tail_nonneg _)]
    exact tail_uniform (by positivity) hy

theorem smoothed_gap (q a : ℤ) (hL : 0 < L) (hJ : 2 * A * L ≤ 2 ^ J) :
    |smoothed q a L J - hit q a L| ≤ gaussian A := by
  have h₁ := half_integer_gap q a hL hJ
  have h₂ := half_integer_gap q (a + L) hL hJ
  have hi : hit q a L =
      (if a ≤ q then (1 : ℝ) else 0) - (if a + L ≤ q then 1 else 0) := by
    unfold hit
    split_ifs <;> norm_num <;> omega
  rw [smoothed, ← shift_coordinate q a hL, cdf_difference, hi, sub_sub_sub_comm]
  exact (abs_sub _ _).trans (by linarith)

theorem smoothing_precision (q a : ℤ) (hL : 0 < L) (hJ : 2 * A * L ≤ 2 ^ J)
    (hA : 4 * T ≤ A ^ 2) :
    |smoothed q a L J - hit q a L| ≤ 1 / 2 ^ (4 * T) := by
  apply (smoothed_gap q a hL hJ).trans
  rw [gaussian, neg_mul, Real.exp_neg, one_div]
  apply inv_anti₀ (by positivity)
  have h₂ : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  apply (pow_le_pow_left₀ (by norm_num) h₂ (4 * T)).trans
  rw [← Real.exp_nat_mul, mul_one, Real.exp_le_exp]
  exact (show ((4 * T : ℕ) : ℝ) ≤ (A : ℝ) ^ 2 by exact_mod_cast hA).trans
    (le_mul_of_one_le_left (sq_nonneg _) (by linarith [Real.two_le_pi]))

end IntegerWindows

section ScaleExpansion

/-- One coarse choice and two signed endpoint choices per finer level. -/
abbrev Choice (J : ℕ) := Option (Fin J × Bool)

theorem choice_card (J : ℕ) : Fintype.card (Choice J) = 1 + 2 * J := by
  unfold Choice
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

def level (x : ℝ) (j : ℕ) : ℝ :=
  trueWindow (2 ^ j * x) (2 ^ j * (x - 1))

def leftEnd {J : ℕ} (x : ℝ) : Choice J → ℝ
  | none => x
  | some (j, b) => 2 ^ (j.val + 1) * (if b then x - 1 else x)

def rightEnd {J : ℕ} (x : ℝ) (m : Choice J) : ℝ :=
  if m.isSome then leftEnd x m / 2 else leftEnd x m - 1

def choiceSign {J : ℕ} : Choice J → ℝ
  | none => 1
  | some (_, b) => if b then -1 else 1

theorem endpoints {J : ℕ} (x : ℝ) (m : Choice J) :
    rightEnd x m = leftEnd x m - 1 ∨ rightEnd x m = leftEnd x m / 2 := by
  unfold rightEnd
  split_ifs <;> simp

theorem choice_norm {J : ℕ} (m : Choice J) : ‖(choiceSign m : ℂ)‖ = 1 := by
  rcases m with _ | ⟨i, b⟩
  · simp [choiceSign]
  · cases b <;> simp [choiceSign]

theorem scale_step (x : ℝ) {J : ℕ} (j : Fin J) :
    (∑ b : Bool, choiceSign (some (j, b)) *
      trueWindow (leftEnd x (some (j, b))) (rightEnd x (some (j, b)))) =
      level x (j.val + 1) - level x j.val := by
  simp only [Fintype.sum_bool, choiceSign, leftEnd, rightEnd, Option.isSome_some,
    Bool.false_eq_true, if_false, if_true, level, cdf_difference]
  rw [show (2 : ℝ) ^ (j.val + 1) * (x - 1) / 2 = 2 ^ j.val * (x - 1) by rw [pow_succ]; ring,
    show (2 : ℝ) ^ (j.val + 1) * x / 2 = 2 ^ j.val * x by rw [pow_succ]; ring]
  ring

theorem scale_identity (x : ℝ) (J : ℕ) :
    (∑ m : Choice J, choiceSign m * trueWindow (leftEnd x m) (rightEnd x m)) = level x J := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp_rw [scale_step]
  rw [Fin.sum_univ_eq_sum_range (fun j => level x (j + 1) - level x j), sum_range_sub]
  simp [choiceSign, leftEnd, rightEnd, level]

variable {σ ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Choices (J : ι → ℕ) := (i : ι) → Choice (J i)

theorem choices_card (J : ι → ℕ) :
    Fintype.card (Choices J) = ∏ i, (1 + 2 * J i) := by
  unfold Choices
  rw [Fintype.card_pi]
  exact prod_congr rfl fun i _ => choice_card (J i)

def signedWeight {J : ι → ℕ} (w : σ → ℂ) (m : Choices J) (a : σ) : ℂ :=
  w a * ∏ i, (choiceSign (m i) : ℂ)

def selectedX {J : ι → ℕ} (X : σ → ι → ℝ) (m : Choices J) (a : σ) (i : ι) : ℝ :=
  leftEnd (X a i) (m i)

def selectedY {J : ι → ℕ} (X : σ → ι → ℝ) (m : Choices J) (a : σ) (i : ι) : ℝ :=
  rightEnd (X a i) (m i)

omit [DecidableEq ι] in
theorem signedWeight_norm {J : ι → ℕ} (w : σ → ℂ) (m : Choices J) (a : σ) :
    ‖signedWeight w m a‖ = ‖w a‖ := by
  simp only [signedWeight, norm_mul, norm_prod, choice_norm, prod_const_one, mul_one]

theorem expand_point (J : ι → ℕ) (w : σ → ℂ) (X : σ → ι → ℝ) (a : σ) :
    w a * (∏ i, (level (X a i) (J i) : ℂ)) =
      ∑ m : Choices J, signedWeight w m a *
        ∏ i, (trueWindow (selectedX X m a i) (selectedY X m a i) : ℂ) := by
  have hi (i : ι) : (level (X a i) (J i) : ℂ) =
      ∑ c : Choice (J i), (choiceSign c : ℂ) *
        (trueWindow (leftEnd (X a i) c) (rightEnd (X a i) c) : ℂ) := by
    rw [← scale_identity, Complex.ofReal_sum]
    exact sum_congr rfl fun c _ => Complex.ofReal_mul _ _
  simp_rw [hi]
  rw [Fintype.prod_sum, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [prod_mul_distrib, ← mul_assoc]
  rfl

theorem expand_scales (J : ι → ℕ) {w : σ → ℂ} (hw : Summable fun a => ‖w a‖)
    (X : σ → ι → ℝ) :
    (∑' a, w a * ∏ i, (level (X a i) (J i) : ℂ)) =
      ∑ m : Choices J, ∑' a, signedWeight w m a *
        ∏ i, (trueWindow (selectedX X m a i) (selectedY X m a i) : ℂ) := by
  simp_rw [expand_point J w X]
  apply HasSum.tsum_eq
  refine hasSum_sum fun m _ => Summable.hasSum ?_
  refine Summable.of_norm_bounded hw fun a => ?_
  rw [norm_mul, signedWeight_norm, norm_prod]
  apply mul_le_of_le_one_right (norm_nonneg _)
  refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact trueWindow_bound _ _

end ScaleExpansion

section SmoothingError

variable {σ ι : Type*}

theorem unit_product_error {s : Finset ι} {f g : ι → ℂ} {δ : ℝ}
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1)
    (he : ∀ i ∈ s, ‖f i - g i‖ ≤ δ) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ (s.card : ℝ) * δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have ih' := ih (fun j hj => hf j (mem_insert_of_mem hj))
      (fun j hj => hg j (mem_insert_of_mem hj)) (fun j hj => he j (mem_insert_of_mem hj))
    have hprod : ‖∏ j ∈ s, g j‖ ≤ 1 := by
      rw [norm_prod]
      exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j hj => hg j (mem_insert_of_mem hj))
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi,
      show f i * (∏ j ∈ s, f j) - g i * (∏ j ∈ s, g j) =
        f i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j) +
          (f i - g i) * (∏ j ∈ s, g j) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add
      ((mul_le_of_le_one_left (norm_nonneg _) (hf i (mem_insert_self _ _))).trans ih')
      ((mul_le_of_le_one_right (norm_nonneg _) hprod).trans (he i (mem_insert_self _ _)))

variable [Fintype ι] {w : σ → ℂ} {b T A : ℕ}
  {p : σ → ι → ℤ} {a : ι → ℤ} {L J : ι → ℕ}

def exactSum (w : σ → ℂ) (p : σ → ι → ℤ) (a : ι → ℤ) (L : ι → ℕ) : ℂ :=
  ∑' z, w z * ∏ i, (hit (p z i) (a i) (L i) : ℂ)

def smoothSum (w : σ → ℂ) (p : σ → ι → ℤ) (a : ι → ℤ) (L J : ι → ℕ) : ℂ :=
  ∑' z, w z * ∏ i, (smoothed (p z i) (a i) (L i) (J i) : ℂ)

theorem norm_hit (q a : ℤ) (L : ℕ) : ‖(hit q a L : ℂ)‖ ≤ 1 := by
  unfold hit
  split_ifs <;> simp

theorem norm_smoothed (q a : ℤ) (L J : ℕ) : ‖(smoothed q a L J : ℂ)‖ ≤ 1 := by
  rw [smoothed, Complex.norm_real, Real.norm_eq_abs]
  exact trueWindow_bound _ _

theorem weighted_summable (hw : Summable fun z => ‖w z‖)
    {f : σ → ι → ℂ} (hf : ∀ z i, ‖f z i‖ ≤ 1) :
    Summable fun z => w z * ∏ i, f z i := by
  refine Summable.of_norm_bounded hw fun z => ?_
  rw [norm_mul, norm_prod]
  exact mul_le_of_le_one_right (norm_nonneg _) (prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun i _ => hf z i))

theorem smoothing_error (hw : Summable fun z => ‖w z‖) (hb : ∑' z, ‖w z‖ ≤ 2 ^ b)
    (p : σ → ι → ℤ) (a : ι → ℤ) (hL : ∀ i, 0 < L i)
    (hJ : ∀ i, 2 * A * L i ≤ 2 ^ J i) (hA : 4 * T ≤ A ^ 2) :
    ‖smoothSum w p a L J - exactSum w p a L‖ ≤
      2 ^ b * (Fintype.card ι * ((1 : ℝ) / 2 ^ (4 * T))) := by
  let f (z : σ) (i : ι) : ℂ := smoothed (p z i) (a i) (L i) (J i)
  let g (z : σ) (i : ι) : ℂ := hit (p z i) (a i) (L i)
  have hf (z : σ) (i : ι) : ‖f z i‖ ≤ 1 := norm_smoothed _ _ _ _
  have hg (z : σ) (i : ι) : ‖g z i‖ ≤ 1 := norm_hit _ _ _
  let C : ℝ := Fintype.card ι * ((1 : ℝ) / 2 ^ (4 * T))
  have he (z : σ) : ‖w z * (∏ i, f z i) - w z * (∏ i, g z i)‖ ≤ ‖w z‖ * C := by
    rw [← mul_sub, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hstep (i : ι) : ‖f z i - g z i‖ ≤ 1 / 2 ^ (4 * T) := by
      unfold f g
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact smoothing_precision _ _ (hL i) (hJ i) hA
    simpa only [card_univ] using unit_product_error (s := univ) (f := f z) (g := g z)
      (fun i _ => hf z i) (fun i _ => hg z i) (fun i _ => hstep i)
  have hm := hw.mul_right C
  have hs := hm.of_nonneg_of_le (fun _ => norm_nonneg _) he
  change ‖(∑' z, w z * ∏ i, f z i) - ∑' z, w z * ∏ i, g z i‖ ≤ _
  rw [← (weighted_summable hw hf).tsum_sub (weighted_summable hw hg)]
  apply (norm_tsum_le_tsum_norm hs).trans
  apply (hs.tsum_le_tsum he hm).trans
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right hb (by unfold C; positivity)

end SmoothingError

section AllWindows

variable {σ ι : Type*} [Fintype ι] [DecidableEq ι] {w : σ → ℂ} {b T Λ l₀ l₁ r A₀ A : ℕ}
variable {p : σ → ι → ℤ} {a : ι → ℤ} {L J : ι → ℕ}

/-- The only numerical inputs are the endpoint sums of the short boxes.
The outer variable z can range over an arbitrary index type σ. -/
def Accurate (w : σ → ℂ) (p : σ → ι → ℤ) (a : ι → ℤ) (L J : ι → ℕ)
    (r l₀ l₁ A : ℕ) (Z : Choices J → ℕ → ℕ → (ι → Bool) → ℂ) : Prop :=
  let X := fun z i => coordinate (p z i) (a i) (L i)
  ∀ m : Choices J, Samples (signedWeight w m) (selectedX X m) (selectedY X m)
    r l₀ l₁ A (Z m)

def assembled {J : ι → ℕ} (l₀ l₁ A : ℕ) (Z : Choices J → ℕ → ℕ → (ι → Bool) → ℂ) : ℂ :=
  ∑ m, doubleExtrapolate l₀ l₁ A (Z m)

theorem all_scales_error
    (hw : Summable fun z => ‖w z‖) (hb : ∑' z, ‖w z‖ ≤ 2 ^ b)
    (hΛ : b + 5 * Fintype.card ι + 32 ≤ Λ) (hl₀ : 1024 * Λ ≤ l₀)
    (hr : 16 * l₀ + b + 20 * Fintype.card ι + 32 ≤ r)
    (hl₁ : depth (16 * l₀) b (8 * r * r) (Fintype.card ι) ≤ l₁)
    (hA : firstDenominator (8 * r * r) l₁ ≤ A)
    {Z : Choices J → ℕ → ℕ → (ι → Bool) → ℂ} (hZ : Accurate w p a L J r l₀ l₁ A Z) :
    ‖assembled l₀ l₁ A Z - smoothSum w p a L J‖ ≤
      Fintype.card (Choices J) * ((1 : ℝ) / 2 ^ (10 * Λ) + 1 / 2 ^ (6 * l₀)) := by
  let X := fun z i => coordinate (p z i) (a i) (L i)
  have hs : smoothSum w p a L J =
      ∑ m : Choices J, ∑' z, signedWeight w m z *
        ∏ i, (trueWindow (selectedX X m z i) (selectedY X m z i) : ℂ) :=
    expand_scales J hw X
  rw [hs, assembled, ← sum_sub_distrib]
  calc
    _ ≤ ∑ _m : Choices J, ((1 : ℝ) / 2 ^ (10 * Λ) + 1 / 2 ^ (6 * l₀)) := by
      refine norm_sum_le_of_le _ fun m _ => ?_
      have hwm : Summable (fun z => ‖signedWeight w m z‖) := by
        simpa only [signedWeight_norm] using hw
      have hbm : (∑' z, ‖signedWeight w m z‖) ≤ 2 ^ b := by
        simpa only [signedWeight_norm] using hb
      exact (double_error hwm hbm (fun z i => endpoints (X z i) (m i))
        hΛ hl₀ hr hl₁ hA (hZ m)).le
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

private theorem error_budget {C : ℝ} {k n m : ℕ} (hC : C ≤ 2 ^ k) (hn : k + m ≤ n) :
    C * (1 / 2 ^ n) ≤ 1 / 2 ^ m := by
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  apply (mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ (2 : ℝ) ^ m)).trans
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) hn

/-- Total absolute error for the window sum, including an independent
final rounding allowance. The estimates are valid for noninjective,
correlated and constant integer-valued coordinate maps. -/
theorem windows_error
    (hw : Summable fun z => ‖w z‖) (hb : ∑' z, ‖w z‖ ≤ 2 ^ b)
    (hL : ∀ i, 0 < L i) (hT : M + b + Fintype.card ι + 32 ≤ T)
    (hA₀ : 4 * T ≤ A₀ ^ 2) (hJ : ∀ i, 2 * A₀ * L i ≤ 2 ^ J i)
    (hΛ : M + b + 5 * Fintype.card ι + Nat.clog 2 (Fintype.card (Choices J)) + 32 ≤ Λ)
    (hl₀ : 1024 * Λ ≤ l₀) (hr : 16 * l₀ + b + 20 * Fintype.card ι + 32 ≤ r)
    (hl₁ : depth (16 * l₀) b (8 * r * r) (Fintype.card ι) ≤ l₁)
    (hA : firstDenominator (8 * r * r) l₁ ≤ A)
    {Z : Choices J → ℕ → ℕ → (ι → Bool) → ℂ} (hZ : Accurate w p a L J r l₀ l₁ A Z)
    {result : ℂ} (hround : ‖result - assembled l₀ l₁ A Z‖ ≤ 1 / 2 ^ (M + 2)) :
    ‖result - exactSum w p a L‖ < 1 / 2 ^ M := by
  have h₁ := smoothing_error hw hb p a hL hJ hA₀
  have h₂ := all_scales_error hw hb
    (by omega : b + 5 * Fintype.card ι + 32 ≤ Λ) hl₀ hr hl₁ hA hZ
  have hc : (Fintype.card ι : ℝ) ≤ 2 ^ Fintype.card ι := by exact_mod_cast Nat.lt_two_pow_self.le
  have hbc : (2 : ℝ) ^ b * Fintype.card ι ≤ 2 ^ (b + Fintype.card ι) := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  have hg : (Fintype.card (Choices J) : ℝ) ≤ 2 ^ Nat.clog 2 (Fintype.card (Choices J)) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card (Choices J))
  rw [← mul_assoc] at h₁
  have h₁' := h₁.trans (error_budget (m := M + 3) hbc (by omega))
  rw [mul_add] at h₂
  have h₂' := h₂.trans (add_le_add (error_budget (m := M + 3) hg (by omega))
    (error_budget (m := M + 3) hg (by omega)))
  rw [← sub_add_sub_cancel _ (assembled l₀ l₁ A Z) _,
    ← sub_add_sub_cancel (assembled l₀ l₁ A Z) (smoothSum w p a L J) _]
  apply (norm_add_le _ _).trans_lt
  apply (add_le_add hround ((norm_add_le _ _).trans (add_le_add h₂' h₁'))).trans_lt
  rw [pow_add (2 : ℝ) M 2, pow_add (2 : ℝ) M 3]
  field_simp
  norm_num

/-- Least power of two whose square is at least 4T. -/
def cutoff (T : ℕ) : ℕ := 2 ^ ((Nat.clog 2 (4 * T) + 1) / 2)

theorem cutoff_bound (T : ℕ) : 4 * T ≤ cutoff T ^ 2 := by
  rw [cutoff, ← pow_mul, ← Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  omega

theorem cutoff_minimal {n : ℕ} (h : 4 * T ≤ (2 ^ n) ^ 2) : cutoff T ≤ 2 ^ n := by
  rw [← pow_mul, ← Nat.clog_le_iff_le_pow (by decide : 1 < 2)] at h
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)

def levels (T : ℕ) (L : ι → ℕ) (i : ι) := Nat.clog 2 (2 * cutoff T * L i)

omit [Fintype ι] [DecidableEq ι] in
theorem levels_cover (T : ℕ) (L : ι → ℕ) (i : ι) : 2 * cutoff T * L i ≤ 2 ^ levels T L i :=
  Nat.le_pow_clog (by decide : 1 < 2) _

/-- Fixed parameters from the two extrapolations. This specialization
leaves just the outer mass bound, the endpoint-series accuracy and the
final rounding hypothesis to a numerical implementation. -/
theorem prescribed_windows (M b : ℕ) (w : σ → ℂ) (p : σ → ι → ℤ) (a : ι → ℤ) (L : ι → ℕ)
    (hw : Summable fun z => ‖w z‖) (hb : ∑' z, ‖w z‖ ≤ 2 ^ b) (hL : ∀ i, 0 < L i) :
    let d := Fintype.card ι
    let T := M + b + d + 32
    let J := levels T L
    let Λ := M + b + 5 * d + Nat.clog 2 (Fintype.card (Choices J)) + 32
    let l₀ := 1024 * Λ
    let r := 16 * l₀ + b + 20 * d + 32
    let l₁ := depth (16 * l₀) b (8 * r * r) d
    let A := firstDenominator (8 * r * r) l₁
    ∀ (Z : Choices J → ℕ → ℕ → (ι → Bool) → ℂ), Accurate w p a L J r l₀ l₁ A Z →
      ∀ result, ‖result - assembled l₀ l₁ A Z‖ ≤ 1 / 2 ^ (M + 2) →
        ‖result - exactSum w p a L‖ < 1 / 2 ^ M := by
  intro d T J Λ l₀ r l₁ A Z hZ result hround
  exact windows_error hw hb hL (T := T) le_rfl (cutoff_bound T) (levels_cover T L)
    (Λ := Λ) le_rfl le_rfl le_rfl le_rfl le_rfl hZ hround

end AllWindows

section GaussianForm

variable {σ ι : Type*}

/-- Original Gaussian times a unit complex phase. -/
def packet (g q : ℝ) : ℂ :=
  (Real.exp (-π * g) : ℂ) * exp (2 * π * I * (q : ℂ))

theorem packet_norm (g q : ℝ) : ‖packet g q‖ = Real.exp (-π * g) := by
  rw [packet, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  simp [Complex.mul_re, Complex.mul_im]

theorem packet_add (g q g' q' : ℝ) :
    packet g q * packet g' q' = packet (g + g') (q + q') := by
  unfold packet
  rw [mul_mul_mul_comm, ← Complex.ofReal_mul, ← Real.exp_add, ← Complex.exp_add,
    Complex.ofReal_add, mul_add, mul_add]

theorem packet_product (s : Finset ι) (g q : ι → ℝ) :
    ∏ i ∈ s, packet (g i) (q i) = packet (∑ i ∈ s, g i) (∑ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [packet]
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, sum_insert hi, ih, packet_add]

def penalty (ε D x : ℝ) (j : ℤ) : ℝ :=
  ε * x ^ 2 + ((2 * j + 1 : ℤ) : ℝ) ^ 2 / (4 * D ^ 2)

def mixed (D x y : ℝ) (M : ℕ) (b : Bool) (j : ℤ) (k : ℕ) : ℝ :=
  ((2 * j + 1 : ℤ) : ℝ) * (if b then y else x) / (2 * D) +
    ((2 * j + 1 : ℤ) : ℝ) * k / (2 * M)

theorem penalty_nonneg {ε : ℝ} (hε : 0 ≤ ε) (D x : ℝ) (j : ℤ) :
    0 ≤ penalty ε D x j := by unfold penalty; positivity

theorem endpoint_factor (ε D x y : ℝ) (M : ℕ) (b : Bool) (j : ℤ) (k : ℕ) :
    damping ε x * endpointMode D x y M b j k =
      packet (penalty ε D x j) (mixed D x y M b j k) := by
  rw [endpoint_phase, damping, packet, penalty, mixed, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.exp_add]
  rw [show -π * ε * x ^ 2 + -π * ((2 * j + 1 : ℤ) : ℝ) ^ 2 / (4 * D ^ 2) =
    -π * (ε * x ^ 2 + ((2 * j + 1 : ℤ) : ℝ) ^ 2 / (4 * D ^ 2)) by ring]
  push_cast
  rfl

variable [Fintype ι]

/-- Gaussian and phase of the short-box sum, with the phase written
explicitly using only the two sets of additional coordinates. -/
theorem endpoint_formula (G Q : σ → ℝ) (X Y : σ → ι → ℝ) (ε D : ℝ) (J M : ℕ)
    (b : ι → Bool) (j : ι → ↥(modes J)) (k : ι → Fin M) (z : σ) :
    endpointTerm (fun a => packet (G a) (Q a)) X Y ε D J M b j k z =
      packet (G z + ∑ i, penalty ε D (X z i) (j i))
        (Q z + ∑ i, mixed D (X z i) (Y z i) M (b i) (j i) (k i)) := by
  unfold endpointTerm
  simp_rw [endpoint_factor]
  rw [packet_product, packet_add]

theorem exact_indicator (w : σ → ℂ) (p : σ → ι → ℤ) (a : ι → ℤ) (L : ι → ℕ) :
    exactSum w p a L =
      ∑' z, if ∀ i, a i ≤ p z i ∧ p z i < a i + L i then w z else 0 := by
  classical
  refine tsum_congr fun z => ?_
  split_ifs with hz
  · have h (i : ι) : hit (p z i) (a i) (L i) = 1 := if_pos (hz i)
    simp only [h, Complex.ofReal_one, prod_const_one, mul_one]
  · obtain ⟨i, hi⟩ := not_forall.mp hz
    have he : hit (p z i) (a i) (L i) = 0 := if_neg hi
    rw [prod_eq_zero (mem_univ i) (by rw [he, Complex.ofReal_zero]), mul_zero]

/-- Specialization to an original Gaussian with mass at most 2^b.
The premise Accurate involves only the short-box sums with no original
coordinate restrictions. The final error includes both extrapolations,
the initial smoothing, all scale choices and a final rounding allowance. -/
theorem gaussian_windows [DecidableEq ι] (M b : ℕ) (G Q : σ → ℝ)
    (p : σ → ι → ℤ) (a : ι → ℤ) (L : ι → ℕ)
    (hs : Summable fun z => Real.exp (-π * G z))
    (hb : ∑' z, Real.exp (-π * G z) ≤ 2 ^ b) (hL : ∀ i, 0 < L i) :
    let d := Fintype.card ι
    let T := M + b + d + 32
    let J := levels T L
    let Λ := M + b + 5 * d + Nat.clog 2 (Fintype.card (Choices J)) + 32
    let l₀ := 1024 * Λ
    let r := 16 * l₀ + b + 20 * d + 32
    let l₁ := depth (16 * l₀) b (8 * r * r) d
    let A := firstDenominator (8 * r * r) l₁
    ∀ (Z : Choices J → ℕ → ℕ → (ι → Bool) → ℂ),
      Accurate (fun z => packet (G z) (Q z)) p a L J r l₀ l₁ A Z →
      ∀ result, ‖result - assembled l₀ l₁ A Z‖ ≤ 1 / 2 ^ (M + 2) →
        ‖result - ∑' z, if ∀ i, a i ≤ p z i ∧ p z i < a i + L i then
          packet (G z) (Q z) else 0‖ < 1 / 2 ^ M := by
  intro d T J Λ l₀ r l₁ A Z hZ result hround
  let w (z : σ) := packet (G z) (Q z)
  have hw : Summable fun z => ‖w z‖ := by simpa only [w, packet_norm] using hs
  have hmass : ∑' z, ‖w z‖ ≤ 2 ^ b := by simpa only [w, packet_norm] using hb
  have h := prescribed_windows M b w p a L hw hmass hL Z hZ result hround
  rw [exact_indicator] at h
  exact h

end GaussianForm

end ECIdentity.HalfGrid

end

#print axioms ECIdentity.HalfGrid.index_odd
#print axioms ECIdentity.HalfGrid.odd_nonzero
#print axioms ECIdentity.HalfGrid.angle_nonzero
#print axioms ECIdentity.HalfGrid.norm_angle
#print axioms ECIdentity.HalfGrid.exp_angle
#print axioms ECIdentity.HalfGrid.grid_ratio_pow
#print axioms ECIdentity.HalfGrid.grid_ratio_ne
#print axioms ECIdentity.HalfGrid.grid_eq
#print axioms ECIdentity.HalfGrid.half_grid
#print axioms ECIdentity.HalfGrid.grid_norm
#print axioms ECIdentity.HalfGrid.diffExp_zero
#print axioms ECIdentity.HalfGrid.diffExp_ne
#print axioms ECIdentity.HalfGrid.diffExp_analytic
#print axioms ECIdentity.HalfGrid.diffExp_error
#print axioms ECIdentity.HalfGrid.diffExp_lower
#print axioms ECIdentity.HalfGrid.diffExp_nonzero
#print axioms ECIdentity.HalfGrid.kernel_zero
#print axioms ECIdentity.HalfGrid.kernel_eq
#print axioms ECIdentity.HalfGrid.kernel_analytic
#print axioms ECIdentity.HalfGrid.kernel_analyticOn
#print axioms ECIdentity.HalfGrid.kernel_bound
#print axioms ECIdentity.HalfGrid.quotient_bound
#print axioms ECIdentity.HalfGrid.quotient_limit
#print axioms ECIdentity.HalfGrid.grid_limit
#print axioms ECIdentity.HalfGrid.abs_odd
#print axioms ECIdentity.HalfGrid.kernel_le_one
#print axioms ECIdentity.HalfGrid.kernel_error
#print axioms ECIdentity.HalfGrid.weight_odd
#print axioms ECIdentity.HalfGrid.weight_pos
#print axioms ECIdentity.HalfGrid.weight_le_one
#print axioms ECIdentity.HalfGrid.norm_wave
#print axioms ECIdentity.HalfGrid.norm_fourierTerm
#print axioms ECIdentity.HalfGrid.norm_imageTerm
#print axioms ECIdentity.HalfGrid.half_poisson
#print axioms ECIdentity.HalfGrid.gaussian_summable
#print axioms ECIdentity.HalfGrid.fourier_absolute
#print axioms ECIdentity.HalfGrid.image_absolute
#print axioms ECIdentity.HalfGrid.mode_count
#print axioms ECIdentity.HalfGrid.mode_bound
#print axioms ECIdentity.HalfGrid.wave_continuous
#print axioms ECIdentity.HalfGrid.fourierTerm_continuous
#print axioms ECIdentity.HalfGrid.partial_continuous
#print axioms ECIdentity.HalfGrid.wave_primitive
#print axioms ECIdentity.HalfGrid.integrated_term
#print axioms ECIdentity.HalfGrid.window_integral
#print axioms ECIdentity.HalfGrid.safe_zero
#print axioms ECIdentity.HalfGrid.Safe.mode
#print axioms ECIdentity.HalfGrid.safe_disk
#print axioms ECIdentity.HalfGrid.window_analytic
#print axioms ECIdentity.HalfGrid.window_bound
#print axioms ECIdentity.HalfGrid.window_disk
#print axioms ECIdentity.HalfGrid.product_analytic
#print axioms ECIdentity.HalfGrid.product_bound
#print axioms ECIdentity.HalfGrid.grid_atom
#print axioms ECIdentity.HalfGrid.window_grid
#print axioms ECIdentity.HalfGrid.product_grid
#print axioms ECIdentity.HalfGrid.exponential_tail
#print axioms ECIdentity.HalfGrid.two_tails
#print axioms ECIdentity.HalfGrid.image_tails
#print axioms ECIdentity.HalfGrid.weight_symmetry
#print axioms ECIdentity.HalfGrid.weight_tail
#print axioms ECIdentity.HalfGrid.fourier_tail
#print axioms ECIdentity.HalfGrid.image_tail_term
#print axioms ECIdentity.HalfGrid.image_tail
#print axioms ECIdentity.HalfGrid.partial_error
#print axioms ECIdentity.HalfGrid.trueWindow_bound
#print axioms ECIdentity.HalfGrid.central_window_error
#print axioms ECIdentity.HalfGrid.damped_error
#print axioms ECIdentity.HalfGrid.gaussian_budget
#print axioms ECIdentity.HalfGrid.half_grid_error
#print axioms ECIdentity.HalfGrid.product_error
#print axioms ECIdentity.HalfGrid.norm_damping
#print axioms ECIdentity.HalfGrid.damping_le_one
#print axioms ECIdentity.HalfGrid.group_term_bound
#print axioms ECIdentity.HalfGrid.group_summable
#print axioms ECIdentity.HalfGrid.true_term_bound
#print axioms ECIdentity.HalfGrid.trueGroup_summable
#print axioms ECIdentity.HalfGrid.group_bound
#print axioms ECIdentity.HalfGrid.group_analytic
#print axioms ECIdentity.HalfGrid.simultaneous_error
#print axioms ECIdentity.HalfGrid.simultaneous_precision
#print axioms ECIdentity.HalfGrid.coeff_sum
#print axioms ECIdentity.HalfGrid.resolvent_identity
#print axioms ECIdentity.HalfGrid.integrand_continuous
#print axioms ECIdentity.HalfGrid.integrand_integral
#print axioms ECIdentity.HalfGrid.remainder_integral
#print axioms ECIdentity.HalfGrid.remainder_bound
#print axioms ECIdentity.HalfGrid.cauchy_error
#print axioms ECIdentity.HalfGrid.node_injective
#print axioms ECIdentity.HalfGrid.node_nonzero
#print axioms ECIdentity.HalfGrid.norm_node
#print axioms ECIdentity.HalfGrid.node_distance
#print axioms ECIdentity.HalfGrid.node_mem
#print axioms ECIdentity.HalfGrid.node_ratio
#print axioms ECIdentity.HalfGrid.reciprocal_error
#print axioms ECIdentity.HalfGrid.gaps
#print axioms ECIdentity.HalfGrid.basis_factor
#print axioms ECIdentity.HalfGrid.omega_formula
#print axioms ECIdentity.HalfGrid.omega_norm
#print axioms ECIdentity.HalfGrid.omega_mass
#print axioms ECIdentity.HalfGrid.omega_moment
#print axioms ECIdentity.HalfGrid.endpoint_phase
#print axioms ECIdentity.HalfGrid.endpointMode_norm
#print axioms ECIdentity.HalfGrid.endpointSign_norm
#print axioms ECIdentity.HalfGrid.endpoint_summable
#print axioms ECIdentity.HalfGrid.point_grid
#print axioms ECIdentity.HalfGrid.group_grid
#print axioms ECIdentity.HalfGrid.endpoint_mass
#print axioms ECIdentity.HalfGrid.combine_error
#print axioms ECIdentity.HalfGrid.reciprocal_budget
#print axioms ECIdentity.HalfGrid.extrapolate_error
#print axioms ECIdentity.HalfGrid.guard_bound
#print axioms ECIdentity.HalfGrid.node_at_nat
#print axioms ECIdentity.HalfGrid.group_remainder
#print axioms ECIdentity.HalfGrid.endpoint_extrapolation
#print axioms ECIdentity.HalfGrid.recovered_group
#print axioms ECIdentity.HalfGrid.coarse_decay
#print axioms ECIdentity.HalfGrid.fine_decay
#print axioms ECIdentity.HalfGrid.window_decay
#print axioms ECIdentity.HalfGrid.damping_analytic
#print axioms ECIdentity.HalfGrid.analyticDamping_bound
#print axioms ECIdentity.HalfGrid.outer_real
#print axioms ECIdentity.HalfGrid.outer_zero
#print axioms ECIdentity.HalfGrid.outer_disk_re
#print axioms ECIdentity.HalfGrid.outer_term_bound
#print axioms ECIdentity.HalfGrid.outer_bound
#print axioms ECIdentity.HalfGrid.outer_analytic
#print axioms ECIdentity.HalfGrid.offset_ge
#print axioms ECIdentity.HalfGrid.offset_le
#print axioms ECIdentity.HalfGrid.outerNode_injective
#print axioms ECIdentity.HalfGrid.outerNode_ne
#print axioms ECIdentity.HalfGrid.outerNode_dist
#print axioms ECIdentity.HalfGrid.outerNode_mem
#print axioms ECIdentity.HalfGrid.outerNode_ratio
#print axioms ECIdentity.HalfGrid.outer_basis_factor
#print axioms ECIdentity.HalfGrid.outerWeight_formula
#print axioms ECIdentity.HalfGrid.outerWeight_bound
#print axioms ECIdentity.HalfGrid.outerWeight_mass
#print axioms ECIdentity.HalfGrid.outerWeight_error
#print axioms ECIdentity.HalfGrid.outer_remainder
#print axioms ECIdentity.HalfGrid.outer_budget
#print axioms ECIdentity.HalfGrid.first_extrapolation
#print axioms ECIdentity.HalfGrid.double_error
#print axioms ECIdentity.HalfGrid.gaussian_integrable
#print axioms ECIdentity.HalfGrid.cdf_difference
#print axioms ECIdentity.HalfGrid.cdf_tail
#print axioms ECIdentity.HalfGrid.cdf_neg
#print axioms ECIdentity.HalfGrid.tail_shift
#print axioms ECIdentity.HalfGrid.tail_nonneg
#print axioms ECIdentity.HalfGrid.tail_decay
#print axioms ECIdentity.HalfGrid.tail_uniform
#print axioms ECIdentity.HalfGrid.shift_coordinate
#print axioms ECIdentity.HalfGrid.half_integer_gap
#print axioms ECIdentity.HalfGrid.smoothed_gap
#print axioms ECIdentity.HalfGrid.smoothing_precision
#print axioms ECIdentity.HalfGrid.choice_card
#print axioms ECIdentity.HalfGrid.endpoints
#print axioms ECIdentity.HalfGrid.choice_norm
#print axioms ECIdentity.HalfGrid.scale_step
#print axioms ECIdentity.HalfGrid.scale_identity
#print axioms ECIdentity.HalfGrid.choices_card
#print axioms ECIdentity.HalfGrid.signedWeight_norm
#print axioms ECIdentity.HalfGrid.expand_point
#print axioms ECIdentity.HalfGrid.expand_scales
#print axioms ECIdentity.HalfGrid.unit_product_error
#print axioms ECIdentity.HalfGrid.norm_hit
#print axioms ECIdentity.HalfGrid.norm_smoothed
#print axioms ECIdentity.HalfGrid.weighted_summable
#print axioms ECIdentity.HalfGrid.smoothing_error
#print axioms ECIdentity.HalfGrid.all_scales_error
#print axioms ECIdentity.HalfGrid.windows_error
#print axioms ECIdentity.HalfGrid.cutoff_bound
#print axioms ECIdentity.HalfGrid.cutoff_minimal
#print axioms ECIdentity.HalfGrid.levels_cover
#print axioms ECIdentity.HalfGrid.prescribed_windows
#print axioms ECIdentity.HalfGrid.packet_norm
#print axioms ECIdentity.HalfGrid.packet_add
#print axioms ECIdentity.HalfGrid.packet_product
#print axioms ECIdentity.HalfGrid.penalty_nonneg
#print axioms ECIdentity.HalfGrid.endpoint_factor
#print axioms ECIdentity.HalfGrid.endpoint_formula
#print axioms ECIdentity.HalfGrid.exact_indicator
#print axioms ECIdentity.HalfGrid.gaussian_windows
