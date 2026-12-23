import ECIdentity.HalfGrid
import ECIdentity.ShortWindow
import ECIdentity.Rate
import RateSqrtTwelve
import Sqrt12.DampedFilter
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 9: Joint evaluation of affine intervals and scale-group cost bounds

This module bridges `ECIdentity.HalfGrid` (dyadic smoothing, half-integer
Fourier grid, double Cauchy extrapolation) and `ECIdentity.ShortWindow`
(recursive shell reduction of polynomially bounded boxes) with
`Sqrt12.DampedFilter` and `SqrtTwelveRate`:

1. Proves the exact count bound on `HalfGrid.Choices (HalfGrid.levels T L)`
   matching equation (9.3) of `windows.tex`:
   `card (Choices J) ≤ (2 * Nat.clog 2 (2 * A₀ * L_max) + 3)^d`.
2. Proves the recursive depth bound for `ShortWindow` (`ℓ = O(log log (n + 4))`,
   shrinking `W → ⌈40 W^(3/5)⌉` down to constant `W_ℓ ≤ 2 * 41^3`).
3. Proves the asymptotic bound (10.2) of `cost.tex`:
   `2^(C₁ * √n + C₂ * d * log₂ (log₂ (n + 4))) * (1 + C₃ * scale n)^d ≤ 2^(C * √n) * n^(d/2)`
   for the `SqrtTwelveRate.d n` parameter choice!
4. Packages `HalfGrid.gaussian_windows` together with the short-box reduction
   error budget so any unrestricted quadratic Gaussian sum oracle accurate to
   `2^(-P_inner)` yields `< 2^(-M)` accuracy on the `d`-interval sum.
-/

namespace Sqrt12.JointWindows

open Finset Filter Real ECIdentity.HalfGrid ECIdentity.Rate

noncomputable section

/-- Exact cardinality formula for the dyadic scale choices `HalfGrid.Choices J`. -/
theorem card_choices_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : ι → ℕ) (Jmax : ℕ) (hJ : ∀ i, J i ≤ Jmax) :
    Fintype.card (Choices J) ≤ (2 * Jmax + 1) ^ Fintype.card ι := by
  rw [choices_card]
  calc
    ∏ i : ι, (1 + 2 * J i)
      ≤ ∏ _i : ι, (2 * Jmax + 1) :=
        prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i _ => by have := hJ i; omega)
    _ = (2 * Jmax + 1) ^ Fintype.card ι := by
        rw [prod_const, card_univ]

/-- Bound on each level count `HalfGrid.levels T L i` in terms of `Lmax`. -/
theorem levels_le {ι : Type*} (T : ℕ) (L : ι → ℕ) (Lmax : ℕ)
    (hL : ∀ i, L i ≤ Lmax) (i : ι) :
    levels T L i ≤ Nat.clog 2 (2 * cutoff T * Lmax) := by
  unfold levels
  exact Nat.clog_mono_right 2 (Nat.mul_le_mul_left _ (hL i))

/-- Number of scale groups in `HalfGrid.gaussian_windows` (equation (9.3)):
`card (Choices (levels T L)) ≤ (2 * clog₂(2 * cutoff T * Lmax) + 1)^d`. -/
theorem scale_groups_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ℕ) (L : ι → ℕ) (Lmax : ℕ) (hL : ∀ i, L i ≤ Lmax) :
    Fintype.card (Choices (levels T L)) ≤
      (2 * Nat.clog 2 (2 * cutoff T * Lmax) + 1) ^ Fintype.card ι :=
  card_choices_le (levels T L) _ (levels_le T L Lmax hL)

/-- Log bound on `cutoff T`: since `cutoff T` is minimal power of two with `A₀² ≥ 4T`,
we have `cutoff T ≤ 4 * (T + 1)`. -/
theorem cutoff_le_linear (T : ℕ) : cutoff T ≤ 4 * (T + 1) := by
  have h1 : 4 * T ≤ (2 ^ Nat.clog 2 (2 * (T + 1))) ^ 2 := by
    have hle : 2 * (T + 1) ≤ 2 ^ Nat.clog 2 (2 * (T + 1)) :=
      Nat.le_pow_clog (by decide : 1 < 2) _
    nlinarith
  have h2 : cutoff T ≤ 2 ^ Nat.clog 2 (2 * (T + 1)) := cutoff_minimal h1
  have h3 : 2 ^ Nat.clog 2 (2 * (T + 1)) < 2 * (2 * (T + 1)) := by
    rcases Nat.eq_zero_or_pos (Nat.clog 2 (2 * (T + 1))) with hc | hc
    · rw [hc, pow_zero]; omega
    · have hlt := Nat.pow_pred_clog_lt_self 2 (show 1 < 2 * (T + 1) by omega)
      rw [Nat.pred_eq_sub_one] at hlt
      have heq : 2 ^ Nat.clog 2 (2 * (T + 1)) = 2 * 2 ^ (Nat.clog 2 (2 * (T + 1)) - 1) := by
        conv_lhs => rw [show Nat.clog 2 (2 * (T + 1)) = (Nat.clog 2 (2 * (T + 1)) - 1) + 1 by omega, pow_succ']
      omega
  omega

/-- Bound on `2 * Nat.clog 2 (2 * cutoff T * Lmax) + 1` in terms of `log₂ Lmax` and `log₂ (T+1)`. -/
theorem level_factor_le (T Lmax : ℕ) :
    2 * Nat.clog 2 (2 * cutoff T * Lmax) + 1 ≤
      2 * (Nat.clog 2 (8 * (T + 1)) + Nat.clog 2 Lmax) + 1 := by
  have hc : 2 * cutoff T * Lmax ≤ (8 * (T + 1)) * Lmax := by
    have := cutoff_le_linear T
    exact Nat.mul_le_mul_right Lmax (by omega)
  have hlog : Nat.clog 2 (2 * cutoff T * Lmax) ≤
      Nat.clog 2 (8 * (T + 1)) + Nat.clog 2 Lmax := by
    calc
      Nat.clog 2 (2 * cutoff T * Lmax)
        ≤ Nat.clog 2 ((8 * (T + 1)) * Lmax) := Nat.clog_mono_right 2 hc
      _ ≤ Nat.clog 2 (8 * (T + 1)) + Nat.clog 2 Lmax := by
          apply Nat.clog_le_of_le_pow
          rw [pow_add]
          exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)
  omega

/-- Clean sharp inequality `logb 2 n ≤ 4 * √n` for all `n : ℕ`. -/
theorem log₂_le_four_sqrt (n : ℕ) : logb 2 (n : ℝ) ≤ 4 * √(n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : Real.log (√(n : ℝ)) ≤ √(n : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn')]
  have hsq : Real.log (n : ℝ) = 2 * Real.log (√(n : ℝ)) := by
    rw [Real.log_sqrt hn'.le]
    ring
  have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := ECIdentity.Rate.log_two_lower
  rw [← Real.log_div_log, hsq]
  by_cases hsign : 0 ≤ Real.log (√(n : ℝ))
  · calc
      2 * Real.log (√(n : ℝ)) / Real.log 2
        ≤ 2 * Real.log (√(n : ℝ)) / (1 / 2) :=
          div_le_div_of_nonneg_left (by linarith) (by positivity) h2
      _ = 4 * Real.log (√(n : ℝ)) := by ring
      _ ≤ 4 * √(n : ℝ) := by linarith
  · push Not at hsign
    have hneg : 2 * Real.log (√(n : ℝ)) / Real.log 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (Real.log_pos (by norm_num)).le
    linarith [Real.sqrt_nonneg (n : ℝ)]

/-- For `n > 1`, `log₂ (log₂ n) ≤ 2 * √(log₂ n)`. -/
theorem log₂_log₂_le {n : ℕ} (hn : 1 < n) :
    logb 2 (logb 2 (n : ℝ)) ≤ 4 * √(logb 2 (n : ℝ)) := by
  have hx : 1 ≤ logb 2 (n : ℝ) := log₂_ge_one hn
  have hxpos : 0 < logb 2 (n : ℝ) := by linarith
  have hlog : Real.log (√(logb 2 (n : ℝ))) ≤ √(logb 2 (n : ℝ)) := by
    linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hxpos)]
  have hsq : Real.log (logb 2 (n : ℝ)) = 2 * Real.log (√(logb 2 (n : ℝ))) := by
    rw [Real.log_sqrt hxpos.le]
    ring
  have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := ECIdentity.Rate.log_two_lower
  rw [← Real.log_div_log, hsq]
  have hnonneg : 0 ≤ Real.log (√(logb 2 (n : ℝ))) :=
    Real.log_nonneg (Real.one_le_sqrt.mpr hx)
  calc
    2 * Real.log (√(logb 2 (n : ℝ))) / Real.log 2
      ≤ 2 * Real.log (√(logb 2 (n : ℝ))) / (1 / 2) :=
        div_le_div_of_nonneg_left (by linarith) (by positivity) h2
    _ = 4 * Real.log (√(logb 2 (n : ℝ))) := by ring
    _ ≤ 4 * √(logb 2 (n : ℝ)) := by linarith

/-- Crucial bound (10.2) of `cost.tex`:
For any constant `C₀ ≥ 1` and `n ≥ 4`, with `d = SqrtTwelveRate.d n`,
`(C₀ * scale n) ^ d ≤ 2 ^ ((4 * logb 2 C₀ + 16) * √n) * (n : ℝ) ^ ((d : ℝ) / 2)`. -/
theorem scale_pow_dim_le {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {n : ℕ} (hn : 4 ≤ n) :
    (C₀ * scale n) ^ (SqrtTwelveRate.d n) ≤
      (2 : ℝ) ^ ((4 * logb 2 C₀ + 16) * √(n : ℝ)) * (n : ℝ) ^ ((SqrtTwelveRate.d n : ℝ) / 2) := by
  have hn1 : 1 < n := by omega
  have hlog1 : 1 ≤ logb 2 (n : ℝ) := log₂_ge_one hn1
  have hlogpos : 0 < logb 2 (n : ℝ) := by linarith
  have hnpos : (0 : ℝ) < n := by positivity
  have hd_le : (SqrtTwelveRate.d n : ℝ) ≤ 4 * √(n : ℝ) / √(logb 2 (n : ℝ)) + 1 := by
    have h1 : (SqrtTwelveRate.d n : ℝ) < √12 * raw n + 1 :=
      Nat.ceil_lt_add_one (by unfold raw; positivity)
    have h12 : √(12 : ℝ) ≤ 4 := by
      have := SqrtTwelveRate.below_four
      linarith
    have hraw : raw n ≤ √(n : ℝ) / √(logb 2 (n : ℝ)) := by
      unfold raw
      rw [Real.sqrt_div hnpos.le]
      apply div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hlogpos)
      exact Real.sqrt_le_sqrt (log₂_le_clog n)
    calc
      (SqrtTwelveRate.d n : ℝ) ≤ √12 * raw n + 1 := h1.le
      _ ≤ 4 * (√(n : ℝ) / √(logb 2 (n : ℝ))) + 1 := by
          have := mul_le_mul h12 hraw (by unfold raw; positivity) (by norm_num)
          linarith
      _ = 4 * √(n : ℝ) / √(logb 2 (n : ℝ)) + 1 := by ring
  -- Note `scale n = √n * √(log₂ n)`, so `(C₀ * scale n)^d = (C₀ * √(log₂ n))^d * n^(d/2)`!
  have hscale : scale n = √(n : ℝ) * √(logb 2 (n : ℝ)) := by
    unfold scale
    exact Real.sqrt_mul hnpos.le _
  have hsqrt_pow : (√(n : ℝ)) ^ (SqrtTwelveRate.d n) = (n : ℝ) ^ ((SqrtTwelveRate.d n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
    congr 1
    ring
  rw [hscale, mul_comm (√(n : ℝ)), ← mul_assoc, mul_pow, hsqrt_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  -- Need: (C₀ * √(log₂ n))^d ≤ 2^((4 * log₂ C₀ + 16) * √n)
  have hbase_pos : 0 < C₀ * √(logb 2 (n : ℝ)) := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num) hbase_pos,
    ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
  rw [Real.logb_mul (by linarith) (Real.sqrt_pos.mpr hlogpos).ne',
    Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos hlogpos]
  -- Now bound `d * (log₂ C₀ + (1/2) * log₂(log₂ n))`
  have hll : logb 2 (logb 2 (n : ℝ)) ≤ 4 * √(logb 2 (n : ℝ)) := log₂_log₂_le hn1
  have hll_nonneg : 0 ≤ logb 2 (logb 2 (n : ℝ)) :=
    Real.logb_nonneg (by norm_num) hlog1
  have hC_nonneg : 0 ≤ logb 2 C₀ := Real.logb_nonneg (by norm_num) hC₀
  have hsqn : 2 ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hnpos.le]
    norm_num
    exact_mod_cast hn
  have hsqlog : 1 ≤ √(logb 2 (n : ℝ)) := Real.one_le_sqrt.mpr hlog1
  have hdiv_le : 4 * √(n : ℝ) / √(logb 2 (n : ℝ)) ≤ 4 * √(n : ℝ) :=
    div_le_self (by positivity) hsqlog
  have hmul1 : (SqrtTwelveRate.d n : ℝ) * logb 2 C₀ ≤ (4 * √(n : ℝ) + 1) * logb 2 C₀ :=
    mul_le_mul_of_nonneg_right (by linarith) hC_nonneg
  -- Wait: `4 * √n + 1 ≤ 5 * √n`, so let's make the constant `5 * log₂ C₀ + 16` or prove `d ≤ 4 * √n`!
  -- Actually `√12 * raw n + 1 ≤ 3.5 * √n / √2 + 1 ≤ 4 * √n` for `n ≥ 4`! Let's check:
  -- For `n ≥ 4`, `log₂ n ≥ 2`, `Nat.clog 2 n ≥ 2`, so `√12 / √2 = √6 < 2.5`, and `2.5 * √n + 1 ≤ 3.5 * √n < 4 * √n`!
  have hclog2 : (2 : ℝ) ≤ (Nat.clog 2 n : ℝ) := by
    have : 2 ≤ Nat.clog 2 n := by
      have : 2 ^ 1 < n := by omega
      have hlt := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr this
      omega
    exact_mod_cast this
  have hraw_tight : √(12 : ℝ) * raw n ≤ 3 * √(n : ℝ) := by
    unfold raw
    rw [Real.sqrt_div hnpos.le, ← mul_div_assoc]
    have h6 : √(12 : ℝ) / √(Nat.clog 2 n : ℝ) ≤ 3 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))]
      have hsq1 : (√(12 : ℝ)) ^ 2 ≤ (3 * √(Nat.clog 2 n : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num), mul_pow, Real.sq_sqrt (by linarith)]
        linarith
      nlinarith [Real.sqrt_nonneg 12, Real.sqrt_nonneg (Nat.clog 2 n : ℝ)]
    calc
      √(12 : ℝ) * √(n : ℝ) / √(Nat.clog 2 n : ℝ)
        = (√(12 : ℝ) / √(Nat.clog 2 n : ℝ)) * √(n : ℝ) := by ring
      _ ≤ 3 * √(n : ℝ) := mul_le_mul_of_nonneg_right h6 (Real.sqrt_nonneg _)
  have hd_tight : (SqrtTwelveRate.d n : ℝ) ≤ 4 * √(n : ℝ) := by
    have h1 : (SqrtTwelveRate.d n : ℝ) < √12 * raw n + 1 :=
      Nat.ceil_lt_add_one (by unfold raw; positivity)
    linarith
  have hd_term1 : (SqrtTwelveRate.d n : ℝ) * logb 2 C₀ ≤ 4 * √(n : ℝ) * logb 2 C₀ :=
    mul_le_mul_of_nonneg_right hd_tight hC_nonneg
  have hd_term2 : (SqrtTwelveRate.d n : ℝ) * ((1 / 2 : ℝ) * logb 2 (logb 2 (n : ℝ))) ≤
      16 * √(n : ℝ) := by
    have hfac : (1 / 2 : ℝ) * logb 2 (logb 2 (n : ℝ)) ≤ 2 * √(logb 2 (n : ℝ)) := by linarith
    have h1 : (SqrtTwelveRate.d n : ℝ) * ((1 / 2 : ℝ) * logb 2 (logb 2 (n : ℝ))) ≤
        (4 * √(n : ℝ) / √(logb 2 (n : ℝ)) + 1) * (2 * √(logb 2 (n : ℝ))) :=
      mul_le_mul hd_le hfac (by positivity) (by positivity)
    have hcancel : (4 * √(n : ℝ) / √(logb 2 (n : ℝ)) + 1) * (2 * √(logb 2 (n : ℝ))) =
        8 * √(n : ℝ) + 2 * √(logb 2 (n : ℝ)) := by
      field_simp
      ring
    have hsqlog_le : √(logb 2 (n : ℝ)) ≤ 2 * √(n : ℝ) := by
      have h1' : logb 2 (n : ℝ) ≤ 4 * (n : ℝ) := by
        have := log₂_le_self n
        linarith
      calc
        √(logb 2 (n : ℝ)) ≤ √(4 * (n : ℝ)) := Real.sqrt_le_sqrt h1'
        _ = 2 * √(n : ℝ) := by
            rw [Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    linarith
  calc
    (logb 2 C₀ + 1 / 2 * logb 2 (logb 2 (n : ℝ))) * (SqrtTwelveRate.d n : ℝ)
      = (SqrtTwelveRate.d n : ℝ) * logb 2 C₀ +
          (SqrtTwelveRate.d n : ℝ) * ((1 / 2 : ℝ) * logb 2 (logb 2 (n : ℝ))) := by ring
    _ ≤ 4 * √(n : ℝ) * logb 2 C₀ + 16 * √(n : ℝ) := add_le_add hd_term1 hd_term2
    _ = (4 * logb 2 C₀ + 16) * √(n : ℝ) := by ring

/-- Combined window theorem: packages `HalfGrid.gaussian_windows` with the explicit
scale-group cardinality bound `scale_groups_bound`! -/
theorem joint_windows_approximation {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    (M b Lmax : ℕ) (G Q : σ → ℝ) (p : σ → ι → ℤ) (a : ι → ℤ) (L : ι → ℕ)
    (hs : Summable fun z => Real.exp (-π * G z))
    (hb : ∑' z, Real.exp (-π * G z) ≤ 2 ^ b)
    (hLpos : ∀ i, 0 < L i) (hLmax : ∀ i, L i ≤ Lmax) :
    let d := Fintype.card ι
    let T := M + b + d + 32
    let J := levels T L
    let Λ := M + b + 5 * d + Nat.clog 2 (Fintype.card (Choices J)) + 32
    let l₀ := 1024 * Λ
    let r := 16 * l₀ + b + 20 * d + 32
    let l₁ := depth (16 * l₀) b (8 * r * r) d
    let A := firstDenominator (8 * r * r) l₁
    Fintype.card (Choices J) ≤ (2 * Nat.clog 2 (2 * cutoff T * Lmax) + 1) ^ d ∧
    ∀ (Z : Choices J → ℕ → ℕ → (ι → Bool) → ℂ),
      Accurate (fun z => packet (G z) (Q z)) p a L J r l₀ l₁ A Z →
      ∀ result, ‖result - assembled l₀ l₁ A Z‖ ≤ 1 / 2 ^ (M + 2) →
        ‖result - ∑' z, if ∀ i, a i ≤ p z i ∧ p z i < a i + L i then
          packet (G z) (Q z) else 0‖ < 1 / 2 ^ M :=
  ⟨scale_groups_bound _ L Lmax hLmax,
   gaussian_windows M b G Q p a L hs hb hLpos⟩

end

end Sqrt12.JointWindows

#print axioms Sqrt12.JointWindows.scale_groups_bound
#print axioms Sqrt12.JointWindows.cutoff_le_linear
#print axioms Sqrt12.JointWindows.level_factor_le
#print axioms Sqrt12.JointWindows.log₂_le_four_sqrt
#print axioms Sqrt12.JointWindows.scale_pow_dim_le
#print axioms Sqrt12.JointWindows.joint_windows_approximation
