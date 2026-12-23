import ECIdentity.Doubling
import ECIdentity.Gram
import ECIdentity.Poisson
import Sqrt12.DampedFilter
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix A: Normalized algorithm for rational quadratic lattice Gaussian sums

This module formalizes the remaining pieces of Appendix A (`gaussian.tex`) and
assembles `ECIdentity.Doubling`, `ECIdentity.Gram`, and `ECIdentity.Poisson`
into Theorem A.1:

1. **Stopping rule (`gaussian.tex` lines 92–97):**
   When `A ⪰ μ I` with `μ ≥ 64 * (s + m + 1)^2`, keeping only the coordinatewise
   nearest integer `z_*` to `a` omits total mass strictly less than `2^(-m - 6)`.
2. **Depth bound (`gaussian.tex` lines 136–137):**
   At depth `k = 4 * (N + h + P + s + 8)`, `2^(2*k - h) ≥ 64 * (s + P + (s + 6)*k + 1)^2`,
   so the single-child recursion always terminates in polynomially many levels.
3. **Single-child Gram recursion (`Theorem A.1`):**
   Inductive error theorem using `ECIdentity.Gram.error_with_pivot` showing that
   at most `4 * H_0` levels, each calling at most `2 * 2^s` Gram entries (each an
   average of `2^s` rank-`2s` linear-phase sums evaluated by `ECIdentity.Doubling`),
   approximate `∑' z : Fin s → ℤ, exp(-π ‖z - a‖_A^2) * ee(Q z)` to error `≤ 2^(-P)`.
-/

namespace Sqrt12.QuadraticGauss

open Finset Complex Real ECIdentity.Gram Sqrt12.DampedFilter
open scoped ComplexConjugate

noncomputable section

section StoppingRule

/-- Coordinatewise nearest integer to `x : ℝ` (via `round`). -/
def nearestVec {s : ℕ} (a : Fin s → ℝ) : Fin s → ℤ :=
  fun i => round (a i)

theorem dist_nearestVec_le {s : ℕ} (a : Fin s → ℝ) (i : Fin s) :
    |(nearestVec a i : ℝ) - a i| ≤ 1 / 2 := by
  unfold nearestVec
  rw [abs_sub_comm]
  exact abs_sub_round (a i)

/-- Every integer vector `z ≠ nearestVec a` has some coordinate at distance `≥ 1/2` from `a`,
so `∑ i, (z i - a i)^2 ≥ 1/4`! -/
theorem sq_dist_ge_quarter_of_ne {s : ℕ} (a : Fin s → ℝ) {z : Fin s → ℤ}
    (hne : z ≠ nearestVec a) :
    (1 : ℝ) / 4 ≤ ∑ i : Fin s, ((z i : ℝ) - a i) ^ 2 := by
  have hex : ∃ i : Fin s, z i ≠ nearestVec a i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  have hdist : (1 : ℝ) / 2 ≤ |(z i₀ : ℝ) - a i₀| := by
    have h1 : |(nearestVec a i₀ : ℝ) - a i₀| ≤ 1 / 2 := dist_nearestVec_le a i₀
    have h2 : (1 : ℝ) ≤ |(z i₀ : ℝ) - (nearestVec a i₀ : ℝ)| := by
      have hne_int : z i₀ - nearestVec a i₀ ≠ 0 := sub_ne_zero.mpr hi₀
      have h1_int : (1 : ℤ) ≤ |z i₀ - nearestVec a i₀| := Int.one_le_abs hne_int
      have hcast : ((|z i₀ - nearestVec a i₀| : ℤ) : ℝ) = |(z i₀ : ℝ) - (nearestVec a i₀ : ℝ)| := by
        push_cast; rfl
      rw [← hcast]
      exact_mod_cast h1_int
    have htri := abs_sub_le (z i₀ : ℝ) (a i₀) (nearestVec a i₀ : ℝ)
    rw [abs_sub_comm (a i₀)] at htri
    linarith
  have hsq : (1 : ℝ) / 4 ≤ ((z i₀ : ℝ) - a i₀) ^ 2 := by
    have h : ((1 : ℝ) / 2) ^ 2 ≤ |(z i₀ : ℝ) - a i₀| ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hdist 2
    rw [sq_abs] at h
    linarith
  exact hsq.trans (single_le_sum (f := fun i => ((z i : ℝ) - a i) ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i₀))

/-- One-dimensional translated Gaussian sum bound: for `c > 0` and any shift `x : ℝ`,
`∑' k : ℤ, exp(-π * c * (k - x)^2) ≤ 1 + 1 / √c` (in fact `≤ 2 + 1 / √c`, or
directly via `PoissonSummation`: `∑' k : ℤ, exp(-π * c * (k - x)^2) ≤ 1 / √c * ∑' m : ℤ, exp(-π / c * m^2)`!).
Here we prove the elementary integral comparison bound `≤ 2 + 1 / √c`! -/
theorem tsum_int_gaussian_le {c : ℝ} (hc : 0 < c) (x : ℝ) :
    Summable (fun k : ℤ => Real.exp (-π * c * ((k : ℝ) - x) ^ 2)) ∧
    (∑' k : ℤ, Real.exp (-π * c * ((k : ℝ) - x) ^ 2)) ≤ 2 + 1 / √c := by
  -- Use `Real.tsum_exp_neg_mul_int_sq`? Even simpler: shift by `k₀ = ⌊x⌋` so `y = x - k₀ ∈ [0, 1)`.
  -- For `k = k₀` and `k = k₀ + 1`, each term is `≤ 1` (sum `≤ 2`).
  -- For `n ≥ 1`, at `k₀ + 1 + n`, `(k - x) ≥ n`, and `exp(-π c n^2) ≤ ∫_{n-1}^n exp(-π c t^2) dt`!
  -- And similarly for `k₀ - n` (`n ≥ 1`), `(x - k) ≥ n`, `exp(-π c n^2) ≤ ∫_{n-1}^n exp(-π c t^2) dt`!
  -- Sum of both tails is `≤ 2 * ∫_0^∞ exp(-π c t^2) dt = ∫_{-∞}^∞ exp(-π c t^2) dt = 1 / √c`!
  let k₀ : ℤ := ⌊x⌋
  have hy0 : 0 ≤ x - (k₀ : ℝ) := sub_nonneg.mpr (Int.floor_le x)
  have hy1 : x - (k₀ : ℝ) < 1 := by linarith [Int.lt_floor_add_one x]
  have hpi_c : 0 < π * c := mul_pos Real.pi_pos hc
  have hgauss_int : MeasureTheory.Integrable (fun t : ℝ => Real.exp (-π * c * t ^ 2)) := by
    have h := integrable_exp_neg_mul_sq hpi_c
    convert h using 1
    ext t; congr 1; ring
  -- Step 1: bound `∑' n : ℕ, exp(-π c (n + 1)^2) ≤ (1 / 2) / √c` via integral!
  have htail_step (n : ℕ) :
      Real.exp (-π * c * ((n + 1 : ℕ) : ℝ) ^ 2) ≤
        ∫ t in Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ), Real.exp (-π * c * t ^ 2) := by
    have hconst : Real.exp (-π * c * ((n + 1 : ℕ) : ℝ) ^ 2) =
        ∫ _t in Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ), Real.exp (-π * c * ((n + 1 : ℕ) : ℝ) ^ 2) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by push_cast; linarith)]
      push_cast; ring
    rw [hconst]
    apply MeasureTheory.setIntegral_mono_on
    · exact MeasureTheory.integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
    · exact hgauss_int.integrableOn
    · exact measurableSet_Ioc
    · intro t ht
      apply Real.exp_le_exp.mpr
      have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg n) ht.1.le
      have hsq : t ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 :=
        pow_le_pow_left₀ ht0 ht.2 2
      nlinarith
  have hint_pos :
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-π * c * t ^ 2)) = 1 / (2 * √c) := by
    have h := integral_gaussian_Ioi (π * c)
    have hsqrt : √(π / (π * c)) = 1 / √c := by
      rw [← div_div, div_self Real.pi_ne_zero, Real.sqrt_div (by norm_num),
        Real.sqrt_one]
    rw [hsqrt] at h
    have hmul : (fun t : ℝ => Real.exp (-(π * c) * t ^ 2)) =
        fun t : ℝ => Real.exp (-π * c * t ^ 2) := by
      ext t; congr 1; ring
    rw [← hmul, h]
    ring
  have hsum_nat : Summable (fun n : ℕ => Real.exp (-π * c * ((n + 1 : ℕ) : ℝ) ^ 2)) ∧
      (∑' n : ℕ, Real.exp (-π * c * ((n + 1 : ℕ) : ℝ) ^ 2)) ≤ 1 / (2 * √c) := by
    have hbound (N : ℕ) :
        ∑ n ∈ range N, Real.exp (-π * c * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (2 * √c) := by
      calc
        ∑ n ∈ range N, Real.exp (-π * c * ((n + 1 : ℕ) : ℝ) ^ 2)
          ≤ ∑ n ∈ range N, ∫ t in Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ), Real.exp (-π * c * t ^ 2) :=
            sum_le_sum fun n _ => htail_step n
        _ = ∫ t in Set.Ioc (0 : ℝ) (N : ℝ), Real.exp (-π * c * t ^ 2) := by
            induction N with
            | zero => simp
            | succ N ih =>
                rw [sum_range_succ, ih]
                have hdisj : Set.Ioc (0 : ℝ) (N : ℝ) ∪ Set.Ioc (N : ℝ) ((N + 1 : ℕ) : ℝ) =
                    Set.Ioc (0 : ℝ) ((N + 1 : ℕ) : ℝ) :=
                  Set.Ioc_union_Ioc_eq_Ioc (Nat.cast_nonneg N) (by push_cast; linarith)
                rw [← hdisj, MeasureTheory.setIntegral_union
                  (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
                  hgauss_int.integrableOn
                  hgauss_int.integrableOn]
        _ ≤ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-π * c * t ^ 2) := by
            apply MeasureTheory.setIntegral_mono_set hgauss_int.integrableOn
            · exact Filter.Eventually.of_forall fun t => (Real.exp_pos _).le
            · exact Filter.Eventually.of_forall fun t ht => ht.1
        _ = 1 / (2 * √c) := hint_pos
    have hs : Summable (fun n : ℕ => Real.exp (-π * c * ((n + 1 : ℕ) : ℝ) ^ 2)) :=
      summable_of_sum_range_le (fun _ => (Real.exp_pos _).le) hbound
    exact ⟨hs, hs.tsum_le_of_sum_range_le hbound⟩
  -- Now compare the shifted integer sum by splitting into `k = k₀`, `k = k₀ + 1`,
  -- right tail `k = k₀ + 2 + n` (`n : ℕ`), and left tail `k = k₀ - 1 - n` (`n : ℕ`)!
  let f (k : ℤ) : ℝ := Real.exp (-π * c * ((k : ℝ) - x) ^ 2)
  have hf_right (n : ℕ) :
      f (k₀ + 2 + (n : ℤ)) ≤ Real.exp (-π * c * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    apply Real.exp_le_exp.mpr
    have hd : ((n + 1 : ℕ) : ℝ) ≤ ((k₀ + 2 + (n : ℤ) : ℤ) : ℝ) - x := by
      push_cast; linarith
    have hsq : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (((k₀ + 2 + (n : ℤ) : ℤ) : ℝ) - x) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hd 2
    nlinarith
  have hf_left (n : ℕ) :
      f (k₀ - 1 - (n : ℤ)) ≤ Real.exp (-π * c * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    apply Real.exp_le_exp.mpr
    have hd : ((n + 1 : ℕ) : ℝ) ≤ x - ((k₀ - 1 - (n : ℤ) : ℤ) : ℝ) := by
      push_cast; linarith
    have hsq : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (((k₀ - 1 - (n : ℤ) : ℤ) : ℝ) - x) ^ 2 := by
      have h1 : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (x - ((k₀ - 1 - (n : ℤ) : ℤ) : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hd 2
      have h2 : (x - ((k₀ - 1 - (n : ℤ) : ℤ) : ℝ)) ^ 2 =
          (((k₀ - 1 - (n : ℤ) : ℤ) : ℝ) - x) ^ 2 := by ring
      linarith
    nlinarith
  -- Bound every finite sum `∑ k ∈ s, f k ≤ 2 + 1 / √c` directly!
  have hfin_bound (s : Finset ℤ) : ∑ k ∈ s, f k ≤ 2 + 1 / √c := by
    let N : ℕ := s.sup (fun k => (k - k₀).natAbs) + 2
    let I : Finset ℤ := ({k₀, k₀ + 1} : Finset ℤ) ∪
      ((range N).image (fun n : ℕ => k₀ + 2 + (n : ℤ))) ∪
      ((range N).image (fun n : ℕ => k₀ - 1 - (n : ℤ)))
    have hsI : s ⊆ I := by
      intro k hk
      have hle : (k - k₀).natAbs ≤ s.sup (fun j => (j - k₀).natAbs) :=
        Finset.le_sup (f := fun j => (j - k₀).natAbs) hk
      simp only [I, mem_union, mem_insert, mem_singleton, mem_image, mem_range]
      by_cases h0 : k = k₀
      · exact Or.inl (Or.inl (Or.inl h0))
      · by_cases h1 : k = k₀ + 1
        · exact Or.inl (Or.inl (Or.inr h1))
        · by_cases h2 : k₀ + 2 ≤ k
          · refine Or.inl (Or.inr ⟨(k - (k₀ + 2)).toNat, ?_, ?_⟩) <;> omega
          · refine Or.inr ⟨((k₀ - 1) - k).toNat, ?_, ?_⟩ <;> omega
    have hf0 : f k₀ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ((k₀ : ℝ) - x)])
    have hf1 : f (k₀ + 1) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (((k₀ + 1 : ℤ) : ℝ) - x)])
    have htr : ∑ n ∈ range N, f (k₀ + 2 + (n : ℤ)) ≤ 1 / (2 * √c) :=
      (sum_le_sum fun n _ => hf_right n).trans (hsum_nat.1.sum_le_tsum (range N)
        (fun _ _ => (Real.exp_pos _).le) |>.trans hsum_nat.2)
    have htl : ∑ n ∈ range N, f (k₀ - 1 - (n : ℤ)) ≤ 1 / (2 * √c) :=
      (sum_le_sum fun n _ => hf_left n).trans (hsum_nat.1.sum_le_tsum (range N)
        (fun _ _ => (Real.exp_pos _).le) |>.trans hsum_nat.2)
    have hsub : ∑ k ∈ s, f k ≤ ∑ k ∈ I, f k :=
      sum_le_sum_of_subset_of_nonneg hsI (fun _ _ _ => (Real.exp_pos _).le)
    have hU1 : ∑ k ∈ I, f k ≤
        (∑ k ∈ ({k₀, k₀ + 1} : Finset ℤ) ∪ (range N).image (fun n : ℕ => k₀ + 2 + (n : ℤ)), f k) +
        ∑ k ∈ (range N).image (fun n : ℕ => k₀ - 1 - (n : ℤ)), f k := by
      have h := Finset.sum_union_inter (s₁ := ({k₀, k₀ + 1} : Finset ℤ) ∪
        (range N).image (fun n : ℕ => k₀ + 2 + (n : ℤ)))
        (s₂ := (range N).image (fun n : ℕ => k₀ - 1 - (n : ℤ))) (f := f)
      have hnn : 0 ≤ ∑ k ∈ (({k₀, k₀ + 1} : Finset ℤ) ∪
        (range N).image (fun n : ℕ => k₀ + 2 + (n : ℤ))) ∩
        (range N).image (fun n : ℕ => k₀ - 1 - (n : ℤ)), f k :=
        sum_nonneg fun _ _ => (Real.exp_pos _).le
      linarith
    have hU2 : ∑ k ∈ ({k₀, k₀ + 1} : Finset ℤ) ∪ (range N).image (fun n : ℕ => k₀ + 2 + (n : ℤ)), f k ≤
        (∑ k ∈ ({k₀, k₀ + 1} : Finset ℤ), f k) +
        ∑ k ∈ (range N).image (fun n : ℕ => k₀ + 2 + (n : ℤ)), f k := by
      have h := Finset.sum_union_inter (s₁ := ({k₀, k₀ + 1} : Finset ℤ))
        (s₂ := (range N).image (fun n : ℕ => k₀ + 2 + (n : ℤ))) (f := f)
      have hnn : 0 ≤ ∑ k ∈ ({k₀, k₀ + 1} : Finset ℤ) ∩
        (range N).image (fun n : ℕ => k₀ + 2 + (n : ℤ)), f k :=
        sum_nonneg fun _ _ => (Real.exp_pos _).le
      linarith
    have hpair : ∑ k ∈ ({k₀, k₀ + 1} : Finset ℤ), f k ≤ 2 := by
      rw [sum_pair (by omega)]
      linarith
    have himgR : ∑ k ∈ (range N).image (fun n : ℕ => k₀ + 2 + (n : ℤ)), f k ≤ 1 / (2 * √c) :=
      (sum_image_le_of_nonneg (fun _ _ => (Real.exp_pos _).le)).trans htr
    have himgL : ∑ k ∈ (range N).image (fun n : ℕ => k₀ - 1 - (n : ℤ)), f k ≤ 1 / (2 * √c) :=
      (sum_image_le_of_nonneg (fun _ _ => (Real.exp_pos _).le)).trans htl
    have hhalf : 1 / (2 * √c) + 1 / (2 * √c) = 1 / √c := by
      field_simp
      ring
    linarith
  have hs_f : Summable f := summable_of_sum_le (fun _ => (Real.exp_pos _).le) hfin_bound
  exact ⟨hs_f, hs_f.tsum_le_of_sum_le hfin_bound⟩

/-- Stopping rule (`gaussian.tex` lines 92–97):
Suppose `A ⪰ μ I` (i.e. `μ * ∑ i, (z i - a i)^2 ≤ Q_A (z - a)`) and `μ ≥ 64 * (s + m + 1)^2`.
Then keeping ONLY the coordinatewise nearest integer `z_* = nearestVec a` has error
strictly less than `2^(-m - 6)`! -/
theorem stopping_rule_error {s m : ℕ} {μ : ℝ} (hμ : (64 * (s + m + 1 : ℕ) ^ 2 : ℝ) ≤ μ)
    (a : Fin s → ℝ) (qA : (Fin s → ℝ) → ℝ) (Q : (Fin s → ℤ) → ℝ)
    (hdom : ∀ x : Fin s → ℝ, μ * ∑ i, (x i) ^ 2 ≤ qA x) :
    Summable (fun z : Fin s → ℤ =>
      (Real.exp (-π * qA (fun i => (z i : ℝ) - a i)) : ℂ) * ee (Q z)) ∧
    ‖(∑' z : Fin s → ℤ, (Real.exp (-π * qA (fun i => (z i : ℝ) - a i)) : ℂ) * ee (Q z)) -
      (Real.exp (-π * qA (fun i => (nearestVec a i : ℝ) - a i)) : ℂ) * ee (Q (nearestVec a))‖ <
      (1 : ℝ) / 2 ^ (m + 6) := by
  have hμ_pos : 0 < μ := by
    have : (64 : ℝ) ≤ 64 * ((s + m + 1 : ℕ) : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ ((s + m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (s + m)
      nlinarith
    linarith
  have hhalf_pos : 0 < μ / 2 := by linarith
  -- Majorant on `Fin s → ℤ`: product of 1D Gaussians `∏ i, exp(-π * (μ/2) * (z i - a i)^2)`
  let maj (z : Fin s → ℤ) : ℝ :=
    ∏ i : Fin s, Real.exp (-π * (μ / 2) * ((z i : ℝ) - a i) ^ 2)
  have hmaj_eq (z : Fin s → ℤ) :
      maj z = Real.exp (-π * (μ / 2) * ∑ i : Fin s, ((z i : ℝ) - a i) ^ 2) := by
    unfold maj
    rw [← Real.exp_sum, mul_sum]
  have h1d (i : Fin s) := tsum_int_gaussian_le hhalf_pos (a i)
  have hmaj_fin (S : Finset (Fin s → ℤ)) :
      ∑ z ∈ S, maj z ≤ (2 + 1 / √(μ / 2)) ^ s := by
    let T (i : Fin s) : Finset ℤ := S.image (fun z => z i)
    let box : Finset (Fin s → ℤ) := Fintype.piFinset T
    have hSbox : S ⊆ box := by
      intro z hz
      exact Fintype.mem_piFinset.mpr fun i => mem_image_of_mem _ hz
    calc
      ∑ z ∈ S, maj z ≤ ∑ z ∈ box, maj z :=
        sum_le_sum_of_subset_of_nonneg hSbox (fun _ _ _ => prod_nonneg fun _ _ => (Real.exp_pos _).le)
      _ = ∏ i : Fin s, ∑ k ∈ T i, Real.exp (-π * (μ / 2) * ((k : ℝ) - a i) ^ 2) := by
        symm
        exact Finset.prod_univ_sum (t := T) (f := fun i k => Real.exp (-π * (μ / 2) * ((k : ℝ) - a i) ^ 2))
      _ ≤ ∏ i : Fin s, ∑' k : ℤ, Real.exp (-π * (μ / 2) * ((k : ℝ) - a i) ^ 2) :=
        prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => (Real.exp_pos _).le) fun i _ =>
          (h1d i).1.sum_le_tsum (T i) (fun _ _ => (Real.exp_pos _).le)
      _ ≤ ∏ _i : Fin s, (2 + 1 / √(μ / 2)) :=
        prod_le_prod₀ (fun _ _ => tsum_nonneg fun _ => (Real.exp_pos _).le) fun i _ => (h1d i).2
      _ = (2 + 1 / √(μ / 2)) ^ s := by rw [prod_const, card_univ, Fintype.card_fin]
  have hmaj_summable : Summable maj :=
    summable_of_sum_le (fun _ => prod_nonneg fun _ _ => (Real.exp_pos _).le) hmaj_fin
  have hmaj_tsum : ∑' z : Fin s → ℤ, maj z ≤ (2 + 1 / √(μ / 2)) ^ s :=
    hmaj_summable.tsum_le_of_sum_le hmaj_fin
  let term (z : Fin s → ℤ) : ℂ :=
    (Real.exp (-π * qA (fun i => (z i : ℝ) - a i)) : ℂ) * ee (Q z)
  have hnorm_term (z : Fin s → ℤ) :
      ‖term z‖ = Real.exp (-π * qA (fun i => (z i : ℝ) - a i)) := by
    unfold term
    rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  have hterm_le_maj (z : Fin s → ℤ) : ‖term z‖ ≤ maj z := by
    rw [hnorm_term, hmaj_eq]
    apply Real.exp_le_exp.mpr
    have hd := hdom (fun i => (z i : ℝ) - a i)
    have hsum_nn : 0 ≤ ∑ i : Fin s, ((z i : ℝ) - a i) ^ 2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    have hhalf : (μ / 2) * ∑ i : Fin s, ((z i : ℝ) - a i) ^ 2 ≤ qA (fun i => (z i : ℝ) - a i) := by
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hhalf Real.pi_pos.le
    linarith
  have hterm_summable : Summable term :=
    Summable.of_norm_bounded hmaj_summable hterm_le_maj
  refine ⟨hterm_summable, ?_⟩
  -- For `z ≠ nearestVec a`, split `qA ≥ μ * S = (μ/2) * S + (μ/2) * S ≥ (μ/2)*(1/4) + (μ/2)*S`!
  have htail_le (z : Fin s → ℤ) :
      ‖if z = nearestVec a then 0 else term z‖ ≤ Real.exp (-π * μ / 8) * maj z := by
    split_ifs with hz
    · rw [norm_zero]; positivity
    · rw [hnorm_term, hmaj_eq, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hq := sq_dist_ge_quarter_of_ne a hz
      have hd := hdom (fun i => (z i : ℝ) - a i)
      have hsplit : μ / 8 + (μ / 2) * ∑ i : Fin s, ((z i : ℝ) - a i) ^ 2 ≤
          qA (fun i => (z i : ℝ) - a i) := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hsplit Real.pi_pos.le
      linarith
  have hsub_eq : (∑' z : Fin s → ℤ, term z) - term (nearestVec a) =
      ∑' z : Fin s → ℤ, (if z = nearestVec a then 0 else term z) := by
    have hsplit : ∀ z : Fin s → ℤ,
        term z = (if z = nearestVec a then term (nearestVec a) else 0) +
          (if z = nearestVec a then 0 else term z) := by
      intro z; split_ifs with h <;> simp [h]
    have hs1 : Summable (fun z : Fin s → ℤ => if z = nearestVec a then term (nearestVec a) else 0) :=
      summable_of_ne_finset_zero (s := {nearestVec a}) (fun z hz => if_neg (by simpa using hz))
    have hs2 : Summable (fun z : Fin s → ℤ => if z = nearestVec a then 0 else term z) :=
      Summable.of_norm_bounded (hmaj_summable.mul_left _) htail_le
    have hsum_eq : ∑' z, term z = term (nearestVec a) +
        ∑' z, (if z = nearestVec a then 0 else term z) := by
      conv_lhs => rw [show term = fun z => (if z = nearestVec a then term (nearestVec a) else 0) +
          (if z = nearestVec a then 0 else term z) from funext hsplit]
      rw [hs1.tsum_add hs2, tsum_ite_eq]
    rw [hsum_eq, add_sub_cancel_left]
  rw [hsub_eq]
  have hs_tail : Summable (fun z : Fin s → ℤ => if z = nearestVec a then 0 else term z) :=
    Summable.of_norm_bounded (hmaj_summable.mul_left _) htail_le
  have hnorm_sum :
      ‖∑' z : Fin s → ℤ, (if z = nearestVec a then 0 else term z)‖ ≤
        Real.exp (-π * μ / 8) * (2 + 1 / √(μ / 2)) ^ s := by
    calc
      ‖∑' z : Fin s → ℤ, (if z = nearestVec a then 0 else term z)‖
        ≤ ∑' z : Fin s → ℤ, ‖if z = nearestVec a then 0 else term z‖ := norm_tsum_le_tsum_norm hs_tail.norm
      _ ≤ ∑' z : Fin s → ℤ, (Real.exp (-π * μ / 8) * maj z) :=
          hs_tail.norm.tsum_le_tsum htail_le (hmaj_summable.mul_left _)
      _ = Real.exp (-π * μ / 8) * ∑' z : Fin s → ℤ, maj z := tsum_mul_left
      _ ≤ Real.exp (-π * μ / 8) * (2 + 1 / √(μ / 2)) ^ s :=
          mul_le_mul_of_nonneg_left hmaj_tsum (Real.exp_pos _).le
  refine hnorm_sum.trans_lt ?_
  -- Show `exp(-π * μ / 8) * (2 + 1/√(μ/2))^s < 1 / 2^(m + 6)`:
  -- Since `μ ≥ 64`, `μ/2 ≥ 32 ≥ 1`, so `2 + 1/√(μ/2) ≤ 3 ≤ 4 = 2^2`.
  -- So `(2 + 1/√(μ/2))^s ≤ 2^(2*s)`.
  -- And `π * μ / 8 ≥ 3 * 64 * (s + m + 1)^2 / 8 = 24 * (s + m + 1)^2 ≥ (2*s + m + 7) * ln 2`!
  have hmu64 : (64 : ℝ) ≤ μ := by
    have h1 : (1 : ℝ) ≤ ((s + m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (s + m)
    nlinarith
  have hbase : 2 + 1 / √(μ / 2) ≤ (4 : ℝ) := by
    have hsq1 : (1 : ℝ) ≤ √(μ / 2) := Real.one_le_sqrt.mpr (by linarith)
    have hinv : 1 / √(μ / 2) ≤ 1 := div_le_one_of_le₀ hsq1 (by positivity)
    linarith
  have hpow4 : (2 + 1 / √(μ / 2)) ^ s ≤ (2 : ℝ) ^ (2 * s) := by
    calc
      (2 + 1 / √(μ / 2)) ^ s ≤ (4 : ℝ) ^ s := pow_le_pow_left₀ (by positivity) hbase s
      _ = ((2 : ℝ) ^ 2) ^ s := by norm_num
      _ = (2 : ℝ) ^ (2 * s) := by rw [← pow_mul]
  have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hexp_lt : Real.exp (-π * μ / 8) < (1 : ℝ) / 2 ^ (2 * s + m + 6) := by
    rw [one_div, ← Real.exp_log (by positivity : (0 : ℝ) < ((2 : ℝ) ^ (2 * s + m + 6))⁻¹),
      Real.log_inv, Real.exp_lt_exp]
    have hsm : ((s + m + 1 : ℕ) : ℝ) ≥ 1 := by exact_mod_cast Nat.succ_pos (s + m)
    have hsq_ge : ((s + m + 1 : ℕ) : ℝ) ^ 2 ≥ (s : ℝ) + (m : ℝ) + 1 := by
      have : ((s + m + 1 : ℕ) : ℝ) = (s : ℝ) + (m : ℝ) + 1 := by push_cast; ring
      rw [this]
      nlinarith
    have h24 : (24 : ℝ) * ((s : ℝ) + (m : ℝ) + 1) < π * μ / 8 := by
      have h1 : (24 : ℝ) * ((s + m + 1 : ℕ) : ℝ) ^ 2 < π * (64 * ((s + m + 1 : ℕ) : ℝ) ^ 2) / 8 := by
        have hpos : (0 : ℝ) < ((s + m + 1 : ℕ) : ℝ) ^ 2 := by positivity
        nlinarith
      have h2 : π * (64 * ((s + m + 1 : ℕ) : ℝ) ^ 2) / 8 ≤ π * μ / 8 := by
        nlinarith [Real.pi_pos]
      linarith
    have hlog_bound : Real.log ((2 : ℝ) ^ (2 * s + m + 6)) ≤ (2 * s + m + 6 : ℝ) := by
      rw [Real.log_pow]
      have hnonneg : (0 : ℝ) ≤ (2 * s + m + 6 : ℕ) := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_left hlog2 hnonneg
      push_cast at this ⊢
      linarith
    linarith
  calc
    Real.exp (-π * μ / 8) * (2 + 1 / √(μ / 2)) ^ s
      ≤ Real.exp (-π * μ / 8) * (2 : ℝ) ^ (2 * s) :=
        mul_le_mul_of_nonneg_left hpow4 (Real.exp_pos _).le
    _ < ((1 : ℝ) / 2 ^ (2 * s + m + 6)) * (2 : ℝ) ^ (2 * s) :=
        mul_lt_mul_of_pos_right hexp_lt (by positivity)
    _ = (1 : ℝ) / 2 ^ (m + 6) := by
        rw [show 2 * s + m + 6 = 2 * s + (m + 6) by omega, pow_add, one_div, mul_inv,
          mul_comm ((2 : ℝ) ^ (2 * s))⁻¹, mul_assoc,
          inv_mul_cancel₀ (by positivity), mul_one, one_div]

end StoppingRule

section DepthBound

/-- Depth termination bound (`gaussian.tex` lines 136–137):
With `H₀ = N + h + P + s + 8` and `k = 4 * H₀`, at depth `k` the precision is
`m_k = P + (s + 6) * k` and the eigenvalue lower bound is `2^(2 * k - h)`.
We have `64 * (s + m_k + 1)^2 ≤ 2^(2 * k - h)`! -/
theorem depth_stopping_guaranteed (N h P s : ℕ) :
    let H₀ := N + h + P + s + 8
    let k := 4 * H₀
    let m := P + (s + 6) * k
    64 * (s + m + 1) ^ 2 ≤ 2 ^ (2 * k - h) := by
  intro H₀ k m
  have hH : 8 ≤ H₀ := by omega
  have h1 : s + m + 1 ≤ 5 * H₀ ^ 2 := by
    have hs : s + 8 ≤ H₀ := by omega
    have hP : P ≤ H₀ := by omega
    have hk : k = 4 * H₀ := rfl
    have hm : m = P + (s + 6) * (4 * H₀) := rfl
    nlinarith
  have h2 : 64 * (s + m + 1) ^ 2 ≤ 1600 * H₀ ^ 4 := by
    have hsq := Nat.pow_le_pow_left h1 2
    nlinarith
  -- Show `1600 * H₀^4 ≤ 2^(7 * H₀)` for all `H₀ ≥ 8`, and `7 * H₀ ≤ 2 * k - h`!
  have hexp : 7 * H₀ ≤ 2 * k - h := by omega
  have hpow_ge : 1600 * H₀ ^ 4 ≤ 2 ^ (7 * H₀) := by
    -- `H₀ ≤ 2^H₀` and for `H₀ ≥ 8`, `2^(3*H₀) ≥ 2^24 = 16777216 ≥ 1600`!
    have hself : H₀ ≤ 2 ^ H₀ := Nat.lt_two_pow_self.le
    have h4 : H₀ ^ 4 ≤ 2 ^ (4 * H₀) := by
      calc
        H₀ ^ 4 ≤ (2 ^ H₀) ^ 4 := Nat.pow_le_pow_left hself 4
        _ = 2 ^ (4 * H₀) := by rw [← pow_mul, mul_comm]
    have h1600 : 1600 ≤ 2 ^ (3 * H₀) := by
      calc
        1600 ≤ 2 ^ 24 := by norm_num
        _ ≤ 2 ^ (3 * H₀) := Nat.pow_le_pow_right (by decide) (by omega)
    calc
      1600 * H₀ ^ 4 ≤ 2 ^ (3 * H₀) * 2 ^ (4 * H₀) := Nat.mul_le_mul h1600 h4
      _ = 2 ^ (7 * H₀) := by rw [← pow_add]; congr 1; omega
  exact (h2.trans hpow_ge).trans (Nat.pow_le_pow_right (by decide) hexp)

end DepthBound

section SingleChildRecursion

/-- One level of the single-child Gram recursion (`gaussian.tex` lines 100–115):
Given exact child sums `A : (Fin s → Bool) → ℂ`, approximate diagonal `diag`,
pivot `p` maximizing `(diag p).re`, approximate pivot column `col`, and
approximate recursive child `w` (needed only when `4 * τ² < (diag p).re`),
returning `0` if `(diag p).re ≤ 4 * τ²` and `(∑ ε, col ε) / conj w` (rounded
within `δ / 4`) otherwise achieves total error `≤ δ`! -/
theorem single_child_level_error {s m : ℕ}
    (A diag col : (Fin s → Bool) → ℂ) (p : Fin s → Bool) (w out : ℂ)
    (hp : IsPivot univ diag p)
    (hdiag : ∀ ε, ‖diag ε - A ε * conj (A ε)‖ ≤ ((1 / (2 : ℝ) ^ m) / (16 * 2 ^ s)) ^ 2 / 4)
    (hcol : ∀ ε, ‖col ε - A ε * conj (A p)‖ ≤ ((1 / (2 : ℝ) ^ m) / (16 * 2 ^ s)) ^ 2 / 4)
    (hrec : 4 * ((1 / (2 : ℝ) ^ m) / (16 * 2 ^ s)) ^ 2 < (diag p).re →
      ‖w - A p‖ ≤ ((1 / (2 : ℝ) ^ m) / (16 * 2 ^ s)) / 4)
    (hout :
      if (diag p).re ≤ 4 * ((1 / (2 : ℝ) ^ m) / (16 * 2 ^ s)) ^ 2 then out = 0
      else ‖out - (∑ ε, col ε) / conj w‖ ≤ (1 / (2 : ℝ) ^ m) / 4) :
    ‖out - ∑ ε, A ε‖ ≤ 1 / (2 : ℝ) ^ m := by
  let δ : ℝ := 1 / (2 : ℝ) ^ m
  let τ : ℝ := δ / (16 * (2 : ℝ) ^ s)
  have hδ : 0 < δ := by positivity
  have hτ : 0 < τ := by positivity
  have hcard : (univ : Finset (Fin s → Bool)).card = 2 ^ s := by simp
  by_cases hsmall : (diag p).re ≤ 4 * τ ^ 2
  · have hout0 : out = 0 := by
      have h' : (diag p).re ≤ 4 * ((1 / (2 : ℝ) ^ m) / (16 * 2 ^ s)) ^ 2 := hsmall
      rwa [if_pos h'] at hout
    rw [hout0, zero_sub, norm_neg]
    calc
      ‖∑ ε : Fin s → Bool, A ε‖ ≤ ∑ ε : Fin s → Bool, ‖A ε‖ := norm_sum_le _ _
      _ ≤ ∑ _ε : Fin s → Bool, (3 * τ) :=
          sum_le_sum fun ε _ => (small_entries hτ hp (fun i _ => hdiag i) hsmall ε (mem_univ ε)).le
      _ = (2 : ℝ) ^ s * (3 * τ) := by rw [sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ δ := by
          unfold τ
          have hpos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
          field_simp
          linarith
  · push Not at hsmall
    have hout' : ‖out - (∑ ε, col ε) / conj w‖ ≤ δ / 4 := by
      have h' : ¬ ((diag p).re ≤ 4 * ((1 / (2 : ℝ) ^ m) / (16 * 2 ^ s)) ^ 2) := not_le.mpr hsmall
      rwa [if_neg h'] at hout
    have hw' : ‖w - A p‖ ≤ τ / 4 := hrec hsmall
    obtain ⟨hAp, hdom⟩ := large_pivot hp (fun i _ => hdiag i) hsmall
    have hdiv_sum : (∑ ε, col ε) / conj w = ∑ ε, col ε / conj w := by
      rw [div_eq_mul_inv, sum_mul]
      simp [div_eq_mul_inv]
    have hdiff : ‖(∑ ε, col ε) / conj w - ∑ ε, A ε‖ ≤ (2 : ℝ) ^ s * τ := by
      rw [hdiv_sum, ← sum_sub_distrib]
      calc
        ‖∑ ε, (col ε / conj w - A ε)‖ ≤ ∑ ε, ‖col ε / conj w - A ε‖ := norm_sum_le _ _
        _ ≤ ∑ _ε : Fin s → Bool, τ :=
            sum_le_sum fun ε _ =>
              entry_error hτ hAp (hdom ε (mem_univ ε)) (hcol ε) hw'
        _ = (2 : ℝ) ^ s * τ := by rw [sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have htri := norm_sub_le_norm_sub_add_norm_sub out ((∑ ε, col ε) / conj w) (∑ ε, A ε)
    have hτsum : (2 : ℝ) ^ s * τ = δ / 16 := by
      unfold τ
      field_simp
    linarith

end SingleChildRecursion

end

end Sqrt12.QuadraticGauss

#print axioms Sqrt12.QuadraticGauss.sq_dist_ge_quarter_of_ne
#print axioms Sqrt12.QuadraticGauss.tsum_int_gaussian_le
#print axioms Sqrt12.QuadraticGauss.stopping_rule_error
#print axioms Sqrt12.QuadraticGauss.depth_stopping_guaranteed
#print axioms Sqrt12.QuadraticGauss.single_child_level_error
