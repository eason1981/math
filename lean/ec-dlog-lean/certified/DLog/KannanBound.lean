/-
Adapted for Lean 4.30.0-rc2 from
https://github.com/kzoacn/math/blob/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/dlog/DLog/KannanBound.lean
Copyright (c) 2026 Kaiyi Zhang. MIT license in DLog/License.lean.
-/
import DLog.License
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-!
# Numerical bounds for a Kannan-type reduction

The finite sequence inequalities and the cost recurrence are hypotheses.
This file proves their mathematical consequences. A separate analysis must
verify them for any specific lattice algorithm or implementation.
-/

namespace DLog.KannanBound

variable {s m : ℕ} {x r : ℕ → ℝ}

/-- The affine contraction gives a useful bound for every intermediate logarithm. -/
theorem halving_bound (h₀ : x 0 ≤ s)
    (hh : ∀ i < m, x (i + 1) ≤ (1 + x i) / 2) (k : ℕ) (hk : k ≤ m) :
    x k ≤ 1 + s / (2 : ℝ) ^ k := by
  induction k with
  | zero => simp only [pow_zero, div_one]; linarith
  | succ k ih =>
    have h := hh k hk
    have h' := ih (by omega)
    rw [pow_succ, ← div_div]
    linarith

/-- Accumulated decrease over the last `k` failures of any subinterval. -/
theorem decrease_bound (hs : ∀ i < m, x (i + 1) ≤ x i - 1 / 8)
    (j k : ℕ) (hj : j + k ≤ m) :
    x (j + k) ≤ x j - k / (8 : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := hs (j + k) (by omega)
    have h' := ih (by omega)
    rw [← Nat.add_assoc, Nat.cast_succ]
    linarith

/-- There are fewer than `⌈log₂(s+1)⌉ + 16` failures. The last logarithm alone
needs to be nonnegative. The statement also covers the degenerate case `s = 0`. -/
theorem failure_bound (h₀ : x 0 ≤ s) (hm : 0 ≤ x m)
    (hh : ∀ i < m, x (i + 1) ≤ (1 + x i) / 2)
    (hs : ∀ i < m, x (i + 1) ≤ x i - 1 / 8) :
    m < Nat.clog 2 (s + 1) + 16 := by
  let j := Nat.clog 2 (s + 1)
  by_cases hj : j ≤ m
  · have hpow : (s : ℝ) < 2 ^ j := by
      exact_mod_cast (Nat.le_pow_clog (by decide : 1 < 2) (s + 1) : s < 2 ^ j)
    have hfrac : (s : ℝ) / 2 ^ j < 1 := (div_lt_one (by positivity)).mpr hpow
    have hmid : x j < 2 := by linarith [halving_bound h₀ hh j hj]
    have hend := decrease_bound hs j (m - j) (by omega)
    rw [Nat.add_sub_of_le hj, Nat.cast_sub hj] at hend
    have hlen : (m : ℝ) < j + 16 := by linarith
    exact_mod_cast hlen
  · change m < j + 16
    omega

/-- The exact contraction factor gives at least one eighth of a bit of decrease. -/
theorem contraction_log : Real.logb 2 (Real.sqrt 3 / 2) ≤ -(1 / 8 : ℝ) := by
  have hs : (Real.sqrt 3 / 2) ^ 8 ≤ (2 : ℝ)⁻¹ := by
    rw [div_pow, show (8 : ℕ) = 2 * 4 by decide, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  have h := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity)
    (by positivity)).mpr hs
  rw [Real.logb_pow, Real.logb_inv, Real.logb_self_eq_one (by norm_num)] at h
  norm_num at h
  linarith

/-- Both logarithmic inequalities follow from the corresponding length-ratio bounds. -/
theorem ratio_step {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hh : v ≤ Real.sqrt (2 * u)) (hs : v ≤ Real.sqrt 3 / 2 * u) :
    Real.logb 2 v ≤ (1 + Real.logb 2 u) / 2 ∧
    Real.logb 2 v ≤ Real.logb 2 u - 1 / 8 := by
  have hu' : 0 < u := by linarith
  have hv' : 0 < v := by linarith
  have hb := (by norm_num : (1 : ℝ) < 2)
  constructor
  · have hsq := (Real.le_sqrt hv'.le (by positivity : 0 ≤ 2 * u)).mp hh
    have h := (Real.logb_le_logb hb (by positivity) (by positivity)).mpr hsq
    rw [Real.logb_pow, Real.logb_mul (by norm_num) hu'.ne', Real.logb_self_eq_one hb] at h
    push_cast at h
    linarith
  · have h := (Real.logb_le_logb hb hv' (by positivity)).mpr hs
    rw [Real.logb_mul (by positivity) hu'.ne'] at h
    linarith [contraction_log]

/-- Direct interface for ratios of a current vector length to a shortest length. -/
theorem ratio_failure_bound (h₀ : Real.logb 2 (r 0) ≤ s) (hr : ∀ i ≤ m, 1 ≤ r i)
    (hh : ∀ i < m, r (i + 1) ≤ Real.sqrt (2 * r i))
    (hs : ∀ i < m, r (i + 1) ≤ Real.sqrt 3 / 2 * r i) :
    m < Nat.clog 2 (s + 1) + 16 := by
  have step (i : ℕ) (hi : i < m) :=
    ratio_step (hr i hi.le) (hr (i + 1) hi) (hh i hi) (hs i hi)
  exact failure_bound (x := fun i => Real.logb 2 (r i)) h₀
    (Real.logb_nonneg (by norm_num) (hr m le_rfl))
    (fun i hi => (step i hi).1) (fun i hi => (step i hi).2)

/-- An elementary power-of-two estimate, including the small exponents. -/
theorem square_le_twice_pow (k : ℕ) : k ^ 2 ≤ 2 * 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k ≤ 2
    · interval_cases k <;> norm_num
    · have hk' : 3 ≤ k := by omega
      have hstep : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by
        nlinarith [Nat.mul_le_mul_left k hk']
      rw [pow_succ (2 : ℕ) k]
      omega

theorem clog_square (s : ℕ) : Nat.clog 2 (s + 2) ^ 2 ≤ 4 * (s + 1) := by
  let k := Nat.clog 2 (s + 2)
  have hk : 0 < k := Nat.clog_pos (by decide) (by omega)
  have hp : 2 ^ k.pred < s + 2 := Nat.pow_pred_clog_lt_self 2 (by omega)
  have hpow : 2 ^ k ≤ 2 * (s + 1) := by
    calc
      2 ^ k = 2 ^ k.pred * 2 := by rw [← pow_succ, show k.pred + 1 = k from Nat.succ_pred_eq_of_pos hk]
      _ ≤ _ := by omega
  change k ^ 2 ≤ 4 * (s + 1)
  have := square_le_twice_pow k
  omega

theorem clog_le_sqrt (s : ℕ) :
    (Nat.clog 2 (s + 2) : ℝ) ≤ 2 * Real.sqrt (s + 1 : ℕ) := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  norm_num
  exact_mod_cast clog_square s

/-- One square-root factor absorbs all lower-dimensional calls. -/
theorem coefficient_le (s : ℕ) :
    (Nat.clog 2 (s + 2) : ℝ) + 24 ≤ 26 * Real.sqrt (s + 1 : ℕ) := by
  have hs : 1 ≤ Real.sqrt (s + 1 : ℕ) := Real.one_le_sqrt.mpr (by exact_mod_cast Nat.le_add_left 1 s)
  linarith [clog_le_sqrt s]

/-- The failure count plus up to eight other calls fits the stated recurrence. -/
theorem calls_le {q : ℕ} (hf : m < Nat.clog 2 (s + 1) + 16) (hq : q ≤ m + 8) :
    q ≤ Nat.clog 2 (s + 1) + 24 := by omega

/-- A numerical recurrence for the cost. The term at zero is interpreted as
`1`, since both powers have exponent zero. -/
def Recurrence (A : ℝ) (T : ℕ → ℝ) : Prop :=
  T 0 ≤ 1 ∧ ∀ s : ℕ, T (s + 1) ≤ ((Nat.clog 2 (s + 2) : ℝ) + 24) * T s +
    A ^ (s + 1) * Real.sqrt (s + 1 : ℕ) ^ (s + 1)

/-- An explicit constant `C = A+26` suffices for every dimension. Only upper
bounds on `T` are needed, so this also applies to nonnegative operation counts. -/
theorem recurrence_bound {A : ℝ} {T : ℕ → ℝ} (hA : 1 ≤ A) (hT : Recurrence A T) (d : ℕ) :
    T d ≤ (A + 26) ^ d * Real.sqrt d ^ d := by
  induction d with
  | zero => simpa only [pow_zero, one_mul] using hT.1
  | succ s ih =>
    let C := A + 26
    let w := Real.sqrt (s + 1 : ℕ)
    have hA' : 0 ≤ A := by linarith
    have hC : 0 ≤ C := by unfold C; linarith
    have hw : 0 ≤ w := Real.sqrt_nonneg _
    have hs : Real.sqrt s ≤ w :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ s)
    have hmain : T s ≤ C ^ s * w ^ s :=
      ih.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hs s)
        (pow_nonneg hC s))
    have hpow : A ^ (s + 1) ≤ A * C ^ s := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA' (by unfold C; linarith) s) hA'
    calc
      T (s + 1) ≤ ((Nat.clog 2 (s + 2) : ℝ) + 24) * T s + A ^ (s + 1) * w ^ (s + 1) :=
        hT.2 s
      _ ≤ 26 * w * (C ^ s * w ^ s) + A * C ^ s * w ^ (s + 1) := by
        refine add_le_add ?_ (mul_le_mul_of_nonneg_right hpow (pow_nonneg hw _))
        exact (mul_le_mul_of_nonneg_left hmain (by positivity :
          0 ≤ (Nat.clog 2 (s + 2) : ℝ) + 24)).trans
          (mul_le_mul_of_nonneg_right (coefficient_le s) (by positivity))
      _ = C ^ (s + 1) * w ^ (s + 1) := by
        unfold C
        rw [pow_succ, pow_succ]
        ring

/-- Quantifier order makes the uniformity in the input sequence explicit. -/
theorem uniform_constant (A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ T : ℕ → ℝ, Recurrence A T →
      ∀ d : ℕ, T d ≤ C ^ d * Real.sqrt d ^ d :=
  ⟨A + 26, by linarith, fun _ hT d => recurrence_bound hA hT d⟩

/-- A single conditional statement linking the ratio analysis to the cost analysis.
The caller supplies, in each positive dimension, a record of the ratios and local
costs. At most eight lower-dimensional calls in addition to the failures are
allowed by this version of the accounting hypothesis. -/
theorem bound_of_ratio_records {A : ℝ} {T : ℕ → ℝ}
    (hA : 1 ≤ A) (hnonneg : ∀ s, 0 ≤ T s) (hbase : T 0 ≤ 1)
    (hstep : ∀ s : ℕ, ∃ (m q : ℕ) (r : ℕ → ℝ),
      Real.logb 2 (r 0) ≤ (s + 1 : ℕ) ∧
      (∀ i ≤ m, 1 ≤ r i) ∧
      (∀ i < m, r (i + 1) ≤ Real.sqrt (2 * r i)) ∧
      (∀ i < m, r (i + 1) ≤ Real.sqrt 3 / 2 * r i) ∧
      q ≤ m + 8 ∧
      T (s + 1) ≤ q * T s + A ^ (s + 1) * Real.sqrt (s + 1 : ℕ) ^ (s + 1))
    (d : ℕ) :
    T d ≤ (A + 26) ^ d * Real.sqrt d ^ d := by
  refine recurrence_bound hA ⟨hbase, ?_⟩ d
  intro s
  obtain ⟨m, q, r, h₀, hr, hh, hs, hq, hT⟩ := hstep s
  have hcount := calls_le (ratio_failure_bound h₀ hr hh hs) hq
  have hcount' : (q : ℝ) ≤ (Nat.clog 2 (s + 2) : ℝ) + 24 := by exact_mod_cast hcount
  exact hT.trans (add_le_add_left (mul_le_mul_of_nonneg_right hcount' (hnonneg s)) _)

end DLog.KannanBound
