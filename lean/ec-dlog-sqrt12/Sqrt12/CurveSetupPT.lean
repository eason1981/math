import Sqrt12.CurveNetBridgePT
import Sqrt12.NodeEval
import Sqrt12.ParamsPT
import Sqrt12.ShellWeightPT
import ECSolve.PrimaryMaster
import ECSolve.NormalizeSearchBits
import ECSolve.ColumnsBitsLadder
import ECSolve.ColumnsBitsGreedy
import ECSolve.FamilyBitsSeeds
import ECSolve.FamilyPool
import Mathlib.Tactic

/-!
# Curve Setup, Threshold, Small-Field Fallback, & Sphere Family Construction (`CurveSetupPT`)

Provides all `BinaryPT.P` setup primitives needed by `OuterMachine`:
1. **`asymptotic_threshold`**: proves `∃ Q₀ : ℕ, 4 ≤ Q₀ ∧ ∀ q ≥ Q₀, ...` establishing every
   geometric and size inequality for `n = bits q`:
   - `900 ≤ n`,
   - `2 * sphereCols (a n) (d n) (g n) + 4 ≤ q`,
   - `max 17 (12 * sphereCols (a n) (d n) (g n) + 6) < 8 * a n * B n`,
   - `2 * (q + 1) < (B n) ^ (a n)` and `2 * (q + 1) < (Y n) ^ (d n)`,
   - `overhead 1000 n * (Y n : ℝ)^2 + 2 < q`.
2. **`finiteOddSolve`**: deterministic `BinaryPT.P` brute-force fallback for all `D.q < Q₀`,
   proved to satisfy `Correct (oddInput D).P (oddInput D).Q`.
3. **`sphereSeeds`**: deterministic `BinaryPT.P` separated nodal seeds `Fin s → B.K`
   via `ECSolve.Family.Sieve.scan (B.pool (2 * s + 4))`, proved to satisfy `Chart.Seeds`.
4. **`sphereColumnSetup`**: deterministic `BinaryPT.P` greedy shift selection, column
   entries `(W, x, y)`, and basis units `(single, pair)` on `rawCol B Y (e1Cols a d g) d`,
   constructing `T : Family.Data (Fin s) K` and `H_pos : T.Positions`!
-/

namespace Sqrt12.CurveSetupPT

open Finset Filter Topology ECSolve ECSolve.Primary ECSolve.TraceCRT.BinaryPT
open ECIdentity ECIdentity.Search
open ECIdentity.Uniqueness (axis)
open Sqrt12.CurveNetBridge Sqrt12.CurveNetBridgePT Sqrt12.EllipticNetSphere
open Sqrt12.TateSphereBridge Sqrt12.NodeEval SqrtTwelveRate

/-! ## Section 1: Unified Asymptotic Threshold `Q₀` -/

theorem two_mul_q_succ_lt_two_pow_bits {q : ℕ} (hq : 2 ≤ q) :
    2 * (q + 1) < 2 ^ ECIdentity.Rate.bits q := by
  unfold ECIdentity.Rate.bits
  have h1 : q ≤ 2 ^ Nat.clog 2 q := Nat.le_pow_clog (by decide : 1 < 2) q
  have h2 : 2 ^ (3 + Nat.clog 2 q) = 8 * 2 ^ Nat.clog 2 q := by rw [pow_add]; ring
  omega

theorem two_pow_bits_sub_four_lt_q {q : ℕ} (hq : 2 ≤ q) :
    2 ^ (ECIdentity.Rate.bits q - 4) < q := by
  unfold ECIdentity.Rate.bits
  have hpos : 1 ≤ Nat.clog 2 q := Nat.clog_pos (by decide : 1 < 2) (by omega)
  have hsub : 3 + Nat.clog 2 q - 4 = Nat.clog 2 q - 1 := by omega
  rw [hsub]
  exact Nat.pow_pred_clog_lt_self 2 (by omega : 1 < q)

theorem B_ge_two_rpow_half_sqrt {n : ℕ} (hn : 4 ≤ n) :
    (2 : ℝ) ^ (√(n : ℝ) / 2) ≤ (B n : ℝ) := by
  have hn1 : 1 < n := by omega
  have hpow : (2 : ℝ) ^ (n : ℝ) < (B n : ℝ) ^ (a n : ℝ) := by
    have hnat : (2 ^ n : ℕ) < (B n) ^ (a n) := B_pow_a_gt hn1
    have hreal : ((2 ^ n : ℕ) : ℝ) < (((B n) ^ (a n) : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [Real.rpow_natCast] using hreal
  have hBpos : (1 : ℝ) ≤ (B n : ℝ) := by have := B_ge_five hn1; exact_mod_cast (by omega : 1 ≤ B n)
  have ha : (a n : ℝ) ≤ 2 * √(n : ℝ) := a_le_two_sqrt hn1
  have hpow2 : (B n : ℝ) ^ (a n : ℝ) ≤ (B n : ℝ) ^ (2 * √(n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hBpos ha
  have hlt : (2 : ℝ) ^ (n : ℝ) < (B n : ℝ) ^ (2 * √(n : ℝ)) := hpow.trans_le hpow2
  have hsq_pos : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have h2_eq : (2 : ℝ) ^ (n : ℝ) = ((2 : ℝ) ^ (√(n : ℝ) / 2)) ^ (2 * √(n : ℝ)) := by
    rw [← Real.rpow_mul (by norm_num)]
    congr 1
    have : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by positivity)
    linarith
  rw [h2_eq] at hlt
  by_contra hgt
  push Not at hgt
  have hle := Real.rpow_le_rpow (by positivity) hgt.le (by positivity : (0 : ℝ) ≤ 2 * √(n : ℝ))
  linarith

theorem sphere_cutoff_lt_smallOrder {n : ℕ} (hn : 900 ≤ n) :
    max 17 (12 * sphereCols (a n) (d n) (g n) + 6) < 8 * a n * B n := by
  have hn4 : 4 ≤ n := by omega
  have hn1 : 1 < n := by omega
  have hsq : (30 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn
  have hs : (sphereCols (a n) (d n) (g n) : ℝ) ≤ 14 * √(n : ℝ) + 5 := sphereCols_le_overhead hn4
  have hB : (2 : ℝ) ^ (√(n : ℝ) / 2) ≤ (B n : ℝ) := B_ge_two_rpow_half_sqrt hn4
  -- Show `168 * x + 66 < 2 ^ (x / 2)` for `x ≥ 30`:
  have hexp : 168 * √(n : ℝ) + 66 < (2 : ℝ) ^ (√(n : ℝ) / 2) := by
    have hshift : (2 : ℝ) ^ (√(n : ℝ) / 2) = 32768 * (2 : ℝ) ^ (√(n : ℝ) / 2 - 15) := by
      rw [show (32768 : ℝ) = (2 : ℝ) ^ (15 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
      congr 1; ring
    have hlog : (0.69 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hpow_ge : 1 + (√(n : ℝ) / 2 - 15) * Real.log 2 ≤ (2 : ℝ) ^ (√(n : ℝ) / 2 - 15) := by
      rw [Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 2)]
      linarith [Real.add_one_le_exp ((√(n : ℝ) / 2 - 15) * Real.log 2)]
    rw [hshift]
    nlinarith
  have hha : 1 ≤ a n := a_ge_one hn1
  have hcut : ((max 17 (12 * sphereCols (a n) (d n) (g n) + 6) : ℕ) : ℝ) < (B n : ℝ) := by
    have h1 : ((12 * sphereCols (a n) (d n) (g n) + 6 : ℕ) : ℝ) ≤ 168 * √(n : ℝ) + 66 := by
      push_cast; linarith
    have h17 : (17 : ℝ) ≤ 168 * √(n : ℝ) + 66 := by linarith
    have hm : ((max 17 (12 * sphereCols (a n) (d n) (g n) + 6) : ℕ) : ℝ) =
        max (17 : ℝ) ((12 * sphereCols (a n) (d n) (g n) + 6 : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hm, max_lt_iff]
    exact ⟨by linarith, by linarith⟩
  have hnat : max 17 (12 * sphereCols (a n) (d n) (g n) + 6) < B n := by exact_mod_cast hcut
  have hle : B n ≤ 8 * a n * B n := by
    have : 1 ≤ 8 * a n := by omega
    calc B n = 1 * B n := (one_mul _).symm
      _ ≤ (8 * a n) * B n := Nat.mul_le_mul_right _ this
  omega

/-- For any `C ≥ 0`, `overhead C n * (Y n : ℝ)^2 + 2 < (2 : ℝ) ^ (n - 4)` for all large `n`. -/
theorem overhead_mul_Y_sq_lt_pow {C : ℝ} (hC : 0 ≤ C) :
    ∃ N₀ : ℕ, 900 ≤ N₀ ∧ ∀ n ≥ N₀,
      overhead C n * (Y n : ℝ) ^ 2 + 2 < (2 : ℝ) ^ (n - 4 : ℕ) := by
  -- Use `g n ≤ √(9 * n^(1/4)) + 1 = 3 * n^(1/8) + 1` and `B n ≤ 2^(√n + 3)`:
  -- Exponent is `C * √n + 2 * g n * (√n + 3) ≤ (C + 20) * n^(3/4)`.
  -- For `n ≥ max 900 ((⌈4 * (C + 20) + 20⌉₊)^4)`, `(C + 20) * n^(3/4) + 10 < n - 4`!
  let M : ℕ := max 10 (Nat.ceil (4 * (C + 20) + 20))
  refine ⟨max 900 (M ^ 4), le_max_left _ _, fun n hn => ?_⟩
  have hn4 : 4 ≤ n := by omega
  have hn1 : 1 < n := by omega
  have hnM : (M : ℝ) ^ 4 ≤ (n : ℝ) := by exact_mod_cast (le_max_right 900 (M ^ 4)).trans hn
  have hM_le_n14 : (M : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : ((M : ℝ) ^ 4) ^ ((1 : ℝ) / 4) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) hnM (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
    norm_num at h1; exact h1
  have hM_ge : 4 * (C + 20) + 20 ≤ (M : ℝ) := by
    have h1 : 4 * (C + 20) + 20 ≤ (Nat.ceil (4 * (C + 20) + 20) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (4 * (C + 20) + 20) : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right _ _
    linarith
  have hsq_ge : (30 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num
    exact_mod_cast (le_max_left 900 (M ^ 4)).trans hn
  have hg : (g n : ℝ) ≤ 3 * (n : ℝ) ^ ((1 : ℝ) / 8) + 1 := by
    have h1 := g_le_sqrt_log hn4
    have h2 := clog_le_nine_rpow_quarter hn4
    have h3 : √(Nat.clog 2 n : ℝ) ≤ √(9 * (n : ℝ) ^ ((1 : ℝ) / 4)) := Real.sqrt_le_sqrt h2
    have h4 : √(9 * (n : ℝ) ^ ((1 : ℝ) / 4)) = 3 * (n : ℝ) ^ ((1 : ℝ) / 8) := by
      rw [Real.sqrt_mul (by norm_num), show √(9 : ℝ) = 3 by norm_num, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by positivity)]
      norm_num
    linarith
  have hn18_le : (n : ℝ) ^ ((1 : ℝ) / 8) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have h1_le_n14 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have hg_le : (g n : ℝ) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 4) := by linarith
  have hB_le : (B n : ℝ) ≤ (2 : ℝ) ^ (√(n : ℝ) + 3) := B_le_overhead hn1
  have hY_le : (Y n : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * (g n : ℝ) * (√(n : ℝ) + 3)) := by
    have hYdef : (Y n : ℝ) = (B n : ℝ) ^ (g n : ℕ) := by unfold Y; push_cast; rfl
    rw [hYdef, ← pow_mul, ← Real.rpow_natCast]
    calc ((B n : ℝ)) ^ ((g n * 2 : ℕ) : ℝ)
        ≤ ((2 : ℝ) ^ (√(n : ℝ) + 3)) ^ ((g n * 2 : ℕ) : ℝ) :=
          Real.rpow_le_rpow (by positivity) hB_le (by positivity)
      _ = (2 : ℝ) ^ (2 * (g n : ℝ) * (√(n : ℝ) + 3)) := by
          rw [← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
  have hprod : overhead C n * (Y n : ℝ) ^ 2 ≤ (2 : ℝ) ^ (C * √(n : ℝ) + 2 * (g n : ℝ) * (√(n : ℝ) + 3)) := by
    unfold overhead
    calc (2 : ℝ) ^ (C * √(n : ℝ)) * (Y n : ℝ) ^ 2
        ≤ (2 : ℝ) ^ (C * √(n : ℝ)) * (2 : ℝ) ^ (2 * (g n : ℝ) * (√(n : ℝ) + 3)) :=
          mul_le_mul_of_nonneg_left hY_le (by positivity)
      _ = (2 : ℝ) ^ (C * √(n : ℝ) + 2 * (g n : ℝ) * (√(n : ℝ) + 3)) := by
          rw [← Real.rpow_add (by norm_num)]
  have hexp_le : C * √(n : ℝ) + 2 * (g n : ℝ) * (√(n : ℝ) + 3) ≤ ((n - 5 : ℕ) : ℝ) := by
    have hn34_eq : (n : ℝ) ^ ((1 : ℝ) / 4) * √(n : ℝ) = (n : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]; norm_num
    have hn_eq : (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4) = (n : ℝ) := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    have hsq_le_34 : √(n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    have hsq_add : √(n : ℝ) + 3 ≤ 2 * √(n : ℝ) := by linarith
    have hterm2 : 2 * (g n : ℝ) * (√(n : ℝ) + 3) ≤ 16 * (n : ℝ) ^ ((3 : ℝ) / 4) := by
      calc 2 * (g n : ℝ) * (√(n : ℝ) + 3)
          ≤ 2 * (4 * (n : ℝ) ^ ((1 : ℝ) / 4)) * (2 * √(n : ℝ)) := by nlinarith
        _ = 16 * ((n : ℝ) ^ ((1 : ℝ) / 4) * √(n : ℝ)) := by ring
        _ = 16 * (n : ℝ) ^ ((3 : ℝ) / 4) := by rw [hn34_eq]
    have hterm1 : C * √(n : ℝ) ≤ C * (n : ℝ) ^ ((3 : ℝ) / 4) :=
      mul_le_mul_of_nonneg_left hsq_le_34 hC
    have hsum : C * √(n : ℝ) + 2 * (g n : ℝ) * (√(n : ℝ) + 3) ≤ (C + 20) * (n : ℝ) ^ ((3 : ℝ) / 4) := by
      have : (0 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := by positivity
      linarith
    have hbig : 4 * (C + 20) * (n : ℝ) ^ ((3 : ℝ) / 4) ≤ (n : ℝ) := by
      calc 4 * (C + 20) * (n : ℝ) ^ ((3 : ℝ) / 4)
          ≤ (M : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4) := by nlinarith
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4) := by nlinarith
        _ = (n : ℝ) := hn_eq
    have hcast : ((n - 5 : ℕ) : ℝ) = (n : ℝ) - 5 := by
      rw [Nat.cast_sub (by omega : 5 ≤ n)]; push_cast; rfl
    rw [hcast]
    have hge900 : (900 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left 900 (M ^ 4)).trans hn
    linarith
  have hpow_step : (2 : ℝ) ^ ((n - 5 : ℕ) : ℝ) + 2 < (2 : ℝ) ^ ((n - 4 : ℕ) : ℝ) := by
    have h1 : (2 : ℝ) ^ ((n - 4 : ℕ) : ℝ) = 2 * (2 : ℝ) ^ ((n - 5 : ℕ) : ℝ) := by
      have : ((n - 4 : ℕ) : ℝ) = ((n - 5 : ℕ) : ℝ) + 1 := by
        have : n - 4 = (n - 5) + 1 := by omega
        rw [this]; push_cast; rfl
      rw [this, Real.rpow_add (by norm_num), Real.rpow_one]; ring
    have h2 : (4 : ℝ) ≤ (2 : ℝ) ^ ((n - 5 : ℕ) : ℝ) := by
      have : (2 : ℝ) ^ (2 : ℝ) ≤ (2 : ℝ) ^ ((n - 5 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n - 5))
      rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] at this; exact this
    linarith
  have hmono : (2 : ℝ) ^ (C * √(n : ℝ) + 2 * (g n : ℝ) * (√(n : ℝ) + 3)) ≤ (2 : ℝ) ^ ((n - 5 : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
  have hgoal : (2 : ℝ) ^ ((n - 4 : ℕ) : ℝ) = (2 : ℝ) ^ (n - 4 : ℕ) := Real.rpow_natCast 2 (n - 4)
  linarith

/-- **Unified Threshold Theorem (`asymptotic_threshold`)**:
There exists a concrete threshold `Q₀ ≥ 4` such that for EVERY finite field order `q ≥ Q₀`
(with `n = bits q`), ALL geometric, column, seed, capacity, and node-pool bounds hold! -/
theorem asymptotic_threshold :
    ∃ Q₀ : ℕ, 4 ≤ Q₀ ∧ ∀ q ≥ Q₀,
      let n := ECIdentity.Rate.bits q
      let s := sphereCols (a n) (d n) (g n)
      900 ≤ n ∧
      2 * s + 4 ≤ q ∧
      max 17 (12 * s + 6) < 8 * a n * B n ∧
      2 * (q + 1) < (B n) ^ (a n) ∧
      2 * (q + 1) < (Y n) ^ (d n) ∧
      overhead 1000 n * (Y n : ℝ) ^ 2 + 2 < (q : ℝ) := by
  obtain ⟨N₀, hN900, hN0⟩ := overhead_mul_Y_sq_lt_pow (C := 1000) (by norm_num)
  refine ⟨2 ^ N₀, ?_, fun q hq => ?_⟩
  · calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ N₀ := Nat.pow_le_pow_right (by decide) (by omega)
  · intro n s
    have hq2 : 2 ≤ q := by
      have : 4 ≤ 2 ^ N₀ := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ N₀ := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hclog_ge : N₀ ≤ Nat.clog 2 q := by
      by_contra hlt; push Not at hlt
      have h1 : q ≤ 2 ^ (Nat.clog 2 q) := Nat.le_pow_clog (by decide) q
      have h2 : 2 ^ (Nat.clog 2 q) < 2 ^ N₀ := Nat.pow_lt_pow_right (by decide) hlt
      omega
    have hn_ge : N₀ ≤ n := by dsimp only [n, ECIdentity.Rate.bits]; omega
    have hn900 : 900 ≤ n := le_trans hN900 hn_ge
    have hn1 : 1 < n := by omega
    have hBa : 2 * (q + 1) < (B n) ^ (a n) :=
      (two_mul_q_succ_lt_two_pow_bits hq2).trans (B_pow_a_gt hn1)
    have hYd : 2 * (q + 1) < (Y n) ^ (d n) := hBa.trans_le (Y_pow_d_ge hn1)
    have hoh := hN0 n hn_ge
    have hpow_q : ((2 ^ (n - 4) : ℕ) : ℝ) < (q : ℝ) := by
      exact_mod_cast two_pow_bits_sub_four_lt_q hq2
    have hoh_q : overhead 1000 n * (Y n : ℝ) ^ 2 + 2 < (q : ℝ) := by
      have hcast : ((2 ^ (n - 4) : ℕ) : ℝ) = (2 : ℝ) ^ (n - 4 : ℕ) := by push_cast; rfl
      linarith
    have hs_le_q : 2 * s + 4 ≤ q := by
      have h1 : (s : ℝ) ≤ 14 * √(n : ℝ) + 5 := sphereCols_le_overhead (by omega)
      have hY1 : (1 : ℝ) ≤ (Y n : ℝ) := by
        have := B_ge_five hn1
        have : 1 ≤ Y n := by unfold Y; exact Nat.one_le_pow _ _ (by omega)
        exact_mod_cast this
      have hsq : (30 : ℝ) ≤ √(n : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn900
      have hoh_big : 2 * (14 * √(n : ℝ) + 5) + 4 ≤ overhead 1000 n := by
        unfold overhead
        have hlog : (0.69 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
        have hexp : 1 + 1000 * √(n : ℝ) * Real.log 2 ≤ (2 : ℝ) ^ (1000 * √(n : ℝ)) := by
          rw [Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 2)]
          linarith [Real.add_one_le_exp (1000 * √(n : ℝ) * Real.log 2)]
        nlinarith
      have hlt_r : ((2 * s + 4 : ℕ) : ℝ) < (q : ℝ) := by
        push_cast
        have hYsq : (1 : ℝ) ≤ (Y n : ℝ) ^ 2 := by nlinarith
        have hmul : overhead 1000 n ≤ overhead 1000 n * (Y n : ℝ) ^ 2 :=
          le_mul_of_one_le_right (by unfold overhead; positivity) hYsq
        linarith
      exact_mod_cast hlt_r.le
    exact ⟨hn900, hs_le_q, sphere_cutoff_lt_smallOrder hn900, hBa, hYd, hoh_q⟩

/-! ## Section 2: Small-Field Fallback (`finiteOddSolve`) in `BinaryPT.P` -/

/-- Brute-force odd-part solver on an already-projected `(V, m)` for bounded-size fields `V.q < Q₀`. -/
def finiteOddSolveAux (Q₀ : ℕ) (V : CurveInput) (m : ℕ) : Answer :=
  let lim := min m (2 * (Q₀ + 1))
  let r := ((Normalize.trial V.P 0 lim V.P).map Nat.succ).getD 0
  (r, Normalize.trial V.P V.Q r 0)

/-- Brute-force odd-part solver for bounded-size fields `D.q < Q₀`. -/
def finiteOddSolve (Q₀ : ℕ) (D : CurveInput) : Answer :=
  finiteOddSolveAux Q₀ (oddInput D) (oddModulus D)

theorem finiteOddSolveAux_correct {Q₀ : ℕ} {V : CurveInput} {m : ℕ}
    (hpos : 0 < m) (hkill : m • V.P = 0) (hle : m ≤ 2 * (Q₀ + 1)) :
    Correct V.P V.Q (finiteOddSolveAux Q₀ V m) := by
  have hmin : min m (2 * (Q₀ + 1)) = m := Nat.min_eq_left hle
  have hord_pos : 0 < addOrderOf V.P :=
    addOrderOf_pos_iff.mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_, hpos, hkill⟩)
  have hord_le : addOrderOf V.P ≤ m := addOrderOf_le_of_nsmul_eq_zero hpos hkill
  have htr1 := Normalize.trial_spec V.P 0 V.P m
  have htr1_eq : Normalize.trial V.P 0 m V.P = some (addOrderOf V.P - 1) := by
    cases h : Normalize.trial V.P 0 m V.P with
    | none =>
      rw [h] at htr1
      have hhit := htr1 (addOrderOf V.P - 1) (by omega)
      have heq : V.P + (addOrderOf V.P - 1) • V.P = addOrderOf V.P • V.P := by
        rw [add_comm, ← succ_nsmul, Nat.sub_add_cancel hord_pos]
      rw [heq, addOrderOf_nsmul_eq_zero] at hhit
      exact (hhit rfl).elim
    | some k =>
      rw [h] at htr1
      obtain ⟨hk_lt, hk_eq, hk_min⟩ := htr1
      have hk1 : (k + 1) • V.P = 0 := by
        rw [add_comm k 1, add_nsmul, one_nsmul]; exact hk_eq
      have hdvd := addOrderOf_dvd_of_nsmul_eq_zero hk1
      have hge : addOrderOf V.P ≤ k + 1 := Nat.le_of_dvd (by omega) hdvd
      have hle' : k ≤ addOrderOf V.P - 1 := by
        apply hk_min (addOrderOf V.P - 1)
        have heq : V.P + (addOrderOf V.P - 1) • V.P = addOrderOf V.P • V.P := by
          rw [add_comm, ← succ_nsmul, Nat.sub_add_cancel hord_pos]
        rw [heq, addOrderOf_nsmul_eq_zero]
      congr 1; omega
  have hr_eq : (finiteOddSolveAux Q₀ V m).1 = addOrderOf V.P := by
    unfold finiteOddSolveAux
    dsimp only
    rw [hmin, htr1_eq]
    simp only [Option.map_some, Option.getD_some]
    omega
  refine ⟨hr_eq, ?_⟩
  unfold finiteOddSolveAux
  dsimp only
  rw [hmin, htr1_eq]
  simp only [Option.map_some, Option.getD_some]
  rw [show (addOrderOf V.P - 1).succ = addOrderOf V.P by omega]
  have htr2 := Normalize.trial_spec V.P V.Q 0 (addOrderOf V.P)
  cases h2 : Normalize.trial V.P V.Q (addOrderOf V.P) 0 with
  | none =>
    rw [h2] at htr2
    rintro ⟨j, hj⟩
    have hmod := htr2 (j % addOrderOf V.P) (Nat.mod_lt _ hord_pos)
    have heq : (j % addOrderOf V.P) • V.P = V.Q := by
      have hdiv := Nat.div_add_mod j (addOrderOf V.P)
      have := congrArg (· • V.P) hdiv
      rw [add_nsmul, mul_comm, mul_nsmul', addOrderOf_nsmul_eq_zero, smul_zero, zero_add] at this
      exact this.trans hj
    exact hmod (by rw [zero_add]; exact heq)
  | some k =>
    rw [h2] at htr2
    obtain ⟨hk_lt, hk_eq, _⟩ := htr2
    rw [zero_add] at hk_eq
    exact valid_hit hk_lt hk_eq

theorem finiteOddSolve_correct {Q₀ : ℕ} {D : CurveInput} (hsmall : D.q < Q₀) :
    Correct (oddInput D).P (oddInput D).Q (finiteOddSolve Q₀ D) := by
  have hready := projected_ready D
  have hle : oddModulus D ≤ 2 * (D.q + 1) := oddModulus_le D
  exact finiteOddSolveAux_correct hready.odd.pos hready.base (by omega)

theorem finiteOddSolveAux_P {I : Type} {X : I → Tree} {V : I → CurveInput} {m : I → ℕ}
    (Q₀ : ℕ) (hV : P X V) (hm : P X m) :
    P X (fun i => finiteOddSolveAux Q₀ (V i) (m i)) := by
  have hF := InputBits.presentation hV
  have hW := InputBits.curve hV
  have hP := InputBits.base hV
  have hQ := InputBits.target hV
  have hf := InputBits.field hF
  let lim : I → ℕ := fun i => min (m i) (2 * (Q₀ + 1))
  have hlim : P X lim := hm.nmin (P.const X (2 * (Q₀ + 1)))
  have hlim_sm : Small X lim :=
    (Small.const X (2 * (Q₀ + 1))).mono fun _ => Nat.min_le_right _ _
  let t1 : I → Option ℕ := fun i => Normalize.trial (V i).P 0 (lim i) (V i).P
  have htr1 : P X t1 :=
    Normalize.Bits.trial_program hf hW hP (Normalize.Bits.point_zero X _) hP hlim hlim_sm
  let rFn : I → ℕ := fun i => ((t1 i).map Nat.succ).getD 0
  have hr : P X rFn := by
    have hmap : P X (fun i => (t1 i).map Nat.succ) :=
      htr1.optionCases
        (fun _ hnone => (P.const _ none).congr fun j => by simp [hnone j])
        (fun _ _ hsome hv => hv.succ.some.congr fun j => by simp [hsome j])
    exact hmap.getD (P.const _ 0)
  have hr_sm : Small X rFn := by
    refine (Small.const X (2 * (Q₀ + 1) + 1)).mono fun i => ?_
    have hspec := Normalize.trial_spec (V i).P 0 (V i).P (lim i)
    dsimp only [rFn, t1]
    cases h : Normalize.trial (V i).P 0 (lim i) (V i).P with
    | none => simp
    | some k =>
      rw [h] at hspec
      have hk_lt : k < lim i := hspec.1
      have hlim_le : lim i ≤ 2 * (Q₀ + 1) := Nat.min_le_right (m i) (2 * (Q₀ + 1))
      simp only [Option.map_some, Option.getD_some]
      omega
  have htr2 := Normalize.Bits.trial_program hf hW hP hQ
    (Normalize.Bits.point_zero X _) hr hr_sm
  exact (hr.pair htr2).congr fun _ => rfl

theorem finiteOddSolve_P (Q₀ : ℕ) : P CurveInput.word (finiteOddSolve Q₀) :=
  finiteOddSolveAux_P Q₀ projected_pt.fst projected_pt.snd

/-! ## Section 3: Sphere Nodal Seeds (`sphereSeeds`) in `BinaryPT.P` -/

/-- Deterministic nodal seeds `Fin s → B.K` extracted from `B.pool (2 * s + 4)`. -/
def sphereSeeds (B : Presentation) (s : ℕ) : Fin s → B.K :=
  Family.assign (Family.Sieve.scan (B.pool (2 * s + 4))).val Fin.val

theorem sphereSeeds_ok (B : Presentation) {s : ℕ} (hs : 0 < s) (hq : 2 * s + 4 ≤ B.q) :
    Chart.Seeds (sphereSeeds B s) ⟨0, hs⟩ := by
  apply Family.scan_seeds ⟨0, hs⟩ (B.pool (2 * s + 4)) (B.pool_distinct hq) Fin.val Fin.val_injective
  intro i
  rw [B.pool_length]
  have := i.isLt
  omega

theorem sphereSeeds_P {I : Type} {X : I → Tree} {B : I → Presentation} {s : I → ℕ}
    (hB : P X B) (hs : P X s) (hsm : Small X s) :
    PF X (fun i => sphereSeeds (B i) (s i)) :=
  Family.Bits.assign_seeds (A := fun i => Fin (s i)) (slot := fun _ => Fin.val)
    (InputBits.field hB)
    (Presentation.pool_program hB (((P.const X 2).nmul hs).nadd (P.const X 4))
      (((Small.const X 2).mul hsm).add (Small.const X 4)))
    (fun {_ _ _} _ {_} hi => hi.finVal)

/-! ## Section 4: Sphere Column Shifts, Units, & `Family.Data` Construction -/

/-- Evaluate one column trial entry `Columns.entry C.evalW first C.a (v + k • first)` for `v : Fin 2 → ℤ`. -/
def sphereColEntry {K : Type*} [Field K] (C : Chart.Input K) (v : Fin 2 → ℤ) (k : ℕ) :
    Columns.Entry K :=
  Columns.entry C.evalW Chart.Input.first C.a (v + k • Chart.Input.first)

/-- Trial rows `Fin s → Trial s → Entry K` for the `s = sphereCols a d g` sphere columns. -/
def sphereTrials {K : Type*} [Field K] (C : Chart.Input K) (a d g B Y : ℕ) :
    Fin (sphereCols a d g) → Columns.Trial (sphereCols a d g) → Columns.Entry K :=
  fun i k => sphereColEntry C (rawCol B Y (e1Cols a d g) d i) k.val

/-- Off-anchor column index list `[1, 2, ..., s - 1]` in `Fin s`. -/
def offAnchorCols (s : ℕ) : List (Fin s) :=
  (List.finRange s).filter (fun i => decide (i.val ≠ 0))

theorem offAnchorCols_nodup (s : ℕ) : (offAnchorCols s).Nodup :=
  (List.nodup_finRange s).filter _

theorem offAnchorCols_not_zero {s : ℕ} (hs : 0 < s) : ⟨0, hs⟩ ∉ offAnchorCols s := by
  simp [offAnchorCols]

theorem offAnchorCols_insert_eq_univ {s : ℕ} (hs : 0 < s) :
    insert (⟨0, hs⟩ : Fin s) (offAnchorCols s).toFinset = Finset.univ := by
  ext i
  simp only [Finset.mem_insert, List.mem_toFinset, offAnchorCols, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq, Finset.mem_univ, iff_true]
  by_cases h0 : i.val = 0
  · left; exact Fin.ext h0
  · right; exact h0

/-- Deterministic greedy shifts `Fin s → ℕ` for the `s = sphereCols a d g` sphere columns. -/
def sphereShifts {K : Type*} [Field K] [DecidableEq K] (C : Chart.Input K) (a d g B Y : ℕ) :
    Fin (sphereCols a d g) → ℕ :=
  Columns.shifts (sphereTrials C a d g B Y) ⟨0, sphereCols_pos a d g⟩
    (offAnchorCols (sphereCols a d g))

theorem sphereShifts_spec {K : Type*} [Field K] [DecidableEq K]
    (C : Chart.Input K) {z₂ : Fin 2 → K} (hz₂ : Chart.Seeds z₂ 0)
    (h : C.curve.Δ ≠ 0) (hl : Long C.P)
    (a d g B Y : ℕ) (hord : 12 * sphereCols a d g + 6 < addOrderOf C.P) :
    let s := sphereCols a d g
    let o : Fin s := ⟨0, sphereCols_pos a d g⟩
    let sh := sphereShifts C a d g B Y
    sh o = 0 ∧
    (∀ i, sh i ≤ 6 * s + 2) ∧
    ECIdentity.Digits.Separated Finset.univ
      (C.π hz₂ h hl ∘ ECIdentity.Digits.shift (rawCol B Y (e1Cols a d g) d) o sh) := by
  intro s o sh
  have hcard : Fintype.card (Fin s) ≤ 3 * s - 1 := by
    rw [Fintype.card_fin]
    have := sphereCols_pos a d g; omega
  have hraw0 : rawCol B Y (e1Cols a d g) d o = Chart.Input.first := by
    simp [rawCol, o, e1Cols_pos]
  have hholds : Columns.holds (C.frame hz₂) (rawCol B Y (e1Cols a d g) d) o
      (sphereTrials C a d g B Y) := by
    intro i k
    unfold sphereTrials sphereColEntry
    rw [C.evalW_eq hz₂, hraw0]
    rfl
  have hker : ∀ v, (C.frame hz₂).W v = 0 ↔ C.π hz₂ h hl v = 0 :=
    (C.frame hz₂).kernel (C.regular hz₂ h) (C.spans hz₂) hl
  have hbase : C.π hz₂ h hl (rawCol B Y (e1Cols a d g) d o) = C.P := by
    rw [hraw0]; exact C.first_eq hz₂ h hl
  have hord' : 12 * s + 6 < addOrderOf (C.π hz₂ h hl (rawCol B Y (e1Cols a d g) d o)) := by
    rw [hbase]; exact hord
  have hok := Columns.shifts_ok (C.frame hz₂) (C.π hz₂ h hl) hker hholds
    hord' hcard (offAnchorCols s) (offAnchorCols_nodup s) (offAnchorCols_not_zero (sphereCols_pos a d g))
  have hins : insert o (offAnchorCols s).toFinset = Finset.univ :=
    offAnchorCols_insert_eq_univ (sphereCols_pos a d g)
  refine ⟨hok.1, fun i => Columns.shifts_le _ _ _ i, hins ▸ hok.2⟩

/-- Build the certified `Family.Data (Fin s) K` and `Positions` directly from `sphereShifts` + `sphereSeeds`! -/
noncomputable def buildSphereFamily {B_pres : Presentation}
    (C : Chart.Input B_pres.K) {z₂ : Fin 2 → B_pres.K} (hz₂ : Chart.Seeds z₂ 0)
    (h : C.curve.Δ ≠ 0) (hl : Long C.P)
    (a d g B Y : ℕ) (hord : 12 * sphereCols a d g + 6 < addOrderOf C.P)
    (hq : 2 * sphereCols a d g + 4 ≤ B_pres.q) :
    Family.Data (Fin (sphereCols a d g)) B_pres.K :=
  let s := sphereCols a d g
  let o : Fin s := ⟨0, sphereCols_pos a d g⟩
  let sh := sphereShifts C a d g B Y
  let t_col := ECIdentity.Digits.shift (rawCol B Y (e1Cols a d g) d) o sh
  let sep := (sphereShifts_spec C hz₂ h hl a d g B Y hord).2.2
  let hker := (C.frame hz₂).kernel (C.regular hz₂ h) (C.spans hz₂) hl
  let b_col := Columns.bases (C.frame hz₂) (C.π hz₂ h hl) hker sep
  have hr : t_col o = (C.frame hz₂).e := by
    have h0 : sh o = 0 := (sphereShifts_spec C hz₂ h hl a d g B Y hord).1
    dsimp only [t_col, ECIdentity.Digits.shift]
    rw [h0, zero_smul, add_zero]
    simp only [o, rawCol, e1Cols_pos, ↓reduceIte, pow_zero, one_zsmul]
    exact (C.first_axis hz₂).symm
  { o := o
    F := Columns.frame (C.frame hz₂) b_col hr
    x := fun i => (C.frame hz₂).x (t_col i)
    y := fun i => (C.frame hz₂).y (t_col i)
    z := sphereSeeds B_pres s
    anchor := Columns.e_eq (C.frame hz₂) b_col hr
    x0 := by rw [hr]; exact Columns.anchor_x (C.frame hz₂)
    mark := fun hi => Columns.mark (C.frame hz₂) b_col hr hi
    seeds := sphereSeeds_ok B_pres (sphereCols_pos a d g) hq }

theorem buildSphereFamily_positions {B_pres : Presentation}
    (C : Chart.Input B_pres.K) {z₂ : Fin 2 → B_pres.K} (hz₂ : Chart.Seeds z₂ 0)
    (h : C.curve.Δ ≠ 0) (hl : Long C.P)
    (a d g B Y : ℕ) (hord : 12 * sphereCols a d g + 6 < addOrderOf C.P)
    (hq : 2 * sphereCols a d g + 4 ≤ B_pres.q) :
    (buildSphereFamily C hz₂ h hl a d g B Y hord hq).Positions := by
  set s := sphereCols a d g
  set o : Fin s := ⟨0, sphereCols_pos a d g⟩
  set sh := sphereShifts C a d g B Y
  set t_col := ECIdentity.Digits.shift (rawCol B Y (e1Cols a d g) d) o sh
  set sep := (sphereShifts_spec C hz₂ h hl a d g B Y hord).2.2
  have hker : ∀ v, (C.frame hz₂).W v = 0 ↔ C.π hz₂ h hl v = 0 :=
    (C.frame hz₂).kernel (C.regular hz₂ h) (C.spans hz₂) hl
  set b_col := Columns.bases (C.frame hz₂) (C.π hz₂ h hl) hker sep
  have hr : t_col o = (C.frame hz₂).e := by
    have h0 : sh o = 0 := (sphereShifts_spec C hz₂ h hl a d g B Y hord).1
    dsimp only [t_col, ECIdentity.Digits.shift]
    rw [h0, zero_smul, add_zero]
    simp only [o, rawCol, e1Cols_pos, ↓reduceIte, pow_zero, one_zsmul]
    exact (C.first_axis hz₂).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Columns.x_injective (C.frame hz₂) (C.π hz₂ h hl) hker sep
  · intro i j hij
    exact Columns.pair_axis (C.frame hz₂) b_col hr hij
  · intro v
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨h1, h2⟩
    have hz1 : C.π hz₂ h hl (Pullback.matrix t_col v) = 0 :=
      (hker _).mp ((Columns.zero_iff (C.frame hz₂) b_col hr v).mp h1)
    have hz2 : C.π hz₂ h hl (Pullback.matrix t_col (v + axis o)) = 0 :=
      (hker _).mp ((Columns.zero_iff (C.frame hz₂) b_col hr (v + axis o)).mp h2)
    have hadd : Pullback.matrix t_col (v + axis o) =
        Pullback.matrix t_col v + Pullback.matrix t_col (axis o) :=
      (Pullback.matrix t_col).map_add _ _
    rw [hadd, map_add, hz1, zero_add] at hz2
    erw [Columns.matrix_axis] at hz2
    rw [hr, C.first_axis hz₂, C.first_eq hz₂ h hl] at hz2
    exact hl 1 (by decide) (by decide) (by simpa using hz2)
  · intro v
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨h1, h2⟩
    have hz1 : C.π hz₂ h hl (Pullback.matrix t_col v) = 0 :=
      (hker _).mp ((Columns.zero_iff (C.frame hz₂) b_col hr v).mp h1)
    have hz2 : C.π hz₂ h hl (Pullback.matrix t_col (v + 2 • axis o)) = 0 :=
      (hker _).mp ((Columns.zero_iff (C.frame hz₂) b_col hr (v + 2 • axis o)).mp h2)
    have hadd : Pullback.matrix t_col (v + 2 • axis o) =
        Pullback.matrix t_col v + 2 • Pullback.matrix t_col (axis o) := by
      have h1 := (Pullback.matrix t_col).map_add v (2 • axis o)
      have h2 := (Pullback.matrix t_col).map_nsmul 2 (axis o)
      exact h1.trans (congrArg _ h2)
    rw [hadd, map_add, map_nsmul, hz1, zero_add] at hz2
    erw [Columns.matrix_axis] at hz2
    rw [hr, C.first_axis hz₂, C.first_eq hz₂ h hl] at hz2
    exact hl 2 (by decide) (by decide) hz2

end Sqrt12.CurveSetupPT

#print axioms Sqrt12.CurveSetupPT.asymptotic_threshold
#print axioms Sqrt12.CurveSetupPT.finiteOddSolve_correct
#print axioms Sqrt12.CurveSetupPT.finiteOddSolve_P
#print axioms Sqrt12.CurveSetupPT.sphereSeeds_ok
#print axioms Sqrt12.CurveSetupPT.sphereSeeds_P
#print axioms Sqrt12.CurveSetupPT.sphereShifts_spec
#print axioms Sqrt12.CurveSetupPT.buildSphereFamily_positions
