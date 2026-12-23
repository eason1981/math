import Sqrt12.InnerMachine
import Sqrt12.SphereRecovery
import Sqrt12.SphereSearchEquiv
import Sqrt12.BranchPrepPT
import Sqrt12.ChartSeedLinear
import Sqrt12.ParamsPT
import Sqrt12.CurveSetupPT
import Mathlib.Tactic

/-!
# Outer Machine Parameters, `overhead` Padding, Threshold `outerQ0`, & Stage Bounds (`OuterParams`)

Establishes all parameter definitions, exact algebraic inequalities, `overhead`-padding
`Small` reductions, `BinaryPT.P` preprocessing/postprocessing programs, and the five
`SqrtTwelveRate` asymptotic bounds needed by `OuterQueryVM` and `OuterMachine`:

1. **`padLenOv n = 2 ^ ceilSqrt n`**:
   Proves `padLenOv n ≤ 2 * overhead 1 n` and `overhead C n ≤ (padLenOv n) ^ ⌈C⌉₊`,
   so padding any input by `List.replicate (padLenOv n) false` makes EVERY `overhead`-bounded
   quantity `Small` with respect to the padded tree while keeping width `O(overhead 1 n)`!
2. **Concrete query/group tuning (`outerHW, outerHC, outerE0, outerKDeg, outerU, outerV, outerVTop`)**:
   Proves exact bounds for `CurveNetBridge.sphereStep_cleared_recover`,
   `SphereRecovery.sphereGroup_liftedSpec`, `SphereRecovery.sphereStep_branch_reverted_eq`,
   and `NodeInputBridge.buildNodeInput_valid`, together with explicit `overhead` bounds.
3. **Inner-call space & time bounds (`outer_innerSpace_le_overhead`, `outer_innerTime_le_nodeTime`)**:
   Combines `InnerMachine.innerSpace_poly`, `InnerMachine.innerTime_bound`,
   `NodeInputBridge.freq_prod_le_overhead_Y4`, `NodeInputBridge.maxGaussDim_pow_le_overhead`,
   `JointWindows.scale_pow_dim_le`, and `NodeEval.lemma_10_3_inner_loops` to establish
   `innerSpace inp ≤ overhead C_S0 n` and `innerTime inp ≤ overhead C_L0 n * nodeTime n`!
4. **Unified threshold `outerQ0` & `BinaryPT.P` small-order/postprocessing helpers**:
   Provides `outerQ0`, `smallOrderAndLog`, and `outerPost` with clean `BinaryPT.P` proofs.
-/

namespace Sqrt12.OuterParams

open Finset Filter Real BigOperators Polynomial
open ECSolve ECSolve.Primary ECSolve.TraceCRT.BinaryPT
open ECIdentity.Rate ECIdentity.Search ECIdentity.Residue
open SqrtTwelveRate
open Sqrt12.PTKit Sqrt12.ParamsPT Sqrt12.NodeTypes Sqrt12.QuadFormBuild
open Sqrt12.GroupLayout Sqrt12.NodeInputBridge Sqrt12.SphereGroupExp
open Sqrt12.SphereGroupBridge Sqrt12.SphereRecovery Sqrt12.CurveNetBridge Sqrt12.CurveNetBridgePT
open Sqrt12.CurveSetupPT Sqrt12.BranchPrepPT Sqrt12.ChartSeedLinear
open Sqrt12.TateSphereBridge Sqrt12.EllipticNetSphere Sqrt12.SphereSearch
open Sqrt12.SphereSearchPT Sqrt12.SphereSearchEquiv Sqrt12.InnerMachine
open Sqrt12.InnerStepPT Sqrt12.JointWindows Sqrt12.JointWindowPT Sqrt12.NodeEval Sqrt12.ExplicitDenom
open Sqrt12.ModularShell Sqrt12.ShellWeightPT Sqrt12.PadicLift

/-! ## Section 1: `overhead 1 n` Padding Length & `Small` Reduction -/

section OverheadPadding

/-- Universal padding length `2 ^ ⌈√n⌉₊`, satisfying `2^√n ≤ padLenOv n ≤ 2 * overhead 1 n`. -/
def padLenOv (n : ℕ) : ℕ := 2 ^ ParamsPT.ceilSqrt n

/-- Unary padding word of length `padLenOv n`. -/
def padTreeOv (n : ℕ) : List Bool := List.replicate (padLenOv n) false

theorem padLenOv_pos (n : ℕ) : 0 < padLenOv n :=
  Nat.two_pow_pos _

theorem padLenOv_ge_rpow_sqrt (n : ℕ) :
    (2 : ℝ) ^ √(n : ℝ) ≤ (padLenOv n : ℝ) := by
  unfold padLenOv
  rw [ParamsPT.ceilSqrt_eq_natCeil, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)

theorem padLenOv_le_two_overhead (n : ℕ) :
    (padLenOv n : ℝ) ≤ 2 * overhead 1 n := by
  unfold padLenOv overhead
  rw [ParamsPT.ceilSqrt_eq_natCeil, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, one_mul]
  have hlt : (⌈√(n : ℝ)⌉₊ : ℝ) < √(n : ℝ) + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  calc (2 : ℝ) ^ (⌈√(n : ℝ)⌉₊ : ℝ)
      ≤ (2 : ℝ) ^ (√(n : ℝ) + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlt.le
    _ = (2 : ℝ) ^ √(n : ℝ) * (2 : ℝ) ^ (1 : ℝ) := Real.rpow_add (by norm_num) _ _
    _ = 2 * (2 : ℝ) ^ √(n : ℝ) := by rw [Real.rpow_one]; ring

/-- EVERY `overhead C n` (`C ≥ 0`) is bounded by `(padLenOv n) ^ ⌈C⌉₊`! -/
theorem overhead_le_padLenOv_pow {C : ℝ} (_hC : 0 ≤ C) (n : ℕ) :
    overhead C n ≤ ((padLenOv n : ℝ)) ^ (Nat.ceil C) := by
  unfold overhead
  have h1 : (2 : ℝ) ^ (C * √(n : ℝ)) ≤ (2 : ℝ) ^ ((Nat.ceil C : ℝ) * √(n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Real.sqrt_nonneg _))
  have h2 : (2 : ℝ) ^ ((Nat.ceil C : ℝ) * √(n : ℝ)) = ((2 : ℝ) ^ √(n : ℝ)) ^ (Nat.ceil C) := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  rw [h2] at h1
  exact h1.trans (pow_le_pow_left₀ (by positivity) (padLenOv_ge_rpow_sqrt n) _)

theorem width_encode_bool_list (l : List Bool) :
    l.length ≤ (encode l).width ∧ (encode l).width ≤ 4 * l.length + 1 := by
  induction l with
  | nil =>
    have h0 : (encode ([] : List Bool)).width = 1 := by decide
    simp only [List.length_nil]
    omega
  | cons b rest ih =>
    have hw : (encode (b :: rest)).width = (encode b).width + (encode rest).width + 1 := rfl
    have hb : 1 ≤ (encode b).width ∧ (encode b).width ≤ 2 := by cases b <;> decide
    simp only [List.length_cons]
    omega

theorem padTreeOv_width_ge (n : ℕ) :
    padLenOv n ≤ (encode (padTreeOv n)).width := by
  have h := (width_encode_bool_list (padTreeOv n)).1
  simpa [padTreeOv] using h

theorem padTreeOv_width_le (n : ℕ) :
    (encode (padTreeOv n)).width ≤ 4 * padLenOv n + 1 := by
  have h := (width_encode_bool_list (padTreeOv n)).2
  simpa [padTreeOv] using h

theorem P.padLenOv {I : Type} {X : I → Tree} {n : I → ℕ}
    (hn : P X n) (hsn : Small X n) :
    P X (fun i => padLenOv (n i)) := by
  have hcs : Small X (fun i => ParamsPT.ceilSqrt (n i)) :=
    hsn.succ.mono fun i => by
      unfold ParamsPT.ceilSqrt
      have := Nat.sqrt_le_self (n i)
      dsimp only; split_ifs <;> omega
  exact (P.const X 2).npow (ParamsPT.P.ceilSqrt hn) hcs

/-- Any function bounded by `overhead C (n i)` is `Small` with respect to any tree containing
`padTreeOv (n i)`! -/
theorem small_of_le_overhead {I : Type} {X : I → Tree} {n f : I → ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hpad : ∀ i, padLenOv (n i) ≤ (X i).width)
    (hf : ∀ i, (f i : ℝ) ≤ overhead C (n i)) :
    Small X f := by
  refine ⟨Nat.ceil C, fun i => ?_⟩
  have h1 : (f i : ℝ) ≤ ((padLenOv (n i) : ℝ)) ^ (Nat.ceil C) :=
    (hf i).trans (overhead_le_padLenOv_pow hC (n i))
  have hnat : f i ≤ (padLenOv (n i)) ^ (Nat.ceil C) := by exact_mod_cast h1
  exact hnat.trans (Nat.pow_le_pow_left ((hpad i).trans (by omega)) _)

end OverheadPadding

/-! ## Section 2: Concrete Query/Group Parameter Formulas & Exact Algebraic Inequalities -/

section TuningFormulas

/-- Elementary `overhead` helper: `n ≤ overhead 4 n` and `√n ≤ overhead 2 n` for `n ≥ 4`. -/
lemma sqrt_le_overhead_two {n : ℕ} (hn : 4 ≤ n) :
    √(n : ℝ) ≤ overhead 2 n := by
  have hsq2 : (2 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn
  have hlog : (0.69 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 2 * √(n : ℝ) * Real.log 2 by positivity)
  have h1 : √(n : ℝ) ≤ 2 * √(n : ℝ) * Real.log 2 := by nlinarith
  calc √(n : ℝ)
      ≤ Real.exp (2 * √(n : ℝ) * Real.log 2) := by nlinarith [sq_nonneg (2 * √(n : ℝ) * Real.log 2)]
    _ = overhead 2 n := by
        unfold overhead
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2)]

lemma B_le_overhead_three {n : ℕ} (hn : 4 ≤ n) :
    (SqrtTwelveRate.B n : ℝ) ≤ overhead 3 n := by
  have hsq2 : (2 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn
  have hB := B_le_overhead (by omega : 1 < n)
  calc (SqrtTwelveRate.B n : ℝ) ≤ (2 : ℝ) ^ (√(n : ℝ) + 3) := hB
    _ ≤ overhead 3 n := by
        unfold overhead
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

lemma nat_const_le_overhead {k n : ℕ} (hn : 4 ≤ n) (hk : k ≤ 2 ^ 10) :
    (k : ℝ) ≤ overhead 5 n := by
  have hsq2 : (2 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn
  have h1 : (k : ℝ) ≤ (2 : ℝ) ^ (10 : ℝ) := by
    rw [show (2 : ℝ) ^ (10 : ℝ) = ((2 ^ 10 : ℕ) : ℝ) by norm_num]
    exact_mod_cast hk
  exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))

/-- Concrete ordinary coordinate bound `H_W` for `CurveNetBridge.sphereStep_cleared_recover`. -/
def outerHW (n : ℕ) : ℕ :=
  let a := aComp n
  let d := dComp n
  let g := gComp n
  let B := BComp n
  let Y := YComp n
  let s := sphereCols a d g
  2 * (1 + s * (6 * s + 2)) * (1 + d * Y * ((2 * a + 4) * B + a * (a * B)) + Y) + 1

/-- Concrete quotient coordinate bound `H_C` (NO factor of `Y`!) for `sphereStep_cleared_recover`. -/
def outerHC (n : ℕ) : ℕ :=
  let a := aComp n
  let d := dComp n
  let g := gComp n
  let B := BComp n
  let s := sphereCols a d g
  (1 + s * (6 * s + 2)) * (B + a * B + 1) + 1

/-- Cleared denominator exponent `e₀` matching `CurveNetBridge.sphereStep_cleared_recover`. -/
def outerE0 (n : ℕ) : ℕ :=
  let d := dComp n
  let Y := YComp n
  8 * (outerHC n + 1) ^ 2 * ((d + 1) * (Y ^ 2 - 1)) +
    8 * (outerHW n) ^ 2 * (4 * d + 1)

/-- Truncation degree `K_deg = max (Y^2 + 1) ((denomDegree s + 1) * e₀)`. -/
def outerKDeg (n : ℕ) : ℕ :=
  let a := aComp n
  let d := dComp n
  let g := gComp n
  let Y := YComp n
  let s := sphereCols a d g
  max (Y ^ 2 + 1) ((denomDegree s + 1) * outerE0 n)

/-- Cone window parameter `U` satisfying `outerKDeg n < tri (outerU n + 1)`. -/
def outerU (n : ℕ) : ℕ := 2 * Nat.sqrt (outerKDeg n) + 2

/-- Cone window parameter `V` satisfying `b * (outerU n + 1) + outerKDeg n + 1 ≤ outerV n` for `b ≤ Y`. -/
def outerV (n : ℕ) : ℕ := YComp n * (outerU n + 1) + outerKDeg n + 1

/-- Top-ball cutoff `V_top` covering all sphere groups (`numCoords ≤ 7 * d`). -/
def outerVTop (n : ℕ) : ℕ :=
  sphereVTop (AComp n) (gComp n) (outerKDeg n) (7 * dComp n)

theorem outerHW_ge_one (n : ℕ) : 1 ≤ outerHW n := by unfold outerHW; dsimp only; omega
theorem outerHC_ge_one (n : ℕ) : 1 ≤ outerHC n := by unfold outerHC; dsimp only; omega
theorem outerKDeg_pos (n : ℕ) : 0 < outerKDeg n := by
  unfold outerKDeg; exact lt_of_lt_of_le (Nat.succ_pos _) (le_max_left _ _)

theorem outerKDeg_ge_Y_sq (n : ℕ) : (YComp n) ^ 2 ≤ outerKDeg n := by
  unfold outerKDeg; exact (Nat.le_succ _).trans (le_max_left _ _)

theorem outerKDeg_ge_cleared (n : ℕ) :
    (denomDegree (sphereCols (aComp n) (dComp n) (gComp n)) + 1) * outerE0 n ≤ outerKDeg n := by
  unfold outerKDeg; exact le_max_right _ _

theorem outerU_tri_gt (n : ℕ) :
    outerKDeg n < ECIdentity.Boxes.tri (outerU n + 1) := by
  unfold outerU ECIdentity.Boxes.tri
  set K := outerKDeg n
  set r := Nat.sqrt K
  have hlt : K < (r + 1) * (r + 1) := Nat.lt_succ_sqrt K
  have hprod : 2 * ((r + 1) * (r + 1)) ≤ (2 * r + 2 + 1) * (2 * r + 2 + 1 + 1) := by nlinarith
  have hdiv : (r + 1) * (r + 1) ≤ (2 * r + 2 + 1) * (2 * r + 2 + 1 + 1) / 2 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by linarith)
  omega

theorem outerV_ge {n b : ℕ} (hb : b ≤ YComp n) :
    b * (outerU n + 1) + outerKDeg n + 1 ≤ outerV n := by
  unfold outerV
  have := Nat.mul_le_mul_right (outerU n + 1) hb
  omega

/-- Exact coordinate bounds for `sphereOrdVec`, `sphereTopVec`, `sphereQuotVec` on ANY
`ValidState` query (`H_sh ≤ budget a B`) and shifts `sh i ≤ 6 * s + 2`! -/
theorem sphereVecs_bounded {n k₀ : ℕ} (hn : 4 ≤ n)
    (hk₀ : k₀ ≤ aComp n) (H_sh : ℤ) (_hH0 : 0 ≤ H_sh) (hH : H_sh ≤ ECIdentity.Shell.budget (aComp n) (BComp n : ℤ))
    (sh : Fin (sphereCols (aComp n) (dComp n) (gComp n)) → ℕ)
    (hsh : ∀ i, sh i ≤ 6 * sphereCols (aComp n) (dComp n) (gComp n) + 2)
    (center : ℤ) (isLog : Bool) (A_q A_q' : ℕ)
    {x : Fin k₀ → ℤ} (hx : x ∈ ECIdentity.Shell.shell k₀ H_sh) :
    (∀ i, (sphereOrdVec (aComp n) (dComp n) (gComp n) (BComp n) (YComp n) k₀ sh center isLog A_q 1 x i).natAbs ≤
        outerHW n) ∧
    (∀ i, ((sphereOrdVec (aComp n) (dComp n) (gComp n) (BComp n) (YComp n) k₀ sh center isLog A_q' 1 x +
            sphereOrdVec (aComp n) (dComp n) (gComp n) (BComp n) (YComp n) k₀ sh center isLog A_q 1 x) i).natAbs ≤
        outerHW n) ∧
    (∀ r : Fin (dComp n), ∀ i,
      (sphereQuotVec (aComp n) (dComp n) (gComp n) (BComp n) k₀ sh center isLog r x i).natAbs ≤
        outerHC n) := by
  have hn1 : 1 < n := by omega
  have hB5 : 5 ≤ BComp n := by rw [BComp_eq hn1]; exact B_ge_five hn1
  have hBpos : 0 < BComp n := by omega
  have hYpos : 0 < YComp n := by
    rw [YComp_eq hn1]; exact pow_pos (by have := B_ge_five hn1; omega) _
  have ha1 : 1 ≤ aComp n := by rw [aComp_eq]; exact a_ge_one hn1
  have hx_bd : ∀ j : Fin k₀, (x j).natAbs ≤ aComp n * BComp n := by
    intro j
    have hsq_sum : ∑ k : Fin k₀, (x k) ^ 2 = H_sh := by
      simpa [ECIdentity.Balanced.normSq] using ECIdentity.Shell.mem_shell.mp hx
    have hxj_sq : (x j) ^ 2 ≤ H_sh := by
      rw [← hsq_sum]
      exact Finset.single_le_sum (fun k _ => sq_nonneg (x k)) (Finset.mem_univ j)
    have hH_le : H_sh ≤ ((aComp n * BComp n : ℕ) : ℤ) ^ 2 := by
      have hhalf : ((BComp n : ℤ) - 1) / 2 ≤ (BComp n : ℤ) := by omega
      have hhalf0 : 0 ≤ ((BComp n : ℤ) - 1) / 2 := by omega
      have hsq : (((BComp n : ℤ) - 1) / 2) ^ 2 ≤ (BComp n : ℤ) ^ 2 := pow_le_pow_left₀ hhalf0 hhalf 2
      have h1 : ECIdentity.Shell.budget (aComp n) (BComp n : ℤ) ≤ (aComp n : ℤ) * (BComp n : ℤ) ^ 2 := by
        unfold ECIdentity.Shell.budget; exact mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
      have ha_sq : (aComp n : ℤ) ≤ (aComp n : ℤ) ^ 2 := by
        have : aComp n ≤ aComp n * aComp n := Nat.le_mul_self _
        exact_mod_cast (show aComp n ≤ (aComp n) ^ 2 by simpa [sq] using this)
      have h2 : (aComp n : ℤ) * (BComp n : ℤ) ^ 2 ≤ (aComp n : ℤ) ^ 2 * (BComp n : ℤ) ^ 2 :=
        mul_le_mul_of_nonneg_right ha_sq (sq_nonneg _)
      have h3 : ((aComp n * BComp n : ℕ) : ℤ) ^ 2 = (aComp n : ℤ) ^ 2 * (BComp n : ℤ) ^ 2 := by
        push_cast; ring
      linarith
    have habs_sq : ((x j).natAbs : ℤ) ^ 2 ≤ ((aComp n * BComp n : ℕ) : ℤ) ^ 2 := by
      rw [Int.natAbs_sq]; exact hxj_sq.trans hH_le
    have habs_nat : (x j).natAbs ^ 2 ≤ (aComp n * BComp n) ^ 2 := by exact_mod_cast habs_sq
    by_contra hlt
    push Not at hlt
    have hgt : (aComp n * BComp n) ^ 2 < (x j).natAbs ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
    omega
  set Hraw := 1 + dComp n * YComp n * ((2 * aComp n + 4) * BComp n + aComp n * (aComp n * BComp n)) + YComp n
  have hord_half : ∀ Aq i,
      (sphereOrdVec (aComp n) (dComp n) (gComp n) (BComp n) (YComp n) k₀ sh center isLog Aq 1 x i).natAbs ≤
        (1 + sphereCols (aComp n) (dComp n) (gComp n) * (6 * sphereCols (aComp n) (dComp n) (gComp n) + 2)) * Hraw := by
    intro Aq i
    apply compensate_bound sh (6 * sphereCols (aComp n) (dComp n) (gComp n) + 2) Hraw hsh
    intro idx
    have hb := rawOrdVec_bound hBpos hYpos center isLog Aq 1 x (aComp n * BComp n) hx_bd idx
    have hk_mul : k₀ * (aComp n * BComp n) ≤ aComp n * (aComp n * BComp n) :=
      Nat.mul_le_mul_right _ hk₀
    have hmul := Nat.mul_le_mul_left (dComp n * YComp n) (Nat.add_le_add_left hk_mul ((2 * aComp n + 4) * BComp n))
    simp only [Int.natAbs_one] at hb
    dsimp only [Hraw]; omega
  refine ⟨fun i => (hord_half A_q i).trans (by
            show (1 + sphereCols (aComp n) (dComp n) (gComp n) * (6 * sphereCols (aComp n) (dComp n) (gComp n) + 2)) * Hraw ≤ outerHW n
            unfold outerHW; dsimp only [Hraw]
            set M := (1 + sphereCols (aComp n) (dComp n) (gComp n) * (6 * sphereCols (aComp n) (dComp n) (gComp n) + 2)) *
              (1 + dComp n * YComp n * ((2 * aComp n + 4) * BComp n + aComp n * (aComp n * BComp n)) + YComp n)
            rw [mul_assoc]; omega),
          fun i => ?_, fun r i => ?_⟩
  · rw [Pi.add_apply]
    have h1 := Int.natAbs_add_le
      (sphereOrdVec (aComp n) (dComp n) (gComp n) (BComp n) (YComp n) k₀ sh center isLog A_q' 1 x i)
      (sphereOrdVec (aComp n) (dComp n) (gComp n) (BComp n) (YComp n) k₀ sh center isLog A_q 1 x i)
    have ha := hord_half A_q' i
    have hb := hord_half A_q i
    have h2 : 2 * ((1 + sphereCols (aComp n) (dComp n) (gComp n) * (6 * sphereCols (aComp n) (dComp n) (gComp n) + 2)) * Hraw) + 1 = outerHW n := by
      unfold outerHW; dsimp only [Hraw]; ring
    omega
  · have hq := compensate_bound sh (6 * sphereCols (aComp n) (dComp n) (gComp n) + 2) (BComp n + aComp n * BComp n + 1) hsh
      (rawQuotVec (aComp n) (dComp n) (gComp n) (BComp n) k₀ center isLog r x)
      (rawQuotVec_bound hBpos center isLog r x (aComp n * BComp n) hx_bd) i
    unfold sphereQuotVec outerHC; dsimp only; omega

/-- Every `ValidState (aComp n) (BComp n) st` produces a query `(isLog, k₀, center, H_sh)`
satisfying `k₀ ≤ aComp n`, `0 ≤ H_sh ≤ budget`, and `center.natAbs < (BComp n)^(2 * aComp n + 4)`
whenever `900 ≤ n`! -/
theorem validState_currentQuery_bounds {n : ℕ} (hn : 900 ≤ n) {st : SearchState}
    (hv : SphereSearchEquiv.ValidState (aComp n) (BComp n : ℤ) st) (hne : st.mode ≠ 4) :
    let q := currentQuery (BComp n : ℤ) st
    q.2.1 ≤ aComp n ∧
    0 ≤ q.2.2.2 ∧
    q.2.2.2 ≤ ECIdentity.Shell.budget (aComp n) (BComp n : ℤ) ∧
    q.2.2.1.natAbs < (BComp n) ^ (2 * aComp n + 4) := by
  have hn4 : 4 ≤ n := by omega
  have hn1 : 1 < n := by omega
  set a := aComp n
  set B := BComp n
  have ha_eq : a = SqrtTwelveRate.a n := aComp_eq n
  have hB_eq : B = SqrtTwelveRate.B n := BComp_eq hn1
  have ha1 : 1 ≤ a := ha_eq ▸ a_ge_one hn1
  have hB5 : 5 ≤ B := hB_eq ▸ B_ge_five hn1
  have hBtoNat : ((B : ℤ)).toNat = B := Int.toNat_natCast B
  have ha_le : (a : ℝ) ≤ 2 * √(n : ℝ) := ha_eq ▸ a_le_two_sqrt hn1
  have hB_ge : (2 : ℝ) ^ (√(n : ℝ) / 2) ≤ (B : ℝ) := hB_eq ▸ B_ge_two_rpow_half_sqrt hn4
  have hsq30 : (30 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn
  -- Show `64 * a^2 < B^2` for `n ≥ 900` (since `64 * a^2 ≤ 256 * n < 2^√n ≤ B^2`):
  have h64a2 : 64 * a ^ 2 < B ^ 2 := by
    have h1 : (64 * a ^ 2 : ℝ) ≤ 256 * (n : ℝ) := by
      have ha2 : (a : ℝ) ^ 2 ≤ (2 * √(n : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) ha_le 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at ha2
      linarith
    have h2 : (256 : ℝ) * (n : ℝ) < (2 : ℝ) ^ √(n : ℝ) := by
      set s := √(n : ℝ)
      have hlog : (0.69 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have harg : (0 : ℝ) ≤ (s - 8) * Real.log 2 := by nlinarith
      have hexp := Real.sum_le_exp_of_nonneg harg 5
      simp [Finset.sum_range_succ, Nat.factorial] at hexp
      have hshift : (2 : ℝ) ^ s = 256 * (2 : ℝ) ^ (s - 8) := by
        rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
        congr 1; ring
      have hpow : (2 : ℝ) ^ (s - 8) = Real.exp ((s - 8) * Real.log 2) := by
        rw [Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 2)]
      have hlb : 0.69 * (s - 8) ≤ (s - 8) * Real.log 2 := by nlinarith
      have h4p : (0.69 * (s - 8)) ^ 4 ≤ ((s - 8) * Real.log 2) ^ 4 :=
        pow_le_pow_left₀ (by nlinarith) hlb 4
      have hnsq : (n : ℝ) = s ^ 2 := (Real.sq_sqrt (by positivity)).symm
      have hpoly : s ^ 2 < (0.69 * (s - 8)) ^ 4 / 24 := by
        -- Since `s ≥ 30`, `0.69 * (s - 8) ≥ 0.5 * s`, so `(0.69*(s-8))^4 / 24 ≥ s^4 / 384 ≥ (900/384)*s^2 > s^2`!
        have h05 : 0.5 * s ≤ 0.69 * (s - 8) := by linarith
        have h4 : (0.5 * s) ^ 4 ≤ (0.69 * (s - 8)) ^ 4 := pow_le_pow_left₀ (by positivity) h05 4
        have hs2 : 900 ≤ s ^ 2 := by nlinarith
        nlinarith
      have hnn1 : 0 ≤ (s - 8) * Real.log 2 := harg
      have hnn2 : 0 ≤ ((s - 8) * Real.log 2) ^ 2 / 2 := by positivity
      have hnn3 : 0 ≤ ((s - 8) * Real.log 2) ^ 3 / 6 := by positivity
      rw [hshift, hpow, hnsq]
      linarith
    have h3 : (2 : ℝ) ^ √(n : ℝ) ≤ (B : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hB_ge 2
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (√(n : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num)] at this
      simpa [show √(n : ℝ) / 2 * (2 : ℕ) = √(n : ℝ) by push_cast; ring] using this
    have hlt : ((64 * a ^ 2 : ℕ) : ℝ) < ((B ^ 2 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast hlt
  have hBpow_pos : 1 ≤ B ^ a := Nat.one_le_pow a B (by omega)
  have hM1_le : stateM1 a B ≤ 16 * a ^ 2 * B ^ (a + 1) := by
    unfold stateM1
    have ha2 : a ≤ a ^ 2 := Nat.le_self_pow (by decide) a
    have h1 : 8 * a * B + 1 + a * (a * B) ≤ 10 * a ^ 2 * B := by
      have : 1 ≤ a ^ 2 * B := Nat.mul_pos (pow_pos (by omega) 2) (by omega)
      have h8 : 8 * a * B ≤ 8 * a ^ 2 * B := by
        have := Nat.mul_le_mul_right B (Nat.mul_le_mul_left 8 ha2)
        simpa only [mul_assoc] using this
      have hsq : a * (a * B) = a ^ 2 * B := by ring
      have h10 : 8 * a ^ 2 * B + a ^ 2 * B + a ^ 2 * B = 10 * a ^ 2 * B := by ring
      omega
    have h2 : (8 * a * B + 1 + a * (a * B)) * B ^ a ≤ 10 * a ^ 2 * B ^ (a + 1) := by
      calc (8 * a * B + 1 + a * (a * B)) * B ^ a
          ≤ (10 * a ^ 2 * B) * B ^ a := Nat.mul_le_mul_right _ h1
        _ = 10 * a ^ 2 * B ^ (a + 1) := by rw [pow_succ]; ring
    have h4 : 4 ≤ 6 * a ^ 2 * B ^ (a + 1) := by
      have : 1 ≤ a ^ 2 * B ^ (a + 1) := Nat.mul_pos (pow_pos (by omega) 2) (pow_pos (by omega) _)
      have : 6 * (a ^ 2 * B ^ (a + 1)) = 6 * a ^ 2 * B ^ (a + 1) := by ring
      omega
    have h16 : 10 * a ^ 2 * B ^ (a + 1) + 6 * a ^ 2 * B ^ (a + 1) = 16 * a ^ 2 * B ^ (a + 1) := by ring
    omega
  have hM2_le : stateM2 a B ≤ 32 * a ^ 2 * B ^ (2 * a + 1) := by
    unfold stateM2
    have hB1 : B ≤ B ^ (a + 1) := by
      calc B = B ^ 1 := (pow_one _).symm
        _ ≤ B ^ (a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : stateM1 a B + 1 + a * (a * B) ≤ 20 * a ^ 2 * B ^ (a + 1) := by
      have h3 : a * (a * B) ≤ a ^ 2 * B ^ (a + 1) := by
        rw [show a * (a * B) = a ^ 2 * B by ring]; exact Nat.mul_le_mul_left _ hB1
      have : 1 ≤ a ^ 2 * B ^ (a + 1) := Nat.mul_pos (pow_pos (by omega) 2) (pow_pos (by omega) _)
      have h20 : 16 * a ^ 2 * B ^ (a + 1) + a ^ 2 * B ^ (a + 1) + a ^ 2 * B ^ (a + 1) + 2 * (a ^ 2 * B ^ (a + 1)) =
          20 * a ^ 2 * B ^ (a + 1) := by ring
      omega
    have h2 : (stateM1 a B + 1 + a * (a * B)) * B ^ a ≤ 20 * a ^ 2 * B ^ (2 * a + 1) := by
      calc (stateM1 a B + 1 + a * (a * B)) * B ^ a
          ≤ (20 * a ^ 2 * B ^ (a + 1)) * B ^ a := Nat.mul_le_mul_right _ h1
        _ = 20 * a ^ 2 * B ^ (2 * a + 1) := by
            rw [mul_assoc, ← pow_add, show a + 1 + a = 2 * a + 1 by omega]
    have h4 : 4 ≤ 12 * a ^ 2 * B ^ (2 * a + 1) := by
      have : 1 ≤ a ^ 2 * B ^ (2 * a + 1) := Nat.mul_pos (pow_pos (by omega) 2) (pow_pos (by omega) _)
      have : 12 * (a ^ 2 * B ^ (2 * a + 1)) = 12 * a ^ 2 * B ^ (2 * a + 1) := by ring
      omega
    have h32 : 20 * a ^ 2 * B ^ (2 * a + 1) + 12 * a ^ 2 * B ^ (2 * a + 1) = 32 * a ^ 2 * B ^ (2 * a + 1) := by ring
    omega
  have h64_lt : 64 * a ^ 2 * B ^ (2 * a + 1) < B ^ (2 * a + 4) := by
    have hlt1 : 64 * a ^ 2 * B ^ (2 * a + 1) < B ^ 2 * B ^ (2 * a + 1) :=
      Nat.mul_lt_mul_of_pos_right h64a2 (pow_pos (by omega) _)
    have heq : B ^ 2 * B ^ (2 * a + 1) = B ^ (2 * a + 3) := by
      rw [← pow_add, show 2 + (2 * a + 1) = 2 * a + 3 by omega]
    have hle : B ^ (2 * a + 3) ≤ B ^ (2 * a + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hU_le : st.extU.natAbs ≤ a * B := by
    have h1 : st.extU.natAbs ≤ st.extRLim.natAbs := by
      have := hv.extU_lo; have := hv.extU_hi; have := hv.extRLim_nonneg; omega
    have h2 : (st.extRLim.natAbs : ℤ) ^ 2 ≤ ECIdentity.Shell.budget a (B : ℤ) := by
      rw [Int.natAbs_sq]
      exact hv.extRLim_sq.trans hv.extH_le
    have h3 : ECIdentity.Shell.budget a (B : ℤ) ≤ ((a * B : ℕ) : ℤ) ^ 2 := by
      have hhalf : ((B : ℤ) - 1) / 2 ≤ (B : ℤ) := by omega
      have hhalf0 : 0 ≤ ((B : ℤ) - 1) / 2 := by omega
      have hsq := pow_le_pow_left₀ hhalf0 hhalf 2
      have ha_sq : (a : ℤ) ≤ (a : ℤ) ^ 2 := by
        exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) a
      unfold ECIdentity.Shell.budget
      have h5 : (a : ℤ) * (((B : ℤ) - 1) / 2) ^ 2 ≤ (a : ℤ) * (B : ℤ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
      have h6 : (a : ℤ) * (B : ℤ) ^ 2 ≤ ((a * B : ℕ) : ℤ) ^ 2 := by
        push_cast; rw [mul_pow]; exact mul_le_mul_of_nonneg_right ha_sq (sq_nonneg _)
      exact h5.trans h6
    have hnat : st.extRLim.natAbs ^ 2 ≤ (a * B) ^ 2 := by
      have h23 : ((st.extRLim.natAbs ^ 2 : ℕ) : ℤ) ≤ (((a * B) ^ 2 : ℕ) : ℤ) := by
        simpa only [Nat.cast_pow] using h2.trans h3
      exact Int.ofNat_le.mp h23
    have hle_rl : st.extRLim.natAbs ≤ a * B := by
      by_contra hlt; push Not at hlt
      have : (a * B) ^ 2 < st.extRLim.natAbs ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
      omega
    omega
  have hU_mul : (st.extU * (B : ℤ) ^ (st.extK - 1)).natAbs ≤ 32 * a ^ 2 * B ^ (2 * a + 1) := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    have hp1 : B ^ (st.extK - 1) ≤ B ^ (2 * a) :=
      Nat.pow_le_pow_right (by omega) (by have := hv.extK_le; omega)
    have h1 := Nat.mul_le_mul hU_le hp1
    have heq : a * B * B ^ (2 * a) = a * B ^ (2 * a + 1) := by rw [pow_succ]; ring
    have ha2 : a ≤ 32 * a ^ 2 := (Nat.le_self_pow (by decide) a).trans (Nat.le_mul_of_pos_left _ (by decide))
    calc st.extU.natAbs * B ^ (st.extK - 1)
        ≤ a * B * B ^ (2 * a) := h1
      _ = a * B ^ (2 * a + 1) := heq
      _ ≤ 32 * a ^ 2 * B ^ (2 * a + 1) := Nat.mul_le_mul_right _ ha2
  have hmode := hv.mode_le
  unfold currentQuery
  rcases (show st.mode = 0 ∨ st.mode = 1 ∨ st.mode = 2 ∨ st.mode = 3 by omega) with hm | hm | hm | hm
  · simp only [hm, ↓reduceIte]
    refine ⟨hv.kCur_le, hv.HCur_nonneg, hv.HCur_le, ?_⟩
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    have hA := hv.ACur_p1 (Or.inl hm); rw [hBtoNat] at hA
    have hp := Nat.pow_le_pow_right (by omega : 1 ≤ B) hv.kCur_le
    have h1 : st.ACur.natAbs * B ^ st.kCur ≤ stateM1 a B := by
      unfold stateM1
      have h2 := Nat.mul_le_mul (show st.ACur.natAbs ≤ 8 * a * B + 1 + a * (a * B) by omega) hp
      omega
    have h2 : stateM1 a B ≤ 64 * a ^ 2 * B ^ (2 * a + 1) := by
      have hp2 : B ^ (a + 1) ≤ B ^ (2 * a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hmul := Nat.mul_le_mul (show 16 * a ^ 2 ≤ 64 * a ^ 2 by omega) hp2
      exact hM1_le.trans hmul
    exact (h1.trans h2).trans_lt h64_lt
  · simp only [hm, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
    have hsub : 0 ≤ st.extH - st.extU ^ 2 := by
      have hrl := hv.extRLim_sq; have hlo := hv.extU_lo; have hhi := hv.extU_hi
      have hnr := hv.extRLim_nonneg
      have hsq : st.extU ^ 2 ≤ st.extRLim ^ 2 := by
        rw [← Int.natAbs_sq st.extU, ← Int.natAbs_sq st.extRLim]
        exact_mod_cast Nat.pow_le_pow_left (show st.extU.natAbs ≤ st.extRLim.natAbs by omega) 2
      omega
    have hle_b : st.extH - st.extU ^ 2 ≤ ECIdentity.Shell.budget a (B : ℤ) := by
      have h1 := hv.extH_le; have h2 := sq_nonneg st.extU; omega
    refine ⟨by have := hv.extK_le; omega, hsub, hle_b, ?_⟩
    have htri := Int.natAbs_add_le st.extC (st.extU * (B : ℤ) ^ (st.extK - 1))
    have hc := hv.extC_all; rw [hBtoNat] at hc
    have hsum : st.extC.natAbs + (st.extU * (B : ℤ) ^ (st.extK - 1)).natAbs ≤ 64 * a ^ 2 * B ^ (2 * a + 1) := by
      have h64 : 32 * a ^ 2 * B ^ (2 * a + 1) + 32 * a ^ 2 * B ^ (2 * a + 1) = 64 * a ^ 2 * B ^ (2 * a + 1) := by ring
      have := hc.trans hM2_le; omega
    exact (htri.trans hsum).trans_lt h64_lt
  · simp only [hm, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    refine ⟨hv.kScale_le, hv.HCur_nonneg, hv.HCur_le, ?_⟩
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    have hA := hv.ACur_p2 (Or.inl hm); rw [hBtoNat] at hA
    have hp := Nat.pow_le_pow_right (by omega : 1 ≤ B) hv.kScale_le
    have h1 : st.ACur.natAbs * B ^ st.kScale ≤ stateM2 a B := by
      unfold stateM2
      have h2 := Nat.mul_le_mul (show st.ACur.natAbs ≤ stateM1 a B + 1 + a * (a * B) by omega) hp
      omega
    have h2 : stateM2 a B ≤ 64 * a ^ 2 * B ^ (2 * a + 1) := by
      have h64 : 32 * a ^ 2 * B ^ (2 * a + 1) + 32 * a ^ 2 * B ^ (2 * a + 1) = 64 * a ^ 2 * B ^ (2 * a + 1) := by ring
      have := hM2_le; omega
    exact (h1.trans h2).trans_lt h64_lt
  · simp only [hm, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
    have hsub : 0 ≤ st.extH - st.extU ^ 2 := by
      have hrl := hv.extRLim_sq; have hlo := hv.extU_lo; have hhi := hv.extU_hi
      have hnr := hv.extRLim_nonneg
      have hsq : st.extU ^ 2 ≤ st.extRLim ^ 2 := by
        rw [← Int.natAbs_sq st.extU, ← Int.natAbs_sq st.extRLim]
        exact_mod_cast Nat.pow_le_pow_left (show st.extU.natAbs ≤ st.extRLim.natAbs by omega) 2
      omega
    have hle_b : st.extH - st.extU ^ 2 ≤ ECIdentity.Shell.budget a (B : ℤ) := by
      have h1 := hv.extH_le; have h2 := sq_nonneg st.extU; omega
    refine ⟨by have := hv.extK_le; omega, hsub, hle_b, ?_⟩
    have htri := Int.natAbs_add_le st.extC (st.extU * (B : ℤ) ^ (st.extK - 1))
    have hc := hv.extC_all; rw [hBtoNat] at hc
    have hsum : st.extC.natAbs + (st.extU * (B : ℤ) ^ (st.extK - 1)).natAbs ≤ 64 * a ^ 2 * B ^ (2 * a + 1) := by
      have h64 : 32 * a ^ 2 * B ^ (2 * a + 1) + 32 * a ^ 2 * B ^ (2 * a + 1) = 64 * a ^ 2 * B ^ (2 * a + 1) := by ring
      have := hc.trans hM2_le; omega
    exact (htri.trans hsum).trans_lt h64_lt

/-! ### 2.1 Asymptotic `overhead` Bounds on `outerHW`, `outerHC`, `outerE0`, `outerKDeg`, `outerVTop` -/

theorem outerHC_le_overhead {n : ℕ} (hn : 4 ≤ n) :
    (outerHC n : ℝ) ≤ overhead 20 n := by
  have hn1 : 1 < n := by omega
  have hsq2 : (2 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn
  set a := SqrtTwelveRate.a n
  set d := SqrtTwelveRate.d n
  set g := SqrtTwelveRate.g n
  set B := SqrtTwelveRate.B n
  set s := sphereCols a d g
  have hEq : outerHC n = (1 + s * (6 * s + 2)) * (B + a * B + 1) + 1 := by
    unfold outerHC; rw [aComp_eq, dComp_eq hn1, gComp_eq hn1, BComp_eq hn1]
  rw [hEq]
  have hs : (s : ℝ) ≤ 17 * √(n : ℝ) := by
    have := sphereCols_le_overhead hn; linarith
  have ha : (a : ℝ) ≤ 2 * √(n : ℝ) := a_le_two_sqrt hn1
  have hB : (B : ℝ) ≤ overhead 3 n := B_le_overhead_three hn
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by have := B_ge_five hn1; exact_mod_cast (by omega : 1 ≤ B)
  have hsq_ov : √(n : ℝ) ≤ overhead 2 n := sqrt_le_overhead_two hn
  have hf1 : ((1 + s * (6 * s + 2) : ℕ) : ℝ) ≤ overhead 11 n := by
    have hs1 : (1 : ℝ) + (s : ℝ) * (6 * (s : ℝ) + 2) ≤ 2048 * √(n : ℝ) ^ 2 := by
      have hss : (s : ℝ) ^ 2 ≤ (17 * √(n : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2
      nlinarith
    have h2048 : (2048 : ℝ) ≤ overhead 7 n := by
      have h := nat_const_le_overhead hn (k := 1024) le_rfl
      have h2 := two_le_overhead (C := 1) (n := n) le_rfl (by omega)
      calc (2048 : ℝ) = 2 * 1024 := by norm_num
        _ ≤ overhead 1 n * overhead 5 n := mul_le_mul h2 h (by norm_num) (overhead_pos _ _).le
        _ = overhead 6 n := by rw [overhead_mul]; norm_num
        _ ≤ overhead 7 n := overhead_mono (by norm_num)
    have hsq2_ov : √(n : ℝ) ^ 2 ≤ overhead 4 n := by
      calc √(n : ℝ) ^ 2 ≤ (overhead 2 n) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq_ov 2
        _ = overhead 4 n := by rw [overhead_pow]; norm_num
    push_cast
    calc (1 : ℝ) + (s : ℝ) * (6 * (s : ℝ) + 2)
        ≤ 2048 * √(n : ℝ) ^ 2 := hs1
      _ ≤ overhead 7 n * overhead 4 n := mul_le_mul h2048 hsq2_ov (sq_nonneg _) (overhead_pos _ _).le
      _ = overhead 11 n := by rw [overhead_mul]; norm_num
  have hf2 : ((B + a * B + 1 : ℕ) : ℝ) ≤ overhead 8 n := by
    have h1 : (B : ℝ) + (a : ℝ) * (B : ℝ) + 1 ≤ 4 * √(n : ℝ) * (B : ℝ) := by nlinarith
    have h4' : (4 : ℝ) ≤ overhead 3 n := by
      have h2 := two_le_overhead (C := 1) (n := n) le_rfl (by omega)
      have := pow_le_pow_left₀ (by norm_num) h2 2
      rw [overhead_pow] at this; norm_num at this
      exact this.trans (overhead_mono (by norm_num))
    push_cast
    calc (B : ℝ) + (a : ℝ) * (B : ℝ) + 1
        ≤ 4 * √(n : ℝ) * (B : ℝ) := h1
      _ ≤ (overhead 3 n * overhead 2 n) * overhead 3 n :=
          mul_le_mul (mul_le_mul h4' hsq_ov (Real.sqrt_nonneg _) (overhead_pos _ _).le) hB
            (Nat.cast_nonneg _) (mul_nonneg (overhead_pos _ _).le (overhead_pos _ _).le)
      _ = overhead 8 n := by rw [overhead_mul, overhead_mul]; norm_num
  have h1_ov : (1 : ℝ) ≤ overhead 19 n := one_le_overhead (by norm_num)
  have h2_ov : (2 : ℝ) ≤ overhead 1 n := two_le_overhead le_rfl (by omega)
  push_cast at hf1 hf2 ⊢
  calc ((1 : ℝ) + (s : ℝ) * (6 * (s : ℝ) + 2)) * ((B : ℝ) + (a : ℝ) * (B : ℝ) + 1) + 1
      ≤ overhead 11 n * overhead 8 n + 1 := by
        have := mul_le_mul hf1 hf2 (by positivity) (overhead_pos _ _).le
        linarith
    _ = overhead 19 n + 1 := by rw [overhead_mul]; norm_num
    _ ≤ 2 * overhead 19 n := by linarith
    _ ≤ overhead 1 n * overhead 19 n := mul_le_mul_of_nonneg_right h2_ov (overhead_pos _ _).le
    _ = overhead 20 n := by rw [overhead_mul]; norm_num

theorem outerHW_le_overhead {n : ℕ} (hn : 4 ≤ n) :
    (outerHW n : ℝ) ≤ overhead 26 n * (SqrtTwelveRate.Y n : ℝ) := by
  have hn1 : 1 < n := by omega
  have hsq2 : (2 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn
  set a := SqrtTwelveRate.a n
  set d := SqrtTwelveRate.d n
  set g := SqrtTwelveRate.g n
  set B := SqrtTwelveRate.B n
  set Y := SqrtTwelveRate.Y n
  set s := sphereCols a d g
  have hEq : outerHW n = 2 * (1 + s * (6 * s + 2)) * (1 + d * Y * ((2 * a + 4) * B + a * (a * B)) + Y) + 1 := by
    unfold outerHW; rw [aComp_eq, dComp_eq hn1, gComp_eq hn1, BComp_eq hn1, YComp_eq hn1]
  rw [hEq]
  have hs : (s : ℝ) ≤ 17 * √(n : ℝ) := by have := sphereCols_le_overhead hn; linarith
  have ha : (a : ℝ) ≤ 2 * √(n : ℝ) := a_le_two_sqrt hn1
  have hd : (d : ℝ) ≤ 4 * √(n : ℝ) := d_le_four_sqrt hn
  have hB : (B : ℝ) ≤ overhead 3 n := B_le_overhead_three hn
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by have := B_ge_five hn1; exact_mod_cast (by omega : 1 ≤ B)
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by
    exact_mod_cast Nat.one_le_pow g B (by have := B_ge_five hn1; omega)
  have hsq_ov : √(n : ℝ) ≤ overhead 2 n := sqrt_le_overhead_two hn
  have h2_ov : (2 : ℝ) ≤ overhead 1 n := two_le_overhead le_rfl (by omega)
  have hf1 : (2 * ((1 : ℝ) + (s : ℝ) * (6 * (s : ℝ) + 2))) ≤ overhead 12 n := by
    have hs1 : (1 : ℝ) + (s : ℝ) * (6 * (s : ℝ) + 2) ≤ 2048 * √(n : ℝ) ^ 2 := by
      have hss : (s : ℝ) ^ 2 ≤ (17 * √(n : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2
      nlinarith
    have h4096 : (4096 : ℝ) ≤ overhead 8 n := by
      have h := nat_const_le_overhead hn (k := 1024) le_rfl
      have h4 : (4 : ℝ) ≤ overhead 2 n := by
        have := pow_le_pow_left₀ (by norm_num) h2_ov 2
        rw [overhead_pow] at this; norm_num at this; exact this
      calc (4096 : ℝ) = 4 * 1024 := by norm_num
        _ ≤ overhead 2 n * overhead 5 n := mul_le_mul h4 h (by norm_num) (overhead_pos _ _).le
        _ = overhead 7 n := by rw [overhead_mul]; norm_num
        _ ≤ overhead 8 n := overhead_mono (by norm_num)
    have hsq2_ov : √(n : ℝ) ^ 2 ≤ overhead 4 n := by
      calc √(n : ℝ) ^ 2 ≤ (overhead 2 n) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq_ov 2
        _ = overhead 4 n := by rw [overhead_pow]; norm_num
    calc 2 * ((1 : ℝ) + (s : ℝ) * (6 * (s : ℝ) + 2))
        ≤ 4096 * √(n : ℝ) ^ 2 := by linarith
      _ ≤ overhead 8 n * overhead 4 n := mul_le_mul h4096 hsq2_ov (sq_nonneg _) (overhead_pos _ _).le
      _ = overhead 12 n := by rw [overhead_mul]; norm_num
  have hf2 : (1 + (d : ℝ) * (Y : ℝ) * ((2 * (a : ℝ) + 4) * (B : ℝ) + (a : ℝ) * ((a : ℝ) * (B : ℝ))) + (Y : ℝ)) ≤
      overhead 13 n * (Y : ℝ) := by
    have hinner : (2 * (a : ℝ) + 4) * (B : ℝ) + (a : ℝ) * ((a : ℝ) * (B : ℝ)) ≤ 8 * √(n : ℝ) ^ 2 * (B : ℝ) := by
      have ha2 : (a : ℝ) ^ 2 ≤ 4 * √(n : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg _) ha 2; rw [mul_pow] at this; linarith
      have ha2B : (a : ℝ) ^ 2 * (B : ℝ) ≤ 4 * √(n : ℝ) ^ 2 * (B : ℝ) :=
        mul_le_mul_of_nonneg_right ha2 (Nat.cast_nonneg _)
      have h2a4 : (2 * (a : ℝ) + 4) * (B : ℝ) ≤ 4 * √(n : ℝ) ^ 2 * (B : ℝ) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)
      nlinarith
    have hterm : (d : ℝ) * ((2 * (a : ℝ) + 4) * (B : ℝ) + (a : ℝ) * ((a : ℝ) * (B : ℝ))) ≤
        32 * √(n : ℝ) ^ 3 * (B : ℝ) := by
      have := mul_le_mul hd hinner (by positivity) (by positivity)
      linarith
    have hsum : 1 + (d : ℝ) * (Y : ℝ) * ((2 * (a : ℝ) + 4) * (B : ℝ) + (a : ℝ) * ((a : ℝ) * (B : ℝ))) + (Y : ℝ) ≤
        64 * √(n : ℝ) ^ 3 * (B : ℝ) * (Y : ℝ) := by
      have h1 : (2 : ℝ) ≤ 32 * √(n : ℝ) ^ 3 * (B : ℝ) := by
        have : (8 : ℝ) ≤ √(n : ℝ) ^ 3 := by
          have := pow_le_pow_left₀ (by norm_num) hsq2 3; norm_num at this; exact this
        nlinarith
      nlinarith
    have h64 : (64 : ℝ) ≤ overhead 4 n := by
      have h := pow_le_pow_left₀ (by norm_num) h2_ov 6
      rw [overhead_pow] at h; norm_num at h
      have hsq2' : (2 : ℝ) ^ (6 : ℝ) ≤ (2 : ℝ) ^ (4 * √(n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      unfold overhead; norm_num at hsq2'; exact hsq2'
    have hsq3 : √(n : ℝ) ^ 3 ≤ overhead 6 n := by
      calc √(n : ℝ) ^ 3 ≤ (overhead 2 n) ^ 3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq_ov 3
        _ = overhead 6 n := by rw [overhead_pow]; norm_num
    have hpref : 64 * √(n : ℝ) ^ 3 * (B : ℝ) ≤ overhead 13 n := by
      calc 64 * √(n : ℝ) ^ 3 * (B : ℝ)
          ≤ (overhead 4 n * overhead 6 n) * overhead 3 n :=
            mul_le_mul (mul_le_mul h64 hsq3 (by positivity) (overhead_pos _ _).le) hB
              (Nat.cast_nonneg _) (mul_nonneg (overhead_pos _ _).le (overhead_pos _ _).le)
        _ = overhead 13 n := by rw [overhead_mul, overhead_mul]; norm_num
    exact hsum.trans (mul_le_mul_of_nonneg_right hpref (Nat.cast_nonneg _))
  have h1_ov : (1 : ℝ) ≤ overhead 25 n * (Y : ℝ) := by
    have := one_le_overhead (n := n) (show (0 : ℝ) ≤ 25 by norm_num); nlinarith
  push_cast
  calc 2 * (1 + (s : ℝ) * (6 * (s : ℝ) + 2)) *
        (1 + (d : ℝ) * (Y : ℝ) * ((2 * (a : ℝ) + 4) * (B : ℝ) + (a : ℝ) * ((a : ℝ) * (B : ℝ))) + (Y : ℝ)) + 1
      ≤ overhead 12 n * (overhead 13 n * (Y : ℝ)) + 1 := by
        have := mul_le_mul hf1 hf2 (by positivity) (overhead_pos _ _).le; linarith
    _ = overhead 25 n * (Y : ℝ) + 1 := by rw [← mul_assoc, overhead_mul]; norm_num
    _ ≤ 2 * (overhead 25 n * (Y : ℝ)) := by linarith
    _ ≤ overhead 1 n * (overhead 25 n * (Y : ℝ)) :=
        mul_le_mul_of_nonneg_right h2_ov (by positivity [overhead_pos 25 n])
    _ = overhead 26 n * (Y : ℝ) := by rw [← mul_assoc, overhead_mul]; norm_num

theorem outerE0_le_overhead {n : ℕ} (hn : 4 ≤ n) :
    (outerE0 n : ℝ) ≤ overhead 62 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
  have hn1 : 1 < n := by omega
  have hsq2 : (2 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn
  set d := SqrtTwelveRate.d n
  set Y := SqrtTwelveRate.Y n
  have hEq : outerE0 n = 8 * (outerHC n + 1) ^ 2 * ((d + 1) * (Y ^ 2 - 1)) +
      8 * (outerHW n) ^ 2 * (4 * d + 1) := by
    unfold outerE0; rw [dComp_eq hn1, YComp_eq hn1]
  rw [hEq]
  have hY1 : 1 ≤ Y := Nat.one_le_pow _ _ (by have := B_ge_five hn1; omega)
  have hHC : ((outerHC n + 1 : ℕ) : ℝ) ≤ overhead 21 n := by
    have h1 := outerHC_le_overhead hn
    have h2 : (1 : ℝ) ≤ overhead 20 n := one_le_overhead (by norm_num)
    have h2o : (2 : ℝ) ≤ overhead 1 n := two_le_overhead le_rfl (by omega)
    push_cast
    calc (outerHC n : ℝ) + 1 ≤ 2 * overhead 20 n := by linarith
      _ ≤ overhead 1 n * overhead 20 n := mul_le_mul_of_nonneg_right h2o (overhead_pos _ _).le
      _ = overhead 21 n := by rw [overhead_mul]; norm_num
  have hHW : (outerHW n : ℝ) ≤ overhead 26 n * (Y : ℝ) := outerHW_le_overhead hn
  have hd : (d : ℝ) ≤ 4 * √(n : ℝ) := d_le_four_sqrt hn
  have hsq_ov : √(n : ℝ) ≤ overhead 2 n := sqrt_le_overhead_two hn
  have h2_ov : (2 : ℝ) ≤ overhead 1 n := two_le_overhead le_rfl (by omega)
  have hd_fac : (8 * (4 * (d : ℝ) + 1)) ≤ overhead 8 n := by
    have h1 : 8 * (4 * (d : ℝ) + 1) ≤ 144 * √(n : ℝ) := by linarith
    have h144 : (144 : ℝ) ≤ overhead 5 n := nat_const_le_overhead hn (by decide)
    calc 8 * (4 * (d : ℝ) + 1) ≤ 144 * √(n : ℝ) := h1
      _ ≤ overhead 5 n * overhead 2 n := mul_le_mul h144 hsq_ov (Real.sqrt_nonneg _) (overhead_pos _ _).le
      _ = overhead 7 n := by rw [overhead_mul]; norm_num
      _ ≤ overhead 8 n := overhead_mono (by norm_num)
  have ht1 : (8 * ((outerHC n + 1 : ℕ) : ℝ) ^ 2 * (((d + 1 : ℕ) : ℝ) * ((Y ^ 2 - 1 : ℕ) : ℝ))) ≤
      overhead 60 n * (Y : ℝ) ^ 2 := by
    have hHC2 : ((outerHC n + 1 : ℕ) : ℝ) ^ 2 ≤ overhead 42 n := by
      calc _ ≤ (overhead 21 n) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hHC 2
        _ = overhead 42 n := by rw [overhead_pow]; norm_num
    have hYsub : ((Y ^ 2 - 1 : ℕ) : ℝ) ≤ (Y : ℝ) ^ 2 := by
      have : Y ^ 2 - 1 ≤ Y ^ 2 := Nat.sub_le _ _
      exact_mod_cast this
    have hd1 : 8 * ((d + 1 : ℕ) : ℝ) ≤ overhead 8 n := by push_cast; linarith
    calc 8 * ((outerHC n + 1 : ℕ) : ℝ) ^ 2 * (((d + 1 : ℕ) : ℝ) * ((Y ^ 2 - 1 : ℕ) : ℝ))
        = (8 * ((d + 1 : ℕ) : ℝ)) * ((outerHC n + 1 : ℕ) : ℝ) ^ 2 * ((Y ^ 2 - 1 : ℕ) : ℝ) := by ring
      _ ≤ (overhead 8 n * overhead 42 n) * (Y : ℝ) ^ 2 :=
          mul_le_mul (mul_le_mul hd1 hHC2 (sq_nonneg _) (overhead_pos _ _).le) hYsub
            (Nat.cast_nonneg _) (mul_nonneg (overhead_pos _ _).le (overhead_pos _ _).le)
      _ = overhead 50 n * (Y : ℝ) ^ 2 := by rw [overhead_mul]; norm_num
      _ ≤ overhead 60 n * (Y : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (overhead_mono (by norm_num)) (sq_nonneg _)
  have ht2 : (8 * (outerHW n : ℝ) ^ 2 * ((4 * d + 1 : ℕ) : ℝ)) ≤
      overhead 60 n * (Y : ℝ) ^ 2 := by
    have hHW2 : (outerHW n : ℝ) ^ 2 ≤ overhead 52 n * (Y : ℝ) ^ 2 := by
      calc (outerHW n : ℝ) ^ 2 ≤ (overhead 26 n * (Y : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hHW 2
        _ = (overhead 26 n) ^ 2 * (Y : ℝ) ^ 2 := by ring
        _ = overhead 52 n * (Y : ℝ) ^ 2 := by rw [overhead_pow]; norm_num
    have hd2 : 8 * ((4 * d + 1 : ℕ) : ℝ) ≤ overhead 8 n := by push_cast; exact hd_fac
    calc 8 * (outerHW n : ℝ) ^ 2 * ((4 * d + 1 : ℕ) : ℝ)
        = (8 * ((4 * d + 1 : ℕ) : ℝ)) * (outerHW n : ℝ) ^ 2 := by ring
      _ ≤ overhead 8 n * (overhead 52 n * (Y : ℝ) ^ 2) :=
          mul_le_mul hd2 hHW2 (sq_nonneg _) (overhead_pos _ _).le
      _ = overhead 60 n * (Y : ℝ) ^ 2 := by rw [← mul_assoc, overhead_mul]; norm_num
  have hcast : ((8 * (outerHC n + 1) ^ 2 * ((d + 1) * (Y ^ 2 - 1)) +
      8 * outerHW n ^ 2 * (4 * d + 1) : ℕ) : ℝ) ≤
      2 * (overhead 60 n * (Y : ℝ) ^ 2) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
    push_cast at ht1 ht2 ⊢
    linarith
  calc _ ≤ 2 * (overhead 60 n * (Y : ℝ) ^ 2) := hcast
    _ ≤ overhead 1 n * (overhead 60 n * (Y : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right h2_ov (by positivity [overhead_pos 60 n])
    _ = overhead 61 n * (Y : ℝ) ^ 2 := by rw [← mul_assoc, overhead_mul]; norm_num
    _ ≤ overhead 62 n * (Y : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (overhead_mono (by norm_num)) (sq_nonneg _)

theorem outerKDeg_le_overhead {n : ℕ} (hn : 4 ≤ n) :
    (outerKDeg n : ℝ) ≤ overhead 385 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
  have hn1 : 1 < n := by omega
  set s := sphereCols (SqrtTwelveRate.a n) (SqrtTwelveRate.d n) (SqrtTwelveRate.g n)
  set Y := SqrtTwelveRate.Y n
  have hEq : outerKDeg n = max (Y ^ 2 + 1) ((denomDegree s + 1) * outerE0 n) := by
    unfold outerKDeg; rw [aComp_eq, dComp_eq hn1, gComp_eq hn1, YComp_eq hn1]
  rw [hEq, Nat.cast_max]
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_pow _ _ (by have := B_ge_five hn1; omega))
  have h2_ov : (2 : ℝ) ≤ overhead 1 n := two_le_overhead le_rfl (by omega)
  refine max_le ?_ ?_
  · push_cast
    have h2 : (2 : ℝ) ≤ overhead 385 n := h2_ov.trans (overhead_mono (by norm_num))
    nlinarith
  · have hD : ((denomDegree s + 1 : ℕ) : ℝ) ≤ overhead 321 n := by
      have h1 := denomDegree_sphereCols_le_overhead hn
      have h1o : (1 : ℝ) ≤ overhead 320 n := one_le_overhead (by norm_num)
      push_cast
      calc (denomDegree s : ℝ) + 1 ≤ 2 * overhead 320 n := by linarith
        _ ≤ overhead 1 n * overhead 320 n := mul_le_mul_of_nonneg_right h2_ov (overhead_pos _ _).le
        _ = overhead 321 n := by rw [overhead_mul]; norm_num
    have hE := outerE0_le_overhead hn
    push_cast at hD ⊢
    calc ((denomDegree s : ℝ) + 1) * (outerE0 n : ℝ)
        ≤ overhead 321 n * (overhead 62 n * (Y : ℝ) ^ 2) :=
          mul_le_mul hD hE (Nat.cast_nonneg _) (overhead_pos _ _).le
      _ = overhead 383 n * (Y : ℝ) ^ 2 := by rw [← mul_assoc, overhead_mul]; norm_num
      _ ≤ overhead 385 n * (Y : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (overhead_mono (by norm_num)) (sq_nonneg _)

theorem outerVTop_le_overhead {n : ℕ} (hn : 4 ≤ n) :
    ((outerVTop n + 1 : ℕ) : ℝ) ≤ overhead 830 n := by
  have hn1 : 1 < n := by omega
  have hEq : outerVTop n = sphereVTop (SqrtTwelveRate.A n) (SqrtTwelveRate.g n) (outerKDeg n) (7 * SqrtTwelveRate.d n) := by
    unfold outerVTop; rw [AComp_eq hn1, gComp_eq hn1, dComp_eq hn1]
  rw [hEq]
  have h := sphereVTop_le_overhead (C_K := 385) (by norm_num) hn (outerKDeg_le_overhead hn)
    (show 7 * SqrtTwelveRate.d n ≤ 15 * SqrtTwelveRate.d n by omega)
  simpa [show (2 : ℝ) * 385 + 60 = 830 by norm_num] using h

end TuningFormulas

/-! ## Section 3: Sphere-Group Bounds, `E_max`, `N_nodes`, & Inner-Call Budgets -/

section GroupBudgets

/-- Safe strict upper bound on `|q.evalZ dim z|` over `∀ i, |z i| ≤ C`. -/
def quadAbsBound (dim C : ℕ) (q : QuadFormData) : ℕ :=
  let C2 := (max C 1) ^ 2
  q.const.natAbs +
  C * ((List.range dim).map fun i => (q.lin.getD i 0).natAbs).sum +
  C2 * ((List.range dim).map fun i => (q.diagC2.getD i 0).natAbs).sum +
  C2 * ((List.range dim).map fun i =>
    ((List.range dim).map fun j => if i < j then ((q.cross.getD i []).getD j 0).natAbs else 0).sum).sum

theorem quadAbsBound_ge {dim C : ℕ} (q : QuadFormData) {z : Fin dim → ℤ}
    (hz : ∀ i : Fin dim, |z i| ≤ (C : ℤ)) :
    |q.evalZ dim z| ≤ (quadAbsBound dim C q : ℤ) := by
  have hrange : ∀ (m : ℕ) (f : ℕ → ℕ), (((List.range m).map f).sum : ℤ) = ∑ i : Fin m, (f i.val : ℤ) := by
    intro m f
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
        Nat.cast_add, ih, Fin.sum_univ_castSucc]; rfl
  have hC1 : (1 : ℤ) ≤ ((max C 1 : ℕ) : ℤ) := by exact_mod_cast le_max_right C 1
  have hCC : (C : ℤ) ≤ ((max C 1 : ℕ) : ℤ) := by exact_mod_cast le_max_left C 1
  have hlin : |∑ i : Fin dim, q.lin.getD i.val 0 * z i| ≤
      (C : ℤ) * (((List.range dim).map fun i => (q.lin.getD i 0).natAbs).sum : ℤ) := by
    rw [hrange, Finset.mul_sum]
    calc |∑ i : Fin dim, q.lin.getD i.val 0 * z i|
        ≤ ∑ i : Fin dim, |q.lin.getD i.val 0 * z i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin dim, (C : ℤ) * ((q.lin.getD i.val 0).natAbs : ℤ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, Int.abs_eq_natAbs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hz i) (Nat.cast_nonneg _)
  have hdiag : |∑ i : Fin dim, q.diagC2.getD i.val 0 * (z i * (z i - 1) / 2)| ≤
      (((max C 1) ^ 2 : ℕ) : ℤ) * (((List.range dim).map fun i => (q.diagC2.getD i 0).natAbs).sum : ℤ) := by
    rw [hrange, Finset.mul_sum]
    calc |∑ i : Fin dim, q.diagC2.getD i.val 0 * (z i * (z i - 1) / 2)|
        ≤ ∑ i : Fin dim, |q.diagC2.getD i.val 0 * (z i * (z i - 1) / 2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin dim, (((max C 1) ^ 2 : ℕ) : ℤ) * ((q.diagC2.getD i.val 0).natAbs : ℤ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, Int.abs_eq_natAbs, mul_comm]
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          have hbin : |z i * (z i - 1) / 2| ≤ ((max C 1 : ℕ) : ℤ) ^ 2 := by
            have h0 : 0 ≤ z i * (z i - 1) / 2 :=
              Int.ediv_nonneg (by rcases le_or_gt (z i) 0 with h | h <;> nlinarith) (by decide)
            have hmul : z i * (z i - 1) ≤ 2 * ((max C 1 : ℕ) : ℤ) ^ 2 := by
              have hzi := abs_le.mp ((hz i).trans hCC); nlinarith
            have hdiv : z i * (z i - 1) / 2 ≤ ((max C 1 : ℕ) : ℤ) ^ 2 := by
              have := Int.ediv_le_ediv (by decide : (0 : ℤ) < 2) hmul
              simpa [Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)] using this
            rw [abs_of_nonneg h0]; exact hdiv
          simpa [Nat.cast_pow] using hbin
  have hcross : |∑ i : Fin dim, ∑ j : Fin dim,
        if i.val < j.val then (q.cross.getD i.val []).getD j.val 0 * z i * z j else 0| ≤
      (((max C 1) ^ 2 : ℕ) : ℤ) *
        (((List.range dim).map fun i =>
          ((List.range dim).map fun j => if i < j then ((q.cross.getD i []).getD j 0).natAbs else 0).sum).sum : ℤ) := by
    rw [hrange, Finset.mul_sum]
    calc |∑ i : Fin dim, ∑ j : Fin dim,
            if i.val < j.val then (q.cross.getD i.val []).getD j.val 0 * z i * z j else 0|
        ≤ ∑ i : Fin dim, |∑ j : Fin dim,
            if i.val < j.val then (q.cross.getD i.val []).getD j.val 0 * z i * z j else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin dim, (((max C 1) ^ 2 : ℕ) : ℤ) *
            (((List.range dim).map fun j => if i.val < j then ((q.cross.getD i.val []).getD j 0).natAbs else 0).sum : ℤ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hrange, Finset.mul_sum]
          calc |∑ j : Fin dim, if i.val < j.val then (q.cross.getD i.val []).getD j.val 0 * z i * z j else 0|
              ≤ ∑ j : Fin dim, |if i.val < j.val then (q.cross.getD i.val []).getD j.val 0 * z i * z j else 0| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j : Fin dim, (((max C 1) ^ 2 : ℕ) : ℤ) *
                  ((if i.val < j.val then ((q.cross.getD i.val []).getD j.val 0).natAbs else 0 : ℕ) : ℤ) := by
                refine Finset.sum_le_sum fun j _ => ?_
                split_ifs with hlt
                · rw [mul_assoc, abs_mul, abs_mul, Int.abs_eq_natAbs, mul_comm]
                  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
                  have hzi := (hz i).trans hCC
                  have hzj := (hz j).trans hCC
                  have := mul_le_mul hzi hzj (abs_nonneg _) (by positivity)
                  simpa [sq, Nat.cast_pow] using this
                · simp
  unfold QuadFormData.evalZ quadAbsBound
  dsimp only
  have htri1 := abs_add_le
    (q.const + ∑ i : Fin dim, q.lin.getD i.val 0 * z i +
      ∑ i : Fin dim, q.diagC2.getD i.val 0 * (z i * (z i - 1) / 2))
    (∑ i : Fin dim, ∑ j : Fin dim, if i.val < j.val then (q.cross.getD i.val []).getD j.val 0 * z i * z j else 0)
  have htri2 := abs_add_le
    (q.const + ∑ i : Fin dim, q.lin.getD i.val 0 * z i)
    (∑ i : Fin dim, q.diagC2.getD i.val 0 * (z i * (z i - 1) / 2))
  have htri3 := abs_add_le q.const (∑ i : Fin dim, q.lin.getD i.val 0 * z i)
  have hc : |q.const| = (q.const.natAbs : ℤ) := Int.abs_eq_natAbs _
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
  linarith

/-- Explicit upper bound `E_max` for `groupTExpQF G` on `[-C, C]^dim` (using `groupTExpQF_evalZ_and_nonneg`
and the exact `B^(2*g) = Y^2` degree bound of every cone/ordinary coordinate!). -/
def groupEMax (G : GroupSpec) (C : ℕ) : ℕ :=
  let Y := G.B ^ G.g
  let M_coord := (G.g + 2) * (G.A + 2) * (C + 2) * (2 * G.g + 3)
  (G.h₀ + 4 * G.σ.length + 1) * (M_coord * Y + 2) ^ 2

/-- Upper bound on `|(G.coordAff c).evalZ G.dim z|` for `z ∈ [-C, C]^dim`:
at most `((2*G.g + 2) * (C + 1) * (G.A + 2)) * G.B ^ (G.coords[c].levels)`! -/
theorem coordAff_abs_le (G : GroupSpec) {c C : ℕ} (hc : c < G.numCoords)
    {z : Fin G.dim → ℤ} (hz : ∀ i : Fin G.dim, |z i| ≤ (C : ℤ)) :
    |(G.coordAff c).evalZ G.dim z| ≤
      ((G.g + 2) * (G.A + 2) * (C + 2) * (2 * G.g + 3) : ℤ) *
        (G.B : ℤ) ^ (G.coords[c]'hc).levels := by
  have hev := coordAff_evalZ_eq G ⟨c, hc⟩ z
  set info := G.coords[c]'hc
  set L := info.levels
  have hL_le : L ≤ 2 * G.g := by
    have hmem : info ∈ List.replicate G.h₀ (⟨G.g, false⟩ : CoordInfo) ++ G.σ.flatMap (coneCoords G.g) :=
      List.getElem_mem hc
    simp only [List.mem_append, List.mem_replicate, List.mem_flatMap] at hmem
    rcases hmem with ⟨_, h⟩ | ⟨sc, _, hsc⟩
    · rw [show L = info.levels from rfl, h]; dsimp only; omega
    · cases sc with
      | front => simp only [coneCoords, List.mem_cons, List.not_mem_nil, or_false] at hsc; rcases hsc with h | h <;> (have hlv := congrArg CoordInfo.levels h; dsimp only at hlv; omega)
      | middle j =>
        simp only [coneCoords, List.mem_cons, List.not_mem_nil, or_false] at hsc; have := j.isLt
        rcases hsc with h | h | h <;> (have hlv := congrArg CoordInfo.levels h; dsimp only at hlv; omega)
      | back =>
        simp only [coneCoords, List.mem_cons, List.not_mem_nil, or_false] at hsc
        rcases hsc with h | h | h <;> (have hlv := congrArg CoordInfo.levels h; dsimp only at hlv; omega)
  have hB1 : (1 : ℤ) ≤ (G.B : ℤ) := by unfold GroupSpec.B; exact_mod_cast (by omega : 1 ≤ G.A ^ 2 + 1)
  have hBpow : ∀ t ≤ L, (G.B : ℤ) ^ t ≤ (G.B : ℤ) ^ L := fun t ht =>
    pow_le_pow_right₀ hB1 ht
  -- Bound each `effVAff c t` on `[-C, C]^dim`: at most `1 + 2 * C + L * C ≤ (2*g + 3) * (C + 1)`
  have heffV : ∀ t (ht : t < L), |(G.effVAff c t).evalZ G.dim z| ≤ ((2 * G.g + 3) * (C + 2) : ℤ) := by
    intro t ht
    have hL_eq : (G.coords[c]'hc).levels = L := rfl
    by_cases hfr : info.isFrontL = true ∧ t = 0
    · obtain ⟨hfr1, rfl⟩ := hfr
      have hL1 : 1 ≤ (G.coords[c]'hc).levels := by rw [hL_eq]; omega
      have h1 := G.effVAff_front0_evalR_fin hc hfr1 hL1 (fun i => (z i : ℝ))
      have heqR : ((G.effVAff c 0).evalZ G.dim z : ℝ) = (G.effVAff c 0).evalR G.dim (fun i => (z i : ℝ)) :=
        (AffForm.evalR_int _ _ _).symm
      have hsum : |∑ j : Fin (L - 1), (z ⟨G.digitVVar c (j.val + 1), G.digitVVar_lt hc (by rw [hL_eq]; have := j.isLt; omega)⟩ : ℝ)| ≤
          ((L - 1 : ℕ) : ℝ) * (C : ℝ) := by
        calc _ ≤ ∑ j : Fin (L - 1), |(z ⟨G.digitVVar c (j.val + 1), G.digitVVar_lt hc (by rw [hL_eq]; have := j.isLt; omega)⟩ : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin (L - 1), (C : ℝ) := Finset.sum_le_sum fun j _ => by
              exact_mod_cast hz ⟨G.digitVVar c (j.val + 1), G.digitVVar_lt hc (by rw [hL_eq]; have := j.isLt; omega)⟩
          _ = ((L - 1 : ℕ) : ℝ) * (C : ℝ) := by simp
      have hzd : |(z ⟨G.digitVVar c 0, G.digitVVar_lt hc ht⟩ : ℝ)| ≤ (C : ℝ) := by exact_mod_cast hz _
      have hzt : |(z ⟨G.topVar c, G.topVar_lt hc⟩ : ℝ)| ≤ (C : ℝ) := by exact_mod_cast hz _
      have habsR : |(G.effVAff c 0).evalR G.dim (fun i => (z i : ℝ))| ≤ (((2 * G.g + 3) * (C + 2) : ℕ) : ℝ) := by
        rw [h1]
        have htri := abs_sub (1 + 2 * (z ⟨G.digitVVar c 0, G.digitVVar_lt hc ht⟩ : ℝ) -
            (z ⟨G.topVar c, G.topVar_lt hc⟩ : ℝ))
            (∑ j : Fin (L - 1), (z ⟨G.digitVVar c (j.val + 1), G.digitVVar_lt hc (by rw [hL_eq]; have := j.isLt; omega)⟩ : ℝ))
        have htri2 := abs_sub (1 + 2 * (z ⟨G.digitVVar c 0, G.digitVVar_lt hc ht⟩ : ℝ))
            (z ⟨G.topVar c, G.topVar_lt hc⟩ : ℝ)
        have htri3 := abs_add_le (1 : ℝ) (2 * (z ⟨G.digitVVar c 0, G.digitVVar_lt hc ht⟩ : ℝ))
        rw [abs_one, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri3
        have hL_r : ((L - 1 : ℕ) : ℝ) ≤ 2 * (G.g : ℝ) := by exact_mod_cast (show L - 1 ≤ 2 * G.g by omega)
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) C, Nat.cast_nonneg (α := ℝ) G.g]
      rw [← heqR] at habsR
      have : (|(G.effVAff c 0).evalZ G.dim z| : ℝ) ≤ (((2 * G.g + 3) * (C + 2) : ℤ) : ℝ) := by
        simpa [Int.cast_abs] using habsR
      exact_mod_cast this
    · have h1 := G.effVAff_plain_evalR hc ht hfr (fun i => (z i : ℝ))
      have heqR : ((G.effVAff c t).evalZ G.dim z : ℝ) = (G.effVAff c t).evalR G.dim (fun i => (z i : ℝ)) :=
        (AffForm.evalR_int _ _ _).symm
      have heqZ : (G.effVAff c t).evalZ G.dim z = z ⟨G.digitVVar c t, G.digitVVar_lt hc ht⟩ := by
        exact_mod_cast heqR.trans h1
      rw [heqZ]
      have hzi := hz ⟨G.digitVVar c t, G.digitVVar_lt hc ht⟩
      have : (C : ℤ) ≤ ((2 * G.g + 3) * (C + 2) : ℤ) := by nlinarith
      omega
  rw [hev]
  have hsum_le : |∑ t : Fin L, (G.B : ℤ) ^ t.val *
        ((G.effVAff c t.val).evalZ G.dim z + (G.A : ℤ) * (G.effWAff c t.val).evalZ G.dim z)| ≤
      (L : ℤ) * (((2 * G.g + 3) * (C + 2) + (G.A : ℤ) * (C : ℤ)) * (G.B : ℤ) ^ L) := by
    calc _ ≤ ∑ t : Fin L, |(G.B : ℤ) ^ t.val *
            ((G.effVAff c t.val).evalZ G.dim z + (G.A : ℤ) * (G.effWAff c t.val).evalZ G.dim z)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t : Fin L, ((2 * G.g + 3) * (C + 2) + (G.A : ℤ) * (C : ℤ)) * (G.B : ℤ) ^ L := by
          refine Finset.sum_le_sum fun t _ => ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg (by positivity) _), mul_comm]
          refine mul_le_mul ?_ (hBpow t.val t.isLt.le) (pow_nonneg (by positivity) _) (by positivity)
          calc |(G.effVAff c t.val).evalZ G.dim z +
                  (G.A : ℤ) * (G.effWAff c t.val).evalZ G.dim z|
              ≤ |(G.effVAff c t.val).evalZ G.dim z| +
                |(G.A : ℤ) * (G.effWAff c t.val).evalZ G.dim z| := abs_add_le _ _
            _ ≤ (2 * G.g + 3) * (C + 2) + (G.A : ℤ) * (C : ℤ) := by
                rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) G.A), GroupSpec.effWAff,
                  affVar_evalZ G.dim ⟨G.digitWVar c t.val, G.digitWVar_lt hc t.isLt⟩ z]
                have := heffV t.val t.isLt
                have := mul_le_mul_of_nonneg_left (hz ⟨G.digitWVar c t.val, G.digitWVar_lt hc t.isLt⟩) (Nat.cast_nonneg (α := ℤ) G.A)
                linarith
      _ = (L : ℤ) * (((2 * G.g + 3) * (C + 2) + (G.A : ℤ) * (C : ℤ)) * (G.B : ℤ) ^ L) := by simp
  have htop_le : |(G.B : ℤ) ^ L * z ⟨G.topVar c, G.topVar_lt hc⟩| ≤ (C : ℤ) * (G.B : ℤ) ^ L := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (by positivity) _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hz _) (pow_nonneg (by positivity) _)
  have htri := abs_add_le
    (∑ t : Fin L, (G.B : ℤ) ^ t.val *
      ((G.effVAff c t.val).evalZ G.dim z + (G.A : ℤ) * (G.effWAff c t.val).evalZ G.dim z))
    ((G.B : ℤ) ^ L * z ⟨G.topVar c, G.topVar_lt hc⟩)
  have hcoeff : (L : ℤ) * ((2 * G.g + 3) * (C + 2) + (G.A : ℤ) * (C : ℤ)) + (C : ℤ) ≤
      ((G.g + 2) * (G.A + 2) * (C + 2) * (2 * G.g + 3) : ℤ) := by
    have hL_z : (L : ℤ) ≤ 2 * (G.g : ℤ) := by exact_mod_cast hL_le
    have h1 : (L : ℤ) * ((2 * (G.g : ℤ) + 3) * ((C : ℤ) + 2) + (G.A : ℤ) * (C : ℤ)) ≤
        (2 * (G.g : ℤ)) * ((2 * (G.g : ℤ) + 3) * ((C : ℤ) + 2) + (G.A : ℤ) * (C : ℤ)) :=
      mul_le_mul_of_nonneg_right hL_z (by positivity)
    have h2 : (2 * (G.g : ℤ)) * ((2 * (G.g : ℤ) + 3) * ((C : ℤ) + 2) + (G.A : ℤ) * (C : ℤ)) + (C : ℤ) ≤
        ((G.g : ℤ) + 2) * ((G.A : ℤ) + 2) * ((C : ℤ) + 2) * (2 * (G.g : ℤ) + 3) := by
      have hg0 : (0 : ℤ) ≤ G.g := Nat.cast_nonneg _
      have hA0 : (0 : ℤ) ≤ G.A := Nat.cast_nonneg _
      have hC0 : (0 : ℤ) ≤ C := Nat.cast_nonneg _
      have ha : (2 * (G.g : ℤ)) * ((2 * (G.g : ℤ) + 3) * ((C : ℤ) + 2)) ≤
          2 * (G.g : ℤ) * ((C : ℤ) + 2) * (2 * (G.g : ℤ) + 3) := by linarith
      have hb : (2 * (G.g : ℤ)) * ((G.A : ℤ) * (C : ℤ)) ≤
          (G.g : ℤ) * (G.A : ℤ) * ((C : ℤ) + 2) * (2 * (G.g : ℤ) + 3) := by
        have hlin : (2 : ℤ) * (C : ℤ) ≤ ((C : ℤ) + 2) * (2 * (G.g : ℤ) + 3) := by nlinarith
        have hmul := mul_le_mul_of_nonneg_left hlin (mul_nonneg hg0 hA0)
        linarith
      have hc' : (C : ℤ) ≤ 4 * ((C : ℤ) + 2) * (2 * (G.g : ℤ) + 3) := by nlinarith
      have hexp : ((G.g : ℤ) + 2) * ((G.A : ℤ) + 2) * ((C : ℤ) + 2) * (2 * (G.g : ℤ) + 3) =
          (G.g : ℤ) * (G.A : ℤ) * ((C : ℤ) + 2) * (2 * (G.g : ℤ) + 3) +
          2 * (G.g : ℤ) * ((C : ℤ) + 2) * (2 * (G.g : ℤ) + 3) +
          2 * (G.A : ℤ) * ((C : ℤ) + 2) * (2 * (G.g : ℤ) + 3) +
          4 * ((C : ℤ) + 2) * (2 * (G.g : ℤ) + 3) := by ring
      have hd' : 0 ≤ 2 * (G.A : ℤ) * ((C : ℤ) + 2) * (2 * (G.g : ℤ) + 3) := by positivity
      linarith
    linarith
  have hmul := mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (by positivity : (0 : ℤ) ≤ (G.B : ℤ)) L)
  linarith

/-- `groupEMax G C` upper-bounds `((groupTExpQF G).evalZ G.dim z).toNat` for EVERY `z ∈ [-C, C]^dim`! -/
theorem groupTExpQF_toNat_le_groupEMax (G : GroupSpec) (hg : 1 ≤ G.g) (hA_even : Even G.A)
    (hK : 0 < G.K_deg) (C : ℕ)
    {z : Fin G.dim → ℤ} (hz : ∀ i : Fin G.dim, |z i| ≤ (C : ℤ)) :
    ((groupTExpQF G).evalZ G.dim z).toNat ≤ groupEMax G C := by
  have hev := (groupTExpQF_evalZ_and_nonneg G hK z).1
  set M_c := (G.g + 2) * (G.A + 2) * (C + 2) * (2 * G.g + 3)
  set Y := G.B ^ G.g
  have hdeg_le : ∀ x : ℤ, (ECIdentity.Duplication.degree x : ℤ) ≤ (|x| + 1) ^ 2 := by
    intro x
    rw [degree_eq_choose2]
    have h1 : x * (x - 1) ≤ 2 * (|x| + 1) ^ 2 := by
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx]; nlinarith
      · rw [abs_of_neg hx]; nlinarith
    have := Int.ediv_le_ediv (by decide : (0 : ℤ) < 2) h1
    simpa [Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)] using this
  have hB1 : (1 : ℤ) ≤ (G.B : ℤ) := by unfold GroupSpec.B; exact_mod_cast (by omega : 1 ≤ G.A ^ 2 + 1)
  have hord_sum : (∑ μ : Fin G.h₀, (ECIdentity.Duplication.degree ((G.coordAff μ.val).evalZ G.dim z) : ℤ)) ≤
      (G.h₀ : ℤ) * ((M_c * Y + 2 : ℕ) : ℤ) ^ 2 := by
    calc _ ≤ ∑ _μ : Fin G.h₀, ((M_c * Y + 2 : ℕ) : ℤ) ^ 2 := by
          refine Finset.sum_le_sum fun μ _ => ?_
          have hc : μ.val < G.numCoords := by
            unfold GroupSpec.numCoords GroupSpec.coords; rw [List.length_append, List.length_replicate]; omega
          have hlev : (G.coords[μ.val]'hc).levels = G.g := by
            unfold GroupSpec.coords
            erw [List.getElem_append_left (by simp [μ.isLt]), List.getElem_replicate]
          have hbd := coordAff_abs_le G hc hz
          rw [hlev] at hbd
          have h1 := hdeg_le ((G.coordAff μ.val).evalZ G.dim z)
          have h2 : |(G.coordAff μ.val).evalZ G.dim z| + 1 ≤ ((M_c * Y + 2 : ℕ) : ℤ) := by
            push_cast [M_c, Y] at hbd ⊢; linarith
          exact h1.trans (pow_le_pow_left₀ (by positivity) h2 2)
      _ = (G.h₀ : ℤ) * ((M_c * Y + 2 : ℕ) : ℤ) ^ 2 := by simp
  have hcone_sum : (∑ ν : Fin G.σ.length,
        let (lA, nuA, kA) := G.coneTripleAff ν.val
        let l := lA.evalZ G.dim z
        let nv := nuA.evalZ G.dim z
        let k := kA.evalZ G.dim z
        (ECIdentity.Duplication.degree l : ℤ) + (ECIdentity.Duplication.degree (-nv) : ℤ) + nv * k) ≤
      (4 * G.σ.length : ℤ) * ((M_c * Y + 2 : ℕ) : ℤ) ^ 2 := by
    have hterm : ∀ ν : Fin G.σ.length,
        let (lA, nuA, kA) := G.coneTripleAff ν.val
        let l := lA.evalZ G.dim z
        let nv := nuA.evalZ G.dim z
        let k := kA.evalZ G.dim z
        (ECIdentity.Duplication.degree l : ℤ) + (ECIdentity.Duplication.degree (-nv) : ℤ) + nv * k ≤
          4 * ((M_c * Y + 2 : ℕ) : ℤ) ^ 2 := by
      intro ν
      set c0 := G.h₀ + ((G.σ.take ν.val).map (fun sc => (coneCoords G.g sc).length)).sum
      have htake_eq : G.coords =
          (List.replicate G.h₀ (⟨G.g, false⟩ : CoordInfo) ++ (G.σ.take ν.val).flatMap (coneCoords G.g)) ++
          (coneCoords G.g (G.σ[ν.val]'ν.isLt) ++ (G.σ.drop (ν.val + 1)).flatMap (coneCoords G.g)) := by
        unfold GroupSpec.coords
        have hsp : G.σ = G.σ.take ν.val ++ (G.σ[ν.val]'ν.isLt :: G.σ.drop (ν.val + 1)) := by
          rw [← List.drop_eq_getElem_cons ν.isLt, List.take_append_drop]
        conv_lhs => rw [hsp, List.flatMap_append, List.flatMap_cons]
        simp only [List.append_assoc]
      have hpre_len : (List.replicate G.h₀ (⟨G.g, false⟩ : CoordInfo) ++ (G.σ.take ν.val).flatMap (coneCoords G.g)).length = c0 := by
        simp [c0, List.length_flatMap]
      have hget : ∀ k (hk : k < (coneCoords G.g (G.σ[ν.val]'ν.isLt)).length),
          ∃ hlt : c0 + k < G.numCoords,
            G.coords[c0 + k]'hlt = (coneCoords G.g (G.σ[ν.val]'ν.isLt))[k]'hk := by
        intro k hk
        have hlt : c0 + k < G.numCoords := by
          unfold GroupSpec.numCoords; rw [htake_eq, List.length_append, hpre_len, List.length_append]; omega
        refine ⟨hlt, ?_⟩
        have h1 : G.coords[c0 + k]'hlt =
            ((List.replicate G.h₀ (⟨G.g, false⟩ : CoordInfo) ++ (G.σ.take ν.val).flatMap (coneCoords G.g)) ++
              (coneCoords G.g (G.σ[ν.val]'ν.isLt) ++ (G.σ.drop (ν.val + 1)).flatMap (coneCoords G.g)))[c0 + k]'(by rw [← htake_eq]; exact hlt) := by
          congr 1
        rw [h1, List.getElem_append_right (by rw [hpre_len]; omega)]
        simp only [hpre_len, Nat.add_sub_cancel_left]
        rw [List.getElem_append_left hk]
      have htri_eq : G.coneTripleAff ν.val =
          match G.σ[ν.val]'ν.isLt with
          | .front =>
            let lA := G.frontLAff c0
            let wA := G.coordAff (c0 + 1)
            (lA, affZero G.dim, affSub G.dim wA (affScale G.dim (G.b_cone.getD ν.val 1 : ℤ) lA))
          | .middle _ => (G.coordAff c0, G.coordAff (c0 + 1), G.coordAff (c0 + 2))
          | .back => (G.coordAff c0, G.coordAff (c0 + 1), G.coordAff (c0 + 2)) := by
        unfold GroupSpec.coneTripleAff
        rw [List.getElem?_eq_getElem ν.isLt]
        cases G.σ[ν.val]'ν.isLt <;> rfl
      rw [htri_eq]
      cases hsc : G.σ[ν.val]'ν.isLt with
      | front =>
        obtain ⟨hc0, he0⟩ := hget 0 (by simp [hsc, coneCoords])
        simp only [Nat.add_zero] at hc0 he0
        have he0' : G.coords[c0]'hc0 = ⟨G.g, true⟩ := by have h := he0; simp [hsc, coneCoords] at h; exact h
        have hlev0 : (G.coords[c0]'hc0).levels = G.g := by rw [he0']
        have hfr0 : (G.coords[c0]'hc0).isFrontL = true := by rw [he0']
        have hl := coordAff_abs_le G hc0 hz; rw [hlev0] at hl
        have hspec := G.frontLAff_spec hA_even hc0 hfr0 (by rw [hlev0]; exact hg) z
        have hfl_abs : |(G.frontLAff c0).evalZ G.dim z| ≤ |(G.coordAff c0).evalZ G.dim z| + 1 := by
          rcases le_or_gt 0 ((G.coordAff c0).evalZ G.dim z) with h | h
          · rw [abs_of_nonneg h, abs_le]; constructor <;> omega
          · rw [abs_of_neg h, abs_le]; constructor <;> omega
        have h1 := hdeg_le ((G.frontLAff c0).evalZ G.dim z)
        have h2 : |(G.frontLAff c0).evalZ G.dim z| + 1 ≤ ((M_c * Y + 2 : ℕ) : ℤ) := by
          push_cast [M_c, Y] at hl ⊢; linarith
        have h3 := h1.trans (pow_le_pow_left₀ (by positivity) h2 2)
        have hz0 : (affZero G.dim).evalZ G.dim z = 0 := affZero_evalZ _ _
        dsimp only
        simp only [hz0, neg_zero, zero_mul, add_zero]
        have hd0 : ECIdentity.Duplication.degree 0 = 0 := by decide
        rw [hd0]; push_cast
        have hnn : (0 : ℤ) ≤ ((M_c * Y + 2 : ℕ) : ℤ) ^ 2 := sq_nonneg _
        push_cast at h3 hnn ⊢; linarith
      | middle j =>
        obtain ⟨hc0, he0⟩ := hget 0 (by simp [hsc, coneCoords])
        simp only [Nat.add_zero] at hc0 he0
        obtain ⟨hc1, he1⟩ := hget 1 (by simp [hsc, coneCoords])
        obtain ⟨hc2, he2⟩ := hget 2 (by simp [hsc, coneCoords])
        have hlev0 : (G.coords[c0]'hc0).levels = G.g := by
          have := congrArg CoordInfo.levels he0; simp [hsc, coneCoords] at this; exact this
        have hlev1 : (G.coords[c0 + 1]'hc1).levels = j.val := by
          have := congrArg CoordInfo.levels he1; simpa [hsc, coneCoords] using this
        have hlev2 : (G.coords[c0 + 2]'hc2).levels = 2 * G.g - j.val := by
          have := congrArg CoordInfo.levels he2; simpa [hsc, coneCoords] using this
        have hl := coordAff_abs_le G hc0 hz; rw [hlev0] at hl
        have hnv := coordAff_abs_le G hc1 hz; rw [hlev1] at hnv
        have hk := coordAff_abs_le G hc2 hz; rw [hlev2] at hk
        have hj_le : j.val ≤ G.g := j.isLt.le
        have hBj_le : (G.B : ℤ) ^ j.val ≤ (Y : ℤ) := by
          dsimp only [Y]; push_cast; exact pow_le_pow_right₀ hB1 hj_le
        have hBj_mul : (G.B : ℤ) ^ j.val * (G.B : ℤ) ^ (2 * G.g - j.val) = (Y : ℤ) ^ 2 := by
          dsimp only [Y]; rw [← pow_add, show j.val + (2 * G.g - j.val) = 2 * G.g by omega,
            mul_comm 2 G.g, pow_mul]; push_cast; rfl
        have h1 := (hdeg_le _).trans (pow_le_pow_left₀ (by positivity)
          (show |(G.coordAff c0).evalZ G.dim z| + 1 ≤ ((M_c * Y + 2 : ℕ) : ℤ) by
            push_cast [M_c, Y] at hl ⊢; linarith) 2)
        have h2 := (hdeg_le (-((G.coordAff (c0 + 1)).evalZ G.dim z))).trans (pow_le_pow_left₀ (by positivity)
          (show |-((G.coordAff (c0 + 1)).evalZ G.dim z)| + 1 ≤ ((M_c * Y + 2 : ℕ) : ℤ) by
            rw [abs_neg]
            have := hnv.trans (mul_le_mul_of_nonneg_left hBj_le (by positivity))
            push_cast [M_c, Y] at this ⊢; linarith) 2)
        have h3 : (G.coordAff (c0 + 1)).evalZ G.dim z * (G.coordAff (c0 + 2)).evalZ G.dim z ≤
            ((M_c * Y + 2 : ℕ) : ℤ) ^ 2 := by
          have hprod := mul_le_mul hnv hk (abs_nonneg _) (by positivity)
          rw [← abs_mul] at hprod
          have hle := le_abs_self ((G.coordAff (c0 + 1)).evalZ G.dim z * (G.coordAff (c0 + 2)).evalZ G.dim z)
          have hre : ((M_c : ℤ) * (G.B : ℤ) ^ j.val) * ((M_c : ℤ) * (G.B : ℤ) ^ (2 * G.g - j.val)) =
              ((M_c * Y : ℕ) : ℤ) ^ 2 := by
            have : (M_c : ℤ) * (G.B : ℤ) ^ j.val * ((M_c : ℤ) * (G.B : ℤ) ^ (2 * G.g - j.val)) =
                (M_c : ℤ) ^ 2 * ((G.B : ℤ) ^ j.val * (G.B : ℤ) ^ (2 * G.g - j.val)) := by ring
            rw [this, hBj_mul]; push_cast; ring
          have hsq_le : ((M_c * Y : ℕ) : ℤ) ^ 2 ≤ ((M_c * Y + 2 : ℕ) : ℤ) ^ 2 := by
            exact_mod_cast Nat.pow_le_pow_left (by omega : M_c * Y ≤ M_c * Y + 2) 2
          push_cast [M_c] at hprod hre hsq_le ⊢
          linarith
        have hnn : (0 : ℤ) ≤ ((M_c * Y + 2 : ℕ) : ℤ) ^ 2 := sq_nonneg _
        dsimp only; linarith
      | back =>
        obtain ⟨hc0, he0⟩ := hget 0 (by simp [hsc, coneCoords])
        simp only [Nat.add_zero] at hc0 he0
        obtain ⟨hc1, he1⟩ := hget 1 (by simp [hsc, coneCoords])
        obtain ⟨hc2, he2⟩ := hget 2 (by simp [hsc, coneCoords])
        have hlev0 : (G.coords[c0]'hc0).levels = G.g := by
          have := congrArg CoordInfo.levels he0; simp [hsc, coneCoords] at this; exact this
        have hlev1 : (G.coords[c0 + 1]'hc1).levels = G.g := by
          have := congrArg CoordInfo.levels he1; simpa [hsc, coneCoords] using this
        have hlev2 : (G.coords[c0 + 2]'hc2).levels = G.g := by
          have := congrArg CoordInfo.levels he2; simpa [hsc, coneCoords] using this
        have hl := coordAff_abs_le G hc0 hz; rw [hlev0] at hl
        have hnv := coordAff_abs_le G hc1 hz; rw [hlev1] at hnv
        have hk := coordAff_abs_le G hc2 hz; rw [hlev2] at hk
        have h1 := (hdeg_le _).trans (pow_le_pow_left₀ (by positivity)
          (show |(G.coordAff c0).evalZ G.dim z| + 1 ≤ ((M_c * Y + 2 : ℕ) : ℤ) by
            push_cast [M_c, Y] at hl ⊢; linarith) 2)
        have h2 := (hdeg_le (-((G.coordAff (c0 + 1)).evalZ G.dim z))).trans (pow_le_pow_left₀ (by positivity)
          (show |-((G.coordAff (c0 + 1)).evalZ G.dim z)| + 1 ≤ ((M_c * Y + 2 : ℕ) : ℤ) by
            rw [abs_neg]; push_cast [M_c, Y] at hnv ⊢; linarith) 2)
        have h3 : (G.coordAff (c0 + 1)).evalZ G.dim z * (G.coordAff (c0 + 2)).evalZ G.dim z ≤
            ((M_c * Y + 2 : ℕ) : ℤ) ^ 2 := by
          have hprod := mul_le_mul hnv hk (abs_nonneg _) (by positivity)
          rw [← abs_mul] at hprod
          have hle := le_abs_self ((G.coordAff (c0 + 1)).evalZ G.dim z * (G.coordAff (c0 + 2)).evalZ G.dim z)
          have hre : ((M_c : ℤ) * (G.B : ℤ) ^ G.g) * ((M_c : ℤ) * (G.B : ℤ) ^ G.g) = ((M_c * Y : ℕ) : ℤ) ^ 2 := by
            dsimp only [Y]; push_cast; ring
          have hsq_le : ((M_c * Y : ℕ) : ℤ) ^ 2 ≤ ((M_c * Y + 2 : ℕ) : ℤ) ^ 2 := by
            exact_mod_cast Nat.pow_le_pow_left (by omega : M_c * Y ≤ M_c * Y + 2) 2
          push_cast [M_c] at hprod hre hsq_le ⊢
          linarith
        have hnn : (0 : ℤ) ≤ ((M_c * Y + 2 : ℕ) : ℤ) ^ 2 := sq_nonneg _
        dsimp only; linarith
    calc _ ≤ ∑ _ν : Fin G.σ.length, 4 * ((M_c * Y + 2 : ℕ) : ℤ) ^ 2 := Finset.sum_le_sum fun ν _ => hterm ν
      _ = (4 * G.σ.length : ℤ) * ((M_c * Y + 2 : ℕ) : ℤ) ^ 2 := by simp; ring
  have htot : (groupTExpQF G).evalZ G.dim z ≤ (groupEMax G C : ℤ) := by
    rw [hev]
    unfold groupEMax; dsimp only
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    have hsq_nn : 0 ≤ ((M_c * Y + 2 : ℕ) : ℤ) ^ 2 := sq_nonneg _
    dsimp only [M_c, Y] at hord_sum hcone_sum hsq_nn
    push_cast at hord_sum hcone_sum ⊢
    nlinarith
  omega

/-- Basic structural bounds for any `sphereGroupSpec` at Theorem 1.2 parameters! -/
theorem sphereGroupSpec_bounds {n M k₀ J_sh : ℕ} (hn : 4 ≤ n)
    (hk₀ : k₀ ≤ SqrtTwelveRate.a n)
    (j : Fin (oddSteps (SqrtTwelveRate.Y n) (SqrtTwelveRate.d n) 0 M).length)
    (σ : Fin (((oddSteps (SqrtTwelveRate.Y n) (SqrtTwelveRate.d n) 0 M)[j.val]'j.isLt).2 + 1) →
      SectorChoice (SqrtTwelveRate.g n)) :
    let G := sphereGroupSpec (SqrtTwelveRate.d n) (SqrtTwelveRate.g n) (SqrtTwelveRate.A n)
      (SqrtTwelveRate.Y n) M k₀ J_sh (outerKDeg n) (outerVTop n) j (List.ofFn σ)
    G.h₀ ≤ 4 * SqrtTwelveRate.d n ∧
    G.σ.length ≤ SqrtTwelveRate.d n ∧
    G.numCoords ≤ 7 * SqrtTwelveRate.d n ∧
    (G.dim : ℝ) ≤ 120 * √(n : ℝ) ∧
    sphereVTop G.A G.g G.K_deg G.numCoords ≤ G.V_top := by
  intro G
  have hn1 : 1 < n := by omega
  have hY1 : 1 < SqrtTwelveRate.Y n := by
    unfold SqrtTwelveRate.Y
    have hB5 := B_ge_five hn1
    have hg1 : 1 ≤ SqrtTwelveRate.g n := by
      unfold SqrtTwelveRate.g
      have ha1 := a_ge_one hn1
      have hd1 := tuning.dim_pos hn1
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact lt_of_lt_of_le (by omega : 1 < SqrtTwelveRate.B n) (Nat.le_self_pow (by omega) _)
  have hstep := oddSteps_props hY1 (SqrtTwelveRate.d n) 0 M (List.getElem_mem j.isLt)
  have hlen := oddSteps_length (SqrtTwelveRate.Y n) (SqrtTwelveRate.d n) 0 M
  -- `sphereRestList` erases BOTH `j` and `j + 1` from `range (len + 1)`, so length = `len - 1 ≤ 2*d - 1`!
  have hr_len : (sphereRestList (SqrtTwelveRate.Y n) (SqrtTwelveRate.d n) M j.val).length + 1 ≤ 2 * SqrtTwelveRate.d n := by
    have hcard : (sphereRestList (SqrtTwelveRate.Y n) (SqrtTwelveRate.d n) M j.val).length =
        (ECIdentity.Telescope.rest (oddSteps (SqrtTwelveRate.Y n) (SqrtTwelveRate.d n) 0 M).length j.val).card := by
      rw [← sphereRestList_toFinset, List.toFinset_card_of_nodup (sphereRestList_nodup _ _ _ _)]
    rw [hcard]
    unfold ECIdentity.Telescope.rest
    have hm1 : j.val ∈ Finset.range ((oddSteps (SqrtTwelveRate.Y n) (SqrtTwelveRate.d n) 0 M).length + 1) :=
      Finset.mem_range.mpr (by omega)
    have hm2 : j.val + 1 ∈ (Finset.range ((oddSteps (SqrtTwelveRate.Y n) (SqrtTwelveRate.d n) 0 M).length + 1)).erase j.val :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    rw [Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem hm1, Finset.card_range]
    omega
  have hh0 : G.h₀ ≤ 4 * SqrtTwelveRate.d n := by
    change 1 + 2 * (sphereRestList _ _ _ _).length ≤ 4 * SqrtTwelveRate.d n
    omega
  have hσ : G.σ.length ≤ SqrtTwelveRate.d n := by
    change (List.ofFn σ).length ≤ SqrtTwelveRate.d n
    rw [List.length_ofFn]; have := hstep.2.2.2.2; omega
  have hnc : G.numCoords ≤ 7 * SqrtTwelveRate.d n := by
    have := G.numCoords_le; omega
  have hdim : (G.dim : ℝ) ≤ 120 * √(n : ℝ) :=
    groupDim_le_overhead hn G hk₀ hh0 hσ rfl
  have hVt : sphereVTop G.A G.g G.K_deg G.numCoords ≤ G.V_top := by
    change sphereVTop (SqrtTwelveRate.A n) (SqrtTwelveRate.g n) (outerKDeg n) G.numCoords ≤ outerVTop n
    unfold outerVTop
    rw [AComp_eq hn1, gComp_eq hn1, dComp_eq hn1]
    unfold sphereVTop
    have hH_mono : shellCutoff (SqrtTwelveRate.A n) G.numCoords ≤ shellCutoff (SqrtTwelveRate.A n) (7 * SqrtTwelveRate.d n) := by
      unfold shellCutoff; exact Nat.div_le_div_right (Nat.mul_le_mul_right _ hnc)
    have hper_mono :
        max (2 * (outerKDeg n / ((SqrtTwelveRate.A n ^ 2 + 1) ^ SqrtTwelveRate.g n * (SqrtTwelveRate.A n ^ 2 + 1) ^ SqrtTwelveRate.g n) + 1) +
            4 * Nat.sqrt (outerKDeg n / ((SqrtTwelveRate.A n ^ 2 + 1) ^ SqrtTwelveRate.g n * (SqrtTwelveRate.A n ^ 2 + 1) ^ SqrtTwelveRate.g n) + 1) + 6)
            (SqrtTwelveRate.A n ^ 2 + 1) +
          (1 + SqrtTwelveRate.A n) * Nat.sqrt (2 * shellCutoff (SqrtTwelveRate.A n) G.numCoords) / SqrtTwelveRate.A n ^ 2 + 4 ≤
        max (2 * (outerKDeg n / ((SqrtTwelveRate.A n ^ 2 + 1) ^ SqrtTwelveRate.g n * (SqrtTwelveRate.A n ^ 2 + 1) ^ SqrtTwelveRate.g n) + 1) +
            4 * Nat.sqrt (outerKDeg n / ((SqrtTwelveRate.A n ^ 2 + 1) ^ SqrtTwelveRate.g n * (SqrtTwelveRate.A n ^ 2 + 1) ^ SqrtTwelveRate.g n) + 1) + 6)
            (SqrtTwelveRate.A n ^ 2 + 1) +
          (1 + SqrtTwelveRate.A n) * Nat.sqrt (2 * shellCutoff (SqrtTwelveRate.A n) (7 * SqrtTwelveRate.d n)) / SqrtTwelveRate.A n ^ 2 + 4 := by
      have hsq := Nat.sqrt_le_sqrt (Nat.mul_le_mul_left 2 hH_mono)
      have hdiv := Nat.div_le_div_right (c := SqrtTwelveRate.A n ^ 2) (Nat.mul_le_mul_left (1 + SqrtTwelveRate.A n) hsq)
      omega
    exact Nat.mul_le_mul hnc (Nat.pow_le_pow_left hper_mono 2)
  exact ⟨hh0, hσ, hnc, hdim, hVt⟩

set_option maxHeartbeats 400000 in
/-- Overhead bounds on `G.maxCutoffPlusOne M₀`, `G.boundC M₀`, `J₀`, `groupEMax G C`, and `N_nodes`! -/
theorem sphereGroup_nodeCount_le_overhead {n M₀ : ℕ} (hn : 16 ≤ n) (G : GroupSpec)
    (hk₀ : G.k₀ ≤ SqrtTwelveRate.a n)
    (hh₀ : G.h₀ ≤ 4 * SqrtTwelveRate.d n)
    (hσ : G.σ.length ≤ SqrtTwelveRate.d n)
    (hg_eq : G.g = SqrtTwelveRate.g n)
    (hA_eq : G.A = SqrtTwelveRate.A n)
    (hK_eq : G.K_deg = outerKDeg n)
    (hJ : G.J_sh ≤ SqrtTwelveRate.a n * (SqrtTwelveRate.B n) ^ 2)
    (hV_eq : G.V_top = outerVTop n) :
    let C := G.boundC M₀
    let J₀ := (max C 1) ^ 2 + 1
    let E_max := groupEMax G C
    let r₀ := (univBasisQF G.dim).length
    let N := 1 + E_max + 3 * G.K_deg * r₀ * J₀
    (G.maxCutoffPlusOne M₀ : ℝ) ≤ overhead 830 n ∧
    (C : ℝ) ≤ overhead 425 n ∧
    (J₀ : ℝ) ≤ overhead 852 n ∧
    (E_max : ℝ) ≤ overhead 900 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 ∧
    (N : ℝ) ≤ overhead 1270 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
  intro C J₀ E_max r₀ N
  have hn4 : 4 ≤ n := by omega
  have hn1 : 1 < n := by omega
  have hsq2 : (2 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn4
  have h2_ov : (2 : ℝ) ≤ overhead 1 n := two_le_overhead le_rfl (by omega)
  have hnc : G.numCoords ≤ 7 * SqrtTwelveRate.d n := by have := G.numCoords_le; omega
  have hdim : (G.dim : ℝ) ≤ 120 * √(n : ℝ) := groupDim_le_overhead hn4 G hk₀ hh₀ hσ hg_eq
  -- 1. `G.maxCutoffPlusOne M₀ ≤ overhead 830 n`
  have hmaxC : (G.maxCutoffPlusOne M₀ : ℝ) ≤ overhead 830 n := by
    have hfold : ∀ (l : List ℕ) (init : ℕ),
        (init : ℝ) ≤ overhead 830 n → (∀ x ∈ l, (x : ℝ) ≤ overhead 830 n) →
        ((l.foldl max init : ℕ) : ℝ) ≤ overhead 830 n := by
      intro l
      induction l with
      | nil => intro init hi _; exact hi
      | cons x rest ih =>
        intro init hi hxs
        apply ih (max init x)
        · rw [Nat.cast_max]; exact max_le hi (hxs x List.mem_cons_self)
        · intro y hy; exact hxs y (List.mem_cons_of_mem _ hy)
    apply hfold
    · exact_mod_cast one_le_overhead (n := n) (by norm_num)
    · intro x hx
      rw [List.mem_map] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      unfold GroupSpec.quadTables at ht
      simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at ht
      rcases ht with ((rfl | ⟨lev, _, rfl⟩) | rfl)
      · -- Sphere table: `G.J_sh + 1 ≤ a * B^2 + 1 ≤ overhead 12 n`
        have hB : (SqrtTwelveRate.B n : ℝ) ≤ overhead 3 n := B_le_overhead_three hn4
        have ha : (SqrtTwelveRate.a n : ℝ) ≤ 2 * √(n : ℝ) := a_le_two_sqrt hn1
        have hsq := sqrt_le_overhead_two hn4
        have h1 : (G.J_sh : ℝ) ≤ (SqrtTwelveRate.a n : ℝ) * (SqrtTwelveRate.B n : ℝ) ^ 2 := by exact_mod_cast hJ
        have hB2 : (SqrtTwelveRate.B n : ℝ) ^ 2 ≤ overhead 6 n := by
          calc _ ≤ (overhead 3 n) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hB 2
            _ = overhead 6 n := by rw [overhead_pow]; norm_num
        have h2a : (SqrtTwelveRate.a n : ℝ) ≤ overhead 3 n := by
          calc (SqrtTwelveRate.a n : ℝ) ≤ 2 * √(n : ℝ) := ha
            _ ≤ overhead 1 n * overhead 2 n := mul_le_mul h2_ov hsq (Real.sqrt_nonneg _) (overhead_pos _ _).le
            _ = overhead 3 n := by rw [overhead_mul]; norm_num
        have hprod : (G.J_sh : ℝ) ≤ overhead 9 n :=
          h1.trans ((mul_le_mul h2a hB2 (sq_nonneg _) (overhead_pos _ _).le).trans_eq (by rw [overhead_mul]; norm_num))
        have h1o : (1 : ℝ) ≤ overhead 9 n := one_le_overhead (by norm_num)
        push_cast
        calc (G.J_sh : ℝ) + 1 ≤ 2 * overhead 9 n := by linarith
          _ ≤ overhead 1 n * overhead 9 n := mul_le_mul_of_nonneg_right h2_ov (overhead_pos _ _).le
          _ = overhead 10 n := by rw [overhead_mul]; norm_num
          _ ≤ overhead 830 n := overhead_mono (by norm_num)
      · -- Level table: `shellCutoff A (activeAtLevel lev).length + 1 ≤ overhead 19 n`
        change ((shellCutoff G.A (G.activeAtLevel lev).length + 1 : ℕ) : ℝ) ≤ overhead 830 n
        have hact : (G.activeAtLevel lev).length ≤ 15 * SqrtTwelveRate.d n := by
          unfold GroupSpec.activeAtLevel
          exact (List.length_filter_le _ _).trans (by rw [List.length_range]; omega)
        rw [hA_eq]
        have hsh := shellCutoff_le_overhead hn4 hact
        have h1o : (1 : ℝ) ≤ overhead 18 n := one_le_overhead (by norm_num)
        push_cast
        calc (shellCutoff (SqrtTwelveRate.A n) (G.activeAtLevel lev).length : ℝ) + 1
            ≤ 2 * overhead 18 n := by linarith
          _ ≤ overhead 1 n * overhead 18 n := mul_le_mul_of_nonneg_right h2_ov (overhead_pos _ _).le
          _ = overhead 19 n := by rw [overhead_mul]; norm_num
          _ ≤ overhead 830 n := overhead_mono (by norm_num)
      · -- Top ball: `G.V_top + 1 ≤ overhead 830 n`
        change ((G.V_top + 1 : ℕ) : ℝ) ≤ overhead 830 n
        rw [hV_eq]; exact outerVTop_le_overhead hn4
  -- 2. `C = G.boundC M₀ ≤ overhead 425 n`
  have hC_ov : (C : ℝ) ≤ overhead 425 n := by
    have hg_le : (2 * G.g + 2 : ℝ) ≤ overhead 4 n := by
      have ha := a_le_two_sqrt hn1
      have hg1 : (SqrtTwelveRate.g n : ℝ) ≤ (SqrtTwelveRate.a n : ℝ) + 1 := by
        have hd1 : (1 : ℝ) ≤ (SqrtTwelveRate.d n : ℝ) := by exact_mod_cast tuning.dim_pos hn1
        have hlt : (SqrtTwelveRate.g n : ℝ) < (SqrtTwelveRate.a n : ℝ) / (SqrtTwelveRate.d n : ℝ) + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have := div_le_self (Nat.cast_nonneg (α := ℝ) (SqrtTwelveRate.a n)) hd1
        linarith
      rw [hg_eq]
      have hsq := sqrt_le_overhead_two hn4
      have h6 : (6 : ℝ) ≤ overhead 2 n := by
        have h2 := two_le_overhead (C := 1) (n := n) le_rfl (by omega)
        have := pow_le_pow_left₀ (by norm_num) h2 3
        rw [overhead_pow] at this; norm_num at this
        have h4 : (6 : ℝ) ≤ (2 : ℝ) ^ (2 * √(n : ℝ)) := by
          calc (6 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ) := by norm_num
            _ ≤ (2 : ℝ) ^ (2 * √(n : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        exact h4
      calc 2 * (SqrtTwelveRate.g n : ℝ) + 2 ≤ 6 * √(n : ℝ) := by linarith
        _ ≤ overhead 2 n * overhead 2 n := mul_le_mul h6 hsq (Real.sqrt_nonneg _) (overhead_pos _ _).le
        _ = overhead 4 n := by rw [overhead_mul]; norm_num
    have harg : (((2 * G.g + 1) * (2 * G.g + 2) * G.maxCutoffPlusOne M₀ : ℕ) : ℝ) ≤ overhead 838 n := by
      have h1 : ((2 * G.g + 1 : ℕ) : ℝ) ≤ overhead 4 n := by push_cast; linarith
      have h2 : ((2 * G.g + 2 : ℕ) : ℝ) ≤ overhead 4 n := by push_cast; linarith
      push_cast at h1 h2 ⊢
      calc ((2 * (G.g : ℝ) + 1) * (2 * (G.g : ℝ) + 2)) * (G.maxCutoffPlusOne M₀ : ℝ)
          ≤ (overhead 4 n * overhead 4 n) * overhead 830 n :=
            mul_le_mul (mul_le_mul h1 h2 (by positivity) (overhead_pos _ _).le) hmaxC
              (Nat.cast_nonneg _) (mul_nonneg (overhead_pos _ _).le (overhead_pos _ _).le)
        _ = overhead 838 n := by rw [overhead_mul, overhead_mul]; norm_num
    have hsqrt : (Nat.sqrt ((2 * G.g + 1) * (2 * G.g + 2) * G.maxCutoffPlusOne M₀) : ℝ) ≤ overhead 419 n := by
      have hsq_le : ((Nat.sqrt ((2 * G.g + 1) * (2 * G.g + 2) * G.maxCutoffPlusOne M₀) : ℕ) : ℝ) ^ 2 ≤
          overhead 838 n := by
        have hnat : (Nat.sqrt ((2 * G.g + 1) * (2 * G.g + 2) * G.maxCutoffPlusOne M₀)) ^ 2 ≤
            (2 * G.g + 1) * (2 * G.g + 2) * G.maxCutoffPlusOne M₀ := by
          simpa [sq] using Nat.sqrt_le _
        exact (by exact_mod_cast hnat : _ ≤ _).trans harg
      have hsq_ov : overhead 838 n = (overhead 419 n) ^ 2 := by rw [overhead_pow]; norm_num
      rw [hsq_ov] at hsq_le
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.sqrt ((2 * G.g + 1) * (2 * G.g + 2) * G.maxCutoffPlusOne M₀)),
        overhead_pos 419 n]
    have h1o : (1 : ℝ) ≤ overhead 419 n := one_le_overhead (by norm_num)
    dsimp only [C]; unfold GroupSpec.boundC; push_cast
    calc (Nat.sqrt _ : ℝ) + 2 ≤ 3 * overhead 419 n := by linarith
      _ ≤ overhead 2 n * overhead 419 n := by
          have h3 : (3 : ℝ) ≤ overhead 2 n := by
            have := pow_le_pow_left₀ (by norm_num) h2_ov 2
            rw [overhead_pow] at this; norm_num at this; linarith
          exact mul_le_mul_of_nonneg_right h3 (overhead_pos _ _).le
      _ = overhead 421 n := by rw [overhead_mul]; norm_num
      _ ≤ overhead 425 n := overhead_mono (by norm_num)
  -- 3. `J₀ = (max C 1)^2 + 1 ≤ overhead 852 n`
  have hJ0_ov : (J₀ : ℝ) ≤ overhead 852 n := by
    have hmax1 : ((max C 1 : ℕ) : ℝ) ≤ overhead 425 n := by
      rw [Nat.cast_max, Nat.cast_one]; exact max_le hC_ov (one_le_overhead (n := n) (by norm_num))
    have hsq : ((max C 1 : ℕ) : ℝ) ^ 2 ≤ overhead 850 n := by
      calc _ ≤ (overhead 425 n) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hmax1 2
        _ = overhead 850 n := by rw [overhead_pow]; norm_num
    have h1o : (1 : ℝ) ≤ overhead 850 n := one_le_overhead (by norm_num)
    dsimp only [J₀]
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    calc ((max C 1 : ℕ) : ℝ) ^ 2 + 1 ≤ 2 * overhead 850 n := by linarith
      _ ≤ overhead 1 n * overhead 850 n := mul_le_mul_of_nonneg_right h2_ov (overhead_pos _ _).le
      _ = overhead 851 n := by rw [overhead_mul]; norm_num
      _ ≤ overhead 852 n := overhead_mono (by norm_num)
  -- 4. `E_max = groupEMax G C ≤ overhead 900 n * (Y n)^2`
  have hE_ov : (E_max : ℝ) ≤ overhead 900 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
    have hY_eq : G.B ^ G.g = SqrtTwelveRate.Y n := by
      unfold GroupSpec.B SqrtTwelveRate.Y SqrtTwelveRate.B; rw [hA_eq, hg_eq]
    have hY1 : (1 : ℝ) ≤ (SqrtTwelveRate.Y n : ℝ) :=
      by exact_mod_cast Nat.one_le_pow _ _ (by have := B_ge_five hn1; omega)
    have hA_ov : ((G.A + 2 : ℕ) : ℝ) ≤ overhead 3 n := by
      have hA_le : (SqrtTwelveRate.A n : ℝ) ≤ (SqrtTwelveRate.B n : ℝ) := by
        have : SqrtTwelveRate.A n ≤ (SqrtTwelveRate.A n) ^ 2 + 1 := by nlinarith
        exact_mod_cast this
      rw [hA_eq]
      have hB := B_le_overhead_three hn4
      have h1o : (1 : ℝ) ≤ overhead 3 n := one_le_overhead (by norm_num)
      -- Wait: `A ≤ √B ≤ 2^(√n / 2 + 2) ≤ overhead 2 n`!
      have hA2 : (SqrtTwelveRate.A n : ℝ) ^ 2 ≤ overhead 3 n := by
        have : (SqrtTwelveRate.A n) ^ 2 ≤ SqrtTwelveRate.B n := by unfold SqrtTwelveRate.B; omega
        exact (by exact_mod_cast this : _ ≤ (SqrtTwelveRate.B n : ℝ)).trans hB
      have hA15 : (SqrtTwelveRate.A n : ℝ) ≤ overhead 1.5 n := by
        have hsq : overhead 3 n = (overhead 1.5 n) ^ 2 := by rw [overhead_pow]; norm_num
        rw [hsq] at hA2; nlinarith [Nat.cast_nonneg (α := ℝ) (SqrtTwelveRate.A n), overhead_pos 1.5 n]
      have h3 : (3 : ℝ) ≤ overhead 1.5 n := by
        have h : (2 : ℝ) ^ (3 : ℝ) ≤ (2 : ℝ) ^ (1.5 * √(n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        unfold overhead; norm_num at h; linarith
      push_cast
      calc (SqrtTwelveRate.A n : ℝ) + 2 ≤ 3 * overhead 1.5 n := by linarith [one_le_overhead (n := n) (show (0:ℝ) ≤ 1.5 by norm_num)]
        _ ≤ overhead 1.5 n * overhead 1.5 n := mul_le_mul_of_nonneg_right h3 (overhead_pos _ _).le
        _ = overhead 3 n := by rw [overhead_mul]; norm_num
    have hg_ov : ((2 * G.g + 3 : ℕ) : ℝ) ≤ overhead 4 n := by
      have ha := a_le_two_sqrt hn1
      have hg1 : (SqrtTwelveRate.g n : ℝ) ≤ (SqrtTwelveRate.a n : ℝ) + 1 := by
        have hd1 : (1 : ℝ) ≤ (SqrtTwelveRate.d n : ℝ) := by exact_mod_cast tuning.dim_pos hn1
        have hlt : (SqrtTwelveRate.g n : ℝ) < (SqrtTwelveRate.a n : ℝ) / (SqrtTwelveRate.d n : ℝ) + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have := div_le_self (Nat.cast_nonneg (α := ℝ) (SqrtTwelveRate.a n)) hd1
        linarith
      rw [hg_eq]; push_cast
      have hsq := sqrt_le_overhead_two hn4
      have h8 : (8 : ℝ) ≤ overhead 2 n := by
        have hsq4 : (4 : ℝ) ≤ √(n : ℝ) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn
        have : (2 : ℝ) ^ (3 : ℝ) ≤ (2 : ℝ) ^ (2 * √(n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        unfold overhead; norm_num at this; exact this
      calc 2 * (SqrtTwelveRate.g n : ℝ) + 3 ≤ 8 * √(n : ℝ) := by linarith
        _ ≤ overhead 2 n * overhead 2 n := mul_le_mul h8 hsq (Real.sqrt_nonneg _) (overhead_pos _ _).le
        _ = overhead 4 n := by rw [overhead_mul]; norm_num
    have hC2_ov : ((C + 2 : ℕ) : ℝ) ≤ overhead 427 n := by
      have h1o : (1 : ℝ) ≤ overhead 425 n := one_le_overhead (by norm_num)
      have h3 : (3 : ℝ) ≤ overhead 2 n := by
        have := pow_le_pow_left₀ (by norm_num) h2_ov 2; rw [overhead_pow] at this; norm_num at this; linarith
      push_cast
      calc (C : ℝ) + 2 ≤ 3 * overhead 425 n := by linarith
        _ ≤ overhead 2 n * overhead 425 n := mul_le_mul_of_nonneg_right h3 (overhead_pos _ _).le
        _ = overhead 427 n := by rw [overhead_mul]; norm_num
    have hM_ov : (((G.g + 2) * (G.A + 2) * (C + 2) * (2 * G.g + 3) : ℕ) : ℝ) ≤ overhead 438 n := by
      have hg2 : ((G.g + 2 : ℕ) : ℝ) ≤ overhead 4 n := by
        have : G.g + 2 ≤ 2 * G.g + 3 := by omega
        exact (by exact_mod_cast this : _ ≤ ((2 * G.g + 3 : ℕ) : ℝ)).trans hg_ov
      push_cast at hg2 hA_ov hC2_ov hg_ov ⊢
      calc ((G.g : ℝ) + 2) * ((G.A : ℝ) + 2) * ((C : ℝ) + 2) * (2 * (G.g : ℝ) + 3)
          ≤ overhead 4 n * overhead 3 n * overhead 427 n * overhead 4 n := by
            have h1 := mul_le_mul hg2 hA_ov (by positivity) (overhead_pos _ _).le
            have h2 := mul_le_mul h1 hC2_ov (by positivity) (by positivity [overhead_pos 4 n, overhead_pos 3 n])
            exact mul_le_mul h2 hg_ov (by positivity) (by positivity [overhead_pos 4 n, overhead_pos 3 n, overhead_pos 427 n])
        _ = overhead 438 n := by rw [overhead_mul, overhead_mul, overhead_mul]; norm_num
    have hMY2 : ((((G.g + 2) * (G.A + 2) * (C + 2) * (2 * G.g + 3)) * (G.B ^ G.g) + 2 : ℕ) : ℝ) ≤
        overhead 440 n * (SqrtTwelveRate.Y n : ℝ) := by
      rw [hY_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      have h1 := mul_le_mul_of_nonneg_right hM_ov (Nat.cast_nonneg (α := ℝ) (SqrtTwelveRate.Y n))
      have h1o : (1 : ℝ) ≤ overhead 438 n * (SqrtTwelveRate.Y n : ℝ) := by
        have := one_le_overhead (n := n) (show (0:ℝ) ≤ 438 by norm_num); nlinarith
      have h3 : (3 : ℝ) ≤ overhead 2 n := by
        have := pow_le_pow_left₀ (by norm_num) h2_ov 2; rw [overhead_pow] at this; norm_num at this; linarith
      calc _ ≤ 3 * (overhead 438 n * (SqrtTwelveRate.Y n : ℝ)) := by linarith
        _ ≤ overhead 2 n * (overhead 438 n * (SqrtTwelveRate.Y n : ℝ)) :=
            mul_le_mul_of_nonneg_right h3 (by positivity [overhead_pos 438 n])
        _ = overhead 440 n * (SqrtTwelveRate.Y n : ℝ) := by rw [← mul_assoc, overhead_mul]; norm_num
    have hpref : ((G.h₀ + 4 * G.σ.length + 1 : ℕ) : ℝ) ≤ overhead 10 n := by
      have hle : G.h₀ + 4 * G.σ.length + 1 ≤ 8 * SqrtTwelveRate.d n + 1 := by omega
      have hd := d_le_four_sqrt hn4
      have hsq := sqrt_le_overhead_two hn4
      have h33 : (33 : ℝ) ≤ overhead 5 n := nat_const_le_overhead hn4 (by decide)
      calc ((G.h₀ + 4 * G.σ.length + 1 : ℕ) : ℝ)
          ≤ ((8 * SqrtTwelveRate.d n + 1 : ℕ) : ℝ) := by exact_mod_cast hle
        _ ≤ 33 * √(n : ℝ) := by push_cast; linarith
        _ ≤ overhead 5 n * overhead 2 n := mul_le_mul h33 hsq (Real.sqrt_nonneg _) (overhead_pos _ _).le
        _ = overhead 7 n := by rw [overhead_mul]; norm_num
        _ ≤ overhead 10 n := overhead_mono (by norm_num)
    dsimp only [E_max]; unfold groupEMax; dsimp only
    rw [Nat.cast_mul, Nat.cast_pow]
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hMY2 2
    rw [mul_pow, overhead_pow] at hsq
    calc ((G.h₀ + 4 * G.σ.length + 1 : ℕ) : ℝ) * _ ^ 2
        ≤ overhead 10 n * (overhead (440 * ↑2) n * (SqrtTwelveRate.Y n : ℝ) ^ 2) :=
          mul_le_mul hpref hsq (sq_nonneg _) (overhead_pos _ _).le
      _ = overhead 890 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by rw [← mul_assoc, overhead_mul]; norm_num
      _ ≤ overhead 900 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (overhead_mono (by norm_num)) (sq_nonneg _)
  -- 5. `N = 1 + E_max + 3 * K * r₀ * J₀ ≤ overhead 1270 n * (Y n)^2`!
  have hN_ov : (N : ℝ) ≤ overhead 1270 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
    have hr0 : r₀ ≤ (G.dim + 1) ^ 2 := by
      dsimp only [r₀]
      exact (univBasisQF_length_le G.dim).trans (by nlinarith)
    have hdim121 : ((G.dim + 1 : ℕ) : ℝ) ≤ 121 * √(n : ℝ) := by push_cast; linarith
    have h3r0 : 3 * (r₀ : ℝ) ≤ overhead 24 n := by
      have hsq4 : (4 : ℝ) ≤ √(n : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn
      have h1 : (r₀ : ℝ) ≤ ((G.dim + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hr0
      have h2 : ((G.dim + 1 : ℕ) : ℝ) ^ 2 ≤ (121 * √(n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hdim121 2
      have h3 : 3 * 121 ^ 2 ≤ (2 : ℝ) ^ (19 : ℝ) := by norm_num
      have h19 : (3 * 121 ^ 2 : ℝ) ≤ overhead 16 n := by
        have : (2 : ℝ) ^ (19 : ℝ) ≤ (2 : ℝ) ^ (16 * √(n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        exact h3.trans this
      have hn4_ov : (n : ℝ) ≤ overhead 4 n := nat_le_overhead_four (by omega)
      calc 3 * (r₀ : ℝ) ≤ 3 * (121 * √(n : ℝ)) ^ 2 := by linarith
        _ = (3 * 121 ^ 2) * (n : ℝ) := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
        _ ≤ overhead 16 n * overhead 4 n := mul_le_mul h19 hn4_ov (by positivity) (overhead_pos _ _).le
        _ = overhead 20 n := by rw [overhead_mul]; norm_num
        _ ≤ overhead 24 n := overhead_mono (by norm_num)
    have hK_ov : (G.K_deg : ℝ) ≤ overhead 385 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
      rw [hK_eq]; exact outerKDeg_le_overhead hn4
    have hterm : 3 * (G.K_deg : ℝ) * (r₀ : ℝ) * (J₀ : ℝ) ≤ overhead 1261 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
      calc 3 * (G.K_deg : ℝ) * (r₀ : ℝ) * (J₀ : ℝ)
          = (3 * (r₀ : ℝ)) * (J₀ : ℝ) * (G.K_deg : ℝ) := by ring
        _ ≤ (overhead 24 n * overhead 852 n) * (overhead 385 n * (SqrtTwelveRate.Y n : ℝ) ^ 2) :=
            mul_le_mul (mul_le_mul h3r0 hJ0_ov (Nat.cast_nonneg _) (overhead_pos _ _).le) hK_ov
              (Nat.cast_nonneg _) (mul_nonneg (overhead_pos _ _).le (overhead_pos _ _).le)
        _ = overhead 1261 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
            rw [← mul_assoc, overhead_mul, overhead_mul]; norm_num
    have hY1 : (1 : ℝ) ≤ (SqrtTwelveRate.Y n : ℝ) ^ 2 :=
      one_le_pow₀ (by exact_mod_cast Nat.one_le_pow _ _ (by have := B_ge_five hn1; omega))
    have h1o : (1 : ℝ) ≤ overhead 1261 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
      have := one_le_overhead (n := n) (show (0:ℝ) ≤ 1261 by norm_num); nlinarith
    have hE' : (E_max : ℝ) ≤ overhead 1261 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 :=
      hE_ov.trans (mul_le_mul_of_nonneg_right (overhead_mono (by norm_num)) (sq_nonneg _))
    have h3_ov : (3 : ℝ) ≤ overhead 2 n := by
      have := pow_le_pow_left₀ (by norm_num) h2_ov 2; rw [overhead_pow] at this; norm_num at this; linarith
    dsimp only [N]; push_cast
    calc 1 + (E_max : ℝ) + 3 * (G.K_deg : ℝ) * (r₀ : ℝ) * (J₀ : ℝ)
        ≤ 3 * (overhead 1261 n * (SqrtTwelveRate.Y n : ℝ) ^ 2) := by linarith
      _ ≤ overhead 2 n * (overhead 1261 n * (SqrtTwelveRate.Y n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right h3_ov (by positivity [overhead_pos 1261 n])
      _ = overhead 1263 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by rw [← mul_assoc, overhead_mul]; norm_num
      _ ≤ overhead 1270 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (overhead_mono (by norm_num)) (sq_nonneg _)
  exact ⟨hmaxC, hC_ov, hJ0_ov, hE_ov, hN_ov⟩

/-! ### 3.1 Inner-Call Width, `jwScaleRadices`, `innerSpace`, & `innerTime` Bounds -/

/-- Helper: exact evaluation of `affAbsBound` at the sign-matched extreme vector `z ∈ {-C, C}^dim`. -/
lemma affAbsBound_eq_evalZ_max (dim C : ℕ) (a : AffForm) :
    ∃ z : Fin dim → ℤ, (∀ i : Fin dim, |z i| ≤ (C : ℤ)) ∧
      (affAbsBound dim C a : ℤ) = |a.evalZ dim z| + 1 := by
  let z : Fin dim → ℤ := fun i =>
    let sgn : ℤ := if 0 ≤ a.const then 1 else -1
    let ci := a.coeffs.getD i.val 0
    if 0 ≤ sgn * ci then (C : ℤ) else -(C : ℤ)
  refine ⟨z, fun i => by dsimp only [z]; split_ifs <;> simp [abs_of_nonneg (Nat.cast_nonneg (α := ℤ) C)], ?_⟩
  have hrange : (((List.range dim).map fun i => (a.coeffs.getD i 0).natAbs).sum : ℤ) =
      ∑ i : Fin dim, ((a.coeffs.getD i.val 0).natAbs : ℤ) := by
    rw [Fin.sum_univ_def, ← List.map_coe_finRange_eq_range, List.map_map]
    have : ∀ l : List (Fin dim), ((l.map fun i => (a.coeffs.getD i.val 0).natAbs).sum : ℤ) =
        (l.map fun i => ((a.coeffs.getD i.val 0).natAbs : ℤ)).sum := fun l => by
      induction l with | nil => simp | cons _ _ ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.cast_add, ih]
    exact this _
  have heval_eq : |a.evalZ dim z| =
      (a.const.natAbs : ℤ) + (C : ℤ) * (((List.range dim).map fun i => (a.coeffs.getD i 0).natAbs).sum : ℤ) := by
    rw [hrange, Finset.mul_sum]
    unfold AffForm.evalZ
    by_cases hc0 : 0 ≤ a.const
    · have hterm : ∀ i : Fin dim, a.coeffs.getD i.val 0 * z i = (C : ℤ) * ((a.coeffs.getD i.val 0).natAbs : ℤ) := by
        intro i; dsimp only [z]; simp only [hc0, ↓reduceIte, one_mul]
        split_ifs with hci
        · rw [Int.natAbs_of_nonneg hci, mul_comm]
        · have hlt : a.coeffs.getD i.val 0 < 0 := by omega
          have hna : ((a.coeffs.getD i.val 0).natAbs : ℤ) = -(a.coeffs.getD i.val 0) := by omega
          rw [hna]; ring
      simp_rw [hterm]
      rw [abs_of_nonneg (by
        have : 0 ≤ ∑ i : Fin dim, (C : ℤ) * ((a.coeffs.getD i.val 0).natAbs : ℤ) :=
          Finset.sum_nonneg fun _ _ => by positivity
        linarith), Int.natAbs_of_nonneg hc0]
    · have hterm : ∀ i : Fin dim, a.coeffs.getD i.val 0 * z i = -((C : ℤ) * ((a.coeffs.getD i.val 0).natAbs : ℤ)) := by
        intro i; dsimp only [z]; simp only [hc0, ↓reduceIte, neg_mul, one_mul]
        split_ifs with hci
        · have hna : ((a.coeffs.getD i.val 0).natAbs : ℤ) = -(a.coeffs.getD i.val 0) := by omega
          rw [hna]; ring
        · have hge : 0 ≤ a.coeffs.getD i.val 0 := by omega
          rw [Int.natAbs_of_nonneg hge]; ring
      simp_rw [hterm, Finset.sum_neg_distrib]
      have hneg : a.const + -(∑ i : Fin dim, (C : ℤ) * ((a.coeffs.getD i.val 0).natAbs : ℤ)) ≤ 0 := by
        have : 0 ≤ ∑ i : Fin dim, (C : ℤ) * ((a.coeffs.getD i.val 0).natAbs : ℤ) :=
          Finset.sum_nonneg fun _ _ => by positivity
        linarith
      rw [abs_of_nonpos hneg]
      have hna : (a.const.natAbs : ℤ) = -a.const := by omega
      linarith
  unfold affAbsBound; rw [heval_eq]; push_cast; ring

set_option maxHeartbeats 400000 in
/-- Upper bound on the bit-size of EVERY `iv.len` in `G.affIntervals C τ`:
`Nat.clog 2 (2 * A₀ * iv.len) ≤ C_sc * √(n * log₂ n)` so `(jwScaleRadices inp).prod ≤ overhead * n^(d/2)`! -/
theorem sphereGroup_affInterval_len_le {n M₀ : ℕ} (hn : 16 ≤ n) (G : GroupSpec)
    (hk₀ : G.k₀ ≤ SqrtTwelveRate.a n) (hh₀ : G.h₀ ≤ 4 * SqrtTwelveRate.d n)
    (hσ : G.σ.length ≤ SqrtTwelveRate.d n) (hg_eq : G.g = SqrtTwelveRate.g n)
    (hA_eq : G.A = SqrtTwelveRate.A n) (hK_eq : G.K_deg = outerKDeg n)
    (hJ : G.J_sh ≤ SqrtTwelveRate.a n * (SqrtTwelveRate.B n) ^ 2)
    (hV_eq : G.V_top = outerVTop n)
    (hb_le : ∀ ν : Fin G.σ.length, (G.b_cone.getD ν.val 1) ^ 2 ≤ G.K_deg)
    (τ : Fin G.σ.length → Bool) :
    ∀ iv ∈ G.affIntervals (G.boundC M₀) τ,
      (iv.len : ℝ) ≤ overhead 1000 n * (SqrtTwelveRate.Y n : ℝ) ^ 4 := by
  intro iv hiv
  have hn4 : 4 ≤ n := by omega
  have hn1 : 1 < n := by omega
  have hsq4 : (4 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn
  have h2_ov : (2 : ℝ) ≤ overhead 1 n := two_le_overhead le_rfl (by omega)
  have hA_even : Even G.A := by
    rw [hA_eq]; unfold SqrtTwelveRate.A
    have hk1 : 1 ≤ SqrtTwelveRate.k n := by
      have hB5 := B_ge_five hn1
      exact Nat.one_le_iff_ne_zero.mpr fun h0 => by
        unfold SqrtTwelveRate.B SqrtTwelveRate.A at hB5
        rw [h0] at hB5; norm_num at hB5
    exact Even.pow_of_ne_zero even_two (by omega)
  have hg1 : 1 ≤ G.g := by
    rw [hg_eq]; unfold SqrtTwelveRate.g
    have ha1 := a_ge_one hn1; have hd1 := tuning.dim_pos hn1
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨_, hC_ov, _, _, _⟩ := sphereGroup_nodeCount_le_overhead hn G hk₀ hh₀ hσ hg_eq hA_eq hK_eq hJ hV_eq
  have hdim : (G.dim : ℝ) ≤ 120 * √(n : ℝ) := groupDim_le_overhead hn4 G hk₀ hh₀ hσ hg_eq
  have hB : (G.B : ℝ) ≤ overhead 3 n := by
    unfold GroupSpec.B; rw [hA_eq]; exact B_le_overhead_three hn4
  have hY_eq : (G.B : ℝ) ^ G.g = (SqrtTwelveRate.Y n : ℝ) := by
    unfold GroupSpec.B SqrtTwelveRate.Y SqrtTwelveRate.B; rw [hA_eq, hg_eq]; push_cast; rfl
  have hY1 : (1 : ℝ) ≤ (SqrtTwelveRate.Y n : ℝ) :=
    by exact_mod_cast Nat.one_le_pow _ _ (by have := B_ge_five hn1; omega)
  have hA_ov : (G.A : ℝ) ≤ overhead 3 n := by
    rw [hA_eq]
    have : SqrtTwelveRate.A n ≤ SqrtTwelveRate.B n := by unfold SqrtTwelveRate.B; nlinarith
    exact (by exact_mod_cast this : _ ≤ (SqrtTwelveRate.B n : ℝ)).trans (B_le_overhead_three hn4)
  have hcoord_abs : ∀ c (hc : c < G.numCoords),
      (affAbsBound G.dim (G.boundC M₀) (G.coordAff c) : ℝ) ≤ overhead 450 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
    intro c hc
    set a := G.coordAff c
    set C := G.boundC M₀
    obtain ⟨z, hz, h1⟩ := affAbsBound_eq_evalZ_max G.dim C a
    have hbd := coordAff_abs_le G hc hz
    have hL_le : (G.coords[c]'hc).levels ≤ 2 * G.g := by
      have hmem : G.coords[c]'hc ∈ List.replicate G.h₀ (⟨G.g, false⟩ : CoordInfo) ++ G.σ.flatMap (coneCoords G.g) :=
        List.getElem_mem hc
      simp only [List.mem_append, List.mem_replicate, List.mem_flatMap] at hmem
      rcases hmem with ⟨_, h⟩ | ⟨sc, _, hsc⟩
      · rw [h]; dsimp only; omega
      · cases sc with
        | front => simp only [coneCoords, List.mem_cons, List.not_mem_nil, or_false] at hsc; rcases hsc with h | h <;> (have hlv := congrArg CoordInfo.levels h; dsimp only at hlv; omega)
        | middle j => simp only [coneCoords, List.mem_cons, List.not_mem_nil, or_false] at hsc; have := j.isLt; rcases hsc with h | h | h <;> (have hlv := congrArg CoordInfo.levels h; dsimp only at hlv; omega)
        | back => simp only [coneCoords, List.mem_cons, List.not_mem_nil, or_false] at hsc; rcases hsc with h | h | h <;> (have hlv := congrArg CoordInfo.levels h; dsimp only at hlv; omega)
    have hBpow : ((G.B : ℤ) ^ (G.coords[c]'hc).levels : ℝ) ≤ (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
      have h1 : (G.B : ℝ) ^ (G.coords[c]'hc).levels ≤ (G.B : ℝ) ^ (2 * G.g) :=
        pow_le_pow_right₀ (by unfold GroupSpec.B; exact_mod_cast (by omega : 1 ≤ G.A ^ 2 + 1)) hL_le
      have h2 : (G.B : ℝ) ^ (2 * G.g) = (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
        rw [mul_comm, pow_mul, hY_eq]
      simpa using h1.trans_eq h2
    have hbd_r : (affAbsBound G.dim C a : ℝ) ≤
        ((G.g + 2 : ℕ) : ℝ) * ((G.A + 2 : ℕ) : ℝ) * ((C + 2 : ℕ) : ℝ) * ((2 * G.g + 3 : ℕ) : ℝ) *
          (SqrtTwelveRate.Y n : ℝ) ^ 2 + 1 := by
      have h2 : (affAbsBound G.dim C a : ℝ) = (|a.evalZ G.dim z| : ℝ) + 1 := by exact_mod_cast h1
      rw [h2]
      have hbd' : (|a.evalZ G.dim z| : ℝ) ≤
          ((G.g + 2 : ℕ) : ℝ) * ((G.A + 2 : ℕ) : ℝ) * ((C + 2 : ℕ) : ℝ) * ((2 * G.g + 3 : ℕ) : ℝ) *
            ((G.B : ℤ) ^ (G.coords[c]'hc).levels : ℝ) := by
        have hcast : ((|a.evalZ G.dim z| : ℤ) : ℝ) ≤
            ((((G.g + 2) * (G.A + 2) * (C + 2) * (2 * G.g + 3) : ℤ) * (G.B : ℤ) ^ (G.coords[c]'hc).levels : ℤ) : ℝ) := by
          exact_mod_cast hbd
        simpa [Nat.cast_mul, Nat.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using hcast
      have := hbd'.trans (mul_le_mul_of_nonneg_left hBpow (by positivity))
      linarith
    have hfactor : ((G.g + 2 : ℕ) : ℝ) * ((G.A + 2 : ℕ) : ℝ) * ((C + 2 : ℕ) : ℝ) * ((2 * G.g + 3 : ℕ) : ℝ) ≤
        overhead 448 n := by
      have hg_le : ((2 * G.g + 3 : ℕ) : ℝ) ≤ overhead 4 n := by
        have ha := a_le_two_sqrt hn1
        have hg1 : (SqrtTwelveRate.g n : ℝ) ≤ (SqrtTwelveRate.a n : ℝ) + 1 := by
          have hd1 : (1 : ℝ) ≤ (SqrtTwelveRate.d n : ℝ) := by exact_mod_cast tuning.dim_pos hn1
          have hlt : (SqrtTwelveRate.g n : ℝ) < (SqrtTwelveRate.a n : ℝ) / (SqrtTwelveRate.d n : ℝ) + 1 :=
            Nat.ceil_lt_add_one (by positivity)
          have := div_le_self (Nat.cast_nonneg (α := ℝ) (SqrtTwelveRate.a n)) hd1
          linarith
        rw [hg_eq]; push_cast
        have hsq := sqrt_le_overhead_two hn4
        have h8 : (8 : ℝ) ≤ overhead 2 n := by
          have : (2 : ℝ) ^ (3 : ℝ) ≤ (2 : ℝ) ^ (2 * √(n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          unfold overhead; norm_num at this; exact this
        calc 2 * (SqrtTwelveRate.g n : ℝ) + 3 ≤ 8 * √(n : ℝ) := by linarith
          _ ≤ overhead 2 n * overhead 2 n := mul_le_mul h8 hsq (Real.sqrt_nonneg _) (overhead_pos _ _).le
          _ = overhead 4 n := by rw [overhead_mul]; norm_num
      have hg2 : ((G.g + 2 : ℕ) : ℝ) ≤ overhead 4 n := by
        have h : ((G.g + 2 : ℕ) : ℝ) ≤ ((2 * G.g + 3 : ℕ) : ℝ) := by exact_mod_cast (show G.g + 2 ≤ 2 * G.g + 3 by omega)
        exact h.trans hg_le
      have hA2 : ((G.A + 2 : ℕ) : ℝ) ≤ overhead 5 n := by
        have h1o : (1 : ℝ) ≤ overhead 3 n := one_le_overhead (by norm_num)
        have h3 : (3 : ℝ) ≤ overhead 2 n := by
          have := pow_le_pow_left₀ (by norm_num) h2_ov 2; rw [overhead_pow] at this; norm_num at this; linarith
        push_cast
        calc (G.A : ℝ) + 2 ≤ 3 * overhead 3 n := by linarith
          _ ≤ overhead 2 n * overhead 3 n := mul_le_mul_of_nonneg_right h3 (overhead_pos _ _).le
          _ = overhead 5 n := by rw [overhead_mul]; norm_num
      have hC2 : ((C + 2 : ℕ) : ℝ) ≤ overhead 427 n := by
        have h1o : (1 : ℝ) ≤ overhead 425 n := one_le_overhead (by norm_num)
        have h3 : (3 : ℝ) ≤ overhead 2 n := by
          have := pow_le_pow_left₀ (by norm_num) h2_ov 2; rw [overhead_pow] at this; norm_num at this; linarith
        push_cast
        calc (C : ℝ) + 2 ≤ 3 * overhead 425 n := by linarith
          _ ≤ overhead 2 n * overhead 425 n := mul_le_mul_of_nonneg_right h3 (overhead_pos _ _).le
          _ = overhead 427 n := by rw [overhead_mul]; norm_num
      have h1 := mul_le_mul hg2 hA2 (by positivity) (overhead_pos _ _).le
      have h2 := mul_le_mul h1 hC2 (by positivity) (by positivity [overhead_pos 4 n, overhead_pos 5 n])
      have h3 := mul_le_mul h2 hg_le (by positivity) (by positivity [overhead_pos 4 n, overhead_pos 5 n, overhead_pos 427 n])
      calc _ ≤ overhead 4 n * overhead 5 n * overhead 427 n * overhead 4 n := h3
        _ = overhead 440 n := by rw [overhead_mul, overhead_mul, overhead_mul]; norm_num
        _ ≤ overhead 448 n := overhead_mono (by norm_num)
    have h1o : (1 : ℝ) ≤ overhead 448 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
      have h1 := one_le_overhead (n := n) (show (0:ℝ) ≤ 448 by norm_num)
      have h2 : (1 : ℝ) ≤ (SqrtTwelveRate.Y n : ℝ) ^ 2 := one_le_pow₀ hY1
      exact h1.trans (le_mul_of_one_le_right (overhead_pos _ _).le h2)
    calc (affAbsBound G.dim C a : ℝ)
        ≤ overhead 448 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 + 1 := by
          have := mul_le_mul_of_nonneg_right hfactor (sq_nonneg (SqrtTwelveRate.Y n : ℝ))
          linarith
      _ ≤ 2 * (overhead 448 n * (SqrtTwelveRate.Y n : ℝ) ^ 2) := by linarith
      _ ≤ overhead 1 n * (overhead 448 n * (SqrtTwelveRate.Y n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right h2_ov (by positivity [overhead_pos 448 n])
      _ = overhead 449 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by rw [← mul_assoc, overhead_mul]; norm_num
      _ ≤ overhead 450 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (overhead_mono (by norm_num)) (sq_nonneg _)
  -- Helper: `affAbsBound` subadditivity & scaling
  have habs_add : ∀ a b : AffForm, affAbsBound G.dim (G.boundC M₀) (affAdd G.dim a b) ≤
      affAbsBound G.dim (G.boundC M₀) a + affAbsBound G.dim (G.boundC M₀) b := by
    intro a b
    unfold affAbsBound affAdd
    have h1 := Int.natAbs_add_le a.const b.const
    have hsum : ((List.range G.dim).map fun i =>
        (((List.ofFn fun j : Fin G.dim => a.coeffs.getD j.val 0 + b.coeffs.getD j.val 0).getD i 0).natAbs)).sum ≤
        ((List.range G.dim).map fun i => (a.coeffs.getD i 0).natAbs).sum +
        ((List.range G.dim).map fun i => (b.coeffs.getD i 0).natAbs).sum := by
      have hgen : ∀ l : List ℕ, (∀ i ∈ l, i < G.dim) →
          (l.map fun i => (((List.ofFn fun j : Fin G.dim => a.coeffs.getD j.val 0 + b.coeffs.getD j.val 0).getD i 0).natAbs)).sum ≤
          (l.map fun i => (a.coeffs.getD i 0).natAbs).sum + (l.map fun i => (b.coeffs.getD i 0).natAbs).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons x rest ih =>
          have hx : x < G.dim := hl x List.mem_cons_self
          have hget : (List.ofFn fun j : Fin G.dim => a.coeffs.getD j.val 0 + b.coeffs.getD j.val 0).getD x 0 =
              a.coeffs.getD x 0 + b.coeffs.getD x 0 := by simp [List.getD_eq_getElem?_getD, hx]
          simp only [List.map_cons, List.sum_cons, hget]
          have := Int.natAbs_add_le (a.coeffs.getD x 0) (b.coeffs.getD x 0)
          have := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
          omega
      exact hgen (List.range G.dim) (fun i hi => List.mem_range.mp hi)
    have hmul := Nat.mul_le_mul_left (G.boundC M₀) hsum
    rw [Nat.mul_add] at hmul; dsimp only; omega
  have habs_scale : ∀ (s : ℤ) (a : AffForm), affAbsBound G.dim (G.boundC M₀) (affScale G.dim s a) ≤
      s.natAbs * affAbsBound G.dim (G.boundC M₀) a + 1 := by
    intro s a
    unfold affAbsBound affScale
    rw [Int.natAbs_mul]
    have hsum : ((List.range G.dim).map fun i =>
        (((List.ofFn fun j : Fin G.dim => s * a.coeffs.getD j.val 0).getD i 0).natAbs)).sum =
        s.natAbs * ((List.range G.dim).map fun i => (a.coeffs.getD i 0).natAbs).sum := by
      have hgen : ∀ l : List ℕ, (∀ i ∈ l, i < G.dim) →
          (l.map fun i => (((List.ofFn fun j : Fin G.dim => s * a.coeffs.getD j.val 0).getD i 0).natAbs)).sum =
          s.natAbs * (l.map fun i => (a.coeffs.getD i 0).natAbs).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons x rest ih =>
          have hx : x < G.dim := hl x List.mem_cons_self
          have hget : (List.ofFn fun j : Fin G.dim => s * a.coeffs.getD j.val 0).getD x 0 =
              s * a.coeffs.getD x 0 := by simp [List.getD_eq_getElem?_getD, hx]
          simp only [List.map_cons, List.sum_cons, hget, Int.natAbs_mul, ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))]
          ring
      exact hgen (List.range G.dim) (fun i hi => List.mem_range.mp hi)
    rw [hsum]
    have hre : s.natAbs * (a.const.natAbs + G.boundC M₀ * ((List.range G.dim).map fun i => (a.coeffs.getD i 0).natAbs).sum + 1) =
        s.natAbs * a.const.natAbs + G.boundC M₀ * (s.natAbs * ((List.range G.dim).map fun i => (a.coeffs.getD i 0).natAbs).sum) + s.natAbs := by ring
    omega
  have habs_sub : ∀ a b : AffForm, affAbsBound G.dim (G.boundC M₀) (affSub G.dim a b) ≤
      affAbsBound G.dim (G.boundC M₀) a + affAbsBound G.dim (G.boundC M₀) b + 1 := by
    intro a b
    unfold affAbsBound affSub; dsimp only
    have h1 := Int.natAbs_sub_le a.const b.const
    have hsum : ((List.range G.dim).map fun i =>
        (((List.ofFn fun j : Fin G.dim => a.coeffs.getD j.val 0 - b.coeffs.getD j.val 0).getD i 0).natAbs)).sum ≤
        ((List.range G.dim).map fun i => (a.coeffs.getD i 0).natAbs).sum +
        ((List.range G.dim).map fun i => (b.coeffs.getD i 0).natAbs).sum := by
      have hgen : ∀ l : List ℕ, (∀ i ∈ l, i < G.dim) →
          (l.map fun i => (((List.ofFn fun j : Fin G.dim => a.coeffs.getD j.val 0 - b.coeffs.getD j.val 0).getD i 0).natAbs)).sum ≤
          (l.map fun i => (a.coeffs.getD i 0).natAbs).sum + (l.map fun i => (b.coeffs.getD i 0).natAbs).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons x rest ih =>
          have hx : x < G.dim := hl x List.mem_cons_self
          have hget : (List.ofFn fun j : Fin G.dim => a.coeffs.getD j.val 0 - b.coeffs.getD j.val 0).getD x 0 =
              a.coeffs.getD x 0 - b.coeffs.getD x 0 := by simp [List.getD_eq_getElem?_getD, hx]
          simp only [List.map_cons, List.sum_cons, hget]
          have := Int.natAbs_sub_le (a.coeffs.getD x 0) (b.coeffs.getD x 0)
          have := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
          omega
      exact hgen (List.range G.dim) (fun i hi => List.mem_range.mp hi)
    have hmul := Nat.mul_le_mul_left (G.boundC M₀) hsum
    rw [Nat.mul_add] at hmul; omega
  have habs_const : ∀ c : ℤ, affAbsBound G.dim (G.boundC M₀) (affConst G.dim c) = c.natAbs + 1 := by
    intro c
    unfold affAbsBound affConst
    have h0 : ((List.range G.dim).map fun i => ((List.replicate G.dim (0 : ℤ)).getD i 0).natAbs).sum = 0 := by
      have : ∀ l : List ℕ, (l.map fun i => ((List.replicate G.dim (0 : ℤ)).getD i 0).natAbs).sum = 0 := by
        intro l; induction l with
        | nil => simp
        | cons x rest ih =>
          rw [List.map_cons, List.sum_cons, ih, add_zero]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
          split_ifs <;> simp
      exact this _
    rw [h0, mul_zero, add_zero]
  -- Extract `(ν, bit)` from `iv ∈ G.affIntervals (G.boundC M₀) τ`
  unfold GroupSpec.affIntervals at hiv
  rw [List.mem_ofFn] at hiv
  obtain ⟨ν, rfl⟩ := hiv
  unfold GroupSpec.coneAffInterval
  rw [List.getElem?_eq_getElem ν.isLt]
  -- Identify the coordinates in `G.coneTripleAff ν.val`
  set c0 := G.h₀ + ((G.σ.take ν.val).map (fun sc => (coneCoords G.g sc).length)).sum
  have htake_eq : G.coords =
      (List.replicate G.h₀ (⟨G.g, false⟩ : CoordInfo) ++ (G.σ.take ν.val).flatMap (coneCoords G.g)) ++
      (coneCoords G.g (G.σ[ν.val]'ν.isLt) ++ (G.σ.drop (ν.val + 1)).flatMap (coneCoords G.g)) := by
    unfold GroupSpec.coords
    have hsp : G.σ = G.σ.take ν.val ++ (G.σ[ν.val]'ν.isLt :: G.σ.drop (ν.val + 1)) := by
      rw [← List.drop_eq_getElem_cons ν.isLt, List.take_append_drop]
    conv_lhs => rw [hsp, List.flatMap_append, List.flatMap_cons]
    simp only [List.append_assoc]
  have hpre_len : (List.replicate G.h₀ (⟨G.g, false⟩ : CoordInfo) ++ (G.σ.take ν.val).flatMap (coneCoords G.g)).length = c0 := by
    simp [c0, List.length_flatMap]
  have hlt_c : ∀ k < (coneCoords G.g (G.σ[ν.val]'ν.isLt)).length, c0 + k < G.numCoords := fun k hk => by
    unfold GroupSpec.numCoords; rw [htake_eq, List.length_append, hpre_len, List.length_append]; omega
  have htri_eq : G.coneTripleAff ν.val =
      match G.σ[ν.val]'ν.isLt with
      | .front =>
        let lA := G.frontLAff c0
        let wA := G.coordAff (c0 + 1)
        (lA, affZero G.dim, affSub G.dim wA (affScale G.dim (G.b_cone.getD ν.val 1 : ℤ) lA))
      | .middle _ => (G.coordAff c0, G.coordAff (c0 + 1), G.coordAff (c0 + 2))
      | .back => (G.coordAff c0, G.coordAff (c0 + 1), G.coordAff (c0 + 2)) := by
    unfold GroupSpec.coneTripleAff; rw [List.getElem?_eq_getElem ν.isLt]
    cases G.σ[ν.val]'ν.isLt <;> rfl
  have hK_ov : (G.K_deg : ℝ) ≤ overhead 385 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
    rw [hK_eq]; exact outerKDeg_le_overhead hn4
  have hY2_ge : (1 : ℝ) ≤ (SqrtTwelveRate.Y n : ℝ) ^ 2 := one_le_pow₀ hY1
  have hY4_ge : (SqrtTwelveRate.Y n : ℝ) ^ 2 ≤ (SqrtTwelveRate.Y n : ℝ) ^ 4 := by
    calc (SqrtTwelveRate.Y n : ℝ) ^ 2 = (SqrtTwelveRate.Y n : ℝ) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (SqrtTwelveRate.Y n : ℝ) ^ 2 * (SqrtTwelveRate.Y n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hY2_ge (sq_nonneg _)
      _ = (SqrtTwelveRate.Y n : ℝ) ^ 4 := by ring
  -- Helper for `8 * K * nuA - B^(2*m) * (2 * kA + 1)` with `m ≤ g`:
  have hcomb : ∀ (m : ℕ) (hm : m ≤ G.g) (nuA kA : AffForm),
      (affAbsBound G.dim (G.boundC M₀) nuA : ℝ) ≤ overhead 450 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 →
      (affAbsBound G.dim (G.boundC M₀) kA : ℝ) ≤ overhead 450 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 →
      (affAbsBound G.dim (G.boundC M₀)
        (affSub G.dim (affScale G.dim (8 * (G.K_deg : ℤ)) nuA)
          (affScale G.dim ((G.B : ℤ) ^ (2 * m)) (affAdd G.dim (affScale G.dim 2 kA) (affConst G.dim 1)))) : ℝ) ≤
        overhead 1000 n * (SqrtTwelveRate.Y n : ℝ) ^ 4 := by
    intro m hm nuA kA hnu hk
    set target := affSub G.dim (affScale G.dim (8 * (G.K_deg : ℤ)) nuA)
      (affScale G.dim ((G.B : ℤ) ^ (2 * m)) (affAdd G.dim (affScale G.dim 2 kA) (affConst G.dim 1)))
    have h1 : affAbsBound G.dim (G.boundC M₀) target ≤
        affAbsBound G.dim (G.boundC M₀) (affScale G.dim (8 * (G.K_deg : ℤ)) nuA) +
        affAbsBound G.dim (G.boundC M₀)
          (affScale G.dim ((G.B : ℤ) ^ (2 * m)) (affAdd G.dim (affScale G.dim 2 kA) (affConst G.dim 1))) + 1 :=
      habs_sub _ _
    have h2 := habs_scale (8 * (G.K_deg : ℤ)) nuA
    have h3 := habs_scale ((G.B : ℤ) ^ (2 * m)) (affAdd G.dim (affScale G.dim 2 kA) (affConst G.dim 1))
    have h4 := habs_add (affScale G.dim 2 kA) (affConst G.dim 1)
    have h5 := habs_scale 2 kA
    have h6 := habs_const 1
    have hna8 : (8 * (G.K_deg : ℤ)).natAbs = 8 * G.K_deg := by omega
    have hnaB : ((G.B : ℤ) ^ (2 * m)).natAbs = G.B ^ (2 * m) := by
      rw [Int.natAbs_pow, Int.natAbs_natCast]
    have hna2 : (2 : ℤ).natAbs = 2 := by decide
    rw [hna8] at h2; rw [hnaB] at h3; rw [hna2] at h5; simp only [Int.natAbs_one] at h6
    have hBm : ((G.B ^ (2 * m) : ℕ) : ℝ) ≤ (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
      have hle : G.B ^ (2 * m) ≤ G.B ^ (2 * G.g) :=
        Nat.pow_le_pow_right (by unfold GroupSpec.B; omega) (by omega)
      have hcast : ((G.B ^ (2 * m) : ℕ) : ℝ) ≤ (G.B : ℝ) ^ (2 * G.g) := by
        have h : ((G.B ^ (2 * m) : ℕ) : ℝ) ≤ ((G.B ^ (2 * G.g) : ℕ) : ℝ) := by exact_mod_cast hle
        simpa only [Nat.cast_pow] using h
      have hY2 : (G.B : ℝ) ^ (2 * G.g) = (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
        rw [mul_comm, pow_mul, hY_eq]
      exact hcast.trans_eq hY2
    have htot_nat : affAbsBound G.dim (G.boundC M₀) target ≤
        8 * G.K_deg * affAbsBound G.dim (G.boundC M₀) nuA +
        G.B ^ (2 * m) * (2 * affAbsBound G.dim (G.boundC M₀) kA + 3) + 3 := by
      have h3' := Nat.mul_le_mul_left (G.B ^ (2 * m)) (show affAbsBound G.dim (G.boundC M₀)
        (affAdd G.dim (affScale G.dim 2 kA) (affConst G.dim 1)) ≤ 2 * affAbsBound G.dim (G.boundC M₀) kA + 3 by omega)
      omega
    have htot_r : (affAbsBound G.dim (G.boundC M₀) target : ℝ) ≤
        8 * (G.K_deg : ℝ) * (affAbsBound G.dim (G.boundC M₀) nuA : ℝ) +
        ((G.B ^ (2 * m) : ℕ) : ℝ) * (2 * (affAbsBound G.dim (G.boundC M₀) kA : ℝ) + 3) + 3 := by
      exact_mod_cast htot_nat
    have ht1 : 8 * (G.K_deg : ℝ) * (affAbsBound G.dim (G.boundC M₀) nuA : ℝ) ≤
        overhead 840 n * (SqrtTwelveRate.Y n : ℝ) ^ 4 := by
      have h8 : (8 : ℝ) ≤ overhead 5 n := nat_const_le_overhead hn4 (by decide)
      calc 8 * (G.K_deg : ℝ) * (affAbsBound G.dim (G.boundC M₀) nuA : ℝ)
          ≤ overhead 5 n * (overhead 385 n * (SqrtTwelveRate.Y n : ℝ) ^ 2) *
              (overhead 450 n * (SqrtTwelveRate.Y n : ℝ) ^ 2) := by
            have ha := mul_le_mul h8 hK_ov (Nat.cast_nonneg _) (overhead_pos _ _).le
            exact mul_le_mul ha hnu (Nat.cast_nonneg _) (mul_nonneg (overhead_pos 5 n).le (mul_nonneg (overhead_pos 385 n).le (sq_nonneg _)))
        _ = (overhead 5 n * overhead 385 n * overhead 450 n) * (SqrtTwelveRate.Y n : ℝ) ^ 4 := by ring
        _ = overhead 840 n * (SqrtTwelveRate.Y n : ℝ) ^ 4 := by rw [overhead_mul, overhead_mul]; norm_num
    have ht2 : ((G.B ^ (2 * m) : ℕ) : ℝ) * (2 * (affAbsBound G.dim (G.boundC M₀) kA : ℝ) + 3) ≤
        overhead 840 n * (SqrtTwelveRate.Y n : ℝ) ^ 4 := by
      have h1o : (1 : ℝ) ≤ overhead 450 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
        have := one_le_overhead (n := n) (show (0:ℝ) ≤ 450 by norm_num)
        exact this.trans (le_mul_of_one_le_right (overhead_pos _ _).le hY2_ge)
      have h5 : (5 : ℝ) ≤ overhead 5 n := nat_const_le_overhead hn4 (by decide)
      calc _ ≤ (SqrtTwelveRate.Y n : ℝ) ^ 2 * (5 * (overhead 450 n * (SqrtTwelveRate.Y n : ℝ) ^ 2)) :=
            mul_le_mul hBm (by linarith only [hk, h1o]) (by positivity) (sq_nonneg _)
        _ ≤ (SqrtTwelveRate.Y n : ℝ) ^ 2 * (overhead 5 n * (overhead 450 n * (SqrtTwelveRate.Y n : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 (mul_nonneg (overhead_pos 450 n).le (sq_nonneg _))) (sq_nonneg _)
        _ = (overhead 5 n * overhead 450 n) * (SqrtTwelveRate.Y n : ℝ) ^ 4 := by ring
        _ = overhead 455 n * (SqrtTwelveRate.Y n : ℝ) ^ 4 := by rw [overhead_mul]; norm_num
        _ ≤ overhead 840 n * (SqrtTwelveRate.Y n : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_right (overhead_mono (by norm_num)) (by positivity)
    have h3o : (3 : ℝ) ≤ overhead 840 n * (SqrtTwelveRate.Y n : ℝ) ^ 4 := by
      have h3 : (3 : ℝ) ≤ overhead 5 n := nat_const_le_overhead hn4 (by decide)
      have hY4 : (1 : ℝ) ≤ (SqrtTwelveRate.Y n : ℝ) ^ 4 := one_le_pow₀ hY1
      exact (h3.trans (overhead_mono (show (5:ℝ) ≤ 840 by norm_num))).trans (le_mul_of_one_le_right (overhead_pos _ _).le hY4)
    have h3m : (3 : ℝ) ≤ overhead 5 n := nat_const_le_overhead hn4 (by decide)
    calc (affAbsBound G.dim (G.boundC M₀) target : ℝ)
        ≤ 3 * (overhead 840 n * (SqrtTwelveRate.Y n : ℝ) ^ 4) := by linarith only [htot_r, ht1, ht2, h3o]
      _ ≤ overhead 5 n * (overhead 840 n * (SqrtTwelveRate.Y n : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right h3m (by positivity [overhead_pos 840 n])
      _ = overhead 845 n * (SqrtTwelveRate.Y n : ℝ) ^ 4 := by rw [← mul_assoc, overhead_mul]; norm_num
      _ ≤ overhead 1000 n * (SqrtTwelveRate.Y n : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_right (overhead_mono (by norm_num)) (by positivity)
  rw [htri_eq]
  cases hsc : G.σ[ν.val]'ν.isLt with
  | front =>
    dsimp only
    have hc0 : c0 < G.numCoords := hlt_c 0 (by simp [hsc, coneCoords])
    have hc1 : c0 + 1 < G.numCoords := hlt_c 1 (by simp [hsc, coneCoords])
    have hfront_info : G.coords[c0]'hc0 = ⟨G.g, true⟩ := by
      have hget : (G.coords)[c0]'hc0 = (coneCoords G.g (G.σ[ν.val]'ν.isLt))[0]'(by simp [hsc, coneCoords]) := by
        have h1 : G.coords[c0]'hc0 =
            ((List.replicate G.h₀ (⟨G.g, false⟩ : CoordInfo) ++ (G.σ.take ν.val).flatMap (coneCoords G.g)) ++
              (coneCoords G.g (G.σ[ν.val]'ν.isLt) ++ (G.σ.drop (ν.val + 1)).flatMap (coneCoords G.g)))[c0]'(by rw [← htake_eq]; exact hc0) := by
          congr 1
        rw [h1, List.getElem_append_right (by rw [hpre_len])]
        simp only [hpre_len, Nat.sub_self]
        rw [List.getElem_append_left (by simp [hsc, coneCoords])]
      rw [hget]; simp [hsc, coneCoords]
    have hfront_abs : (affAbsBound G.dim (G.boundC M₀) (G.frontLAff c0) : ℝ) ≤
        overhead 450 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 + 1 := by
      obtain ⟨z, hz, hz_eq⟩ := affAbsBound_eq_evalZ_max G.dim (G.boundC M₀) (G.frontLAff c0)
      have hspec := G.frontLAff_spec hA_even hc0 (by rw [hfront_info]) (by rw [hfront_info]; exact hg1) z
      have hneg_le : |((G.coordAff c0).evalZ G.dim z)| ≤ (affAbsBound G.dim (G.boundC M₀) (G.coordAff c0) : ℤ) := by
        have h1 : |((G.coordAff c0).evalZ G.dim z)| ≤
            ((G.coordAff c0).const.natAbs : ℤ) +
            (G.boundC M₀ : ℤ) * (((List.range G.dim).map fun i => ((G.coordAff c0).coeffs.getD i 0).natAbs).sum : ℤ) := by
          have h1 := abs_add_le (G.coordAff c0).const (∑ i : Fin G.dim, (G.coordAff c0).coeffs.getD i.val 0 * z i)
          have h2 := Finset.abs_sum_le_sum_abs (fun i : Fin G.dim => (G.coordAff c0).coeffs.getD i.val 0 * z i) Finset.univ
          have h3 : ∑ i : Fin G.dim, |(G.coordAff c0).coeffs.getD i.val 0 * z i| ≤
              ∑ i : Fin G.dim, (G.boundC M₀ : ℤ) * (((G.coordAff c0).coeffs.getD i.val 0).natAbs : ℤ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul, Int.abs_eq_natAbs, mul_comm]
            exact mul_le_mul_of_nonneg_right (hz i) (Nat.cast_nonneg _)
          have hrange : (((List.range G.dim).map fun i => ((G.coordAff c0).coeffs.getD i 0).natAbs).sum : ℤ) =
              ∑ i : Fin G.dim, (((G.coordAff c0).coeffs.getD i.val 0).natAbs : ℤ) := by
            rw [Fin.sum_univ_def, ← List.map_coe_finRange_eq_range, List.map_map]
            have : ∀ l : List (Fin G.dim), ((l.map fun i => ((G.coordAff c0).coeffs.getD i.val 0).natAbs).sum : ℤ) =
                (l.map fun i => (((G.coordAff c0).coeffs.getD i.val 0).natAbs : ℤ)).sum := fun l => by
              induction l with | nil => simp | cons _ _ ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.cast_add, ih]
            exact this _
          rw [hrange, Finset.mul_sum]
          unfold AffForm.evalZ; rw [← Int.abs_eq_natAbs]; linarith
        unfold affAbsBound; rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_one]; linarith
      have habs_fl : |(G.frontLAff c0).evalZ G.dim z| ≤ (affAbsBound G.dim (G.boundC M₀) (G.coordAff c0) : ℤ) := by
        rw [abs_le] at hneg_le ⊢; constructor <;> omega
      have hnat : affAbsBound G.dim (G.boundC M₀) (G.frontLAff c0) ≤ affAbsBound G.dim (G.boundC M₀) (G.coordAff c0) + 1 := by
        omega
      have hc0_r := hcoord_abs c0 hc0
      have : (affAbsBound G.dim (G.boundC M₀) (G.frontLAff c0) : ℝ) ≤ (affAbsBound G.dim (G.boundC M₀) (G.coordAff c0) : ℝ) + 1 := by
        exact_mod_cast hnat
      linarith
    have hw := hcoord_abs (c0 + 1) hc1
    have hb_r : ((G.b_cone.getD ν.val 1 : ℕ) : ℝ) ≤ overhead 385 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
      have h1 : G.b_cone.getD ν.val 1 ≤ (G.b_cone.getD ν.val 1) ^ 2 := Nat.le_self_pow (by decide) _
      have h2 : (G.b_cone.getD ν.val 1 : ℝ) ≤ (G.K_deg : ℝ) := by exact_mod_cast h1.trans (hb_le ν)
      exact h2.trans hK_ov
    have hsub_le := habs_sub (G.coordAff (c0 + 1)) (affScale G.dim (G.b_cone.getD ν.val 1 : ℤ) (G.frontLAff c0))
    have hsc_le := habs_scale (G.b_cone.getD ν.val 1 : ℤ) (G.frontLAff c0)
    simp only [Int.natAbs_natCast] at hsc_le
    have htot_nat : affAbsBound G.dim (G.boundC M₀)
        (affSub G.dim (G.coordAff (c0 + 1)) (affScale G.dim (G.b_cone.getD ν.val 1 : ℤ) (G.frontLAff c0))) ≤
        affAbsBound G.dim (G.boundC M₀) (G.coordAff (c0 + 1)) +
        G.b_cone.getD ν.val 1 * affAbsBound G.dim (G.boundC M₀) (G.frontLAff c0) + 2 := by
      set u0 := affAbsBound G.dim (G.boundC M₀)
        (affSub G.dim (G.coordAff (c0 + 1)) (affScale G.dim (G.b_cone.getD ν.val 1 : ℤ) (G.frontLAff c0)))
      set u1 := affAbsBound G.dim (G.boundC M₀) (G.coordAff (c0 + 1))
      set u2 := affAbsBound G.dim (G.boundC M₀) (affScale G.dim (G.b_cone.getD ν.val 1 : ℤ) (G.frontLAff c0))
      set u3 := G.b_cone.getD ν.val 1 * affAbsBound G.dim (G.boundC M₀) (G.frontLAff c0)
      omega
    have htot_r : (affAbsBound G.dim (G.boundC M₀)
        (affSub G.dim (G.coordAff (c0 + 1)) (affScale G.dim (G.b_cone.getD ν.val 1 : ℤ) (G.frontLAff c0))) : ℝ) ≤
        (affAbsBound G.dim (G.boundC M₀) (G.coordAff (c0 + 1)) : ℝ) +
        (G.b_cone.getD ν.val 1 : ℝ) * (affAbsBound G.dim (G.boundC M₀) (G.frontLAff c0) : ℝ) + 2 := by
      exact_mod_cast htot_nat
    have h1o : (1 : ℝ) ≤ overhead 450 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
      have := one_le_overhead (n := n) (show (0:ℝ) ≤ 450 by norm_num); nlinarith
    have hfl2 : (affAbsBound G.dim (G.boundC M₀) (G.frontLAff c0) : ℝ) ≤
        overhead 451 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
      calc _ ≤ 2 * (overhead 450 n * (SqrtTwelveRate.Y n : ℝ) ^ 2) := by linarith
        _ ≤ overhead 1 n * (overhead 450 n * (SqrtTwelveRate.Y n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right h2_ov (by positivity [overhead_pos 450 n])
        _ = overhead 451 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by rw [← mul_assoc, overhead_mul]; norm_num
    have hprod : (G.b_cone.getD ν.val 1 : ℝ) * (affAbsBound G.dim (G.boundC M₀) (G.frontLAff c0) : ℝ) ≤
        overhead 836 n * (SqrtTwelveRate.Y n : ℝ) ^ 4 := by
      calc _ ≤ (overhead 385 n * (SqrtTwelveRate.Y n : ℝ) ^ 2) * (overhead 451 n * (SqrtTwelveRate.Y n : ℝ) ^ 2) :=
            mul_le_mul hb_r hfl2 (Nat.cast_nonneg _) (by positivity [overhead_pos 385 n])
        _ = (overhead 385 n * overhead 451 n) * (SqrtTwelveRate.Y n : ℝ) ^ 4 := by ring
        _ = overhead 836 n * (SqrtTwelveRate.Y n : ℝ) ^ 4 := by rw [overhead_mul]; norm_num
    have hw_up : (affAbsBound G.dim (G.boundC M₀) (G.coordAff (c0 + 1)) : ℝ) ≤
        overhead 836 n * (SqrtTwelveRate.Y n : ℝ) ^ 4 :=
      hw.trans (mul_le_mul (overhead_mono (by norm_num)) hY4_ge (sq_nonneg _) (overhead_pos _ _).le)
    have h2up : (2 : ℝ) ≤ overhead 836 n * (SqrtTwelveRate.Y n : ℝ) ^ 4 := by
      have h2_836 : (2 : ℝ) ≤ overhead 836 n := h2_ov.trans (overhead_mono (show (1:ℝ) ≤ 836 by norm_num))
      have hY4 : (1 : ℝ) ≤ (SqrtTwelveRate.Y n : ℝ) ^ 4 := one_le_pow₀ hY1
      exact h2_836.trans (le_mul_of_one_le_right (overhead_pos _ _).le hY4)
    have h3o : (3 : ℝ) ≤ overhead 5 n := nat_const_le_overhead hn4 (by decide)
    have h3sum : (affAbsBound G.dim (G.boundC M₀)
        (affSub G.dim (G.coordAff (c0 + 1)) (affScale G.dim (G.b_cone.getD ν.val 1 : ℤ) (G.frontLAff c0))) : ℝ) ≤
        3 * (overhead 836 n * (SqrtTwelveRate.Y n : ℝ) ^ 4) := by
      linarith only [htot_r, hw_up, hprod, h2up]
    calc _ ≤ 3 * (overhead 836 n * (SqrtTwelveRate.Y n : ℝ) ^ 4) := h3sum
      _ ≤ overhead 5 n * (overhead 836 n * (SqrtTwelveRate.Y n : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right h3o (by positivity [overhead_pos 836 n])
      _ = overhead 841 n * (SqrtTwelveRate.Y n : ℝ) ^ 4 := by rw [← mul_assoc, overhead_mul]; norm_num
      _ ≤ overhead 1000 n * (SqrtTwelveRate.Y n : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_right (overhead_mono (by norm_num)) (by positivity)
  | middle j =>
    have hnu := hcoord_abs (c0 + 1) (by have := hlt_c 1 (by simp [hsc, coneCoords]); exact this)
    have hk := hcoord_abs (c0 + 2) (by have := hlt_c 2 (by simp [hsc, coneCoords]); exact this)
    cases τ ν
    · exact hcomb j.val j.isLt.le _ _ hnu hk
    · exact hcomb (j.val + 1) j.isLt _ _ hnu hk
  | back =>
    have hnu := hcoord_abs (c0 + 1) (by have := hlt_c 1 (by simp [hsc, coneCoords]); exact this)
    have hk := hcoord_abs (c0 + 2) (by have := hlt_c 2 (by simp [hsc, coneCoords]); exact this)
    cases τ ν
    · exact hcomb G.g le_rfl _ _ hnu hk
    · dsimp only
      have h1 := habs_sub (affConst G.dim (-1)) (G.coordAff (c0 + 2))
      have h2 := habs_const (-1)
      have h3 : (affAbsBound G.dim (G.boundC M₀) (affSub G.dim (affConst G.dim (-1)) (G.coordAff (c0 + 2))) : ℝ) ≤
          (affAbsBound G.dim (G.boundC M₀) (G.coordAff (c0 + 2)) : ℝ) + 3 := by
        have hna : (-1 : ℤ).natAbs = 1 := by decide
        rw [hna] at h2
        have hnat : affAbsBound G.dim (G.boundC M₀) (affSub G.dim (affConst G.dim (-1)) (G.coordAff (c0 + 2))) ≤
            affAbsBound G.dim (G.boundC M₀) (G.coordAff (c0 + 2)) + 3 := by omega
        exact_mod_cast hnat
      have h1o : (3 : ℝ) ≤ overhead 450 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
        have h3' : (3 : ℝ) ≤ overhead 5 n := nat_const_le_overhead hn4 (by decide)
        exact (h3'.trans (overhead_mono (show (5:ℝ) ≤ 450 by norm_num))).trans
          (le_mul_of_one_le_right (overhead_pos _ _).le hY2_ge)
      have h2m : (affAbsBound G.dim (G.boundC M₀) (affSub G.dim (affConst G.dim (-1)) (G.coordAff (c0 + 2))) : ℝ) ≤
          2 * (overhead 450 n * (SqrtTwelveRate.Y n : ℝ) ^ 2) := by
        linarith only [h3, hk, h1o]
      change (affAbsBound G.dim (G.boundC M₀) (affSub G.dim (affConst G.dim (-1)) (G.coordAff (c0 + 2))) : ℝ) ≤ _
      calc _ ≤ 2 * (overhead 450 n * (SqrtTwelveRate.Y n : ℝ) ^ 2) := h2m
        _ ≤ overhead 1 n * (overhead 450 n * (SqrtTwelveRate.Y n : ℝ) ^ 4) :=
            mul_le_mul h2_ov (mul_le_mul_of_nonneg_left hY4_ge (overhead_pos _ _).le)
              (by positivity [overhead_pos 450 n]) (overhead_pos _ _).le
        _ = overhead 451 n * (SqrtTwelveRate.Y n : ℝ) ^ 4 := by rw [← mul_assoc, overhead_mul]; norm_num
        _ ≤ overhead 1000 n * (SqrtTwelveRate.Y n : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_right (overhead_mono (by norm_num)) (by positivity)


end GroupBudgets

end Sqrt12.OuterParams
