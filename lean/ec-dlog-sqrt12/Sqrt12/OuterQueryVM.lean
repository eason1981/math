import Sqrt12.OuterQueryAlg
import Sqrt12.OuterQueryGroupVM
import Mathlib.Tactic

/-!
# Outer Single-Query Two-Zone VM Specification (`OuterQueryVM`)

Exports `queryProg : TwoZoneProg InnerMachine.innerMachine` and proves the master specification
`queryProg_spec` matching `Sqrt12/OuterMachine.lean`:
- Exact Boolean agreement via `OuterQueryAlg.runQueryBool_agrees`,
- `G ≤ overhead C n * outerOps n`,
- `S ≤ s.length + u.length + overhead C n * scan n`,
- `N₀ ≤ overhead C n * nodes n`,
- `L₀ ≤ overhead C n * nodeTime n`,
- `S₀ ≤ overhead C n`.

All loop stages (`prepStageA_runs`, `sigmaBody_runs`, `jBody_runs`, `stageC_runs`, `branchBody_runs`)
are proved as independent modular lemmas to keep typechecking fast and memory-light.
-/

namespace Sqrt12.OuterQueryVM

open Finset BigOperators Polynomial PowerSeries
open ECSolve ECSolve.Primary ECSolve.TraceCRT.BinaryPT ECSolve.TraceCRT.BinaryPT.StackVM
open ECSolve.TraceCRT hiding scan
open ECSolve.TraceCRT.BinaryPT.SingleTape
open ECIdentity ECIdentity.Rate ECIdentity.Sector ECIdentity.Uniqueness
open SqrtTwelveRate
open Sqrt12.TwoZoneTape Sqrt12.TwoZoneDSL Sqrt12.PTKit Sqrt12.ParamsPT Sqrt12.SeriesOps
open Sqrt12.PadicLift Sqrt12.TateSphereBridge Sqrt12.NodeTypes Sqrt12.QuadFormBuild Sqrt12.GroupLayout Sqrt12.NodeInputBridge
open Sqrt12.SphereGroupExp Sqrt12.SphereGroupBridge Sqrt12.SphereRecovery Sqrt12.CurveNetBridge Sqrt12.CurveNetBridgePT
open Sqrt12.ArrayScanVM Sqrt12.OuterArrayVM Sqrt12.DenomMemoVM
open Sqrt12.InnerMachine Sqrt12.OuterParams Sqrt12.OuterBudgets Sqrt12.OuterPrepPT
open Sqrt12.OuterGroupPT Sqrt12.OuterFieldBridge Sqrt12.OuterVMKit
open Sqrt12.OuterBranchVM1 Sqrt12.OuterBranchVM2 Sqrt12.OuterBranchVM
open Sqrt12.OuterNodeEvalVM Sqrt12.OuterQueryHelpers Sqrt12.OuterQueryGroupVM
open Sqrt12.OuterQueryBuildPT Sqrt12.OuterQueryAlg

/-- **Exported Single-Query Two-Zone Program (`queryProg`)** consumed by `Sqrt12/OuterMachine.lean`. -/
noncomputable abbrev queryProg : TwoZoneProg InnerMachine.innerMachine := OuterQueryAlg.queryProg

/-! ## Section 1: Uniform Machine Constants & Asymptotic Helpers -/

section UniformBudgets

private noncomputable abbrev k_qi : ℕ := Classical.choose (Classical.choose_spec (P_spaceRuns_tight P_qInit))
private noncomputable abbrev k_ec : ℕ := Classical.choose (Classical.choose_spec (P_spaceRuns_tight P_epsCond))
private noncomputable abbrev k_pz : ℕ := Classical.choose (Classical.choose_spec (P_spaceRuns_tight P_brPrepZero))
private noncomputable abbrev k_az : ℕ := Classical.choose (Classical.choose_spec (P_spaceRuns_tight P_brAfterZero))
private noncomputable abbrev k_pa : ℕ := Classical.choose (Classical.choose_spec (P_spaceRuns_tight P_brPrepStageA))
private noncomputable abbrev k_sa : ℕ := Classical.choose (Classical.choose_spec (P_spaceRuns_tight P_brStartStageA))
private noncomputable abbrev k_ej : ℕ := Classical.choose (Classical.choose_spec (P_spaceRuns_tight P_brEnterJ))
private noncomputable abbrev k_jc : ℕ := Classical.choose (Classical.choose_spec (P_spaceRuns_tight P_jCond))
private noncomputable abbrev k_es : ℕ := Classical.choose (Classical.choose_spec (P_spaceRuns_tight P_jEnterSig))
private noncomputable abbrev k_sc : ℕ := Classical.choose (Classical.choose_spec (P_spaceRuns_tight P_sigCond))
private noncomputable abbrev k_pg : ℕ := Classical.choose (Classical.choose_spec (P_spaceRuns_tight P_sigPrepGrp))
private noncomputable abbrev k_po : ℕ := Classical.choose (Classical.choose_spec (P_spaceRuns_tight P_sigPostGrp))
private noncomputable abbrev k_jn : ℕ := Classical.choose (Classical.choose_spec (P_spaceRuns_tight P_jStepNext))
private noncomputable abbrev k_pf : ℕ := Classical.choose (Classical.choose_spec (P_spaceRuns_tight P_brPrepFin))
private noncomputable abbrev k_wu : ℕ := Classical.choose (Classical.choose_spec (P_spaceRuns_tight P_brWrapUnit))
private noncomputable abbrev k_uu : ℕ := Classical.choose (Classical.choose_spec (P_spaceRuns_tight P_brUnwrapUnit))
private noncomputable abbrev k_fp : ℕ := Classical.choose (Classical.choose_spec (P_spaceRuns_tight P_qFinPrep))

private noncomputable abbrev C_al : ℕ := Classical.choose allocArray_space
private noncomputable abbrev k_al : ℕ := Classical.choose (Classical.choose_spec allocArray_space)
private noncomputable abbrev C_z0 : ℕ := Classical.choose (Classical.choose_spec (Realizes.runScan 0 0 0 0))
private noncomputable abbrev k_z0 : ℕ := Classical.choose (Classical.choose_spec (Classical.choose_spec (Realizes.runScan 0 0 0 0)))
private noncomputable abbrev C_br : ℕ := Classical.choose (Classical.choose_spec branchPrepOnMem_spaceRuns)
private noncomputable abbrev k_br : ℕ := Classical.choose (Classical.choose_spec (Classical.choose_spec branchPrepOnMem_spaceRuns))
private noncomputable abbrev C_gp : ℕ := Classical.choose runGroupProg_runs
private noncomputable abbrev k_gp : ℕ := Classical.choose (Classical.choose_spec runGroupProg_runs)
private noncomputable abbrev C_fb : ℕ := Classical.choose (Classical.choose_spec memStep_finalizeBranch.rel)
private noncomputable abbrev k_fb : ℕ := Classical.choose (Classical.choose_spec (Classical.choose_spec memStep_finalizeBranch.rel))
private noncomputable abbrev C_ev : ℕ := Classical.choose (Classical.choose_spec evalAtOneNeZeroFn_spaceRuns)
private noncomputable abbrev k_ev : ℕ := Classical.choose (Classical.choose_spec (Classical.choose_spec evalAtOneNeZeroFn_spaceRuns))
private noncomputable def C_bW : ℝ := Classical.choose OuterVMKit.mkBranchScalarInput_width_le_overhead
private noncomputable def C_gW : ℝ := Classical.choose buildGroupRunCtx_width_le_overhead

private noncomputable def qKMax : ℕ :=
  k_qi + k_ec + k_pz + k_az + k_pa + k_sa + k_ej + k_jc +
  k_es + k_sc + k_pg + k_po + k_jn + k_pf + k_wu + k_uu + k_fp +
  k_al + k_z0 + k_br + k_gp + k_fb + k_ev + 2

private noncomputable def qCConst : ℕ := C_al + C_z0 + C_br + C_gp + C_fb + C_ev + 500

private lemma one_le_qCConst : 1 ≤ qCConst := by unfold qCConst; omega
private lemma C_al_le_qCConst : C_al ≤ qCConst := by unfold qCConst; omega
private lemma C_z0_le_qCConst : C_z0 ≤ qCConst := by unfold qCConst; omega
private lemma C_br_le_qCConst : C_br ≤ qCConst := by unfold qCConst; omega
private lemma C_gp_le_qCConst : C_gp ≤ qCConst := by unfold qCConst; omega
private lemma C_fb_le_qCConst : C_fb ≤ qCConst := by unfold qCConst; omega
private lemma C_ev_le_qCConst : C_ev ≤ qCConst := by unfold qCConst; omega

private lemma k_qi_le_qKMax : k_qi ≤ qKMax := by unfold qKMax; omega
private lemma k_ec_le_qKMax : k_ec ≤ qKMax := by unfold qKMax; omega
private lemma k_pz_le_qKMax : k_pz ≤ qKMax := by unfold qKMax; omega
private lemma k_az_le_qKMax : k_az ≤ qKMax := by unfold qKMax; omega
private lemma k_pa_le_qKMax : k_pa ≤ qKMax := by unfold qKMax; omega
private lemma k_sa_le_qKMax : k_sa ≤ qKMax := by unfold qKMax; omega
private lemma k_ej_le_qKMax : k_ej ≤ qKMax := by unfold qKMax; omega
private lemma k_jc_le_qKMax : k_jc ≤ qKMax := by unfold qKMax; omega
private lemma k_es_le_qKMax : k_es ≤ qKMax := by unfold qKMax; omega
private lemma k_sc_le_qKMax : k_sc ≤ qKMax := by unfold qKMax; omega
private lemma k_pg_le_qKMax : k_pg ≤ qKMax := by unfold qKMax; omega
private lemma k_po_le_qKMax : k_po ≤ qKMax := by unfold qKMax; omega
private lemma k_jn_le_qKMax : k_jn ≤ qKMax := by unfold qKMax; omega
private lemma k_pf_le_qKMax : k_pf ≤ qKMax := by unfold qKMax; omega
private lemma k_wu_le_qKMax : k_wu ≤ qKMax := by unfold qKMax; omega
private lemma k_uu_le_qKMax : k_uu ≤ qKMax := by unfold qKMax; omega
private lemma k_fp_le_qKMax : k_fp ≤ qKMax := by unfold qKMax; omega
private lemma k_al_le_qKMax : k_al ≤ qKMax := by unfold qKMax; omega
private lemma k_z0_le_qKMax : k_z0 ≤ qKMax := by unfold qKMax; omega
private lemma k_br_le_qKMax : k_br ≤ qKMax := by unfold qKMax; omega
private lemma k_gp_le_qKMax : k_gp ≤ qKMax := by unfold qKMax; omega
private lemma k_fb_le_qKMax : k_fb ≤ qKMax := by unfold qKMax; omega
private lemma k_ev_le_qKMax : k_ev ≤ qKMax := by unfold qKMax; omega

private noncomputable def qCw0 : ℝ :=
  max (max C_bW C_gW) (max innerBudgetsCW (max innerBudgetsCS0 innerBudgetsCL0)) + 200

private noncomputable def qCpoly : ℝ := (qCw0 + 20) * ((qKMax : ℝ) + 4) + (qCConst : ℝ) + 100

private noncomputable def qCout : ℝ := 4 * qCpoly + 8000

private lemma qCw0_ge_200 : 200 ≤ qCw0 := by
  have h1 : 0 ≤ C_bW := (Classical.choose_spec OuterVMKit.mkBranchScalarInput_width_le_overhead).1
  dsimp only [qCw0]
  linarith [le_max_left C_bW C_gW, le_max_left (max C_bW C_gW) (max innerBudgetsCW (max innerBudgetsCS0 innerBudgetsCL0))]

private lemma qCw0_nonneg : 0 ≤ qCw0 := by linarith only [qCw0_ge_200]

private lemma C_bW_le_qCw0 : C_bW ≤ qCw0 := by
  dsimp only [qCw0]
  linarith [le_max_left C_bW C_gW, le_max_left (max C_bW C_gW) (max innerBudgetsCW (max innerBudgetsCS0 innerBudgetsCL0))]

private lemma C_gW_le_qCw0 : C_gW ≤ qCw0 := by
  dsimp only [qCw0]
  linarith [le_max_right C_bW C_gW, le_max_left (max C_bW C_gW) (max innerBudgetsCW (max innerBudgetsCS0 innerBudgetsCL0))]

private lemma innerCW_le_qCw0 : innerBudgetsCW ≤ qCw0 := by
  dsimp only [qCw0]
  linarith [le_max_left innerBudgetsCW (max innerBudgetsCS0 innerBudgetsCL0),
    le_max_right (max C_bW C_gW) (max innerBudgetsCW (max innerBudgetsCS0 innerBudgetsCL0))]

private lemma innerCS0_le_qCw0 : innerBudgetsCS0 ≤ qCw0 := by
  dsimp only [qCw0]
  linarith [le_max_left innerBudgetsCS0 innerBudgetsCL0,
    le_max_right innerBudgetsCW (max innerBudgetsCS0 innerBudgetsCL0),
    le_max_right (max C_bW C_gW) (max innerBudgetsCW (max innerBudgetsCS0 innerBudgetsCL0))]

private lemma innerCL0_le_qCw0 : innerBudgetsCL0 ≤ qCw0 := by
  dsimp only [qCw0]
  linarith [le_max_right innerBudgetsCS0 innerBudgetsCL0,
    le_max_right innerBudgetsCW (max innerBudgetsCS0 innerBudgetsCL0),
    le_max_right (max C_bW C_gW) (max innerBudgetsCW (max innerBudgetsCS0 innerBudgetsCL0))]

private lemma qCw0_le_qCpoly : qCw0 ≤ qCpoly := by
  dsimp only [qCpoly]
  nlinarith [qCw0_ge_200, Nat.cast_nonneg (α := ℝ) qKMax, Nat.cast_nonneg (α := ℝ) qCConst]

private lemma qCpoly_ge_900 : 900 ≤ qCpoly := by
  dsimp only [qCpoly]
  nlinarith [qCw0_ge_200, Nat.cast_nonneg (α := ℝ) qKMax, Nat.cast_nonneg (α := ℝ) qCConst]

private lemma qCpoly_nonneg : 0 ≤ qCpoly := by linarith only [qCpoly_ge_900]

private lemma ctrlWidth_le_dunit (ctx : RingCtx) (B : ℕ) : ctrlWidthBound ctx B ≤ D_unit ctx B := by
  unfold D_unit; omega

private lemma D_unit_mono {ctx : RingCtx} {B₁ B₂ : ℕ} (h : B₁ ≤ B₂) :
    D_unit ctx B₁ ≤ D_unit ctx B₂ := by
  unfold D_unit ctrlWidthBound
  have := Nat.mul_le_mul_left numIRegs (Nat.add_le_add_right (Nat.size_le_size h) 2)
  omega

private lemma queryBTot_le_Mden (D : BigInput) :
    queryBTot D ≤ seriesMemLen (queryS D - 1) (queryL D) (3 ^ (queryS D - 1)) := by
  unfold queryBTot seriesMemLen seriesNzBase seriesNumSlots
  simp only [mul_zero, zero_mul, add_zero]
  exact le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) (Nat.le_add_right _ _)

private lemma zero_le_ov50 (n : ℕ) : ((0 : ℕ) : ℝ) ≤ overhead 50 n := by
  rw [Nat.cast_zero]; exact (overhead_pos 50 n).le

private lemma const_le_overhead_four {k n : ℕ} (hn : 4 ≤ n) (hk : k ≤ 256) :
    (k : ℝ) ≤ overhead 4 n := by
  have hsq2 : (2 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn
  have h1 : (k : ℝ) ≤ (2 : ℝ) ^ (8 : ℝ) := by
    rw [show (2 : ℝ) ^ (8 : ℝ) = ((256 : ℕ) : ℝ) by norm_num]; exact_mod_cast hk
  exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))

private lemma seq_S {M₁ M₂ : StackVM.Machine} {a b c : StackVM.Store} {t₁ t₂ S : ℕ}
    (h₁ : SpaceRuns M₁ a b t₁ S) (h₂ : SpaceRuns M₂ b c t₂ S) :
    SpaceRuns (M₁.seq M₂) a c (t₁ + t₂) S :=
  (seq_space h₁ h₂).mono le_rfl (max_le le_rfl le_rfl)

private lemma to_S (S' : ℕ) {M : StackVM.Machine} {a b : StackVM.Store} {t S : ℕ}
    (h : SpaceRuns M a b t S) (hS : S ≤ S') : SpaceRuns M a b t S' :=
  h.mono le_rfl hS

private lemma liftR_runs_mono_S {M : StackVM.Machine} {a b : StackVM.Store} {T S T' L₀ S₀ : ℕ}
    (h : SpaceRuns M a b T S) (hT : T ≤ T') :
    (TwoZoneProg.liftR (inner := innerMachine) M).Runs S L₀ S₀ a (io [] []) b (io [] []) T' 0 :=
  (TwoZoneProg.liftR_runs (inner := innerMachine) (l := io [] []) (L₀ := L₀) h).mono
    le_rfl le_rfl (by simp [width_io_two]) hT le_rfl

private lemma real_max_add (a b c : ℝ) : max a b + c = max (a + c) (b + c) := by
  rcases le_total a b with h | h <;> simp [h]

private lemma real_add_max (a b c : ℝ) : a + max b c = max (a + b) (a + c) := by
  rcases le_total b c with h | h <;> simp [h]

private lemma outerOps_nonneg (n : ℕ) : 0 ≤ outerOps n := by unfold outerOps; positivity
private lemma scan_nonneg (n : ℕ) : 0 ≤ scan n := by unfold scan; positivity
private lemma ov_1430_le_add (n : ℕ) :
    overhead 1430 n * scan n ≤ overhead (qCpoly + 1430) n * scan n :=
  mul_le_mul_of_nonneg_right (overhead_mono (by linarith only [qCpoly_nonneg])) (scan_nonneg n)

private lemma Y_pow_le_outerOps {n k : ℕ} (hn : 4 ≤ n) (hk : k ≤ 8) :
    (SqrtTwelveRate.Y n : ℝ) ^ k ≤ outerOps n := by
  unfold outerOps SqrtTwelveRate.Y
  exact pow_le_pow_right₀ (by exact_mod_cast Nat.one_le_pow _ _ (by have := EllipticNetSphere.B_ge_five (by omega : 1 < n); omega)) hk
private lemma nodes_nonneg (n : ℕ) : 0 ≤ nodes n := by unfold nodes; positivity
private lemma nodeTime_nonneg (n : ℕ) : 0 ≤ nodeTime n := by unfold nodeTime; positivity

private lemma rate_scales_ge_one {n : ℕ} (hn : 4 ≤ n) :
    1 ≤ outerOps n ∧ 1 ≤ scan n ∧ 1 ≤ nodes n ∧ 1 ≤ nodeTime n := by
  have hn1 : 1 < n := by omega
  have hB5 : 5 ≤ SqrtTwelveRate.B n := EllipticNetSphere.B_ge_five hn1
  have hY1 : (1 : ℝ) ≤ (SqrtTwelveRate.Y n : ℝ) := by
    unfold SqrtTwelveRate.Y; exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold outerOps; exact one_le_pow₀ hY1
  · unfold scan; exact one_le_pow₀ hY1
  · unfold nodes; exact one_le_pow₀ hY1
  · unfold nodeTime; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hY1) (Real.one_le_rpow hn_r (by positivity))

private lemma queryS_le_15_sqrt {n : ℕ} (hn : 900 ≤ n) :
    (sphereCols (aComp n) (dComp n) (gComp n) : ℝ) ≤ 15 * √(n : ℝ) := by
  have hn4 : 4 ≤ n := by omega
  have hn1 : 1 < n := by omega
  rw [aComp_eq, dComp_eq hn1, gComp_eq hn1]
  have h1 := sphereCols_le_overhead hn4
  have hsq30 : (30 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn
  linarith

private lemma two_pow_s_le_overhead {n : ℕ} (hn : 900 ≤ n) :
    ((2 ^ sphereCols (aComp n) (dComp n) (gComp n) : ℕ) : ℝ) ≤ overhead 15 n := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (queryS_le_15_sqrt hn)

private lemma three_pow_s_le_overhead {n : ℕ} (hn : 900 ≤ n) :
    ((3 ^ sphereCols (aComp n) (dComp n) (gComp n) : ℕ) : ℝ) ≤ overhead 30 n := by
  have h34 : (3 : ℕ) ^ sphereCols (aComp n) (dComp n) (gComp n) ≤
      (2 ^ sphereCols (aComp n) (dComp n) (gComp n)) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; exact Nat.pow_le_pow_left (by decide : 3 ≤ 2 ^ 2) _
  calc ((3 ^ sphereCols (aComp n) (dComp n) (gComp n) : ℕ) : ℝ)
      ≤ ((2 ^ sphereCols (aComp n) (dComp n) (gComp n) : ℕ) : ℝ) ^ 2 := by exact_mod_cast h34
    _ ≤ (overhead 15 n) ^ 2 := pow_le_pow_left₀ (by positivity) (two_pow_s_le_overhead hn) 2
    _ = overhead 30 n := by rw [overhead_pow]; norm_num

private lemma Y_size_le_six_n {n : ℕ} (hn : 900 ≤ n) :
    (YComp n).size ≤ 6 * n + 1 := by
  have hn4 : 4 ≤ n := by omega
  have hn1 : 1 < n := by omega
  rw [YComp_eq hn1]
  apply Nat.size_le.mpr
  have hB : (SqrtTwelveRate.B n : ℝ) ≤ overhead 3 n := B_le_overhead_three hn4
  have hg : (SqrtTwelveRate.g n : ℝ) ≤ 2 * √(n : ℝ) := by
    have hcl : (Nat.clog 2 n : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.clog_le_of_le_pow (b := 2) (x := n) (y := n) Nat.lt_two_pow_self.le
    have hsq1 : (1 : ℝ) ≤ √(n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast (by omega : 1 ≤ n)
    linarith [NodeEval.g_le_sqrt_log hn4, Real.sqrt_le_sqrt hcl]
  have hY_r : (SqrtTwelveRate.Y n : ℝ) < (2 : ℝ) ^ (6 * n + 1 : ℕ) := by
    unfold SqrtTwelveRate.Y; rw [Nat.cast_pow]
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hB (SqrtTwelveRate.g n)
    rw [overhead_pow] at h1
    have hnsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by positivity)
    have hexp : 3 * (SqrtTwelveRate.g n : ℝ) * √(n : ℝ) < ((6 * n + 1 : ℕ) : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hg (Real.sqrt_nonneg (n : ℝ))
      push_cast; nlinarith
    calc (SqrtTwelveRate.B n : ℝ) ^ SqrtTwelveRate.g n
        ≤ (2 : ℝ) ^ (3 * (SqrtTwelveRate.g n : ℝ) * √(n : ℝ)) := h1
      _ < (2 : ℝ) ^ ((6 * n + 1 : ℕ) : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp
      _ = (2 : ℝ) ^ (6 * n + 1 : ℕ) := Real.rpow_natCast 2 _
  exact_mod_cast hY_r

private lemma queryL_le_overhead {n : ℕ} (hn : 900 ≤ n) :
    ((outerKDeg n + 1 : ℕ) : ℝ) ≤ overhead 386 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
  have hK := outerKDeg_le_overhead (by omega : 4 ≤ n)
  have hY1 : (1 : ℝ) ≤ (SqrtTwelveRate.Y n : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_pow _ _ (by have := EllipticNetSphere.B_ge_five (by omega : 1 < n); omega))
  have h1 : (1 : ℝ) ≤ overhead 385 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_overhead (by norm_num)) hY1
  push_cast
  calc (outerKDeg n : ℝ) + 1 ≤ 2 * (overhead 385 n * (SqrtTwelveRate.Y n : ℝ) ^ 2) := by linarith
    _ ≤ overhead 1 n * (overhead 385 n * (SqrtTwelveRate.Y n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (two_le_overhead le_rfl (by omega)) (by positivity [overhead_pos 385 n])
    _ = overhead 386 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by rw [← mul_assoc, overhead_mul]; norm_num

private lemma seriesMemLen_le_overhead {n : ℕ} (hn : 900 ≤ n) :
    let s := sphereCols (aComp n) (dComp n) (gComp n)
    let L := outerKDeg n + 1
    ((seriesMemLen (s - 1) L (3 ^ (s - 1)) : ℕ) : ℝ) ≤ overhead 440 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
  intro s L
  have hn4 : 4 ≤ n := by omega
  have hsq30 : (30 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn
  have hs := queryS_le_15_sqrt hn
  have h3s := three_pow_s_le_overhead hn
  have h3s_le : 3 ^ (s - 1) ≤ 3 ^ s := Nat.pow_le_pow_right (by decide) (Nat.sub_le s 1)
  have hL := queryL_le_overhead hn
  have hslots : seriesMemLen (s - 1) L (3 ^ (s - 1)) ≤ 100 * (s + 2) ^ 2 * 3 ^ s * L := by
    unfold seriesMemLen seriesNzBase seriesNumSlots seriesOffDP seriesOffRow seriesOffAxis
    have hL1 : 1 ≤ L := Nat.succ_pos _
    have h3_1 : 1 ≤ 3 ^ s := Nat.one_le_pow _ _ (by decide)
    have hs1 : s - 1 ≤ s := Nat.sub_le s 1
    have hterm1 : (2 * (s - 1) + 5 + 2 * (2 * (s - 1) + 8)) + 2 * ((s - 1) + 1) * 2 * (4 * (s - 1) + 15) ≤
        50 * (s + 2) ^ 2 := by nlinarith
    have hterm2 : 2 * 3 ^ (s - 1) * (2 * (s - 1) + 13) ≤ 25 * (s + 2) ^ 2 * 3 ^ s := by
      have h1 : 2 * (2 * (s - 1) + 13) ≤ 25 * (s + 2) ^ 2 := by nlinarith
      calc 2 * 3 ^ (s - 1) * (2 * (s - 1) + 13)
          = (2 * (2 * (s - 1) + 13)) * 3 ^ (s - 1) := by ring
        _ ≤ (25 * (s + 2) ^ 2) * 3 ^ s := Nat.mul_le_mul h1 h3s_le
    have hsum1 : (2 * (s - 1) + 5 + 2 * (2 * (s - 1) + 8) + 2 * ((s - 1) + 1) * 2 * (4 * (s - 1) + 15) +
        2 * 3 ^ (s - 1) * (2 * (s - 1) + 13)) ≤ 75 * (s + 2) ^ 2 * 3 ^ s := by
      have h50 : 50 * (s + 2) ^ 2 ≤ 50 * (s + 2) ^ 2 * 3 ^ s := Nat.le_mul_of_pos_right _ h3_1
      linarith
    have h1 := Nat.mul_le_mul_right L hsum1
    have h2 : 2 * 3 ^ (s - 1) * (2 * (s - 1) + 13) ≤ 25 * (s + 2) ^ 2 * 3 ^ s * L :=
      hterm2.trans (Nat.le_mul_of_pos_right _ hL1)
    linarith
  have hs2_ov : ((s + 2 : ℕ) : ℝ) ^ 2 ≤ overhead 12 n := by
    have h1 : ((s + 2 : ℕ) : ℝ) ≤ 16 * √(n : ℝ) := by push_cast; linarith
    have h16 : (16 : ℝ) ≤ overhead 4 n := const_le_overhead_four hn4 (k := 16) (by decide)
    have h2 : ((s + 2 : ℕ) : ℝ) ≤ overhead 6 n :=
      h1.trans ((mul_le_mul h16 (sqrt_le_overhead_two hn4) (Real.sqrt_nonneg _) (overhead_pos _ _).le).trans_eq (by rw [overhead_mul]; norm_num))
    calc ((s + 2 : ℕ) : ℝ) ^ 2 ≤ (overhead 6 n) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2
      _ = overhead 12 n := by rw [overhead_pow]; norm_num
  have h100 : (100 : ℝ) ≤ overhead 12 n := (nat_const_le_overhead hn4 (k := 100) (by decide)).trans (overhead_mono (by norm_num))
  have hcast : ((seriesMemLen (s - 1) L (3 ^ (s - 1)) : ℕ) : ℝ) ≤
      100 * ((s + 2 : ℕ) : ℝ) ^ 2 * ((3 ^ s : ℕ) : ℝ) * (L : ℝ) := by exact_mod_cast hslots
  calc ((seriesMemLen (s - 1) L (3 ^ (s - 1)) : ℕ) : ℝ)
      ≤ 100 * ((s + 2 : ℕ) : ℝ) ^ 2 * ((3 ^ s : ℕ) : ℝ) * (L : ℝ) := hcast
    _ ≤ overhead 12 n * overhead 12 n * overhead 30 n * (overhead 386 n * (SqrtTwelveRate.Y n : ℝ) ^ 2) :=
        mul_le_mul (mul_le_mul (mul_le_mul h100 hs2_ov (sq_nonneg _) (overhead_pos _ _).le) h3s (Nat.cast_nonneg _) (by positivity [overhead_pos 12 n]))
          hL (Nat.cast_nonneg _) (by positivity [overhead_pos 12 n, overhead_pos 30 n])
    _ = overhead 440 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by simp only [← mul_assoc, overhead_mul]; norm_num

private lemma nat_pow_le_overhead {a k n : ℕ} {C : ℝ} (hC : 0 ≤ C) (hn : 4 ≤ n)
    (ha : (a : ℝ) ≤ overhead C n) :
    (((a + 2) ^ k : ℕ) : ℝ) ≤ overhead ((C + 2) * (k : ℝ)) n := by
  have ha2 : ((a + 2 : ℕ) : ℝ) ≤ overhead (C + 2) n := by
    have h2_2 : (2 : ℝ) ≤ overhead 1 n := two_le_overhead le_rfl (by omega)
    have h1_C : (1 : ℝ) ≤ overhead C n := one_le_overhead hC
    have h3 : (3 : ℝ) ≤ overhead 2 n := by
      have : (2 : ℝ) ^ 2 ≤ (overhead 1 n) ^ 2 := pow_le_pow_left₀ (by norm_num) h2_2 2
      rw [overhead_pow] at this; norm_num at this; linarith
    push_cast
    calc (a : ℝ) + 2 ≤ 3 * overhead C n := by linarith
      _ ≤ overhead 2 n * overhead C n := mul_le_mul_of_nonneg_right h3 (overhead_pos _ _).le
      _ = overhead (C + 2) n := by rw [overhead_mul]; ring_nf
  rw [Nat.cast_pow]
  calc ((a + 2 : ℕ) : ℝ) ^ k ≤ (overhead (C + 2) n) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) ha2 k
    _ = overhead ((C + 2) * (k : ℝ)) n := overhead_pow (C + 2) n k

private lemma qPoly_le {n C_c v e : ℕ} (hn : 900 ≤ n)
    (hCc : C_c ≤ qCConst) (hv : (v : ℝ) ≤ overhead (qCw0 + 15) n) (he : e ≤ qKMax) :
    ((C_c * (v + 2) ^ e : ℕ) : ℝ) ≤ overhead qCpoly n := by
  have hn4 : 4 ≤ n := by omega
  have hsq30 : (30 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn
  have hCconst_ov : (qCConst : ℝ) ≤ overhead (qCConst : ℝ) n := by
    have h1 : (qCConst : ℝ) ≤ (2 : ℝ) ^ (qCConst : ℕ) := by exact_mod_cast Nat.lt_two_pow_self.le
    rw [← Real.rpow_natCast] at h1
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)))
  have h1 := nat_pow_le_overhead (C := qCw0 + 15) (by linarith [qCw0_nonneg]) hn4 hv (k := e)
  have h2 : overhead ((qCw0 + 15 + 2) * (e : ℝ)) n ≤ overhead ((qCw0 + 20) * ((qKMax : ℝ) + 4)) n := by
    apply overhead_mono
    have he' : (e : ℝ) ≤ (qKMax : ℝ) := by exact_mod_cast he
    have he0 : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
    exact mul_le_mul (by linarith) (by linarith) he0 (by linarith [qCw0_nonneg])
  have h3 : (C_c : ℝ) ≤ overhead (qCConst : ℝ) n := (by exact_mod_cast hCc : (C_c : ℝ) ≤ _).trans hCconst_ov
  push_cast
  calc (C_c : ℝ) * ((v : ℝ) + 2) ^ e
      ≤ overhead (qCConst : ℝ) n * overhead ((qCw0 + 20) * ((qKMax : ℝ) + 4)) n :=
        mul_le_mul h3 (by simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using h1.trans h2)
          (by positivity) (overhead_pos _ _).le
    _ = overhead ((qCConst : ℝ) + (qCw0 + 20) * ((qKMax : ℝ) + 4)) n := overhead_mul _ _ n
    _ ≤ overhead qCpoly n := overhead_mono (by dsimp only [qCpoly]; linarith)

private lemma qCtx_w_bound (D : BigInput) (e_w : ℕ)
    (hew : (e_w : ℝ) ≤ overhead 50 (ECIdentity.Rate.bits D.val.val.q)) :
    let n := ECIdentity.Rate.bits D.val.val.q
    let B_pres := (Primary.projected D.val.val).1.presentation
    let ctx_w : RingCtx := (B_pres.p ^ (e_w + 1), (queryCtx D).2)
    let Mlen_den := seriesMemLen (queryS D - 1) (queryL D) (3 ^ (queryS D - 1))
    let B_all := max (max (queryBTot D) Mlen_den) (max D.val.val.q (max B_pres.p (B_pres.p ^ e_w)))
    (D_unit ctx_w B_all : ℝ) ≤ overhead 120 n ∧ (D_ring ctx_w : ℝ) ≤ overhead 120 n := by
  intro n B_pres ctx_w Mlen_den B_all
  have hspec := outerQ0_spec D.val.property
  have hn900 : 900 ≤ n := hspec.2.1
  have hn4 : 4 ≤ n := by omega
  have hn1 : 1 < n := by omega
  have hsq30 : (30 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn900
  have hq_eq : B_pres.p ^ B_pres.degree = D.val.val.q := Primary.oddInput_q D.val.val
  have hp_lt_q : B_pres.p ≤ D.val.val.q := by
    rw [← hq_eq]
    exact Nat.le_self_pow (Nat.ne_of_gt B_pres.degree_pos) B_pres.p
  have hq_lt_2n : D.val.val.q < 2 ^ n := by
    have := CurveSetupPT.two_mul_q_succ_lt_two_pow_bits (q := D.val.val.q) (by have := hspec.1; omega)
    dsimp only [n]; omega
  have hm_le_n : B_pres.degree ≤ n := by
    have h2m : 2 ^ B_pres.degree ≤ D.val.val.q := by
      rw [← hq_eq]
      exact Nat.pow_le_pow_left B_pres.prime_p.two_le _
    exact ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h2m hq_lt_2n)).le
  have hMden_sz : Mlen_den.size ≤ 30 * n + 10 := by
    apply Nat.size_le.mpr
    have hY_sz := Y_size_le_six_n hn900
    have hY_lt : (SqrtTwelveRate.Y n : ℝ) < (2 : ℝ) ^ (6 * n + 1 : ℕ) := by
      rw [← YComp_eq hn1]; exact_mod_cast (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) hY_sz)
    have hnsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by positivity)
    have h440 : overhead 440 n ≤ (2 : ℝ) ^ (15 * n : ℕ) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; nlinarith)
    have hY2 : (SqrtTwelveRate.Y n : ℝ) ^ 2 < (2 : ℝ) ^ (12 * n + 2 : ℕ) := by
      calc (SqrtTwelveRate.Y n : ℝ) ^ 2 < ((2 : ℝ) ^ (6 * n + 1 : ℕ)) ^ 2 := pow_lt_pow_left₀ hY_lt (Nat.cast_nonneg _) (by decide)
        _ = (2 : ℝ) ^ (12 * n + 2 : ℕ) := by rw [← pow_mul]; congr 1; ring
    have hlt : (Mlen_den : ℝ) < (2 : ℝ) ^ (30 * n + 10 : ℕ) :=
      calc (Mlen_den : ℝ) ≤ overhead 440 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := seriesMemLen_le_overhead hn900
        _ ≤ (2 : ℝ) ^ (15 * n : ℕ) * (SqrtTwelveRate.Y n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h440 (sq_nonneg _)
        _ < (2 : ℝ) ^ (15 * n : ℕ) * (2 : ℝ) ^ (12 * n + 2 : ℕ) := mul_lt_mul_of_pos_left hY2 (by positivity)
        _ = (2 : ℝ) ^ (27 * n + 2 : ℕ) := by rw [← pow_add]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (30 * n + 10 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact_mod_cast hlt
  have hBtot_le_Mden : queryBTot D ≤ Mlen_den := queryBTot_le_Mden D
  have hpow_sz : ∀ t : ℕ, (B_pres.p ^ t).size ≤ t * n + 1 := fun t => by
    apply Nat.size_le.mpr
    have h1 : B_pres.p < 2 ^ n := lt_of_le_of_lt hp_lt_q hq_lt_2n
    calc B_pres.p ^ t ≤ (2 ^ n) ^ t := Nat.pow_le_pow_left h1.le t
      _ = 2 ^ (t * n) := by rw [← pow_mul, mul_comm]
      _ < 2 ^ (t * n + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hM0_sz : (ctx_w.1).size ≤ (e_w + 1) * n + 1 := hpow_sz (e_w + 1)
  have hBall_sz : B_all.size ≤ (e_w + 1) * n + 30 * n + 12 := by
    have h1 : (max (queryBTot D) Mlen_den).size ≤ 30 * n + 10 := by rw [max_eq_right hBtot_le_Mden]; exact hMden_sz
    have h2 : D.val.val.q.size ≤ n := Nat.size_le.mpr hq_lt_2n
    have h3 : B_pres.p.size ≤ n := Nat.size_le.mpr (lt_of_le_of_lt hp_lt_q hq_lt_2n)
    have h4 : (B_pres.p ^ e_w).size ≤ e_w * n + 1 := hpow_sz e_w
    have hms : ∀ x y : ℕ, (max x y).size = max x.size y.size := fun x y => by
      rcases le_total x y with h | h
      · rw [max_eq_right h, max_eq_right (Nat.size_le_size h)]
      · rw [max_eq_left h, max_eq_left (Nat.size_le_size h)]
    have h5 : (max B_pres.p (B_pres.p ^ e_w)).size ≤ (e_w + 1) * n + 1 := by
      rw [hms]; exact max_le (by rw [Nat.add_mul, one_mul]; omega) (by rw [Nat.add_mul, one_mul]; omega)
    have h6 : (max D.val.val.q (max B_pres.p (B_pres.p ^ e_w))).size ≤ (e_w + 1) * n + 1 := by
      rw [hms]; exact max_le (by rw [Nat.add_mul, one_mul]; omega) h5
    dsimp only [B_all]; rw [hms]; exact max_le (by omega) (by omega)
  have hfl : ctx_w.2.length = B_pres.degree := fRemOfPres_length B_pres
  have hel : elemWidthBound ctx_w ≤ n * ((e_w + 1) * n + 3) + 1 := by
    unfold elemWidthBound; rw [hfl]; exact Nat.add_le_add_right (Nat.mul_le_mul hm_le_n (by omega)) 1
  have hdu : D_unit ctx_w B_all ≤ 400 * ((e_w + 1) * n ^ 2 + n ^ 2 + 100) := by
    have hn2 : n ≤ n ^ 2 := Nat.le_self_pow (by decide) n
    have h_en : (e_w + 1) * n ≤ (e_w + 1) * n ^ 2 := Nat.mul_le_mul_left (e_w + 1) hn2
    have h_30n : 30 * n ≤ 30 * n ^ 2 := Nat.mul_le_mul_left 30 hn2
    have h_3n : 3 * n ≤ 3 * n ^ 2 := Nat.mul_le_mul_left 3 hn2
    have h1 : elemWidthBound ctx_w ≤ (e_w + 1) * n ^ 2 + 3 * n ^ 2 + 1 := by
      have heq : n * ((e_w + 1) * n + 3) = (e_w + 1) * n ^ 2 + 3 * n := by ring
      omega
    have h2 : B_all.size ≤ (e_w + 1) * n ^ 2 + 30 * n ^ 2 + 12 := by omega
    have h3 : ctx_w.1.size ≤ (e_w + 1) * n ^ 2 + 1 := by omega
    unfold D_unit ctrlWidthBound ctxWidthBound rowWidthBound numSlots numIRegs numSRegs
    omega
  have hdu_r : (D_unit ctx_w B_all : ℝ) ≤ overhead 120 n := by
    have h1 : (D_unit ctx_w B_all : ℝ) ≤ 400 * (((e_w : ℝ) + 1) * (n : ℝ) ^ 2 + (n : ℝ) ^ 2 + 100) := by exact_mod_cast hdu
    have hn2 : (n : ℝ) ^ 2 ≤ overhead 8 n := by
      calc (n : ℝ) ^ 2 ≤ (overhead 4 n) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (nat_le_overhead_four (by omega : 1 ≤ n)) 2
        _ = overhead 8 n := by rw [overhead_pow]; norm_num
    have h1_50 : (1 : ℝ) ≤ overhead 50 n := one_le_overhead (by norm_num)
    have hprod : ((e_w : ℝ) + 1) * (n : ℝ) ^ 2 + (n : ℝ) ^ 2 + 100 ≤ 104 * overhead 58 n := by
      have hmul : ((e_w : ℝ) + 1) * (n : ℝ) ^ 2 ≤ (2 * overhead 50 n) * overhead 8 n :=
        mul_le_mul (by linarith) hn2 (sq_nonneg _) (by positivity [overhead_pos 50 n])
      rw [mul_assoc, overhead_mul] at hmul; norm_num at hmul
      have h8_58 : overhead 8 n ≤ overhead 58 n := overhead_mono (by norm_num)
      have h1_58 : (1 : ℝ) ≤ overhead 58 n := one_le_overhead (by norm_num)
      linarith
    have h41600 : (41600 : ℝ) ≤ overhead 20 n :=
      (show (41600 : ℝ) ≤ (2 : ℝ) ^ (16 : ℝ) by norm_num).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    calc (D_unit ctx_w B_all : ℝ) ≤ 400 * (104 * overhead 58 n) := by linarith
      _ = 41600 * overhead 58 n := by ring
      _ ≤ overhead 20 n * overhead 58 n := mul_le_mul_of_nonneg_right h41600 (overhead_pos _ _).le
      _ = overhead 78 n := by rw [overhead_mul]; norm_num
      _ ≤ overhead 120 n := overhead_mono (by norm_num)
  have hdr_le : D_ring ctx_w ≤ D_unit ctx_w B_all := by
    unfold D_ring D_unit ctrlWidthBound rowWidthBound numSlots; omega
  exact ⟨hdu_r, (by exact_mod_cast hdr_le : (D_ring ctx_w : ℝ) ≤ _).trans hdu_r⟩

private lemma qArrW_bound (D : BigInput) (e_w len : ℕ)
    (hew : (e_w : ℝ) ≤ overhead 50 (ECIdentity.Rate.bits D.val.val.q))
    (hlen : (len : ℝ) ≤ overhead 1300 (ECIdentity.Rate.bits D.val.val.q) *
      (SqrtTwelveRate.Y (ECIdentity.Rate.bits D.val.val.q) : ℝ) ^ 2) :
    let n := ECIdentity.Rate.bits D.val.val.q
    let ctx_w : RingCtx := ((Primary.projected D.val.val).1.presentation.p ^ (e_w + 1), (queryCtx D).2)
    (arrayWidthBound ctx_w len : ℝ) ≤ overhead 1430 n * scan n ∧
    (memWidthBound ctx_w len : ℝ) ≤ overhead 1430 n * scan n := by
  intro n ctx_w
  have hn4 : 4 ≤ n := by have := (outerQ0_spec D.val.property).2.1; omega
  have hSc1 := (rate_scales_ge_one hn4).2.1
  let B_all := max (max (queryBTot D) (seriesMemLen (queryS D - 1) (queryL D) (3 ^ (queryS D - 1))))
    (max D.val.val.q (max (Primary.projected D.val.val).1.presentation.p ((Primary.projected D.val.val).1.presentation.p ^ e_w)))
  have hdu : (D_unit ctx_w B_all : ℝ) ≤ overhead 120 n := (qCtx_w_bound D e_w hew).1
  have h1 : 2 * (D_unit ctx_w B_all : ℝ) + 1 ≤ overhead 125 n := by
    have h3 : (3 : ℝ) ≤ overhead 5 n := nat_const_le_overhead hn4 (k := 3) (by decide)
    have h1o : (1 : ℝ) ≤ overhead 120 n := one_le_overhead (by norm_num)
    calc 2 * (D_unit ctx_w B_all : ℝ) + 1 ≤ 3 * overhead 120 n := by linarith
      _ ≤ overhead 5 n * overhead 120 n := mul_le_mul_of_nonneg_right h3 (overhead_pos _ _).le
      _ = overhead 125 n := by rw [overhead_mul]; norm_num
  have h2 : ((len * (2 * D_unit ctx_w B_all + 1) + 1 : ℕ) : ℝ) ≤ overhead 1430 n * scan n := by
    have hprod : (len : ℝ) * (2 * (D_unit ctx_w B_all : ℝ) + 1) ≤ overhead 1425 n * scan n := by
      unfold scan
      calc (len : ℝ) * (2 * (D_unit ctx_w B_all : ℝ) + 1)
          ≤ (overhead 1300 n * (SqrtTwelveRate.Y n : ℝ) ^ 2) * overhead 125 n :=
            mul_le_mul hlen h1 (by positivity) (by positivity [overhead_pos 1300 n])
        _ = (overhead 1300 n * overhead 125 n) * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by ring
        _ = overhead 1425 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by rw [overhead_mul]; norm_num
    have h1o : (1 : ℝ) ≤ overhead 1425 n * scan n :=
      one_le_mul_of_one_le_of_one_le (one_le_overhead (by norm_num)) hSc1
    push_cast
    calc (len : ℝ) * (2 * (D_unit ctx_w B_all : ℝ) + 1) + 1
        ≤ 2 * (overhead 1425 n * scan n) := by linarith
      _ ≤ overhead 5 n * (overhead 1425 n * scan n) :=
          mul_le_mul_of_nonneg_right (nat_const_le_overhead hn4 (k := 2) (by decide)) (mul_nonneg (overhead_pos _ _).le (scan_nonneg n))
      _ = overhead 1430 n * scan n := by rw [← mul_assoc, overhead_mul]; norm_num
  have hrw_le : rowWidthBound ctx_w ≤ D_unit ctx_w B_all := by unfold D_unit; omega
  have hel_le : elemWidthBound ctx_w ≤ D_unit ctx_w B_all := by unfold D_unit rowWidthBound numSlots; omega
  refine ⟨(by exact_mod_cast (show arrayWidthBound ctx_w len ≤ len * (2 * D_unit ctx_w B_all + 1) + 1 by
      unfold arrayWidthBound; nlinarith) : (arrayWidthBound ctx_w len : ℝ) ≤ _).trans h2,
    (by exact_mod_cast (show memWidthBound ctx_w len ≤ len * (2 * D_unit ctx_w B_all + 1) + 1 by
      unfold memWidthBound; nlinarith) : (memWidthBound ctx_w len : ℝ) ≤ _).trans h2⟩

private lemma qIdx_bounds (D : BigInput) :
    let n := ECIdentity.Rate.bits D.val.val.q
    (∀ εIdx ≤ 2 ^ queryS D, ((encode εIdx).width : ℝ) ≤ overhead 12 n) ∧
    (∀ j ≤ (queryOddSteps D).length, ((encode j).width : ℝ) ≤ overhead 12 n) ∧
    (∀ j < (queryOddSteps D).length, ((querySigmaCount D j : ℕ) : ℝ) ≤ overhead 20 n) ∧
    (∀ j < (queryOddSteps D).length, ∀ σIdx ≤ querySigmaCount D j, ((encode σIdx).width : ℝ) ≤ overhead 12 n) := by
  intro n
  have hn900 : 900 ≤ n := (outerQ0_spec D.val.property).2.1
  have hn4 : 4 ≤ n := by omega
  have hn1 : 1 < n := by omega
  have hsq30 : (30 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn900
  have hcnt : ∀ j < (queryOddSteps D).length, ((querySigmaCount D j : ℕ) : ℝ) ≤ overhead 20 n := fun j hj => by
    have hY1 : 1 < YComp n := by
      rw [YComp_eq hn1]; unfold SqrtTwelveRate.Y
      have := EllipticNetSphere.B_ge_five hn1
      have hg1 : 1 ≤ SqrtTwelveRate.g n := by
        unfold SqrtTwelveRate.g; have := EllipticNetSphere.a_ge_one hn1; have := tuning.dim_pos hn1
        exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      exact lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) _)
    have hh_le : ((queryOddSteps D).getD j (1, 0)).2 + 1 ≤ SqrtTwelveRate.d n := by
      rw [List.getD_eq_getElem _ _ hj]
      have h2 := (EllipticNetSphere.oddSteps_props hY1 (dComp n) 0 (Primary.projected D.val.val).2 (List.getElem_mem hj)).2.2.2.2
      rw [dComp_eq hn1] at h2; omega
    unfold querySigmaCount; dsimp only; rw [gComp_eq hn1]; exact sectorChoicesCount_le_overhead hn900 hh_le
  refine ⟨fun εIdx hε => ?_, fun j hj => ?_, hcnt, fun j hj σIdx hσ => ?_⟩
  · rw [width_encode_nat]
    have hsz : εIdx.size ≤ queryS D + 1 := Nat.size_le.mpr (lt_of_le_of_lt hε (Nat.pow_lt_pow_right (by decide) (by omega)))
    have hs15 : (queryS D : ℝ) ≤ 15 * √(n : ℝ) := queryS_le_15_sqrt hn900
    have h1 : ((εIdx.size + 1 : ℕ) : ℝ) ≤ 17 * √(n : ℝ) := by
      have : (εIdx.size : ℝ) ≤ (queryS D : ℝ) + 1 := by exact_mod_cast hsz
      push_cast; linarith
    have h17 : (17 : ℝ) ≤ overhead 10 n := (nat_const_le_overhead hn4 (k := 17) (by decide)).trans (overhead_mono (by norm_num))
    exact h1.trans ((mul_le_mul h17 (sqrt_le_overhead_two hn4) (Real.sqrt_nonneg _) (overhead_pos _ _).le).trans_eq (by rw [overhead_mul]; norm_num))
  · rw [width_encode_nat]
    have hlen : (queryOddSteps D).length ≤ 2 * dComp n := EllipticNetSphere.oddSteps_length _ _ _ _
    have hsz : j.size ≤ 2 * dComp n := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
    have hd4 : (dComp n : ℝ) ≤ 4 * √(n : ℝ) := dComp_eq hn1 ▸ d_le_four_sqrt hn4
    have h1 : ((j.size + 1 : ℕ) : ℝ) ≤ 10 * √(n : ℝ) := by
      have : (j.size : ℝ) ≤ 2 * (dComp n : ℝ) := by exact_mod_cast hsz
      push_cast; linarith
    have h10 : (10 : ℝ) ≤ overhead 10 n := (nat_const_le_overhead hn4 (k := 10) (by decide)).trans (overhead_mono (by norm_num))
    exact h1.trans ((mul_le_mul h10 (sqrt_le_overhead_two hn4) (Real.sqrt_nonneg _) (overhead_pos _ _).le).trans_eq (by rw [overhead_mul]; norm_num))
  · rw [width_encode_nat]
    have hsz : σIdx.size ≤ Nat.ceil (20 * √(n : ℝ)) + 1 := by
      apply Nat.size_le.mpr
      have h1 : (σIdx : ℝ) < (2 : ℝ) ^ (Nat.ceil (20 * √(n : ℝ)) + 1 : ℕ) := by
        rw [← Real.rpow_natCast]
        have hle : (σIdx : ℝ) ≤ overhead 20 n := (by exact_mod_cast hσ : (σIdx : ℝ) ≤ _).trans (hcnt j hj)
        have hexp : 20 * √(n : ℝ) < ((Nat.ceil (20 * √(n : ℝ)) + 1 : ℕ) : ℝ) := by
          have := Nat.le_ceil (20 * √(n : ℝ)); push_cast; linarith
        exact lt_of_le_of_lt hle (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp)
      exact_mod_cast h1
    have hceil : (Nat.ceil (20 * √(n : ℝ)) : ℝ) < 20 * √(n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : ((σIdx.size + 1 : ℕ) : ℝ) ≤ 25 * √(n : ℝ) := by
      have : (σIdx.size : ℝ) ≤ (Nat.ceil (20 * √(n : ℝ)) : ℝ) + 1 := by exact_mod_cast hsz
      push_cast; linarith
    have h25 : (25 : ℝ) ≤ overhead 10 n := (nat_const_le_overhead hn4 (k := 25) (by decide)).trans (overhead_mono (by norm_num))
    exact h1.trans ((mul_le_mul h25 (sqrt_le_overhead_two hn4) (Real.sqrt_nonneg _) (overhead_pos _ _).le).trans_eq (by rw [overhead_mul]; norm_num))

private lemma qParams_valid (D : BigInput) :
    ValidRingCtx (queryCtx D) ∧
    queryMlenBr D ≤ queryBTot D ∧
    queryL D ≤ queryBTot D ∧
    queryS D - 1 ≤ queryBTot D ∧
    ValidCtrl (queryCtx D) (queryL D) (queryBTot D) (queryInitCtrl D) := by
  let hB_pres := (Primary.projected D.val.val).1.presentation
  have hctx : ValidRingCtx (queryCtx D) := ⟨hB_pres.prime_p.pos, fRemOfPres_lt hB_pres⟩
  have hs_pos : 0 < queryS D := sphereCols_pos _ _ _
  have hMlen_le : queryMlenBr D ≤ queryBTot D := by
    have h1 := totalBranchSlots_le_seriesNumSlots (queryS D) hs_pos
    unfold queryMlenBr queryBTot seriesMemLen seriesNzBase
    have := Nat.mul_le_mul_right (queryL D) h1; omega
  have hL_le : queryL D ≤ queryBTot D := by
    have h1 : 1 ≤ totalBranchSlots (queryS D) := by unfold totalBranchSlots branchWorkSlots; omega
    exact (Nat.le_mul_of_pos_left (queryL D) h1).trans hMlen_le
  have hs1_le : queryS D - 1 ≤ queryBTot D := by
    have h1 : queryS D - 1 ≤ totalBranchSlots (queryS D) := by unfold totalBranchSlots branchWorkSlots; omega
    exact h1.trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hMlen_le)
  exact ⟨hctx, hMlen_le, hL_le, hs1_le, validCtrl_mkInitCtrl hctx hL_le hs1_le (Nat.zero_le _)⟩

private lemma qS_sub_le {s u : Word} {n x pad : ℕ}
    (hx : (x : ℝ) + (pad : ℝ) ≤ ((s.length + u.length : ℕ) : ℝ) + overhead (qCpoly + 2000) n * scan n) :
    x ≤ s.length + u.length + Nat.floor (overhead (qCpoly + 2000) n * scan n) - pad := by
  have hfl : ((Nat.floor (overhead (qCpoly + 2000) n * scan n) : ℕ) : ℝ) + 1 > overhead (qCpoly + 2000) n * scan n :=
    Nat.lt_floor_add_one _
  have hlt : x + pad ≤ s.length + u.length + Nat.floor (overhead (qCpoly + 2000) n * scan n) := by
    have : ((x + pad : ℕ) : ℝ) < ((s.length + u.length + Nat.floor (overhead (qCpoly + 2000) n * scan n) : ℕ) : ℝ) + 1 := by
      push_cast at hx ⊢; linarith
    exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
  omega

-- Shared budget abbreviations (pure functions of `n`, `s`, `u`):
private noncomputable def bWNode (n : ℕ) : ℕ := Nat.floor (overhead innerBudgetsCW n)
private noncomputable def bLNode (n : ℕ) : ℕ := Nat.floor (overhead innerBudgetsCL0 n * nodeTime n)
private noncomputable def bS0Node (n : ℕ) : ℕ := Nat.floor (overhead innerBudgetsCS0 n)
private noncomputable def bPPoly (n : ℕ) : ℕ := Nat.floor (overhead qCpoly n)
private noncomputable def bSTot (s u : Word) (n : ℕ) : ℕ := s.length + u.length + Nat.floor (overhead (qCpoly + 2000) n * scan n)
private lemma bSTot_ge_100 (s u : Word) {n : ℕ} (hn : 4 ≤ n) : 100 ≤ bSTot s u n := by
  unfold bSTot
  have h1 : (100 : ℝ) ≤ overhead (qCpoly + 2000) n * scan n := by
    have h100 := (nat_const_le_overhead hn (k := 100) (by decide)).trans
      (overhead_mono (by linarith only [qCpoly_nonneg] : (5 : ℝ) ≤ qCpoly + 2000))
    exact h100.trans (le_mul_of_one_le_right (overhead_pos _ _).le (rate_scales_ge_one hn).2.1)
  have hfl : 100 ≤ Nat.floor (overhead (qCpoly + 2000) n * scan n) := Nat.le_floor (by exact_mod_cast h1)
  omega

private noncomputable def bS0Tot (n : ℕ) : ℕ := Nat.floor (overhead (qCpoly + 100) n)
private noncomputable def bGSig (n : ℕ) : ℕ := Nat.floor (overhead (2 * qCpoly + 6000) n * outerOps n)
private noncomputable def bNSig (n : ℕ) : ℕ := Nat.floor (overhead 1280 n * nodes n)
private noncomputable def bGJ (n : ℕ) : ℕ := Nat.floor (overhead (2 * qCpoly + 6100) n * outerOps n)
private noncomputable def bNJ (n : ℕ) : ℕ := Nat.floor (overhead 1310 n * nodes n)
private noncomputable def bGBr (n : ℕ) : ℕ := Nat.floor (overhead (2 * qCpoly + 6200) n * outerOps n)
private noncomputable def bNBr (n : ℕ) : ℕ := Nat.floor (overhead 1320 n * nodes n)
private noncomputable def bGTot (n : ℕ) : ℕ := Nat.floor (overhead (2 * qCpoly + 6300) n * outerOps n)
private noncomputable def bN0Tot (n : ℕ) : ℕ := Nat.floor (overhead 1350 n * nodes n)

end UniformBudgets

/-! ## Section 2: Modular Stage-by-Stage `TwoZoneProg.Runs` Lemmas -/

section StageRuns

set_option maxHeartbeats 800000 in
/-- Stage A (`prepStageAM`): zeroes col `0` of `rs_tot`, allocates `mem_br` & `rs_work`,
runs `branchPrepOnMemMachine`, and discards `(b, c_work)` and `rs_work`. -/
private lemma prepStageA_runs (q : QueryInput)
    {z₂ : Fin 2 → (Primary.projected q.val.1.val.val).1.K} (hz₂ : Chart.Seeds z₂ 0)
    (εIdx : ℕ) (hε : εIdx < 2 ^ queryS q.val.1)
    (rs_tot : List Row) (s u : Word)
    (hv_tot : ValidState (queryCtx q.val.1) (queryL q.val.1) (queryBTot q.val.1) (queryInitCtrl q.val.1) rs_tot) :
    let D := q.val.1
    let n := ECIdentity.Rate.bits D.val.val.q
    let c0 := queryInitCtrl D
    let rs_tot1 := (runScanFn 0 0 0 0 (c0, rs_tot)).2
    let mem_br1 := (branchPrepStageFn (mkBranchScalarInput D εIdx,
      (c0, List.replicate (queryL D) (mkZeroRow (queryCtx D)),
           List.replicate (queryMlenBr D) (rZero (queryCtx D).2.length)))).2.2.2
    ValidMemState (queryCtx D) (queryL D) (queryBTot D) (queryMlenBr D) (c0, rs_tot1, mem_br1) ∧
    (TwoZoneProg.liftR (inner := innerMachine) prepStageAM).Runs
      (bSTot s u n - 4) (bLNode n) (bS0Tot n)
      (io ((X_eps (q, εIdx)).bits ++ (arrayBits (rs_tot.map encode) ++ s)) u) (io [] [])
      (io ((X_j ((q, εIdx, c0), 0)).bits ++ (arrayBits (mem_br1.map encode) ++ (arrayBits (rs_tot1.map encode) ++ s))) u) (io [] [])
      (Nat.floor (overhead (qCpoly + 1700) n * outerOps n)) 0 := by
  intro D n c0 rs_tot1_def mem_br1_def
  set ctx := queryCtx D; set s_col := queryS D; set K_deg := outerKDeg n; set L := queryL D
  set Mlen_br := queryMlenBr D; set B_tot := queryBTot D
  set Mlen_den := seriesMemLen (s_col - 1) L (3 ^ (s_col - 1))
  set N_den := 3 ^ s_col * (2 * s_col + 13)
  set B_max_A := max B_tot Mlen_den
  have hn900 : 900 ≤ n := (outerQ0_spec D.val.property).2.1
  have hn4 : 4 ≤ n := by omega
  have hn1 : 1 < n := by omega
  have hs_pos : 0 < s_col := sphereCols_pos _ _ _
  have hscales := rate_scales_ge_one hn4
  have hOO1 := hscales.1; have hSc1 := hscales.2.1
  have h2_ov : (2 : ℝ) ≤ overhead 1 n := two_le_overhead le_rfl (by omega)
  have h1_poly : (1 : ℝ) ≤ overhead qCpoly n := one_le_overhead qCpoly_nonneg
  obtain ⟨hctx_v, hMlen_le_Btot, hL_le_Btot, hs1_le_Btot, hc0_v⟩ := qParams_valid D
  have hBtot_le_Mden : B_tot ≤ Mlen_den := queryBTot_le_Mden D
  have hctx_p := qCtx_w_bound D 0 (zero_le_ov50 n)
  simp only [zero_add, pow_one] at hctx_p
  have hDu_max_ov : (D_unit ctx B_max_A : ℝ) ≤ overhead 120 n :=
    (by exact_mod_cast D_unit_mono (ctx := ctx) (le_max_left B_max_A _) : _ ≤ _).trans hctx_p.1
  have hDu_tot_ov : (D_unit ctx B_tot : ℝ) ≤ overhead 120 n :=
    (by exact_mod_cast D_unit_mono (ctx := ctx) (le_max_left B_tot Mlen_den) : _ ≤ _).trans hDu_max_ov
  have hL_ov : (L : ℝ) ≤ overhead 386 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := queryL_le_overhead hn900
  have hMlen_den_ov : (Mlen_den : ℝ) ≤ overhead 440 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := seriesMemLen_le_overhead hn900
  have hMlen_br_ov : (Mlen_br : ℝ) ≤ overhead 440 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 :=
    (by exact_mod_cast hMlen_le_Btot.trans hBtot_le_Mden : (Mlen_br : ℝ) ≤ _).trans hMlen_den_ov
  have hArrW_p := qArrW_bound D 0 L (zero_le_ov50 n)
    (hL_ov.trans (mul_le_mul_of_nonneg_right (overhead_mono (by norm_num)) (sq_nonneg _)))
  have hMemW_br_p := (qArrW_bound D 0 Mlen_br (zero_le_ov50 n)
    (hMlen_br_ov.trans (mul_le_mul_of_nonneg_right (overhead_mono (by norm_num)) (sq_nonneg _)))).2
  have hMemW_den_p := (qArrW_bound D 0 Mlen_den (zero_le_ov50 n)
    (hMlen_den_ov.trans (mul_le_mul_of_nonneg_right (overhead_mono (by norm_num)) (sq_nonneg _)))).2
  simp only [zero_add, pow_one] at hArrW_p hMemW_br_p hMemW_den_p
  -- Concrete step outputs:
  rcases hz0_eq : runScanFn 0 0 0 0 (c0, rs_tot) with ⟨c_z1, rs_tot1⟩
  have hv_z1 : ValidState ctx L B_tot c_z1 rs_tot1 := by
    have := ValidPres.runScan 0 0 0 0 ctx L B_tot c0 rs_tot hv_tot; rwa [hz0_eq] at this
  have hv_tot1 : ValidState ctx L B_tot c0 rs_tot1 := ⟨hc0_v, hv_z1.2.1, hv_z1.2.2⟩
  set b := mkBranchScalarInput D εIdx
  set mem_br0 := List.replicate Mlen_br (rZero ctx.2.length)
  set rs_work0 := List.replicate L (mkZeroRow ctx)
  have hv_br0 : ValidMemState ctx L B_tot Mlen_br (c0, rs_work0, mem_br0) :=
    validMemState_mkInit hctx_v hL_le_Btot hs1_le_Btot (Nat.zero_le _) le_rfl
  rcases hstA_eq : branchPrepStageFn (b, (c0, rs_work0, mem_br0)) with ⟨b1, stA1⟩
  have hstA_ag := branchPrepOnMem_agrees D εIdx hz₂ (outerKDeg_pos n) (by
    have h1' : outerE0 n ≤ K_deg := le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) (le_max_right _ _)
    have h2' : K_deg + 1 ≤ seriesMemLen (s_col - 1) (K_deg + 1) (3 ^ (s_col - 1)) := by
      have hpos : 1 ≤ seriesNumSlots (s_col - 1) (3 ^ (s_col - 1)) := by
        unfold seriesNumSlots seriesOffDP seriesOffRow seriesOffAxis; omega
      unfold seriesMemLen seriesNzBase; have := Nat.le_mul_of_pos_left (K_deg + 1) hpos; omega
    exact le_trans h1' (Nat.le_trans (Nat.le_succ _) h2')) hv_br0
    (by unfold Mlen_br queryMlenBr totalBranchSlots; exact Nat.mul_le_mul_right L (Nat.le_add_right _ _))
    (by simp [ctrlMemCap, c0, queryInitCtrl, mkInitCtrl, getIReg]
        have h1' : branchWorkSlots s_col * L ≤ Mlen_br := by
          unfold Mlen_br queryMlenBr totalBranchSlots; exact Nat.mul_le_mul_right L (Nat.le_add_right _ _)
        exact h1'.trans hMlen_le_Btot)
  have hb1_eq : b1 = b := by
    have h1 : (branchPrepStageFn (b, (c0, rs_work0, mem_br0))).1 = b := hstA_ag.1
    rw [hstA_eq] at h1; exact h1
  have hv_stA1 : ValidMemState ctx L B_tot Mlen_br stA1 := by
    have h2 : ValidMemState ctx L B_tot Mlen_br (branchPrepStageFn (b, (c0, rs_work0, mem_br0))).2 := hstA_ag.2.1
    rw [hstA_eq] at h2; exact h2
  clear hstA_ag
  subst hb1_eq
  have hv_out : ValidMemState ctx L B_tot Mlen_br (c0, rs_tot1, stA1.2.2) :=
    ⟨hv_tot1, hv_stA1.2.1, hv_stA1.2.2.1, le_rfl⟩
  have hdefs : rs_tot1_def = rs_tot1 ∧ mem_br1_def = stA1.2.2 := by
    dsimp only [rs_tot1_def, mem_br1_def]; rw [hz0_eq, hstA_eq]; exact ⟨rfl, rfl⟩
  rw [hdefs.1, hdefs.2]
  clear hdefs rs_tot1_def mem_br1_def
  refine ⟨hv_out, ?_⟩
  -- Machine execution of the 24 steps of `prepStageAM`:
  let s_rs := arrayBits (rs_tot.map encode) ++ s
  let s_rs1 := arrayBits (rs_tot1.map encode) ++ s
  let s_m0 := arrayBits (mem_br0.map encode) ++ s_rs1
  let s_w0 := arrayBits (rs_work0.map encode) ++ s_m0
  let s_m1 := arrayBits (stA1.2.2.map encode) ++ s_rs1
  have hr1 := Classical.choose_spec (Classical.choose_spec (P_spaceRuns_tight P_brPrepZero)) (q, εIdx) s_rs u
  have hr2 := unpairTag_space (X_eps (q, εIdx)) (encode c0) s_rs u
  have hr3 := stash_space (X_eps (q, εIdx)) ((encode c0).bits ++ s_rs) u
  have hr4 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Realizes.runScan 0 0 0 0)))
    ctx L B_tot c0 rs_tot s ((X_eps (q, εIdx)).bits ++ u) hv_tot
  rw [hz0_eq] at hr4
  clear hz0_eq
  have hr5 := restore_space (X_eps (q, εIdx)) ((encode c_z1).bits ++ s_rs1) u
  have hr6 := pairTag_space (X_eps (q, εIdx)) (encode c_z1) s_rs1 u
  have hr7 := Classical.choose_spec (Classical.choose_spec (P_spaceRuns_tight P_brAfterZero)) ((q, εIdx), c_z1) s_rs1 u
  have hr8 := unpairTag_space (X_eps (q, εIdx)) (encode (Mlen_br, encode (rZero ctx.2.length))) s_rs1 u
  have hr9 := stash_space (X_eps (q, εIdx)) ((encode (Mlen_br, encode (rZero ctx.2.length))).bits ++ s_rs1) u
  have hr10 := Classical.choose_spec (Classical.choose_spec allocArray_space) Mlen_br (encode (rZero ctx.2.length)) s_rs1 ((X_eps (q, εIdx)).bits ++ u)
  rw [show List.replicate Mlen_br (encode (rZero ctx.2.length)) = mem_br0.map encode by simp [mem_br0]] at hr10
  have hr11 := restore_space (X_eps (q, εIdx)) s_m0 u
  have hr12 := Classical.choose_spec (Classical.choose_spec (P_spaceRuns_tight P_brPrepStageA)) (q, εIdx) s_m0 u
  have hr13 := unpairTag_space (X_eps (q, εIdx)) (encode (L, encode (mkZeroRow ctx))) s_m0 u
  have hr14 := stash_space (X_eps (q, εIdx)) ((encode (L, encode (mkZeroRow ctx))).bits ++ s_m0) u
  have hr15 := Classical.choose_spec (Classical.choose_spec allocArray_space) L (encode (mkZeroRow ctx)) s_m0 ((X_eps (q, εIdx)).bits ++ u)
  rw [show List.replicate L (encode (mkZeroRow ctx)) = rs_work0.map encode by simp [rs_work0]] at hr15
  have hr16 := restore_space (X_eps (q, εIdx)) s_w0 u
  have hr17 := Classical.choose_spec (Classical.choose_spec (P_spaceRuns_tight P_brStartStageA)) (q, εIdx) s_w0 u
  have hr18 := unpairTag_space (X_eps (q, εIdx)) (encode (b, c0)) s_w0 u
  have hr19 := stash_space (X_eps (q, εIdx)) ((encode (b, c0)).bits ++ s_w0) u
  have hnzlen : b.nzGrid.length = 3 ^ (b.s - 1) := by unfold b mkBranchScalarInput sphereNzGrid; simp
  have hbs_le : b.s ≤ (encode b).width := by
    have h1 : b.s ≤ (encode b.xDst).width := by
      have : b.xDst.length = b.s := by simp [b, mkBranchScalarInput]
      rw [← this]; clear this
      induction b.xDst with
      | nil => simp [encode]
      | cons x xs ih =>
        have hw : (encode (x :: xs)).width = (encode x).width + (encode xs).width + 1 := rfl
        simp only [List.length_cons]; omega
    change b.s ≤ (((encode b.p).width + ((encode b.m).width + ((encode b.s).width + ((encode b.K_deg).width + (encode b.e₀).width + 1) + 1) + 1) + 1) +
      ((encode b.fRem).width + ((encode b.aDst).width + ((encode b.rDst).width + ((encode b.sDst).width + ((encode b.a0).width + ((encode b.r0).width + (encode b.s0).width + 1) + 1) + 1) + 1) + 1) + 1) + 1) +
      (((encode b.z0).width + ((encode b.z0Inv).width + ((encode b.detInv).width + ((encode b.nodalX0).width + (encode b.epsBits).width + 1) + 1) + 1) + 1) +
       (((encode b.xDst).width + ((encode b.yDst).width + ((encode b.x0).width + ((encode b.zBr).width + ((encode b.zBrInv).width + ((encode b.inv1Sub).width + (encode b.inv1Add).width + 1) + 1) + 1) + 1) + 1) + 1) +
        (((encode b.ordT).width + ((encode b.ordF).width + ((encode b.ordU0T).width + ((encode b.ordU0F).width + (encode b.bx).width + 1) + 1) + 1) + 1) +
         ((encode b.byMat).width + (encode b.nzGrid).width + 1) + 1) + 1) + 1) + 1
    omega
  have hr20 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec branchPrepOnMem_spaceRuns))
    ctx K_deg B_tot Mlen_br (encode b).width b (c0, rs_work0, mem_br0) s_rs1 ((X_eps (q, εIdx)).bits ++ u)
    rfl hnzlen hs_pos hv_br0 le_rfl hbs_le
  rw [hstA_eq] at hr20
  clear hstA_eq
  dsimp only at hr20
  have hbs_eq : b.s = s_col := rfl
  have hm1 : b.s - 1 + 1 = s_col := Nat.sub_add_cancel hs_pos
  have hL_eq : K_deg + 1 = L := rfl
  have hMden_eq : seriesMemLen (s_col - 1) L (3 ^ (s_col - 1)) = Mlen_den := rfl
  have hNden_eq : 3 ^ s_col * (2 * s_col + 13) = N_den := rfl
  have hBmax_eq : max B_tot Mlen_den = B_max_A := rfl
  rw [hm1, hbs_eq, hL_eq, hMden_eq, hNden_eq, hBmax_eq] at hr20
  have hr21 := discard_space (encode (b, stA1.1)) (arrayBits (stA1.2.1.map encode) ++ s_m1) ((X_eps (q, εIdx)).bits ++ u)
  have hr22 := discardArray_space (stA1.2.1.map encode) s_m1 ((X_eps (q, εIdx)).bits ++ u) (rowWidthBound ctx)
    (fun t ht => by obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht; exact width_encode_row_le (hv_stA1.1.2.2 r hr))
  have hr23 := restore_space (X_eps (q, εIdx)) s_m1 u
  have hr24 := Classical.choose_spec (Classical.choose_spec (P_spaceRuns_tight P_brEnterJ)) (q, εIdx) s_m1 u
  -- Width & polynomial sub-bounds:
  have hb_ov : ((encode b).width : ℝ) ≤ overhead C_bW n :=
    (Classical.choose_spec OuterVMKit.mkBranchScalarInput_width_le_overhead).2 D εIdx hε
  have hXeps_ov : ((X_eps (q, εIdx)).width : ℝ) ≤ overhead 16 n := by
    have hw : (X_eps (q, εIdx)).width = (X_query q).width + (encode εIdx).width + 1 := rfl
    have h1 : (1 : ℝ) ≤ overhead 12 n := one_le_overhead (by norm_num)
    have h3 : (3 : ℝ) ≤ overhead 4 n := const_le_overhead_four hn4 (k := 3) (by decide)
    rw [hw]; push_cast
    calc _ ≤ 3 * overhead 12 n := by linarith [X_query_width_le_overhead q, (qIdx_bounds D).1 εIdx hε.le]
      _ ≤ overhead 4 n * overhead 12 n := mul_le_mul_of_nonneg_right h3 (overhead_pos _ _).le
      _ = overhead 16 n := by rw [overhead_mul]; norm_num
  have hcz1_ov : ((encode c_z1).width : ℝ) ≤ overhead 120 n :=
    (by exact_mod_cast (width_encode_ctrl_le hv_z1.1).trans (ctrlWidth_le_dunit ctx B_tot) : _ ≤ _).trans hDu_tot_ov
  have hstA1c_ov : ((encode stA1.1).width : ℝ) ≤ overhead 120 n :=
    (by exact_mod_cast (width_encode_ctrl_le hv_stA1.1.1).trans (ctrlWidth_le_dunit ctx B_tot) : _ ≤ _).trans hDu_tot_ov
  have hc0_ov : ((encode c0).width : ℝ) ≤ overhead 120 n :=
    (by exact_mod_cast (width_encode_ctrl_le hc0_v).trans (ctrlWidth_le_dunit ctx B_tot) : _ ≤ _).trans hDu_tot_ov
  have hrz_w : (encode (rZero ctx.2.length)).width ≤ elemWidthBound ctx := width_encode_ringElem_le (validElem_rZero hctx_v)
  have hzr_w : (encode (mkZeroRow ctx)).width ≤ rowWidthBound ctx := width_encode_row_le (validRow_mkZeroRow hctx_v)
  have hel_ov : (elemWidthBound ctx : ℝ) ≤ overhead 120 n :=
    (by exact_mod_cast (show elemWidthBound ctx ≤ D_unit ctx B_tot by unfold D_unit rowWidthBound numSlots; omega) : _ ≤ _).trans hDu_tot_ov
  have hrw_ov : (rowWidthBound ctx : ℝ) ≤ overhead 120 n :=
    (by exact_mod_cast (show rowWidthBound ctx ≤ D_unit ctx B_tot by unfold D_unit; omega) : _ ≤ _).trans hDu_tot_ov
  have hMlen_sz_ov : (Mlen_br.size : ℝ) ≤ overhead 120 n :=
    (by exact_mod_cast (show Mlen_br.size ≤ D_unit ctx B_tot by
      have hsz : Mlen_br.size ≤ B_tot.size := Nat.size_le_size hMlen_le_Btot
      unfold D_unit ctrlWidthBound numIRegs; omega) : _ ≤ _).trans hDu_tot_ov
  have hL_sz_ov : (L.size : ℝ) ≤ overhead 120 n :=
    (by exact_mod_cast (show L.size ≤ D_unit ctx B_tot by
      have hsz : L.size ≤ B_tot.size := Nat.size_le_size hL_le_Btot
      unfold D_unit ctrlWidthBound numIRegs; omega) : _ ≤ _).trans hDu_tot_ov
  have hbase_A : ((D_unit ctx B_max_A + (encode b).width : ℕ) : ℝ) ≤ overhead (qCw0 + 15) n := by
    have h1 : (D_unit ctx B_max_A : ℝ) ≤ overhead qCw0 n := hDu_max_ov.trans (overhead_mono (by linarith only [qCw0_ge_200]))
    have h2 : ((encode b).width : ℝ) ≤ overhead qCw0 n := hb_ov.trans (overhead_mono C_bW_le_qCw0)
    push_cast
    calc _ ≤ 2 * overhead qCw0 n := by linarith
      _ ≤ overhead 15 n * overhead qCw0 n := mul_le_mul_of_nonneg_right (h2_ov.trans (overhead_mono (by norm_num))) (overhead_pos _ _).le
      _ = overhead (qCw0 + 15) n := by rw [overhead_mul]; ring_nf
  have hpow_br : ((C_br * (D_unit ctx B_max_A + (encode b).width + 2) ^ k_br : ℕ) : ℝ) ≤ overhead qCpoly n :=
    qPoly_le hn900 C_br_le_qCConst hbase_A k_br_le_qKMax
  have hNden_ov : (N_den : ℝ) ≤ overhead 40 n := by
    have hs15 : (s_col : ℝ) ≤ 15 * √(n : ℝ) := queryS_le_15_sqrt hn900
    have hsq30 : (30 : ℝ) ≤ √(n : ℝ) := by rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn900
    have h31 : (31 : ℝ) ≤ overhead 8 n := (nat_const_le_overhead hn4 (k := 31) (by decide)).trans (overhead_mono (by norm_num))
    have hlin : ((2 * s_col + 13 : ℕ) : ℝ) ≤ overhead 10 n :=
      (show ((2 * s_col + 13 : ℕ) : ℝ) ≤ 31 * √(n : ℝ) by push_cast; linarith only [hs15, hsq30]).trans
        ((mul_le_mul h31 (sqrt_le_overhead_two hn4) (Real.sqrt_nonneg _) (overhead_pos _ _).le).trans_eq (by rw [overhead_mul]; norm_num))
    dsimp only [N_den]; rw [Nat.cast_mul]
    exact (mul_le_mul (three_pow_s_le_overhead hn900) hlin (Nat.cast_nonneg _) (overhead_pos _ _).le).trans_eq (by rw [overhead_mul]; norm_num)
  have hsmall_pt : ∀ {w e : ℕ}, (w : ℝ) ≤ overhead (qCw0 + 15) n → e ≤ qKMax → (((w + 2) ^ e : ℕ) : ℝ) ≤ overhead qCpoly n :=
    fun hw he => by simpa using qPoly_le (C_c := 1) hn900 one_le_qCConst hw he
  have hp_pz := hsmall_pt (w := (X_eps (q, εIdx)).width) (e := k_pz) (hXeps_ov.trans (overhead_mono (by linarith only [qCw0_ge_200]))) k_pz_le_qKMax
  have hp_pa := hsmall_pt (w := (X_eps (q, εIdx)).width) (e := k_pa) (hXeps_ov.trans (overhead_mono (by linarith only [qCw0_ge_200]))) k_pa_le_qKMax
  have hp_sa := hsmall_pt (w := (X_eps (q, εIdx)).width) (e := k_sa) (hXeps_ov.trans (overhead_mono (by linarith only [qCw0_ge_200]))) k_sa_le_qKMax
  have hp_ej := hsmall_pt (w := (X_eps (q, εIdx)).width) (e := k_ej) (hXeps_ov.trans (overhead_mono (by linarith only [qCw0_ge_200]))) k_ej_le_qKMax
  have hp_z0 : ((C_z0 * D_unit ctx B_tot ^ k_z0 : ℕ) : ℝ) ≤ overhead qCpoly n :=
    (by exact_mod_cast Nat.mul_le_mul_left C_z0 (Nat.pow_le_pow_left (by omega : D_unit ctx B_tot ≤ D_unit ctx B_tot + 2) k_z0) : _ ≤ _).trans
      (qPoly_le hn900 C_z0_le_qCConst (hDu_tot_ov.trans (overhead_mono (by linarith only [qCw0_ge_200]))) k_z0_le_qKMax)
  have hp_az := hsmall_pt (w := (X_az ((q, εIdx), c_z1)).width) (e := k_az) (by
    have hpair : (X_az ((q, εIdx), c_z1)).width = (X_eps (q, εIdx)).width + (encode c_z1).width + 1 := rfl
    have h1 : (1 : ℝ) ≤ overhead 120 n := one_le_overhead (by norm_num)
    have h16 : overhead 16 n ≤ overhead 120 n := overhead_mono (by norm_num)
    have h3 : (3 : ℝ) ≤ overhead 10 n := (nat_const_le_overhead hn4 (k := 3) (by decide)).trans (overhead_mono (by norm_num))
    rw [hpair]; push_cast
    calc _ ≤ 3 * overhead 120 n := by linarith
      _ ≤ overhead 10 n * overhead 120 n := mul_le_mul_of_nonneg_right h3 (overhead_pos _ _).le
      _ = overhead 130 n := by rw [overhead_mul]; norm_num
      _ ≤ overhead (qCw0 + 15) n := overhead_mono (by linarith only [qCw0_ge_200])) k_az_le_qKMax
  have hp_al1 : ((C_al * (Mlen_br.size + (encode (rZero ctx.2.length)).width + 2) ^ k_al : ℕ) : ℝ) ≤ overhead qCpoly n :=
    qPoly_le hn900 C_al_le_qCConst (by
      have h1 : ((encode (rZero ctx.2.length)).width : ℝ) ≤ overhead 120 n :=
        (by exact_mod_cast hrz_w : ((encode (rZero ctx.2.length)).width : ℝ) ≤ _).trans hel_ov
      push_cast
      calc _ ≤ 2 * overhead 120 n := by linarith only [hMlen_sz_ov, h1]
        _ ≤ overhead 10 n * overhead 120 n := mul_le_mul_of_nonneg_right (h2_ov.trans (overhead_mono (by norm_num))) (overhead_pos _ _).le
        _ = overhead 130 n := by rw [overhead_mul]; norm_num
        _ ≤ overhead (qCw0 + 15) n := overhead_mono (by linarith only [qCw0_ge_200])) k_al_le_qKMax
  have hp_al2 : ((C_al * (L.size + (encode (mkZeroRow ctx)).width + 2) ^ k_al : ℕ) : ℝ) ≤ overhead qCpoly n :=
    qPoly_le hn900 C_al_le_qCConst (by
      have h1 : ((encode (mkZeroRow ctx)).width : ℝ) ≤ overhead 120 n :=
        (by exact_mod_cast hzr_w : ((encode (mkZeroRow ctx)).width : ℝ) ≤ _).trans hrw_ov
      push_cast
      calc _ ≤ 2 * overhead 120 n := by linarith only [hL_sz_ov, h1]
        _ ≤ overhead 10 n * overhead 120 n := mul_le_mul_of_nonneg_right (h2_ov.trans (overhead_mono (by norm_num))) (overhead_pos _ _).le
        _ = overhead 130 n := by rw [overhead_mul]; norm_num
        _ ≤ overhead (qCw0 + 15) n := overhead_mono (by linarith only [qCw0_ge_200])) k_al_le_qKMax
  have h120_p : overhead 120 n ≤ overhead qCpoly n := overhead_mono (by linarith only [qCpoly_ge_900])
  have hxe_p : ((X_eps (q, εIdx)).width : ℝ) ≤ overhead qCpoly n := hXeps_ov.trans ((overhead_mono (by norm_num)).trans h120_p)
  have hb_p : ((encode b).width : ℝ) ≤ overhead qCpoly n :=
    hb_ov.trans (overhead_mono (C_bW_le_qCw0.trans qCw0_le_qCpoly))
  have hstA1_l : (stA1.2.1.map encode).length = L := by rw [List.length_map, hv_stA1.1.2.1]
  have hxaz_p : ((X_az ((q, εIdx), c_z1)).width : ℝ) ≤ 4 * overhead qCpoly n := by
    have hpair : (X_az ((q, εIdx), c_z1)).width = (X_eps (q, εIdx)).width + (encode c_z1).width + 1 := rfl
    rw [hpair]; push_cast; linarith only [hxe_p, hcz1_ov.trans h120_p, h1_poly]
  -- Uniform space bound `bSTot s u n - 4` for all 24 steps via `seq_S` + `to_S`:
  have hDr_sc : ((C_br * (N_den * L * D_ring ctx ^ k_br) : ℕ) : ℝ) ≤ overhead (qCpoly + 1430) n * scan n := by
    have h1 : ((C_br * D_ring ctx ^ k_br : ℕ) : ℝ) ≤ overhead qCpoly n :=
      (by exact_mod_cast Nat.mul_le_mul_left C_br (Nat.pow_le_pow_left (by omega : D_ring ctx ≤ D_ring ctx + 2) k_br) : _ ≤ _).trans
        (qPoly_le hn900 C_br_le_qCConst (hctx_p.2.trans (overhead_mono (by linarith only [qCw0_ge_200]))) k_br_le_qKMax)
    have hre : C_br * (N_den * L * D_ring ctx ^ k_br) = (N_den * L) * (C_br * D_ring ctx ^ k_br) := by ring
    rw [hre, Nat.cast_mul, Nat.cast_mul]
    calc _ ≤ (overhead 40 n * (overhead 386 n * scan n)) * overhead qCpoly n :=
          mul_le_mul (mul_le_mul hNden_ov hL_ov (Nat.cast_nonneg _) (overhead_pos _ _).le) h1
            (Nat.cast_nonneg _) (by positivity [overhead_pos 40 n, overhead_pos 386 n, scan_nonneg n])
      _ = (overhead qCpoly n * (overhead 40 n * overhead 386 n)) * scan n := by ring
      _ ≤ overhead (qCpoly + 1430) n * scan n := by
          rw [overhead_mul, overhead_mul]; exact mul_le_mul_of_nonneg_right (overhead_mono (by norm_num)) (scan_nonneg n)
  have hP_sc : overhead qCpoly n ≤ overhead (qCpoly + 1430) n * scan n :=
    (overhead_mono (by linarith only)).trans (le_mul_of_one_le_right (overhead_pos _ _).le hSc1)
  have h1430 : overhead 1430 n * scan n ≤ overhead (qCpoly + 1430) n * scan n := ov_1430_le_add n
  have h200 : 200 * (overhead (qCpoly + 1430) n * scan n) ≤ overhead (qCpoly + 2000) n * scan n := by
    have h := (nat_const_le_overhead hn4 (k := 200) (by decide)).trans (overhead_mono (by norm_num : (5 : ℝ) ≤ 570))
    calc _ ≤ overhead 570 n * (overhead (qCpoly + 1430) n * scan n) := mul_le_mul_of_nonneg_right h (mul_nonneg (overhead_pos _ _).le (scan_nonneg n))
      _ = overhead (qCpoly + 2000) n * scan n := by rw [← mul_assoc, overhead_mul]; ring_nf
  have hpair_w : ((encode (Mlen_br, encode (rZero ctx.2.length))).width : ℝ) ≤ 4 * overhead qCpoly n ∧
      ((encode (L, encode (mkZeroRow ctx))).width : ℝ) ≤ 4 * overhead qCpoly n ∧
      ((encode (b, c0)).width : ℝ) ≤ 4 * overhead qCpoly n ∧
      ((encode (b, stA1.1)).width : ℝ) ≤ 4 * overhead qCpoly n := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (((encode Mlen_br).width + (encode (rZero ctx.2.length)).width + 1 : ℕ) : ℝ) ≤ _; rw [width_encode_nat]; push_cast
      have h1 := hMlen_sz_ov.trans h120_p
      have h2 := ((by exact_mod_cast hrz_w : ((encode (rZero ctx.2.length)).width : ℝ) ≤ _).trans hel_ov).trans h120_p
      linarith only [h1, h2, h1_poly]
    · change (((encode L).width + (encode (mkZeroRow ctx)).width + 1 : ℕ) : ℝ) ≤ _; rw [width_encode_nat]; push_cast
      have h1 := hL_sz_ov.trans h120_p
      have h2 := ((by exact_mod_cast hzr_w : ((encode (mkZeroRow ctx)).width : ℝ) ≤ _).trans hrw_ov).trans h120_p
      linarith only [h1, h2, h1_poly]
    · change (((encode b).width + (encode c0).width + 1 : ℕ) : ℝ) ≤ _; push_cast; linarith only [hb_p, hc0_ov.trans h120_p, h1_poly]
    · change (((encode b).width + (encode stA1.1).width + 1 : ℕ) : ℝ) ≤ _; push_cast; linarith only [hb_p, hstA1c_ov.trans h120_p, h1_poly]
  have hrs_l := arrayBits_rows_length_le hv_tot.2.1 hv_tot.2.2
  have hrs1_l := arrayBits_rows_length_le hv_tot1.2.1 hv_tot1.2.2
  have hm0_l := arrayBits_mem_length_le hv_br0.2.1 hv_br0.2.2.1
  have hw0_l := arrayBits_rows_length_le hv_br0.1.2.1 hv_br0.1.2.2
  have hm1_l := arrayBits_mem_length_le hv_stA1.2.1 hv_stA1.2.2.1
  have hw1_l := arrayBits_rows_length_le hv_stA1.1.2.1 hv_stA1.1.2.2
  have hMlen_al : Mlen_br * (2 * (encode (rZero ctx.2.length)).width + 1) + 1 ≤ memWidthBound ctx Mlen_br :=
    Nat.add_le_add_right (Nat.mul_le_mul_left Mlen_br (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hrz_w) 1)) 1
  have hL_al : L * (2 * (encode (mkZeroRow ctx)).width + 1) + 1 ≤ arrayWidthBound ctx L :=
    Nat.add_le_add_right (Nat.mul_le_mul_left L (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hzr_w) 1)) 1
  have hS1 : ((arrayBits (rs_tot.map encode)).length : ℝ) ≤ overhead (qCpoly + 1430) n * scan n := (Nat.cast_le.mpr hrs_l).trans (hArrW_p.1.trans h1430)
  have hS2 : ((arrayBits (rs_tot1.map encode)).length : ℝ) ≤ overhead (qCpoly + 1430) n * scan n := (Nat.cast_le.mpr hrs1_l).trans (hArrW_p.1.trans h1430)
  have hS3 : ((arrayBits (mem_br0.map encode)).length : ℝ) ≤ overhead (qCpoly + 1430) n * scan n := (Nat.cast_le.mpr hm0_l).trans (hMemW_br_p.trans h1430)
  have hS4 : ((arrayBits (rs_work0.map encode)).length : ℝ) ≤ overhead (qCpoly + 1430) n * scan n := (Nat.cast_le.mpr hw0_l).trans (hArrW_p.1.trans h1430)
  have hS5 : ((arrayBits (stA1.2.2.map encode)).length : ℝ) ≤ overhead (qCpoly + 1430) n * scan n := (Nat.cast_le.mpr hm1_l).trans (hMemW_br_p.trans h1430)
  have hS6 : ((arrayBits (stA1.2.1.map encode)).length : ℝ) ≤ overhead (qCpoly + 1430) n * scan n := (Nat.cast_le.mpr hw1_l).trans (hArrW_p.1.trans h1430)
  have hS7 : ((Mlen_br * (2 * (encode (rZero ctx.2.length)).width + 1) + 1 : ℕ) : ℝ) ≤ overhead (qCpoly + 1430) n * scan n := (Nat.cast_le.mpr hMlen_al).trans (hMemW_br_p.trans h1430)
  have hS8 : ((L * (2 * (encode (mkZeroRow ctx)).width + 1) + 1 : ℕ) : ℝ) ≤ overhead (qCpoly + 1430) n * scan n := (Nat.cast_le.mpr hL_al).trans (hArrW_p.1.trans h1430)
  have hS9 : (arrayWidthBound ctx L : ℝ) ≤ overhead (qCpoly + 1430) n * scan n := hArrW_p.1.trans h1430
  have hS10 : (memWidthBound ctx Mlen_br : ℝ) ≤ overhead (qCpoly + 1430) n * scan n := hMemW_br_p.trans h1430
  have hS11 : (memWidthBound ctx Mlen_den : ℝ) ≤ overhead (qCpoly + 1430) n * scan n := hMemW_den_p.trans h1430
  let S_A := bSTot s u n - 4
  have liftS : ∀ {M a b t S}, SpaceRuns M a b t S →
      (S : ℝ) + (4 : ℕ) ≤ ((s.length + u.length : ℕ) : ℝ) + overhead (qCpoly + 2000) n * scan n →
      SpaceRuns M a b t S_A := fun h hB => to_S S_A h (qS_sub_le hB)
  have hp_pz' : (((X_eps (q, εIdx)).width : ℝ) + 2) ^ k_pz ≤ overhead qCpoly n := by simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hp_pz
  have hp_pa' : (((X_eps (q, εIdx)).width : ℝ) + 2) ^ k_pa ≤ overhead qCpoly n := by simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hp_pa
  have hp_sa' : (((X_eps (q, εIdx)).width : ℝ) + 2) ^ k_sa ≤ overhead qCpoly n := by simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hp_sa
  have hp_ej' : (((X_eps (q, εIdx)).width : ℝ) + 2) ^ k_ej ≤ overhead qCpoly n := by simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hp_ej
  have hp_az' : (((X_az ((q, εIdx), c_z1)).width : ℝ) + 2) ^ k_az ≤ overhead qCpoly n := by simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hp_az
  have hp_z0' : (C_z0 : ℝ) * (D_unit ctx B_tot : ℝ) ^ k_z0 ≤ overhead qCpoly n := by simpa [Nat.cast_mul, Nat.cast_pow] using hp_z0
  have hp_al1' : (C_al : ℝ) * ((Mlen_br.size : ℝ) + ((encode (rZero ctx.2.length)).width : ℝ) + 2) ^ k_al ≤ overhead qCpoly n := by simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hp_al1
  have hp_al2' : (C_al : ℝ) * ((L.size : ℝ) + ((encode (mkZeroRow ctx)).width : ℝ) + 2) ^ k_al ≤ overhead qCpoly n := by simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hp_al2
  have hpow_br' : (C_br : ℝ) * ((D_unit ctx B_max_A : ℝ) + ((encode b).width : ℝ) + 2) ^ k_br ≤ overhead qCpoly n := by simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hpow_br
  have hDr_sc' : (C_br : ℝ) * ((N_den : ℝ) * (L : ℝ) * (D_ring ctx : ℝ) ^ k_br) ≤ overhead (qCpoly + 1430) n * scan n := by simpa [Nat.cast_mul, Nat.cast_pow] using hDr_sc
  have hhr20_c : (C_br : ℝ) * ((N_den : ℝ) * (L : ℝ) * (D_ring ctx : ℝ) ^ k_br +
      ((D_unit ctx B_max_A : ℝ) + ((encode b).width : ℝ) + 2) ^ k_br) ≤
      overhead (qCpoly + 1430) n * scan n + overhead qCpoly n := by
    rw [mul_add]; linarith only [hDr_sc', hpow_br']
  have hS7' : (Mlen_br : ℝ) * (2 * ((encode (rZero ctx.2.length)).width : ℝ) + 1) + 1 ≤ overhead (qCpoly + 1430) n * scan n := by
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using hS7
  have hS8' : (L : ℝ) * (2 * ((encode (mkZeroRow ctx)).width : ℝ) + 1) + 1 ≤ overhead (qCpoly + 1430) n * scan n := by
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using hS8
  refine liftR_runs_mono_S
    (seq_S (liftS hr1 ?_) (seq_S (liftS hr2 ?_) (seq_S (liftS hr3 ?_) (seq_S (liftS hr4 ?_)
      (seq_S (liftS hr5 ?_) (seq_S (liftS hr6 ?_) (seq_S (liftS hr7 ?_) (seq_S (liftS hr8 ?_)
        (seq_S (liftS hr9 ?_) (seq_S (liftS hr10 ?_) (seq_S (liftS hr11 ?_) (seq_S (liftS hr12 ?_)
          (seq_S (liftS hr13 ?_) (seq_S (liftS hr14 ?_) (seq_S (liftS hr15 ?_) (seq_S (liftS hr16 ?_)
            (seq_S (liftS hr17 ?_) (seq_S (liftS hr18 ?_) (seq_S (liftS hr19 ?_) (seq_S (liftS hr20 ?_)
              (seq_S (liftS hr21 ?_) (seq_S (liftS hr22 ?_) (seq_S (liftS hr23 ?_) (liftS hr24 ?_))))))))))))))))))))))))
    ?hTime
  case hTime =>
    -- Time `≤ Nat.floor (overhead (qCpoly + 1700) n * outerOps n)`
      apply Nat.le_floor
      rw [hstA1_l]
      have hY1 : (1 : ℝ) ≤ (SqrtTwelveRate.Y n : ℝ) ^ 2 :=
        one_le_pow₀ (by exact_mod_cast Nat.one_le_pow _ _ (by have := EllipticNetSphere.B_ge_five hn1; omega))
      have hY2_8 : (SqrtTwelveRate.Y n : ℝ) ^ 2 ≤ outerOps n := by
        unfold outerOps; exact pow_le_pow_right₀ (by unfold SqrtTwelveRate.Y; exact_mod_cast Nat.one_le_pow _ _ (by have := EllipticNetSphere.B_ge_five hn1; omega)) (by decide)
      have hL1_ov : ((L + 1 : ℕ) : ℝ) ≤ overhead 387 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ overhead 386 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_overhead (by norm_num)) hY1
        push_cast
        calc _ ≤ 2 * (overhead 386 n * (SqrtTwelveRate.Y n : ℝ) ^ 2) := by linarith only [hL_ov, h1]
          _ ≤ overhead 1 n * (overhead 386 n * (SqrtTwelveRate.Y n : ℝ) ^ 2) := mul_le_mul_of_nonneg_right h2_ov (mul_nonneg (overhead_pos 386 n).le (sq_nonneg _))
          _ = overhead 387 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by rw [← mul_assoc, overhead_mul]; norm_num
      have hStageA_time :
          ((C_br * (N_den ^ 3 * (L + 1) ^ 4 + (Mlen_den + Mlen_br + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) *
            (D_unit ctx B_max_A + (encode b).width + 2) ^ k_br : ℕ) : ℝ) ≤
          overhead (qCpoly + 1680) n * outerOps n := by
        have hL4 : (((L + 1) ^ 4 : ℕ) : ℝ) ≤ overhead 1548 n * outerOps n := by
          unfold outerOps; rw [Nat.cast_pow]
          calc _ ≤ (overhead 387 n * (SqrtTwelveRate.Y n : ℝ) ^ 2) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hL1_ov 4
            _ = overhead 1548 n * (SqrtTwelveRate.Y n : ℝ) ^ 8 := by rw [mul_pow, overhead_pow]; ring_nf
        have hN3 : ((N_den ^ 3 : ℕ) : ℝ) ≤ overhead 120 n := by
          rw [Nat.cast_pow]; exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hNden_ov 3).trans_eq (by rw [overhead_pow]; norm_num)
        have ht1 : ((N_den ^ 3 * (L + 1) ^ 4 : ℕ) : ℝ) ≤ overhead 1668 n * outerOps n := by
          rw [Nat.cast_mul]; exact (mul_le_mul hN3 hL4 (Nat.cast_nonneg _) (overhead_pos _ _).le).trans_eq (by rw [← mul_assoc, overhead_mul]; norm_num)
        have ht2 : (((Mlen_den + Mlen_br + L + 1) * (L + 1) ^ 2 : ℕ) : ℝ) ≤ overhead 1668 n * outerOps n := by
          have hsumM : ((Mlen_den + Mlen_br + L + 1 : ℕ) : ℝ) ≤ overhead 444 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
            have hL440 : ((L + 1 : ℕ) : ℝ) ≤ overhead 440 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 :=
              hL1_ov.trans (mul_le_mul_of_nonneg_right (overhead_mono (by norm_num)) (sq_nonneg _))
            have h3 : (3 : ℝ) ≤ overhead 4 n := const_le_overhead_four hn4 (k := 3) (by decide)
            push_cast at hL440 ⊢
            calc _ ≤ 3 * (overhead 440 n * (SqrtTwelveRate.Y n : ℝ) ^ 2) := by linarith only [hMlen_den_ov, hMlen_br_ov, hL440]
              _ ≤ overhead 4 n * (overhead 440 n * (SqrtTwelveRate.Y n : ℝ) ^ 2) := mul_le_mul_of_nonneg_right h3 (mul_nonneg (overhead_pos 440 n).le (sq_nonneg _))
              _ = overhead 444 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by rw [← mul_assoc, overhead_mul]; norm_num
          have hL2 : (((L + 1) ^ 2 : ℕ) : ℝ) ≤ overhead 774 n * (SqrtTwelveRate.Y n : ℝ) ^ 4 := by
            rw [Nat.cast_pow]
            calc _ ≤ (overhead 387 n * (SqrtTwelveRate.Y n : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hL1_ov 2
              _ = overhead 774 n * (SqrtTwelveRate.Y n : ℝ) ^ 4 := by rw [mul_pow, overhead_pow]; ring_nf
          have hY6_8 : (SqrtTwelveRate.Y n : ℝ) ^ 6 ≤ outerOps n := Y_pow_le_outerOps hn4 (by decide)
          rw [Nat.cast_mul]
          calc _ ≤ (overhead 444 n * (SqrtTwelveRate.Y n : ℝ) ^ 2) * (overhead 774 n * (SqrtTwelveRate.Y n : ℝ) ^ 4) :=
                mul_le_mul hsumM hL2 (Nat.cast_nonneg _) (mul_nonneg (overhead_pos 444 n).le (sq_nonneg _))
            _ = overhead 1218 n * (SqrtTwelveRate.Y n : ℝ) ^ 6 := by have := overhead_mul 444 774 n; norm_num at this; rw [← this]; ring
            _ ≤ overhead 1668 n * outerOps n := mul_le_mul (overhead_mono (by norm_num)) hY6_8 (pow_nonneg (Nat.cast_nonneg _) 6) (overhead_pos _ _).le
        have hfac : (((N_den ^ 3 * (L + 1) ^ 4 + (Mlen_den + Mlen_br + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4 : ℕ) : ℝ)) ≤
            overhead 1680 n * outerOps n := by
          have ht3 : (((L + 1) ^ 4 : ℕ) : ℝ) ≤ overhead 1668 n * outerOps n :=
            hL4.trans (mul_le_mul_of_nonneg_right (overhead_mono (by norm_num : (1548 : ℝ) ≤ 1668)) (outerOps_nonneg n))
          have h3 : (3 : ℝ) ≤ overhead 12 n := (nat_const_le_overhead hn4 (k := 3) (by decide)).trans (overhead_mono (by norm_num))
          push_cast at ht1 ht2 ht3 ⊢
          calc _ ≤ 3 * (overhead 1668 n * outerOps n) := by linarith only [ht1, ht2, ht3]
            _ ≤ overhead 12 n * (overhead 1668 n * outerOps n) := mul_le_mul_of_nonneg_right h3 (mul_nonneg (overhead_pos _ _).le (outerOps_nonneg n))
            _ = overhead 1680 n * outerOps n := by rw [← mul_assoc, overhead_mul]; norm_num
        have hre : C_br * (N_den ^ 3 * (L + 1) ^ 4 + (Mlen_den + Mlen_br + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) *
            (D_unit ctx B_max_A + (encode b).width + 2) ^ k_br =
            (N_den ^ 3 * (L + 1) ^ 4 + (Mlen_den + Mlen_br + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) *
            (C_br * (D_unit ctx B_max_A + (encode b).width + 2) ^ k_br) := by ring
        rw [hre, Nat.cast_mul]
        exact (mul_le_mul hfac hpow_br (Nat.cast_nonneg _) (mul_nonneg (overhead_pos 1680 n).le (outerOps_nonneg n))).trans_eq
          (by rw [mul_comm (overhead 1680 n * outerOps n), ← mul_assoc, overhead_mul])
      have hP_oo : overhead qCpoly n ≤ overhead (qCpoly + 1680) n * outerOps n :=
        (overhead_mono (by linarith only)).trans (le_mul_of_one_le_right (overhead_pos _ _).le hOO1)
      have hL_oo : ((L + 1 : ℕ) : ℝ) * overhead qCpoly n ≤ overhead (qCpoly + 1680) n * outerOps n := by
        calc ((L + 1 : ℕ) : ℝ) * overhead qCpoly n
            ≤ (overhead 387 n * outerOps n) * overhead qCpoly n :=
              mul_le_mul_of_nonneg_right (hL1_ov.trans (mul_le_mul_of_nonneg_left hY2_8 (overhead_pos _ _).le)) (overhead_pos _ _).le
          _ = overhead (qCpoly + 387) n * outerOps n := by rw [mul_comm (overhead 387 n * outerOps n), ← mul_assoc, overhead_mul]
          _ ≤ overhead (qCpoly + 1680) n * outerOps n := mul_le_mul_of_nonneg_right (overhead_mono (by norm_num)) (outerOps_nonneg n)
      have hMlen_oo : ((Mlen_br + 1 : ℕ) : ℝ) * overhead qCpoly n ≤ overhead (qCpoly + 1680) n * outerOps n := by
        have hM1 : ((Mlen_br + 1 : ℕ) : ℝ) ≤ overhead 441 n * outerOps n := by
          have h1 : (1 : ℝ) ≤ overhead 440 n * outerOps n := one_le_mul_of_one_le_of_one_le (one_le_overhead (by norm_num)) hOO1
          have hM_oo := hMlen_br_ov.trans (mul_le_mul_of_nonneg_left hY2_8 (overhead_pos _ _).le)
          push_cast
          calc _ ≤ overhead 440 n * outerOps n + 1 := by linarith only [hM_oo]
            _ ≤ 2 * (overhead 440 n * outerOps n) := by linarith only [h1]
            _ ≤ overhead 1 n * (overhead 440 n * outerOps n) := mul_le_mul_of_nonneg_right h2_ov (mul_nonneg (overhead_pos _ _).le (outerOps_nonneg n))
            _ = overhead 441 n * outerOps n := by rw [← mul_assoc, overhead_mul]; norm_num
        calc ((Mlen_br + 1 : ℕ) : ℝ) * overhead qCpoly n
            ≤ (overhead 441 n * outerOps n) * overhead qCpoly n := mul_le_mul_of_nonneg_right hM1 (overhead_pos _ _).le
          _ = overhead (qCpoly + 441) n * outerOps n := by rw [mul_comm (overhead 441 n * outerOps n), ← mul_assoc, overhead_mul]
          _ ≤ overhead (qCpoly + 1680) n * outerOps n := mul_le_mul_of_nonneg_right (overhead_mono (by norm_num)) (outerOps_nonneg n)
      have h300 : 300 * (overhead (qCpoly + 1680) n * outerOps n) ≤ overhead (qCpoly + 1700) n * outerOps n := by
        have h := (nat_const_le_overhead hn4 (k := 300) (by decide)).trans (overhead_mono (by norm_num : (5 : ℝ) ≤ 20))
        calc _ ≤ overhead 20 n * (overhead (qCpoly + 1680) n * outerOps n) := mul_le_mul_of_nonneg_right h (mul_nonneg (overhead_pos _ _).le (outerOps_nonneg n))
          _ = overhead (qCpoly + 1700) n * outerOps n := by rw [← mul_assoc, overhead_mul]; ring_nf
      have htz0 : ((C_z0 * (L + 1) ^ 1 * D_unit ctx B_tot ^ k_z0 : ℕ) : ℝ) ≤ overhead (qCpoly + 1680) n * outerOps n := by
        have hre : C_z0 * (L + 1) ^ 1 * D_unit ctx B_tot ^ k_z0 = (L + 1) * (C_z0 * D_unit ctx B_tot ^ k_z0) := by ring
        rw [hre, Nat.cast_mul]; exact (mul_le_mul_of_nonneg_left hp_z0 (Nat.cast_nonneg _)).trans hL_oo
      have htal1 : ((C_al * (Mlen_br + 1) * (Mlen_br.size + (encode (rZero ctx.2.length)).width + 2) ^ k_al : ℕ) : ℝ) ≤
          overhead (qCpoly + 1680) n * outerOps n := by
        have hre : C_al * (Mlen_br + 1) * (Mlen_br.size + (encode (rZero ctx.2.length)).width + 2) ^ k_al =
            (Mlen_br + 1) * (C_al * (Mlen_br.size + (encode (rZero ctx.2.length)).width + 2) ^ k_al) := by ring
        rw [hre, Nat.cast_mul]; exact (mul_le_mul_of_nonneg_left hp_al1 (Nat.cast_nonneg _)).trans hMlen_oo
      have htal2 : ((C_al * (L + 1) * (L.size + (encode (mkZeroRow ctx)).width + 2) ^ k_al : ℕ) : ℝ) ≤
          overhead (qCpoly + 1680) n * outerOps n := by
        have hre : C_al * (L + 1) * (L.size + (encode (mkZeroRow ctx)).width + 2) ^ k_al =
            (L + 1) * (C_al * (L.size + (encode (mkZeroRow ctx)).width + 2) ^ k_al) := by ring
        rw [hre, Nat.cast_mul]; exact (mul_le_mul_of_nonneg_left hp_al2 (Nat.cast_nonneg _)).trans hL_oo
      have hdisc : ((L * (6 * rowWidthBound ctx + 5) + 2 : ℕ) : ℝ) ≤ 14 * (overhead (qCpoly + 1680) n * outerOps n) := by
        have h1 : ((L * (6 * rowWidthBound ctx + 5) + 2 : ℕ) : ℝ) ≤ 13 * (((L + 1 : ℕ) : ℝ) * overhead qCpoly n) := by
          push_cast; nlinarith only [Nat.cast_nonneg (α := ℝ) L, hrw_ov.trans h120_p, h1_poly]
        linarith only [h1, hL_oo]
      have hbst_p : ((encode (b, stA1.1)).width : ℝ) ≤ 4 * overhead qCpoly n := by
        change (((encode b).width + (encode stA1.1).width + 1 : ℕ) : ℝ) ≤ _; push_cast; linarith only [hb_p, hstA1c_ov.trans h120_p, h1_poly]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at *
      linarith only [hp_pz', htz0, hp_az', htal1, hp_pa', htal2, hp_sa', hp_ej', hStageA_time, hdisc, hxe_p, hbst_p, hP_oo, h300, h1_poly, hOO1]
  all_goals
    simp only [List.length_append, Tree.bits_length, s_rs, s_rs1, s_m0, s_w0, s_m1, hstA1_l]
    have ha1 : L * (2 * rowWidthBound ctx + 1) + 1 = arrayWidthBound ctx L := rfl
    try rw [ha1]
    simp only [Nat.cast_add, Nat.cast_max, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat,
      real_max_add, real_add_max, max_le_iff]
    repeat' apply And.intro
    all_goals linarith only [hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS7', hS8, hS8', hS9, hS10, hS11, hxe_p, hxaz_p, hc0_ov.trans h120_p, hcz1_ov.trans h120_p,
      hb_p, hstA1c_ov.trans h120_p, hrw_ov.trans h120_p, hpair_w.1, hpair_w.2.1, hpair_w.2.2.1, hpair_w.2.2.2,
      hp_pz', hp_z0', hp_az', hp_al1', hp_pa', hp_al2', hp_sa', hp_ej', hpow_br', hDr_sc', hhr20_c, hP_sc, h200, h1_poly, hSc1,
      Nat.cast_nonneg (α := ℝ) s.length, Nat.cast_nonneg (α := ℝ) u.length]

/-- Thin wrapper instantiating `runGroupProg_runs` with `buildGroupRunCtx_node_budgets`
without unfolding `buildGroupRunCtx` or `groupUnitsFn`/`nodeEvalWriteStepFn` in `whnf`. -/
private lemma runGroupProg_runs_q (q : QueryInput) (j k : ℕ)
    (hj : j < (queryOddSteps q.val.1).length)
    (B_tot Mlen_br : ℕ) (c_tot : Ctrl) (rs_tot : List Row) (mem_br : List RingElem) (s u : Word)
    (hv : ValidMemState (queryCtx q.val.1) (queryL q.val.1) B_tot Mlen_br (c_tot, rs_tot, mem_br))
    (hK_le : (buildGroupRunCtx q.val.1 q.val.2 j k).K_deg ≤ B_tot) :
    let n := ECIdentity.Rate.bits q.val.1.val.val.q
    let grc := buildGroupRunCtx q.val.1 q.val.2 j k
    let ctx_p : RingCtx := (grc.p, grc.fRem)
    let ctx_w : RingCtx := (grc.p ^ (grc.e_w + 1), grc.fRem)
    let L := grc.K_deg + 1
    let N := grc.N
    let B_nd := max N (max grc.p (grc.p ^ grc.e_w))
    let W_base := (encode grc).width + D_unit ctx_w (max B_tot B_nd) + bWNode n + 4
    let res := runGroupFn grc c_tot rs_tot mem_br
    runGroupProg.Runs
      (s.length + u.length + arrayWidthBound ctx_p L + memWidthBound ctx_w Mlen_br +
        arrayWidthBound ctx_w L + arrayWidthBound ctx_w N + C_gp * (W_base + 2) ^ k_gp)
      (bLNode n)
      (max (bS0Node n) (C_gp * (W_base + 2) ^ k_gp))
      (io ((encode (grc, c_tot)).bits ++ (arrayBits (mem_br.map encode) ++ (arrayBits (rs_tot.map encode) ++ s))) u)
      (io [] [])
      (io ((encode res.1).bits ++ (arrayBits (res.2.2.map encode) ++ (arrayBits (res.2.1.map encode) ++ s))) u)
      (io [] [])
      (C_gp * ((Mlen_br + L + N + 1) * (L + 1) ^ 2 * (N + 1) + (N + 1) ^ 3 + (L + 1) * (Mlen_br + N + L + 1)) *
        (2 ^ grc.gd.σCodes.length + 1) * (W_base + 2) ^ k_gp)
      (N * 2 ^ grc.gd.σCodes.length) := by
  have hok_g := (buildGroupRunCtx_ok q (σIdx := k) hj).1
  have hmb_all := buildGroupRunCtx_node_budgets q (σIdx := k) hj hv
  have hctx_eq : ((buildGroupRunCtx q.val.1 q.val.2 j k).p, (buildGroupRunCtx q.val.1 q.val.2 j k).fRem) = queryCtx q.val.1 := rfl
  have hL_eq : (buildGroupRunCtx q.val.1 q.val.2 j k).K_deg + 1 = queryL q.val.1 := rfl
  rw [← hctx_eq, ← hL_eq] at hv
  generalize buildGroupRunCtx q.val.1 q.val.2 j k = grc at hok_g hmb_all hv hK_le ⊢
  exact Classical.choose_spec (Classical.choose_spec runGroupProg_runs)
    grc hok_g B_tot Mlen_br c_tot rs_tot mem_br s u
    (bWNode (ECIdentity.Rate.bits q.val.1.val.val.q))
    (bLNode (ECIdentity.Rate.bits q.val.1.val.val.q))
    (bS0Node (ECIdentity.Rate.bits q.val.1.val.val.q))
    hv hK_le
    (fun r hr =>
      let hmb := hmb_all r hr
      ⟨hmb.1, fun mask hm hv_m =>
        ⟨Nat.le_floor (hmb.2 mask hm hv_m).1,
         Nat.le_floor (hmb.2 mask hm hv_m).2.1,
         Nat.le_floor (hmb.2 mask hm hv_m).2.2⟩⟩)

set_option maxHeartbeats 800000 in
/-- Single `σIdx` body execution (`sigmaBodyProg`) using `OuterQueryGroupVM.runGroupProg_runs`. -/
private lemma sigmaBody_runs (q : QueryInput) (εIdx j k : ℕ)
    (hε : εIdx < 2 ^ queryS q.val.1) (hj : j < (queryOddSteps q.val.1).length)
    (hk : k < querySigmaCount q.val.1 j)
    (st : MemState) (s u : Word)
    (hv : ValidMemState (queryCtx q.val.1) (queryL q.val.1) (queryBTot q.val.1) (queryMlenBr q.val.1) st) :
    let D := q.val.1
    let n := ECIdentity.Rate.bits D.val.val.q
    let st' := (runSigmaStepFn q j (k, st)).2
    ValidMemState (queryCtx D) (queryL D) (queryBTot D) (queryMlenBr D) st' ∧
    sigmaBodyProg.Runs (bSTot s u n - 20) (bLNode n) (bS0Tot n)
      (io ((X_sig ⟨(((q, εIdx, st.1), j), k), hj⟩).bits ++
        (arrayBits (st.2.2.map encode) ++ (arrayBits (st.2.1.map encode) ++ s))) u) (io [] [])
      (io ((X_sig ⟨(((q, εIdx, st'.1), j), k + 1), hj⟩).bits ++
        (arrayBits (st'.2.2.map encode) ++ (arrayBits (st'.2.1.map encode) ++ s))) u) (io [] [])
      (bGSig n) (bNSig n) := by
  intro D n st'
  set ctx := queryCtx D; set L := queryL D; set Mlen_br := queryMlenBr D; set B_tot := queryBTot D
  have hn900 : 900 ≤ n := (outerQ0_spec D.val.property).2.1
  have hn4 : 4 ≤ n := by omega
  have hn1 : 1 < n := by omega
  have hscales := rate_scales_ge_one hn4
  have hOO1 := hscales.1; have hSc1 := hscales.2.1
  have h2_ov : (2 : ℝ) ≤ overhead 1 n := two_le_overhead le_rfl (by omega)
  have h1_poly : (1 : ℝ) ≤ overhead qCpoly n := one_le_overhead qCpoly_nonneg
  obtain ⟨_, hMlen_le_Btot, hL_le_Btot, _, _⟩ := qParams_valid D
  have hK_le_Btot0 : (buildGroupRunCtx q.val.1 q.val.2 j k).K_deg ≤ B_tot := by
    have h1 : outerKDeg n + 1 ≤ B_tot := hL_le_Btot
    change outerKDeg n ≤ B_tot; omega
  obtain ⟨hok_g, hN_lt_q, hN_ov, hew_ov, _⟩ := buildGroupRunCtx_ok q (σIdx := k) hj
  let saveT : Tree := encode ((X_query q, εIdx), (j, k + 1))
  have hGrp := runGroupProg_runs_q q j k hj B_tot Mlen_br st.1 st.2.1 st.2.2 s (saveT.bits ++ u) hv hK_le_Btot0
  dsimp only at hGrp
  have hn_def : ECIdentity.Rate.bits q.val.1.val.val.q = n := rfl
  rw [hn_def] at hGrp hN_ov hew_ov
  set grc := buildGroupRunCtx q.val.1 q.val.2 j k
  have hL_grc : grc.K_deg + 1 = L := rfl
  rw [hL_grc] at hGrp
  set ctx_w : RingCtx := (grc.p ^ (grc.e_w + 1), grc.fRem)
  set B_nd := max grc.N (max grc.p (grc.p ^ grc.e_w))
  set W_base := (encode grc).width + D_unit ctx_w (max B_tot B_nd) + bWNode n + 4
  rcases hgrp_eq : runGroupFn grc st.1 st.2.1 st.2.2 with ⟨c1, rs1, mem1⟩
  have hst'_eq : st' = (c1, rs1, mem1) := by
    dsimp only [st', runSigmaStepFn]; rw [hgrp_eq]
  rw [hst'_eq]
  clear hst'_eq st'
  have hv' : ValidMemState ctx L B_tot Mlen_br (c1, rs1, mem1) := by
    have h := runGroupFn_valid hok_g hv hK_le_Btot0
    rw [hgrp_eq] at h; exact h
  refine ⟨hv', ?_⟩
  let r0 := arrayBits (st.2.2.map encode) ++ (arrayBits (st.2.1.map encode) ++ s)
  let r1 := arrayBits (mem1.map encode) ++ (arrayBits (rs1.map encode) ++ s)
  -- Machine execution of the 3 parts of `sigmaBodyProg`:
  have hp1 := Classical.choose_spec (Classical.choose_spec (P_spaceRuns_tight P_sigPrepGrp)) ⟨(((q, εIdx, st.1), j), k), hj⟩ r0 u
  have hp2 := unpairTag_space saveT (encode (grc, st.1)) r0 u
  have hp3 := stash_space saveT ((encode (grc, st.1)).bits ++ r0) u
  have hPre := TwoZoneProg.liftR_runs (inner := innerMachine) (l := io [] []) (L₀ := bLNode n)
    (seq_space hp1 (seq_space hp2 hp3))
  rw [hgrp_eq] at hGrp
  clear hgrp_eq
  have hq1 := restore_space saveT ((encode c1).bits ++ r1) u
  have hq2 := pairTag_space saveT (encode c1) r1 u
  have hq3 := Classical.choose_spec (Classical.choose_spec (P_spaceRuns_tight P_sigPostGrp))
    (((X_query q, εIdx), (j, k + 1)), c1) r1 u
  have hPost := TwoZoneProg.liftR_runs (inner := innerMachine) (l := io [] []) (L₀ := bLNode n)
    (seq_space hq1 (seq_space hq2 hq3))
  have hComb := TwoZoneProg.seq_runs hPre (TwoZoneProg.seq_runs hGrp hPost)
  -- Shared width & asymptotic bounds:
  have hidx := qIdx_bounds D
  have hBtot_le_Mden : B_tot ≤ seriesMemLen (queryS D - 1) L (3 ^ (queryS D - 1)) := queryBTot_le_Mden D
  have hL_ov : (L : ℝ) ≤ overhead 386 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := queryL_le_overhead hn900
  have hMlen_br_ov : (Mlen_br : ℝ) ≤ overhead 440 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 :=
    (by exact_mod_cast hMlen_le_Btot.trans hBtot_le_Mden : _ ≤ _).trans (seriesMemLen_le_overhead hn900)
  have hArrW_p := qArrW_bound D 0 L (zero_le_ov50 n)
    (hL_ov.trans (mul_le_mul_of_nonneg_right (overhead_mono (by norm_num)) (sq_nonneg _)))
  have hMemW_br_p := (qArrW_bound D 0 Mlen_br (zero_le_ov50 n)
    (hMlen_br_ov.trans (mul_le_mul_of_nonneg_right (overhead_mono (by norm_num)) (sq_nonneg _)))).2
  simp only [zero_add, pow_one] at hArrW_p hMemW_br_p
  have hctx_p := qCtx_w_bound D 0 (zero_le_ov50 n)
  simp only [zero_add, pow_one] at hctx_p
  have hDu_p_ov : (D_unit ctx B_tot : ℝ) ≤ overhead 120 n :=
    (by exact_mod_cast D_unit_mono (ctx := ctx) ((le_max_left B_tot _).trans (le_max_left _ _)) : _ ≤ _).trans hctx_p.1
  have hDu_w_ov : (D_unit ctx_w (max B_tot B_nd) : ℝ) ≤ overhead 120 n := by
    have hq_eq : grc.p ^ grc.m = D.val.val.q := Primary.oddInput_q D.val.val
    have hN_le_q : grc.N ≤ D.val.val.q := by omega
    have hle : max B_tot B_nd ≤ max (max B_tot (seriesMemLen (queryS D - 1) L (3 ^ (queryS D - 1))))
        (max D.val.val.q (max (Primary.projected D.val.val).1.presentation.p ((Primary.projected D.val.val).1.presentation.p ^ grc.e_w))) :=
      max_le ((le_max_left _ _).trans (le_max_left _ _))
        (max_le (hN_le_q.trans ((le_max_left _ _).trans (le_max_right _ _)))
          (max_le ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
            ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
    exact (by exact_mod_cast D_unit_mono (ctx := ctx_w) hle : _ ≤ _).trans (qCtx_w_bound D grc.e_w hew_ov).1
  have hgrc_ov : ((encode grc).width : ℝ) ≤ overhead C_gW n :=
    (Classical.choose_spec buildGroupRunCtx_width_le_overhead).2 q j k hj hk
  have hWb_ov : (W_base : ℝ) ≤ overhead (qCw0 + 15) n := by
    have h1 : ((encode grc).width : ℝ) ≤ overhead qCw0 n := hgrc_ov.trans (overhead_mono C_gW_le_qCw0)
    have h2 : (D_unit ctx_w (max B_tot B_nd) : ℝ) ≤ overhead qCw0 n := hDu_w_ov.trans (overhead_mono (by linarith only [qCw0_ge_200]))
    have h3 : (bWNode n : ℝ) ≤ overhead qCw0 n :=
      (Nat.floor_le (overhead_pos _ _).le).trans (overhead_mono innerCW_le_qCw0)
    have h8 : (8 : ℝ) ≤ overhead 15 n := (nat_const_le_overhead hn4 (k := 8) (by decide)).trans (overhead_mono (by norm_num))
    have h1_w0 : (1 : ℝ) ≤ overhead qCw0 n := one_le_overhead qCw0_nonneg
    dsimp only [W_base]; push_cast
    calc _ ≤ 8 * overhead qCw0 n := by linarith only [h1, h2, h3, h1_w0]
      _ ≤ overhead 15 n * overhead qCw0 n := mul_le_mul_of_nonneg_right h8 (overhead_pos _ _).le
      _ = overhead (qCw0 + 15) n := by rw [overhead_mul]; ring_nf
  have hP_gp : ((C_gp * (W_base + 2) ^ k_gp : ℕ) : ℝ) ≤ overhead qCpoly n :=
    qPoly_le hn900 C_gp_le_qCConst hWb_ov k_gp_le_qKMax
  have hsave_ov : (saveT.width : ℝ) ≤ overhead 20 n := by
    have hw : saveT.width = ((X_query q).width + (encode εIdx).width + 1) + ((encode j).width + (encode (k + 1)).width + 1) + 1 := rfl
    have h1 : (1 : ℝ) ≤ overhead 12 n := one_le_overhead (by norm_num)
    have h8 : (8 : ℝ) ≤ overhead 8 n := (nat_const_le_overhead hn4 (k := 8) (by decide)).trans (overhead_mono (by norm_num))
    rw [hw]; push_cast
    calc _ ≤ 8 * overhead 12 n := by linarith only [X_query_width_le_overhead q, hidx.1 εIdx hε.le, hidx.2.1 j hj.le, hidx.2.2.2 j hj (k + 1) hk, h1]
      _ ≤ overhead 8 n * overhead 12 n := mul_le_mul_of_nonneg_right h8 (overhead_pos _ _).le
      _ = overhead 20 n := by rw [overhead_mul]; norm_num
  have hc0_ov : ((encode st.1).width : ℝ) ≤ overhead 120 n :=
    (by exact_mod_cast (width_encode_ctrl_le hv.1.1).trans (ctrlWidth_le_dunit ctx B_tot) : _ ≤ _).trans hDu_p_ov
  have hc1_ov : ((encode c1).width : ℝ) ≤ overhead 120 n :=
    (by exact_mod_cast (width_encode_ctrl_le hv'.1.1).trans (ctrlWidth_le_dunit ctx B_tot) : _ ≤ _).trans hDu_p_ov
  have hsig_ov : ((X_sig ⟨(((q, εIdx, st.1), j), k), hj⟩).width : ℝ) ≤ overhead 135 n := by
    have hw : (X_sig ⟨(((q, εIdx, st.1), j), k), hj⟩).width =
        (((X_query q).width + ((encode εIdx).width + (encode st.1).width + 1) + 1) + (encode j).width + 1) + (encode k).width + 1 := rfl
    have h12 : overhead 12 n ≤ overhead 120 n := overhead_mono (by norm_num)
    have h1 : (1 : ℝ) ≤ overhead 120 n := one_le_overhead (by norm_num)
    have h10 : (10 : ℝ) ≤ overhead 15 n := (nat_const_le_overhead hn4 (k := 10) (by decide)).trans (overhead_mono (by norm_num))
    rw [hw]; push_cast
    calc _ ≤ 10 * overhead 120 n := by linarith only [X_query_width_le_overhead q, hidx.1 εIdx hε.le, hidx.2.1 j hj.le, hidx.2.2.2 j hj k hk.le, hc0_ov, h12, h1]
      _ ≤ overhead 15 n * overhead 120 n := mul_le_mul_of_nonneg_right h10 (overhead_pos _ _).le
      _ = overhead 135 n := by rw [overhead_mul]; norm_num
  have hpost_ov : ((encode (((X_query q, εIdx), (j, k + 1)), c1)).width : ℝ) ≤ overhead 135 n := by
    have hw : (encode (((X_query q, εIdx), (j, k + 1)), c1)).width = saveT.width + (encode c1).width + 1 := rfl
    have h20 : overhead 20 n ≤ overhead 120 n := overhead_mono (by norm_num)
    have h1 : (1 : ℝ) ≤ overhead 120 n := one_le_overhead (by norm_num)
    have h3 : (3 : ℝ) ≤ overhead 15 n := (nat_const_le_overhead hn4 (k := 3) (by decide)).trans (overhead_mono (by norm_num))
    rw [hw]; push_cast
    calc _ ≤ 3 * overhead 120 n := by linarith only [hsave_ov, hc1_ov, h20, h1]
      _ ≤ overhead 15 n * overhead 120 n := mul_le_mul_of_nonneg_right h3 (overhead_pos _ _).le
      _ = overhead 135 n := by rw [overhead_mul]; norm_num
  have hp_pg : (((X_sig ⟨(((q, εIdx, st.1), j), k), hj⟩).width + 2 : ℕ) ^ k_pg : ℝ) ≤ overhead qCpoly n := by
    have h := qPoly_le (C_c := 1) (e := k_pg) hn900 one_le_qCConst (hsig_ov.trans (overhead_mono (by linarith only [qCw0_ge_200]))) k_pg_le_qKMax
    simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using h
  have hp_po : (((encode (((X_query q, εIdx), (j, k + 1)), c1)).width + 2 : ℕ) ^ k_po : ℝ) ≤ overhead qCpoly n := by
    have h := qPoly_le (C_c := 1) (e := k_po) hn900 one_le_qCConst (hpost_ov.trans (overhead_mono (by linarith only [qCw0_ge_200]))) k_po_le_qKMax
    simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using h
  have h135_p : overhead 135 n ≤ overhead qCpoly n := overhead_mono (by linarith only [qCpoly_ge_900])
  have h2σ_ov : ((2 ^ grc.gd.σCodes.length : ℕ) : ℝ) ≤ overhead 4 n := by
    have hlen : grc.gd.σCodes.length ≤ SqrtTwelveRate.d n := by
      have hG_eq := buildGroupData_toSpec_eq D q.val.2 hj k
      have h1 : grc.gd.σCodes.length = grc.gd.toSpec.σ.length := (List.length_map _).symm
      rw [h1, show grc.gd = buildGroupData D q.val.2 j k from rfl, hG_eq]
      have hkey : ∀ (d' g' A' Y' : ℕ) (hd : d' = SqrtTwelveRate.d n) (hg : g' = SqrtTwelveRate.g n)
          (hA : A' = SqrtTwelveRate.A n) (hY : Y' = SqrtTwelveRate.Y n)
          (hj' : j < (EllipticNetSphere.oddSteps Y' d' 0 (Primary.projected D.val.val).2).length),
          (sphereGroupSpec d' g' A' Y' (Primary.projected D.val.val).2 q.val.2.2.1 q.val.2.2.2.2.toNat
            (outerKDeg n) (outerVTop n) ⟨j, hj'⟩
            (List.ofFn (decodeSectorFn g' ((EllipticNetSphere.oddSteps Y' d' 0 (Primary.projected D.val.val).2)[j].2 + 1) k))).σ.length ≤
          SqrtTwelveRate.d n := by
        rintro _ _ _ _ rfl rfl rfl rfl hj'
        exact (sphereGroupSpec_bounds (n := n) hn4 (aComp_eq n ▸ q.property.1) (M := (Primary.projected D.val.val).2)
          (J_sh := q.val.2.2.2.2.toNat) ⟨j, hj'⟩ (decodeSectorFn (SqrtTwelveRate.g n) _ k)).2.1
      exact hkey (dComp n) (gComp n) (AComp n) (YComp n) (dComp_eq hn1) (gComp_eq hn1) (AComp_eq hn1) (YComp_eq hn1) hj
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ((by exact_mod_cast hlen : _ ≤ _).trans (d_le_four_sqrt hn4))
  refine hComb.mono ?_ (by refine max_le le_rfl (max_le le_rfl le_rfl)) ?_ ?_ ?_
  · -- Space `≤ bSTot s u n - 20`
    have hP_sc : overhead qCpoly n ≤ overhead (qCpoly + 1430) n * scan n :=
      (overhead_mono (by linarith only)).trans (le_mul_of_one_le_right (overhead_pos _ _).le hSc1)
    have h1430 : overhead 1430 n * scan n ≤ overhead (qCpoly + 1430) n * scan n := ov_1430_le_add n
    have h100 : 100 * (overhead (qCpoly + 1430) n * scan n) ≤ overhead (qCpoly + 2000) n * scan n := by
      have h := (nat_const_le_overhead hn4 (k := 100) (by decide)).trans (overhead_mono (by norm_num : (5 : ℝ) ≤ 570))
      calc _ ≤ overhead 570 n * (overhead (qCpoly + 1430) n * scan n) := mul_le_mul_of_nonneg_right h (mul_nonneg (overhead_pos _ _).le (scan_nonneg n))
        _ = overhead (qCpoly + 2000) n * scan n := by rw [← mul_assoc, overhead_mul]; ring_nf
    have hmax_r : ∀ x y : ℕ, (x : ℝ) + (20 : ℕ) ≤ ((s.length + u.length : ℕ) : ℝ) + overhead (qCpoly + 2000) n * scan n →
        (y : ℝ) + (20 : ℕ) ≤ ((s.length + u.length : ℕ) : ℝ) + overhead (qCpoly + 2000) n * scan n →
        ((max x y : ℕ) : ℝ) + (20 : ℕ) ≤ ((s.length + u.length : ℕ) : ℝ) + overhead (qCpoly + 2000) n * scan n := fun x y hx hy => by
      rw [Nat.cast_max, real_max_add]; exact max_le hx hy
    have hAw_w := qArrW_bound D grc.e_w L hew_ov (hL_ov.trans (mul_le_mul_of_nonneg_right (overhead_mono (by norm_num)) (sq_nonneg _)))
    have hMw_w := (qArrW_bound D grc.e_w Mlen_br hew_ov (hMlen_br_ov.trans (mul_le_mul_of_nonneg_right (overhead_mono (by norm_num)) (sq_nonneg _)))).2
    have hNw_w := (qArrW_bound D grc.e_w grc.N hew_ov (hN_ov.trans (mul_le_mul_of_nonneg_right (overhead_mono (by norm_num)) (sq_nonneg _)))).1
    have hArrW_1 : (arrayWidthBound ctx L : ℝ) ≤ overhead 1430 n * scan n := hArrW_p.1
    have hMemW_1 : (memWidthBound ctx Mlen_br : ℝ) ≤ overhead 1430 n * scan n := hMemW_br_p
    have hArrW_gp : (arrayWidthBound (grc.p, grc.fRem) L : ℝ) ≤ overhead (qCpoly + 1430) n * scan n :=
      hArrW_p.1.trans h1430
    have hAw_w1 : (arrayWidthBound ctx_w L : ℝ) ≤ overhead (qCpoly + 1430) n * scan n :=
      hAw_w.1.trans h1430
    have hMw_w1 : (memWidthBound ctx_w Mlen_br : ℝ) ≤ overhead (qCpoly + 1430) n * scan n :=
      hMw_w.trans h1430
    have hNw_w1 : (arrayWidthBound ctx_w grc.N : ℝ) ≤ overhead (qCpoly + 1430) n * scan n :=
      hNw_w.trans h1430
    have hgc_p : ((encode (grc, st.1)).width : ℝ) ≤ 4 * overhead qCpoly n := by
      change (((encode grc).width + (encode st.1).width + 1 : ℕ) : ℝ) ≤ _; push_cast
      have hg_p := hgrc_ov.trans (overhead_mono (C_gW_le_qCw0.trans qCw0_le_qCpoly))
      linarith only [hg_p, hc0_ov.trans ((overhead_mono (by norm_num)).trans h135_p), h1_poly]
    have hr0_m : ((arrayBits (st.2.2.map encode)).length : ℝ) ≤ overhead (qCpoly + 1430) n * scan n :=
      (Nat.cast_le.mpr (arrayBits_mem_length_le hv.2.1 hv.2.2.1)).trans (hMemW_1.trans h1430)
    have hr0_r : ((arrayBits (st.2.1.map encode)).length : ℝ) ≤ overhead (qCpoly + 1430) n * scan n :=
      (Nat.cast_le.mpr (arrayBits_rows_length_le hv.1.2.1 hv.1.2.2)).trans (hArrW_1.trans h1430)
    have hr1_m : ((arrayBits (mem1.map encode)).length : ℝ) ≤ overhead (qCpoly + 1430) n * scan n := by
      have h1 := arrayBits_mem_length_le hv'.2.1 hv'.2.2.1; dsimp only at h1
      exact (Nat.cast_le.mpr h1).trans (hMemW_1.trans h1430)
    have hr1_r : ((arrayBits (rs1.map encode)).length : ℝ) ≤ overhead (qCpoly + 1430) n * scan n := by
      have h2 := arrayBits_rows_length_le hv'.1.2.1 hv'.1.2.2; dsimp only at h2
      exact (Nat.cast_le.mpr h2).trans (hArrW_1.trans h1430)
    have hP_gp' : (C_gp : ℝ) * ((W_base : ℝ) + 2) ^ k_gp ≤ overhead qCpoly n := by
      simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hP_gp
    have hp_pg' : (((X_sig ⟨(((q, εIdx, st.1), j), k), hj⟩).width : ℝ) + 2) ^ k_pg ≤ overhead qCpoly n := by
      simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hp_pg
    have hp_po' : (((encode (((X_query q, εIdx), (j, k + 1)), c1)).width : ℝ) + 2) ^ k_po ≤ overhead qCpoly n := by
      simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hp_po
    apply qS_sub_le
    repeat' (with_reducible apply hmax_r)
    all_goals
      repeat' rw [List.length_append]
      repeat' rw [Tree.bits_length]
      simp only [Nat.cast_add, Nat.cast_max, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      repeat' rw [real_max_add]
      repeat' rw [max_le_iff]
      repeat' apply And.intro
      all_goals linarith only [hsig_ov.trans h135_p, hsave_ov.trans ((overhead_mono (by norm_num)).trans h135_p), hgc_p,
        hc1_ov.trans ((overhead_mono (by norm_num)).trans h135_p), hpost_ov.trans h135_p,
        hp_pg', hp_po', hP_gp', hArrW_gp, hAw_w1, hMw_w1, hNw_w1,
        hr0_m, hr0_r, hr1_m, hr1_r, hP_sc, h100, h1_poly, hSc1,
        Nat.cast_nonneg (α := ℝ) s.length, Nat.cast_nonneg (α := ℝ) u.length]
  · -- Inner space `≤ bS0Tot n`
    simp only [width_io_two, List.length_nil, max_self, Nat.zero_le, max_eq_right, max_eq_left]
    refine max_le (Nat.le_floor ((Nat.floor_le (overhead_pos _ _).le).trans (overhead_mono (by
      linarith only [innerCS0_le_qCw0, qCw0_le_qCpoly]))))
      (Nat.le_floor (hP_gp.trans (overhead_mono (by linarith only))))
  · -- Time `≤ bGSig n`
    apply Nat.le_floor
    have hY1 : (1 : ℝ) ≤ (SqrtTwelveRate.Y n : ℝ) ^ 2 :=
      one_le_pow₀ (by exact_mod_cast Nat.one_le_pow _ _ (by have := EllipticNetSphere.B_ge_five hn1; omega))
    have hN1 : ((grc.N + 1 : ℕ) : ℝ) ≤ overhead 1280 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ overhead 1270 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_overhead (by norm_num)) hY1
      push_cast
      calc _ ≤ 2 * (overhead 1270 n * (SqrtTwelveRate.Y n : ℝ) ^ 2) := by linarith only [hN_ov, h1]
        _ ≤ overhead 10 n * (overhead 1270 n * (SqrtTwelveRate.Y n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (h2_ov.trans (overhead_mono (by norm_num))) (mul_nonneg (overhead_pos 1270 n).le (sq_nonneg _))
        _ = overhead 1280 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by rw [← mul_assoc, overhead_mul]; norm_num
    have hL1 : ((L + 1 : ℕ) : ℝ) ≤ overhead 1280 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ overhead 386 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_overhead (by norm_num)) hY1
      push_cast
      calc _ ≤ 2 * (overhead 386 n * (SqrtTwelveRate.Y n : ℝ) ^ 2) := by linarith only [hL_ov, h1]
        _ ≤ overhead 10 n * (overhead 386 n * (SqrtTwelveRate.Y n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (h2_ov.trans (overhead_mono (by norm_num))) (mul_nonneg (overhead_pos 386 n).le (sq_nonneg _))
        _ = overhead 396 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by rw [← mul_assoc, overhead_mul]; norm_num
        _ ≤ overhead 1280 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (overhead_mono (by norm_num)) (sq_nonneg _)
    have hSum : ((Mlen_br + L + grc.N + 1 : ℕ) : ℝ) ≤ overhead 1290 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
      have hM1280 : (Mlen_br : ℝ) ≤ overhead 1280 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 :=
        hMlen_br_ov.trans (mul_le_mul_of_nonneg_right (overhead_mono (by norm_num)) (sq_nonneg _))
      have h3 : (3 : ℝ) ≤ overhead 10 n := (nat_const_le_overhead hn4 (k := 3) (by decide)).trans (overhead_mono (by norm_num))
      push_cast at hL1 hN1 ⊢
      calc _ ≤ 3 * (overhead 1280 n * (SqrtTwelveRate.Y n : ℝ) ^ 2) := by linarith only [hM1280, hL1, hN1]
        _ ≤ overhead 10 n * (overhead 1280 n * (SqrtTwelveRate.Y n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right h3 (mul_nonneg (overhead_pos 1280 n).le (sq_nonneg _))
        _ = overhead 1290 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by rw [← mul_assoc, overhead_mul]; norm_num
    have hGrp_time :
        ((C_gp * ((Mlen_br + L + grc.N + 1) * (L + 1) ^ 2 * (grc.N + 1) + (grc.N + 1) ^ 3 +
          (L + 1) * (Mlen_br + grc.N + L + 1)) * (2 ^ grc.gd.σCodes.length + 1) * (W_base + 2) ^ k_gp : ℕ) : ℝ) ≤
        overhead (qCpoly + 5500) n * outerOps n := by
      have ht1 : (((Mlen_br + L + grc.N + 1) * (L + 1) ^ 2 * (grc.N + 1) : ℕ) : ℝ) ≤ overhead 5130 n * outerOps n := by
        unfold outerOps; push_cast
        have hL2 : ((L : ℝ) + 1) ^ 2 ≤ overhead 2560 n * (SqrtTwelveRate.Y n : ℝ) ^ 4 := by
          have hL1' : (L : ℝ) + 1 ≤ overhead 1280 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by push_cast at hL1; exact hL1
          calc _ ≤ (overhead 1280 n * (SqrtTwelveRate.Y n : ℝ) ^ 2) ^ 2 :=
                pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) zero_le_one) hL1' 2
            _ = overhead 2560 n * (SqrtTwelveRate.Y n : ℝ) ^ 4 := by rw [mul_pow, overhead_pow]; ring_nf
        have hSum' : (Mlen_br : ℝ) + (L : ℝ) + (grc.N : ℝ) + 1 ≤ overhead 1290 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
          push_cast at hSum; exact hSum
        have hN1' : (grc.N : ℝ) + 1 ≤ overhead 1280 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
          push_cast at hN1; exact hN1
        refine (mul_le_mul (mul_le_mul hSum' hL2 (sq_nonneg _) (mul_nonneg (overhead_pos 1290 n).le (sq_nonneg _)))
          hN1' (add_nonneg (Nat.cast_nonneg _) zero_le_one)
          (mul_nonneg (mul_nonneg (overhead_pos 1290 n).le (sq_nonneg _))
            (mul_nonneg (overhead_pos 2560 n).le (pow_nonneg (Nat.cast_nonneg _) 4)))).trans_eq ?_
        have h1 := overhead_mul 1290 2560 n; have h2 := overhead_mul (1290 + 2560) 1280 n
        norm_num at h1 h2; rw [← h2, ← h1]; ring
      have hY6_8 : (SqrtTwelveRate.Y n : ℝ) ^ 6 ≤ outerOps n := Y_pow_le_outerOps hn4 (by decide)
      have hY4_8 : (SqrtTwelveRate.Y n : ℝ) ^ 4 ≤ outerOps n := Y_pow_le_outerOps hn4 (by decide)
      have ht2 : (((grc.N + 1) ^ 3 : ℕ) : ℝ) ≤ overhead 5130 n * outerOps n := by
        rw [Nat.cast_pow]
        calc _ ≤ (overhead 1280 n * (SqrtTwelveRate.Y n : ℝ) ^ 2) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hN1 3
          _ = overhead 3840 n * (SqrtTwelveRate.Y n : ℝ) ^ 6 := by rw [mul_pow, overhead_pow]; ring_nf
          _ ≤ overhead 5130 n * outerOps n := mul_le_mul (overhead_mono (by norm_num)) hY6_8 (pow_nonneg (Nat.cast_nonneg _) 6) (overhead_pos _ _).le
      have ht3 : (((L + 1) * (Mlen_br + grc.N + L + 1) : ℕ) : ℝ) ≤ overhead 5130 n * outerOps n := by
        rw [show Mlen_br + grc.N + L + 1 = Mlen_br + L + grc.N + 1 by omega, Nat.cast_mul]
        calc _ ≤ (overhead 1280 n * (SqrtTwelveRate.Y n : ℝ) ^ 2) * (overhead 1290 n * (SqrtTwelveRate.Y n : ℝ) ^ 2) :=
              mul_le_mul hL1 hSum (Nat.cast_nonneg _) (mul_nonneg (overhead_pos 1280 n).le (sq_nonneg _))
          _ = overhead 2570 n * (SqrtTwelveRate.Y n : ℝ) ^ 4 := by have := overhead_mul 1280 1290 n; norm_num at this; rw [← this]; ring
          _ ≤ overhead 5130 n * outerOps n := mul_le_mul (overhead_mono (by norm_num)) hY4_8 (pow_nonneg (Nat.cast_nonneg _) 4) (overhead_pos _ _).le
      have hfac : (((Mlen_br + L + grc.N + 1) * (L + 1) ^ 2 * (grc.N + 1) + (grc.N + 1) ^ 3 +
          (L + 1) * (Mlen_br + grc.N + L + 1) : ℕ) : ℝ) ≤ overhead 5200 n * outerOps n := by
        have h3 : (3 : ℝ) ≤ overhead 70 n := (nat_const_le_overhead hn4 (k := 3) (by decide)).trans (overhead_mono (by norm_num))
        push_cast at ht1 ht2 ht3 ⊢
        calc _ ≤ 3 * (overhead 5130 n * outerOps n) := by linarith only [ht1, ht2, ht3]
          _ ≤ overhead 70 n * (overhead 5130 n * outerOps n) := mul_le_mul_of_nonneg_right h3 (mul_nonneg (overhead_pos _ _).le (outerOps_nonneg n))
          _ = overhead 5200 n * outerOps n := by rw [← mul_assoc, overhead_mul]; norm_num
      have h2σ1 : ((2 ^ grc.gd.σCodes.length + 1 : ℕ) : ℝ) ≤ overhead 10 n := by
        have h1 : (1 : ℝ) ≤ overhead 4 n := one_le_overhead (by norm_num)
        have h2σ' : (2 : ℝ) ^ grc.gd.σCodes.length ≤ overhead 4 n := by simpa using h2σ_ov
        push_cast
        calc _ ≤ 2 * overhead 4 n := by linarith only [h2σ', h1]
          _ ≤ overhead 6 n * overhead 4 n := mul_le_mul_of_nonneg_right (h2_ov.trans (overhead_mono (by norm_num))) (overhead_pos _ _).le
          _ = overhead 10 n := by rw [overhead_mul]; norm_num
      have hre : C_gp * ((Mlen_br + L + grc.N + 1) * (L + 1) ^ 2 * (grc.N + 1) + (grc.N + 1) ^ 3 +
          (L + 1) * (Mlen_br + grc.N + L + 1)) * (2 ^ grc.gd.σCodes.length + 1) * (W_base + 2) ^ k_gp =
          ((Mlen_br + L + grc.N + 1) * (L + 1) ^ 2 * (grc.N + 1) + (grc.N + 1) ^ 3 +
            (L + 1) * (Mlen_br + grc.N + L + 1)) * (2 ^ grc.gd.σCodes.length + 1) * (C_gp * (W_base + 2) ^ k_gp) := by ring
      rw [hre, Nat.cast_mul, Nat.cast_mul]
      calc _ ≤ (overhead 5200 n * outerOps n) * overhead 10 n * overhead qCpoly n :=
            mul_le_mul (mul_le_mul hfac h2σ1 (Nat.cast_nonneg _) (mul_nonneg (overhead_pos 5200 n).le (outerOps_nonneg n)))
              hP_gp (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (overhead_pos 5200 n).le (outerOps_nonneg n)) (overhead_pos 10 n).le)
        _ = (overhead qCpoly n * (overhead 5200 n * overhead 10 n)) * outerOps n := by ring
        _ ≤ overhead (qCpoly + 5500) n * outerOps n := by
            rw [overhead_mul, overhead_mul]; exact mul_le_mul_of_nonneg_right (overhead_mono (by norm_num)) (outerOps_nonneg n)
    have hP_oo : overhead qCpoly n ≤ overhead (qCpoly + 5500) n * outerOps n :=
      (overhead_mono (by linarith only)).trans (le_mul_of_one_le_right (overhead_pos _ _).le hOO1)
    have h100 : 100 * (overhead (qCpoly + 5500) n * outerOps n) ≤ overhead (2 * qCpoly + 6000) n * outerOps n := by
      have h := (nat_const_le_overhead hn4 (k := 100) (by decide)).trans (overhead_mono (by linarith only [qCpoly_nonneg] : (5 : ℝ) ≤ qCpoly + 500))
      calc _ ≤ overhead (qCpoly + 500) n * (overhead (qCpoly + 5500) n * outerOps n) :=
            mul_le_mul_of_nonneg_right h (mul_nonneg (overhead_pos _ _).le (outerOps_nonneg n))
        _ = overhead (2 * qCpoly + 6000) n * outerOps n := by rw [← mul_assoc, overhead_mul]; ring_nf
    have hGrp_time' : (C_gp : ℝ) * (((Mlen_br : ℝ) + (L : ℝ) + (grc.N : ℝ) + 1) * ((L : ℝ) + 1) ^ 2 * ((grc.N : ℝ) + 1) +
        ((grc.N : ℝ) + 1) ^ 3 + ((L : ℝ) + 1) * ((Mlen_br : ℝ) + (grc.N : ℝ) + (L : ℝ) + 1)) *
        ((2 : ℝ) ^ grc.gd.σCodes.length + 1) * ((W_base : ℝ) + 2) ^ k_gp ≤ overhead (qCpoly + 5500) n * outerOps n := by
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using hGrp_time
    have hp_pg' : (((X_sig ⟨(((q, εIdx, st.1), j), k), hj⟩).width : ℝ) + 2) ^ k_pg ≤ overhead qCpoly n := by
      simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hp_pg
    have hp_po' : (((encode (((X_query q, εIdx), (j, k + 1)), c1)).width : ℝ) + 2) ^ k_po ≤ overhead qCpoly n := by
      simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hp_po
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
    linarith only [hGrp_time', hsave_ov.trans ((overhead_mono (by norm_num)).trans h135_p), hp_pg', hp_po', hP_oo, h100, h1_poly, hOO1]
  · -- Inner calls `≤ bNSig n`
    simp only [zero_add, add_zero]
    apply Nat.le_floor
    rw [Nat.cast_mul]; unfold nodes
    calc (grc.N : ℝ) * ((2 ^ grc.gd.σCodes.length : ℕ) : ℝ)
        ≤ (overhead 1270 n * (SqrtTwelveRate.Y n : ℝ) ^ 2) * overhead 4 n :=
          mul_le_mul hN_ov h2σ_ov (Nat.cast_nonneg _) (mul_nonneg (overhead_pos 1270 n).le (sq_nonneg _))
      _ = (overhead 1270 n * overhead 4 n) * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by ring
      _ = overhead 1274 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by rw [overhead_mul]; norm_num
      _ ≤ overhead 1280 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (overhead_mono (by norm_num)) (sq_nonneg _)

set_option maxHeartbeats 800000 in
/-- Single `j` body execution (`jBodyProg`) over `k = 0 .. querySigmaCount D j - 1`. -/
private lemma jBody_runs (q : QueryInput) (εIdx j : ℕ)
    (hε : εIdx < 2 ^ queryS q.val.1) (hj : j < (queryOddSteps q.val.1).length)
    (st : MemState) (s u : Word)
    (hv : ValidMemState (queryCtx q.val.1) (queryL q.val.1) (queryBTot q.val.1) (queryMlenBr q.val.1) st) :
    let D := q.val.1
    let n := ECIdentity.Rate.bits D.val.val.q
    let st' := (runJStepFn q (j, st)).2
    ValidMemState (queryCtx D) (queryL D) (queryBTot D) (queryMlenBr D) st' ∧
    jBodyProg.Runs (bSTot s u n - 12) (bLNode n) (bS0Tot n)
      (io ((X_j ((q, εIdx, st.1), j)).bits ++
        (arrayBits (st.2.2.map encode) ++ (arrayBits (st.2.1.map encode) ++ s))) u) (io [] [])
      (io ((X_j ((q, εIdx, st'.1), j + 1)).bits ++
        (arrayBits (st'.2.2.map encode) ++ (arrayBits (st'.2.1.map encode) ++ s))) u) (io [] [])
      (bGJ n) (bNJ n) := by
  intro D n st'
  set ctx := queryCtx D; set L := queryL D; set Mlen_br := queryMlenBr D; set B_tot := queryBTot D
  have hn900 : 900 ≤ n := (outerQ0_spec D.val.property).2.1
  have hn4 : 4 ≤ n := by omega
  have hscales := rate_scales_ge_one hn4
  have hOO1 := hscales.1; have hSc1 := hscales.2.1
  have h1_poly : (1 : ℝ) ≤ overhead qCpoly n := one_le_overhead qCpoly_nonneg
  obtain ⟨_, hMlen_le_Btot, hL_le_Btot, _, _⟩ := qParams_valid D
  have hBtot_le_Mden : B_tot ≤ seriesMemLen (queryS D - 1) L (3 ^ (queryS D - 1)) := queryBTot_le_Mden D
  have hL_ov : (L : ℝ) ≤ overhead 386 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := queryL_le_overhead hn900
  have hMlen_br_ov : (Mlen_br : ℝ) ≤ overhead 440 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 :=
    (by exact_mod_cast hMlen_le_Btot.trans hBtot_le_Mden : _ ≤ _).trans (seriesMemLen_le_overhead hn900)
  have hArrW_p := qArrW_bound D 0 L (zero_le_ov50 n)
    (hL_ov.trans (mul_le_mul_of_nonneg_right (overhead_mono (by norm_num)) (sq_nonneg _)))
  have hMemW_br_p := (qArrW_bound D 0 Mlen_br (zero_le_ov50 n)
    (hMlen_br_ov.trans (mul_le_mul_of_nonneg_right (overhead_mono (by norm_num)) (sq_nonneg _)))).2
  have hctx_p := qCtx_w_bound D 0 (zero_le_ov50 n)
  simp only [zero_add, pow_one] at hArrW_p hMemW_br_p hctx_p
  have hArrW_1 : (arrayWidthBound ctx L : ℝ) ≤ overhead 1430 n * scan n := hArrW_p.1
  have hMemW_1 : (memWidthBound ctx Mlen_br : ℝ) ≤ overhead 1430 n * scan n := hMemW_br_p
  have hDu_p_ov : (D_unit ctx B_tot : ℝ) ≤ overhead 120 n :=
    (by exact_mod_cast D_unit_mono (ctx := ctx) ((le_max_left B_tot _).trans (le_max_left _ _)) : _ ≤ _).trans hctx_p.1
  have hidx := qIdx_bounds D
  let sigAt : ℕ → ℕ × MemState := fun k => (runSigmaStepFn q j)^[k] (0, st)
  have hsig_inv : ∀ k ≤ querySigmaCount D j, (sigAt k).1 = k ∧ ValidMemState ctx L B_tot Mlen_br (sigAt k).2 := by
    intro k hk; induction k with
    | zero => exact ⟨rfl, hv⟩
    | succ k ihk =>
      obtain ⟨hk1, hvk⟩ := ihk (by omega)
      rw [show sigAt (k + 1) = runSigmaStepFn q j (sigAt k) from Function.iterate_succ_apply' _ _ _]
      rcases hsk : sigAt k with ⟨k', stk⟩
      rw [hsk] at hk1 hvk; dsimp only at hk1; subst k'
      exact ⟨rfl, (sigmaBody_runs q εIdx j k hε hj (Nat.lt_of_succ_le hk) stk s u hvk).1⟩
  have hst'_eq : st' = (sigAt (querySigmaCount D j)).2 := rfl
  rw [hst'_eq]
  clear hst'_eq st'
  refine ⟨(hsig_inv (querySigmaCount D j) le_rfl).2, ?_⟩
  let sigHdr : ℕ → Tree := fun k => X_sig ⟨(((q, εIdx, (sigAt k).2.1), j), k), hj⟩
  let sigRest : ℕ → Word := fun k => arrayBits ((sigAt k).2.2.2.map encode) ++ (arrayBits ((sigAt k).2.2.1.map encode) ++ s)
  have hsig_w : ∀ k ≤ querySigmaCount D j, ((sigHdr k).width : ℝ) ≤ overhead 135 n := fun k hk => by
    have hvk := (hsig_inv k hk).2
    have hc_ov : ((encode (sigAt k).2.1).width : ℝ) ≤ overhead 120 n :=
      (by exact_mod_cast (width_encode_ctrl_le hvk.1.1).trans (ctrlWidth_le_dunit ctx B_tot) : _ ≤ _).trans hDu_p_ov
    have hw : (sigHdr k).width = (((X_query q).width + ((encode εIdx).width + (encode (sigAt k).2.1).width + 1) + 1) + (encode j).width + 1) + (encode k).width + 1 := rfl
    have h12 : overhead 12 n ≤ overhead 120 n := overhead_mono (by norm_num)
    have h1 : (1 : ℝ) ≤ overhead 120 n := one_le_overhead (by norm_num)
    have h10 : (10 : ℝ) ≤ overhead 15 n := (nat_const_le_overhead hn4 (k := 10) (by decide)).trans (overhead_mono (by norm_num))
    rw [hw]; push_cast
    calc _ ≤ 10 * overhead 120 n := by linarith only [X_query_width_le_overhead q, hidx.1 εIdx hε.le, hidx.2.1 j hj.le, hidx.2.2.2 j hj k hk, hc_ov, h12, h1]
      _ ≤ overhead 15 n * overhead 120 n := mul_le_mul_of_nonneg_right h10 (overhead_pos _ _).le
      _ = overhead 135 n := by rw [overhead_mul]; norm_num
  have hP_sc : overhead qCpoly n ≤ overhead (qCpoly + 1430) n * scan n :=
    (overhead_mono (by linarith only)).trans (le_mul_of_one_le_right (overhead_pos _ _).le hSc1)
  have h1430 : overhead 1430 n * scan n ≤ overhead (qCpoly + 1430) n * scan n := ov_1430_le_add n
  have h100_sc : 100 * (overhead (qCpoly + 1430) n * scan n) ≤ overhead (qCpoly + 2000) n * scan n := by
    have h := (nat_const_le_overhead hn4 (k := 100) (by decide)).trans (overhead_mono (by norm_num : (5 : ℝ) ≤ 570))
    calc _ ≤ overhead 570 n * (overhead (qCpoly + 1430) n * scan n) := mul_le_mul_of_nonneg_right h (mul_nonneg (overhead_pos _ _).le (scan_nonneg n))
      _ = overhead (qCpoly + 2000) n * scan n := by rw [← mul_assoc, overhead_mul]; ring_nf
  have h135_p : overhead 135 n ≤ overhead qCpoly n := overhead_mono (by linarith only [qCpoly_ge_900])
  have hsig_cond : ∀ k ≤ querySigmaCount D j,
      SpaceRuns sigCondM (io ((sigHdr k).bits ++ sigRest k) u)
        (io ((Tree.pair (encode (decide (k < querySigmaCount D j))) (sigHdr k)).bits ++ sigRest k) u)
        (bPPoly n) (bSTot s u n - 20) := fun k hk => by
    have hraw := Classical.choose_spec (Classical.choose_spec (P_spaceRuns_tight P_sigCond)) ⟨(((q, εIdx, (sigAt k).2.1), j), k), hj⟩ (sigRest k) u
    have hw := hsig_w k hk
    have hp := qPoly_le (C_c := 1) (e := k_sc) hn900 one_le_qCConst (hw.trans (overhead_mono (by linarith only [qCw0_ge_200]))) k_sc_le_qKMax
    simp only [one_mul] at hp
    have hp' : (((X_sig ⟨(((q, εIdx, (sigAt k).2.1), j), k), hj⟩).width : ℝ) + 2) ^ k_sc ≤ overhead qCpoly n := by
      simpa [sigHdr, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hp
    have hw' : ((X_sig ⟨(((q, εIdx, (sigAt k).2.1), j), k), hj⟩).width : ℝ) ≤ overhead qCpoly n :=
      hw.trans h135_p
    have hvk := (hsig_inv k hk).2
    have hrl : ((sigRest k).length : ℝ) ≤ (memWidthBound ctx Mlen_br : ℝ) + (arrayWidthBound ctx L : ℝ) + (s.length : ℝ) := by
      have h1 := arrayBits_mem_length_le hvk.2.1 hvk.2.2.1; have h2 := arrayBits_rows_length_le hvk.1.2.1 hvk.1.2.2
      simp only [sigRest, List.length_append]; exact_mod_cast (show _ ≤ _ by omega)
    refine hraw.mono (Nat.le_floor hp) (qS_sub_le ?_)
    push_cast
    simp only [real_max_add, max_le_iff]
    repeat' apply And.intro
    all_goals linarith only [hrl, hArrW_1, hMemW_1, hp', hw', hP_sc, h1430, h100_sc, h1_poly, hSc1,
      Nat.cast_nonneg (α := ℝ) s.length, Nat.cast_nonneg (α := ℝ) u.length]
  have hWhile := ctrlWhileTZ_runs_rest sigCondM sigmaBodyProg sigHdr sigRest
    (fun k => decide (k < querySigmaCount D j)) u
    (querySigmaCount D j) (bPPoly n) (bSTot s u n - 20) (bGSig n) (bNSig n) (bSTot s u n - 20) (bLNode n) (bS0Tot n)
    (fun k hk => decide_eq_true hk) (decide_eq_false (lt_irrefl _)) hsig_cond
    (fun k hk => by
      have hinv := hsig_inv k hk.le
      have hsucc : (sigAt (k + 1)).2 = (runSigmaStepFn q j (k, (sigAt k).2)).2 := by
        rw [show sigAt (k + 1) = runSigmaStepFn q j (sigAt k) from Function.iterate_succ_apply' _ _ _]
        conv_lhs => rw [show sigAt k = (k, (sigAt k).2) from Prod.ext hinv.1 rfl]
      simpa only [sigHdr, sigRest, hsucc] using (sigmaBody_runs q εIdx j k hε hj hk (sigAt k).2 s u hinv.2).2)
  have hEnt := TwoZoneProg.liftR_runs (inner := innerMachine) (l := io [] []) (L₀ := bLNode n)
    (Classical.choose_spec (Classical.choose_spec (P_spaceRuns_tight P_jEnterSig)) ((q, εIdx, st.1), j) (sigRest 0) u)
  have hNext := TwoZoneProg.liftR_runs (inner := innerMachine) (l := io [] []) (L₀ := bLNode n)
    (Classical.choose_spec (Classical.choose_spec (P_spaceRuns_tight P_jStepNext))
      (((X_query q, (εIdx, (sigAt (querySigmaCount D j)).2.1)), j), querySigmaCount D j)
      (sigRest (querySigmaCount D j)) u)
  have hEnt_out : encode (X_j ((q, εIdx, st.1), j), (0 : ℕ)) = sigHdr 0 := rfl
  have hNext_in : ∀ c : Ctrl, encode (((X_query q, (εIdx, c)), j), querySigmaCount D j) =
      X_sig ⟨(((q, εIdx, c), j), querySigmaCount D j), hj⟩ := fun _ => rfl
  have hNext_out : ∀ c : Ctrl, encode ((X_query q, (εIdx, c)), j + 1) = X_j ((q, εIdx, c), j + 1) := fun _ => rfl
  rw [hEnt_out] at hEnt
  rw [hNext_in, hNext_out] at hNext
  have hJComb := TwoZoneProg.seq_runs hEnt (TwoZoneProg.seq_runs hWhile hNext)
  have hRest0 : sigRest 0 = arrayBits (st.2.2.map encode) ++ (arrayBits (st.2.1.map encode) ++ s) := rfl
  have hRestF : sigRest (querySigmaCount D j) =
      arrayBits ((sigAt (querySigmaCount D j)).2.2.2.map encode) ++
      (arrayBits ((sigAt (querySigmaCount D j)).2.2.1.map encode) ++ s) := rfl
  rw [hRest0, hRestF] at hJComb
  have hj0_ov : ((X_j ((q, εIdx, st.1), j)).width : ℝ) ≤ overhead 135 n :=
    (by exact_mod_cast (show (X_j ((q, εIdx, st.1), j)).width ≤ (sigHdr 0).width by
      change (X_j ((q, εIdx, st.1), j)).width ≤ (X_j ((q, εIdx, st.1), j)).width + (encode (0 : ℕ)).width + 1; omega) : _ ≤ _).trans (hsig_w 0 (Nat.zero_le _))
  have hp_e : (((X_j ((q, εIdx, st.1), j)).width + 2 : ℕ) ^ k_es : ℝ) ≤ overhead qCpoly n := by
    have h := qPoly_le (C_c := 1) (e := k_es) hn900 one_le_qCConst (hj0_ov.trans (overhead_mono (by linarith only [qCw0_ge_200]))) k_es_le_qKMax
    simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using h
  have hp_n : (((X_sig ⟨(((q, εIdx, (sigAt (querySigmaCount D j)).2.1), j), querySigmaCount D j), hj⟩).width + 2 : ℕ) ^ k_jn : ℝ) ≤ overhead qCpoly n := by
    have h := qPoly_le (C_c := 1) (e := k_jn) hn900 one_le_qCConst ((hsig_w (querySigmaCount D j) le_rfl).trans (overhead_mono (by linarith only [qCw0_ge_200]))) k_jn_le_qKMax
    simpa [sigHdr, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using h
  have hp_e' : (((X_j ((q, εIdx, st.1), j)).width : ℝ) + 2) ^ k_es ≤ overhead qCpoly n := by
    simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hp_e
  have hp_n' : (((X_sig ⟨(((q, εIdx, (sigAt (querySigmaCount D j)).2.1), j), querySigmaCount D j), hj⟩).width : ℝ) + 2) ^ k_jn ≤ overhead qCpoly n := by
    simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hp_n
  have hsigF_w : ((X_sig ⟨(((q, εIdx, (sigAt (querySigmaCount D j)).2.1), j), querySigmaCount D j), hj⟩).width : ℝ) ≤ overhead qCpoly n :=
    (hsig_w (querySigmaCount D j) le_rfl).trans h135_p
  have hbS := bSTot_ge_100 s u hn4
  refine hJComb.mono ?_ (by refine max_le le_rfl (max_le le_rfl le_rfl))
    (by simp only [width_io_two, List.length_nil, max_self, Nat.zero_le, max_eq_right, max_eq_left, le_refl]) ?_ ?_
  · -- Space `≤ bSTot s u n - 12`
    refine max_le (qS_sub_le ?_) (max_le (by omega) (qS_sub_le ?_))
    · have hrl : ((sigRest 0).length : ℝ) ≤ (memWidthBound ctx Mlen_br : ℝ) + (arrayWidthBound ctx L : ℝ) + (s.length : ℝ) := by
        have h1 := arrayBits_mem_length_le hv.2.1 hv.2.2.1; have h2 := arrayBits_rows_length_le hv.1.2.1 hv.1.2.2
        simp only [sigRest, sigAt, Function.iterate_zero_apply, List.length_append]; exact_mod_cast (show _ ≤ _ by omega)
      rw [← hRest0]; push_cast
      simp only [real_max_add, max_le_iff]
      repeat' apply And.intro
      all_goals linarith only [hrl, hArrW_1, hMemW_1, hp_e', hj0_ov.trans h135_p, hP_sc, h1430, h100_sc, h1_poly, hSc1,
        Nat.cast_nonneg (α := ℝ) s.length, Nat.cast_nonneg (α := ℝ) u.length]
    · have hvF := (hsig_inv (querySigmaCount D j) le_rfl).2
      have hrl : ((sigRest (querySigmaCount D j)).length : ℝ) ≤ (memWidthBound ctx Mlen_br : ℝ) + (arrayWidthBound ctx L : ℝ) + (s.length : ℝ) := by
        have h1 := arrayBits_mem_length_le hvF.2.1 hvF.2.2.1; have h2 := arrayBits_rows_length_le hvF.1.2.1 hvF.1.2.2
        simp only [sigRest, List.length_append]; exact_mod_cast (show _ ≤ _ by omega)
      rw [← hRestF]; push_cast
      simp only [real_max_add, max_le_iff]
      repeat' apply And.intro
      all_goals linarith only [hrl, hArrW_1, hMemW_1, hp_n', hsigF_w, hP_sc, h1430, h100_sc, h1_poly, hSc1,
        Nat.cast_nonneg (α := ℝ) s.length, Nat.cast_nonneg (α := ℝ) u.length]
  · -- Time `≤ bGJ n`
    apply Nat.le_floor
    have hcnt := hidx.2.2.1 j hj
    have hGsig_r : (bGSig n : ℝ) ≤ overhead (2 * qCpoly + 6000) n * outerOps n := Nat.floor_le (mul_nonneg (overhead_pos (2 * qCpoly + 6000) n).le (outerOps_nonneg n))
    have hPp_r : (bPPoly n : ℝ) ≤ overhead qCpoly n := Nat.floor_le (overhead_pos _ _).le
    have hP_oo : overhead qCpoly n ≤ overhead (2 * qCpoly + 6000) n * outerOps n :=
      (overhead_mono (by linarith only [qCpoly_nonneg])).trans (le_mul_of_one_le_right (overhead_pos _ _).le hOO1)
    have h1_oo : (1 : ℝ) ≤ overhead (2 * qCpoly + 6000) n * outerOps n :=
      one_le_mul_of_one_le_of_one_le (one_le_overhead (by linarith only [qCpoly_nonneg])) hOO1
    have h100_oo : 100 * (overhead 20 n * (overhead (2 * qCpoly + 6000) n * outerOps n)) ≤ overhead (2 * qCpoly + 6100) n * outerOps n := by
      have h := (nat_const_le_overhead hn4 (k := 100) (by decide)).trans (overhead_mono (by norm_num : (5 : ℝ) ≤ 80))
      calc _ ≤ overhead 80 n * (overhead 20 n * (overhead (2 * qCpoly + 6000) n * outerOps n)) :=
            mul_le_mul_of_nonneg_right h (mul_nonneg (overhead_pos 20 n).le (mul_nonneg (overhead_pos (2 * qCpoly + 6000) n).le (outerOps_nonneg n)))
        _ = overhead (2 * qCpoly + 6100) n * outerOps n := by simp only [← mul_assoc, overhead_mul]; ring_nf
    have hmul_c : ((querySigmaCount D j : ℕ) : ℝ) * ((bGSig n : ℝ) + (bPPoly n : ℝ) + 6) ≤
        overhead 20 n * (8 * (overhead (2 * qCpoly + 6000) n * outerOps n)) :=
      mul_le_mul hcnt (by linarith only [hGsig_r, hPp_r, hP_oo, h1_oo]) (by linarith only [Nat.cast_nonneg (α := ℝ) (bGSig n), Nat.cast_nonneg (α := ℝ) (bPPoly n)]) (overhead_pos _ _).le
    have h1_20 : (1 : ℝ) ≤ overhead 20 n := one_le_overhead (by norm_num)
    have hA_le : overhead (2 * qCpoly + 6000) n * outerOps n ≤ overhead 20 n * (overhead (2 * qCpoly + 6000) n * outerOps n) :=
      le_mul_of_one_le_left (mul_nonneg (overhead_pos _ _).le (outerOps_nonneg n)) h1_20
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    linarith only [h100_oo, hmul_c, hA_le, hP_oo, h1_oo, hp_e', hp_n', hPp_r]
  · -- Inner calls `≤ bNJ n`
    simp only [zero_add, add_zero]
    apply Nat.le_floor
    have hNs_r : (bNSig n : ℝ) ≤ overhead 1280 n * nodes n := Nat.floor_le (mul_nonneg (overhead_pos 1280 n).le (nodes_nonneg n))
    rw [Nat.cast_mul]
    calc ((querySigmaCount D j : ℕ) : ℝ) * (bNSig n : ℝ)
        ≤ overhead 20 n * (overhead 1280 n * nodes n) := mul_le_mul (hidx.2.2.1 j hj) hNs_r (Nat.cast_nonneg _) (overhead_pos _ _).le
      _ = overhead 1300 n * nodes n := by rw [← mul_assoc, overhead_mul]; norm_num
      _ ≤ overhead 1310 n * nodes n := mul_le_mul_of_nonneg_right (overhead_mono (by norm_num)) (nodes_nonneg n)

set_option maxHeartbeats 800000 in
/-- Stage C (`stageCAndCleanM`): swaps `mem_br` and `rs_tot`, runs `finalizeBranchM`, and discards `mem_br`. -/
private lemma stageC_runs (q : QueryInput) (εIdx : ℕ) (hε : εIdx < 2 ^ queryS q.val.1)
    (st : MemState) (s u : Word)
    (hv : ValidMemState (queryCtx q.val.1) (queryL q.val.1) (queryBTot q.val.1) (queryMlenBr q.val.1) st) :
    let D := q.val.1
    let n := ECIdentity.Rate.bits D.val.val.q
    let st_fb := (finalizeBranchFn ((), st)).2
    ValidState (queryCtx D) (queryL D) (queryBTot D) (queryInitCtrl D) st_fb.2.1 ∧
    (TwoZoneProg.liftR (inner := innerMachine) stageCAndCleanM).Runs
      (bSTot s u n - 4) (bLNode n) (bS0Tot n)
      (io ((X_j ((q, εIdx, st.1), (queryOddSteps D).length)).bits ++
        (arrayBits (st.2.2.map encode) ++ (arrayBits (st.2.1.map encode) ++ s))) u) (io [] [])
      (io ((X_eps (q, εIdx + 1)).bits ++ (arrayBits (st_fb.2.1.map encode) ++ s)) u) (io [] [])
      (Nat.floor (overhead (qCpoly + 1700) n * outerOps n)) 0 := by
  intro D n st_fb_def
  set ctx := queryCtx D; set L := queryL D; set Mlen_br := queryMlenBr D; set B_tot := queryBTot D
  set steps := queryOddSteps D
  have hn900 : 900 ≤ n := (outerQ0_spec D.val.property).2.1
  have hn4 : 4 ≤ n := by omega
  have hn1 : 1 < n := by omega
  have hscales := rate_scales_ge_one hn4
  have hOO1 := hscales.1; have hSc1 := hscales.2.1
  have h2_ov : (2 : ℝ) ≤ overhead 1 n := two_le_overhead le_rfl (by omega)
  have h1_poly : (1 : ℝ) ≤ overhead qCpoly n := one_le_overhead qCpoly_nonneg
  obtain ⟨_, hMlen_le_Btot, _, _, hc0_v⟩ := qParams_valid D
  have hBtot_le_Mden : B_tot ≤ seriesMemLen (queryS D - 1) L (3 ^ (queryS D - 1)) := queryBTot_le_Mden D
  have hL_ov : (L : ℝ) ≤ overhead 386 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := queryL_le_overhead hn900
  have hMlen_br_ov : (Mlen_br : ℝ) ≤ overhead 440 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 :=
    (by exact_mod_cast hMlen_le_Btot.trans hBtot_le_Mden : _ ≤ _).trans (seriesMemLen_le_overhead hn900)
  have hArrW_p := qArrW_bound D 0 L (zero_le_ov50 n)
    (hL_ov.trans (mul_le_mul_of_nonneg_right (overhead_mono (by norm_num)) (sq_nonneg _)))
  have hMemW_br_p := (qArrW_bound D 0 Mlen_br (zero_le_ov50 n)
    (hMlen_br_ov.trans (mul_le_mul_of_nonneg_right (overhead_mono (by norm_num)) (sq_nonneg _)))).2
  have hctx_p := qCtx_w_bound D 0 (zero_le_ov50 n)
  simp only [zero_add, pow_one] at hArrW_p hMemW_br_p hctx_p
  have hDu_120 : (D_unit ctx B_tot : ℝ) ≤ overhead 120 n :=
    (by exact_mod_cast D_unit_mono (ctx := ctx) ((le_max_left B_tot _).trans (le_max_left _ _)) : _ ≤ _).trans hctx_p.1
  rcases hfb_eq : finalizeBranchFn ((), st) with ⟨u_fb, st_fb⟩
  have hv_fb : ValidMemState ctx L B_tot Mlen_br st_fb := by
    have := (memStep_finalizeBranch.vp ctx L B_tot Mlen_br (encode ()).width () st hv le_rfl).1
    rwa [hfb_eq] at this
  have hu_fb : u_fb = () := rfl; subst hu_fb
  have hdef : st_fb_def = st_fb := by dsimp only [st_fb_def]; rw [hfb_eq]
  rw [hdef]
  clear hdef st_fb_def
  refine ⟨⟨hc0_v, hv_fb.1.2.1, hv_fb.1.2.2⟩, ?_⟩
  let saveE : Tree := X_eps (q, εIdx + 1)
  let rJ := arrayBits (st.2.2.map encode) ++ (arrayBits (st.2.1.map encode) ++ s)
  have hsr1 := Classical.choose_spec (Classical.choose_spec (P_spaceRuns_tight P_brPrepFin)) (((X_query q, (εIdx, st.1)), steps.length)) rJ u
  have hsr2 := unpairTag_space saveE (encode st.1) rJ u
  have hsr3 := stash_space saveE ((encode st.1).bits ++ rJ) u
  have hsr4 := swapTwoArrM_space (encode st.1) (st.2.2.map encode) (st.2.1.map encode) s (saveE.bits ++ u)
    (D_unit ctx B_tot) (elemWidthBound ctx) (rowWidthBound ctx)
    ((width_encode_ctrl_le hv.1.1).trans (ctrlWidth_le_dunit ctx B_tot))
    (fun t ht => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht; exact width_encode_ringElem_le (hv.2.2.1 e he))
    (fun t ht => by obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht; exact width_encode_row_le (hv.1.2.2 r hr))
  have hsr5 := Classical.choose_spec (Classical.choose_spec (P_spaceRuns_tight P_brWrapUnit)) st.1
    (arrayBits (st.2.1.map encode) ++ (arrayBits (st.2.2.map encode) ++ s)) (saveE.bits ++ u)
  have hsr6 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec memStep_finalizeBranch.rel))
    ctx L B_tot Mlen_br (encode ()).width () st s (saveE.bits ++ u) hv le_rfl
  rw [hfb_eq] at hsr6
  clear hfb_eq
  have hsr7 := Classical.choose_spec (Classical.choose_spec (P_spaceRuns_tight P_brUnwrapUnit)) ((), st_fb.1)
    (arrayBits (st_fb.2.1.map encode) ++ (arrayBits (st_fb.2.2.map encode) ++ s)) (saveE.bits ++ u)
  have hsr8 := hideArrM_space (encode st_fb.1) (st_fb.2.1.map encode)
    (arrayBits (st_fb.2.2.map encode) ++ s) (saveE.bits ++ u) (D_unit ctx B_tot) (rowWidthBound ctx)
    ((width_encode_ctrl_le hv_fb.1.1).trans (ctrlWidth_le_dunit ctx B_tot))
    (fun t ht => by obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht; exact width_encode_row_le (hv_fb.1.2.2 r hr))
  have hsr9 := discard_space (encode st_fb.1) (arrayBits (st_fb.2.2.map encode) ++ s)
    (arrayBits (st_fb.2.1.map encode).reverse ++ (saveE.bits ++ u))
  have hsr10 := discardArray_space (st_fb.2.2.map encode) s
    (arrayBits (st_fb.2.1.map encode).reverse ++ (saveE.bits ++ u)) (elemWidthBound ctx)
    (fun t ht => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht; exact width_encode_ringElem_le (hv_fb.2.2.1 e he))
  have hsr11 := arrayRevFromAux_space (st_fb.2.1.map encode).reverse s (saveE.bits ++ u) (rowWidthBound ctx)
    (fun t ht => by obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ht); exact width_encode_row_le (hv_fb.1.2.2 r hr))
  simp only [List.reverse_reverse, List.length_reverse, arrayBits_reverse_length] at hsr11
  have hsr12 := restore_space saveE (arrayBits (st_fb.2.1.map encode) ++ s) u
  -- Width & polynomial bounds:
  have hidx := qIdx_bounds D
  have hlen_mF : (st.2.2.map encode).length = Mlen_br := by rw [List.length_map, hv.2.1]
  have hlen_rF : (st.2.1.map encode).length = L := by rw [List.length_map, hv.1.2.1]
  have hlen_mB : (st_fb.2.2.map encode).length = Mlen_br := by rw [List.length_map, hv_fb.2.1]
  have hlen_rB : (st_fb.2.1.map encode).length = L := by rw [List.length_map, hv_fb.1.2.1]
  have hcF_120 : ((encode st.1).width : ℝ) ≤ overhead 120 n :=
    (by exact_mod_cast (width_encode_ctrl_le hv.1.1).trans (ctrlWidth_le_dunit ctx B_tot) : _ ≤ _).trans hDu_120
  have hcB_120 : ((encode st_fb.1).width : ℝ) ≤ overhead 120 n :=
    (by exact_mod_cast (width_encode_ctrl_le hv_fb.1.1).trans (ctrlWidth_le_dunit ctx B_tot) : _ ≤ _).trans hDu_120
  have hsaveE_ov : (saveE.width : ℝ) ≤ overhead 16 n := by
    have hw : saveE.width = (X_query q).width + (encode (εIdx + 1)).width + 1 := rfl
    have h1 : (1 : ℝ) ≤ overhead 12 n := one_le_overhead (by norm_num)
    have h3 : (3 : ℝ) ≤ overhead 4 n := const_le_overhead_four hn4 (k := 3) (by decide)
    rw [hw]; push_cast
    calc _ ≤ 3 * overhead 12 n := by linarith [X_query_width_le_overhead q, hidx.1 (εIdx + 1) hε]
      _ ≤ overhead 4 n * overhead 12 n := mul_le_mul_of_nonneg_right h3 (overhead_pos _ _).le
      _ = overhead 16 n := by rw [overhead_mul]; norm_num
  have hjF_ov : ((X_j ((q, εIdx, st.1), steps.length)).width : ℝ) ≤ overhead 130 n := by
    have hw : (X_j ((q, εIdx, st.1), steps.length)).width = ((X_query q).width + ((encode εIdx).width + (encode st.1).width + 1) + 1) + (encode steps.length).width + 1 := rfl
    have h12 : overhead 12 n ≤ overhead 120 n := overhead_mono (by norm_num)
    have h1 : (1 : ℝ) ≤ overhead 120 n := one_le_overhead (by norm_num)
    have h7 : (7 : ℝ) ≤ overhead 10 n := (nat_const_le_overhead hn4 (k := 7) (by decide)).trans (overhead_mono (by norm_num))
    rw [hw]; push_cast
    calc _ ≤ 7 * overhead 120 n := by linarith [X_query_width_le_overhead q, hidx.1 εIdx hε.le, hidx.2.1 steps.length le_rfl, hcF_120]
      _ ≤ overhead 10 n * overhead 120 n := mul_le_mul_of_nonneg_right h7 (overhead_pos _ _).le
      _ = overhead 130 n := by rw [overhead_mul]; norm_num
  have hfb_pow : ((C_fb * (D_unit ctx B_tot + (encode ()).width + 2) ^ k_fb : ℕ) : ℝ) ≤ overhead qCpoly n :=
    qPoly_le hn900 C_fb_le_qCConst (by
      have huw : (encode ()).width = 1 := rfl
      have h1 : (1 : ℝ) ≤ overhead 120 n := one_le_overhead (by norm_num)
      rw [huw]; push_cast
      calc _ ≤ 2 * overhead 120 n := by linarith
        _ ≤ overhead 10 n * overhead 120 n := mul_le_mul_of_nonneg_right (h2_ov.trans (overhead_mono (by norm_num))) (overhead_pos _ _).le
        _ = overhead 130 n := by rw [overhead_mul]; norm_num
        _ ≤ overhead (qCw0 + 15) n := overhead_mono (by linarith only [qCw0_ge_200])) k_fb_le_qKMax
  have hp_pf := qPoly_le (C_c := 1) (e := k_pf) hn900 one_le_qCConst (hjF_ov.trans (overhead_mono (by linarith only [qCw0_ge_200]))) k_pf_le_qKMax
  have hp_wu := qPoly_le (C_c := 1) (e := k_wu) hn900 one_le_qCConst (hcF_120.trans (overhead_mono (by linarith only [qCw0_ge_200]))) k_wu_le_qKMax
  have hp_uu := qPoly_le (C_c := 1) (v := (encode ((), st_fb.1)).width) (e := k_uu) hn900 one_le_qCConst (by
    have hpair : (encode ((), st_fb.1)).width = (encode ()).width + (encode st_fb.1).width + 1 := rfl
    have huw : (encode ()).width = 1 := rfl
    have h1 : (1 : ℝ) ≤ overhead 120 n := one_le_overhead (by norm_num)
    rw [hpair, huw]; push_cast
    calc _ ≤ 3 * overhead 120 n := by linarith only [hcB_120, h1]
      _ ≤ overhead 10 n * overhead 120 n := mul_le_mul_of_nonneg_right ((nat_const_le_overhead hn4 (k := 3) (by decide)).trans (overhead_mono (by norm_num))) (overhead_pos _ _).le
      _ = overhead 130 n := by rw [overhead_mul]; norm_num
      _ ≤ overhead (qCw0 + 15) n := overhead_mono (by linarith only [qCw0_ge_200])) k_uu_le_qKMax
  simp only [one_mul] at hp_pf hp_wu hp_uu
  have h130_p : overhead 130 n ≤ overhead qCpoly n := overhead_mono (by linarith only [qCpoly_ge_900])
  have hel_p : (elemWidthBound ctx : ℝ) ≤ overhead qCpoly n :=
    ((by exact_mod_cast (show elemWidthBound ctx ≤ D_unit ctx B_tot by unfold D_unit rowWidthBound numSlots; omega) : _ ≤ _).trans hDu_120).trans ((overhead_mono (by norm_num)).trans h130_p)
  have hrw_p : (rowWidthBound ctx : ℝ) ≤ overhead qCpoly n :=
    ((by exact_mod_cast (show rowWidthBound ctx ≤ D_unit ctx B_tot by unfold D_unit; omega) : _ ≤ _).trans hDu_120).trans ((overhead_mono (by norm_num)).trans h130_p)
  have hDu_p : (D_unit ctx B_tot : ℝ) ≤ overhead qCpoly n := hDu_120.trans ((overhead_mono (by norm_num)).trans h130_p)
  have hsaveE_p : (saveE.width : ℝ) ≤ overhead qCpoly n := hsaveE_ov.trans ((overhead_mono (by norm_num)).trans h130_p)
  have hcB_p : ((encode st_fb.1).width : ℝ) ≤ overhead qCpoly n := hcB_120.trans ((overhead_mono (by norm_num)).trans h130_p)
  -- Uniform space bound `bSTot s u n - 4` for all 12 steps via `seq_S` + `to_S`:
  have hP_sc : overhead qCpoly n ≤ overhead (qCpoly + 1430) n * scan n :=
    (overhead_mono (by linarith only)).trans (le_mul_of_one_le_right (overhead_pos _ _).le hSc1)
  have h1430 : overhead 1430 n * scan n ≤ overhead (qCpoly + 1430) n * scan n := ov_1430_le_add n
  have h100 : 100 * (overhead (qCpoly + 1430) n * scan n) ≤ overhead (qCpoly + 2000) n * scan n := by
    have h := (nat_const_le_overhead hn4 (k := 100) (by decide)).trans (overhead_mono (by norm_num : (5 : ℝ) ≤ 570))
    calc _ ≤ overhead 570 n * (overhead (qCpoly + 1430) n * scan n) := mul_le_mul_of_nonneg_right h (mul_nonneg (overhead_pos _ _).le (scan_nonneg n))
      _ = overhead (qCpoly + 2000) n * scan n := by rw [← mul_assoc, overhead_mul]; ring_nf
  have hrF_l := arrayBits_rows_length_le hv.1.2.1 hv.1.2.2
  have hmF_l := arrayBits_mem_length_le hv.2.1 hv.2.2.1
  have hrB_l := arrayBits_rows_length_le hv_fb.1.2.1 hv_fb.1.2.2
  have hmB_l := arrayBits_mem_length_le hv_fb.2.1 hv_fb.2.2.1
  have hucB_p : ((encode ((), st_fb.1)).width : ℝ) ≤ 4 * overhead qCpoly n := by
    change (((encode ()).width + (encode st_fb.1).width + 1 : ℕ) : ℝ) ≤ _; have : (encode ()).width = 1 := rfl; rw [this]; push_cast; linarith only [hcB_p, h1_poly]
  have hS1 : ((arrayBits (st.2.1.map encode)).length : ℝ) ≤ overhead (qCpoly + 1430) n * scan n := (Nat.cast_le.mpr hrF_l).trans (hArrW_p.1.trans h1430)
  have hS2 : ((arrayBits (st.2.2.map encode)).length : ℝ) ≤ overhead (qCpoly + 1430) n * scan n := (Nat.cast_le.mpr hmF_l).trans (hMemW_br_p.trans h1430)
  have hS3 : ((arrayBits (st_fb.2.1.map encode)).length : ℝ) ≤ overhead (qCpoly + 1430) n * scan n := (Nat.cast_le.mpr hrB_l).trans (hArrW_p.1.trans h1430)
  have hS4 : ((arrayBits (st_fb.2.2.map encode)).length : ℝ) ≤ overhead (qCpoly + 1430) n * scan n := (Nat.cast_le.mpr hmB_l).trans (hMemW_br_p.trans h1430)
  have hS5 : (arrayWidthBound ctx L : ℝ) ≤ overhead (qCpoly + 1430) n * scan n := hArrW_p.1.trans h1430
  have hS6 : (memWidthBound ctx Mlen_br : ℝ) ≤ overhead (qCpoly + 1430) n * scan n := hMemW_br_p.trans h1430
  have hfb_pow' : (C_fb : ℝ) * ((D_unit ctx B_tot : ℝ) + ((encode ()).width : ℝ) + 2) ^ k_fb ≤ overhead qCpoly n := by
    simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hfb_pow
  have hp_pf' : (((X_j ((q, εIdx, st.1), steps.length)).width : ℝ) + 2) ^ k_pf ≤ overhead qCpoly n := by
    simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hp_pf
  have hp_wu' : (((encode st.1).width : ℝ) + 2) ^ k_wu ≤ overhead qCpoly n := by
    simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hp_wu
  have hp_uu' : (((encode ((), st_fb.1)).width : ℝ) + 2) ^ k_uu ≤ overhead qCpoly n := by
    simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hp_uu
  let S_C := bSTot s u n - 4
  have liftSC : ∀ {M a b t S}, SpaceRuns M a b t S →
      (S : ℝ) + (4 : ℕ) ≤ ((s.length + u.length : ℕ) : ℝ) + overhead (qCpoly + 2000) n * scan n →
      SpaceRuns M a b t S_C := fun h hB => to_S S_C h (qS_sub_le hB)
  refine liftR_runs_mono_S
    (seq_S (liftSC hsr1 ?_) (seq_S (liftSC hsr2 ?_) (seq_S (liftSC hsr3 ?_) (seq_S (liftSC hsr4 ?_)
      (seq_S (liftSC hsr5 ?_) (seq_S (liftSC hsr6 ?_) (seq_S (liftSC hsr7 ?_) (seq_S (liftSC hsr8 ?_)
        (seq_S (liftSC hsr9 ?_) (seq_S (liftSC hsr10 ?_) (seq_S (liftSC hsr11 ?_) (liftSC hsr12 ?_))))))))))))
    ?hTime
  case hTime =>
    -- Time `≤ Nat.floor (overhead (qCpoly + 1700) n * outerOps n)`
      apply Nat.le_floor
      rw [hlen_mF, hlen_rF, hlen_mB, hlen_rB]
      have hY1 : (1 : ℝ) ≤ (SqrtTwelveRate.Y n : ℝ) ^ 2 :=
        one_le_pow₀ (by exact_mod_cast Nat.one_le_pow _ _ (by have := EllipticNetSphere.B_ge_five hn1; omega))
      have hY2_8 : (SqrtTwelveRate.Y n : ℝ) ^ 2 ≤ outerOps n := by
        unfold outerOps; exact pow_le_pow_right₀ (by unfold SqrtTwelveRate.Y; exact_mod_cast Nat.one_le_pow _ _ (by have := EllipticNetSphere.B_ge_five hn1; omega)) (by decide)
      have hfb_time : ((C_fb * ((Mlen_br + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B_tot + (encode ()).width + 2) ^ k_fb : ℕ) : ℝ) ≤
          overhead (qCpoly + 1600) n * outerOps n := by
        have hL1 : ((L + 1 : ℕ) : ℝ) ≤ overhead 387 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
          have h1 : (1 : ℝ) ≤ overhead 386 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_overhead (by norm_num)) hY1
          push_cast
          calc _ ≤ 2 * (overhead 386 n * (SqrtTwelveRate.Y n : ℝ) ^ 2) := by linarith only [hL_ov, h1]
            _ ≤ overhead 1 n * (overhead 386 n * (SqrtTwelveRate.Y n : ℝ) ^ 2) := mul_le_mul_of_nonneg_right h2_ov (mul_nonneg (overhead_pos 386 n).le (sq_nonneg _))
            _ = overhead 387 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by rw [← mul_assoc, overhead_mul]; norm_num
        have hL4 : (((L + 1) ^ 4 : ℕ) : ℝ) ≤ overhead 1548 n * outerOps n := by
          unfold outerOps; rw [Nat.cast_pow]
          calc _ ≤ (overhead 387 n * (SqrtTwelveRate.Y n : ℝ) ^ 2) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hL1 4
            _ = overhead 1548 n * (SqrtTwelveRate.Y n : ℝ) ^ 8 := by rw [mul_pow, overhead_pow]; ring_nf
        have ht1 : (((Mlen_br + L + 1) * (L + 1) ^ 2 : ℕ) : ℝ) ≤ overhead 1548 n * outerOps n := by
          have hM1 : ((Mlen_br + L + 1 : ℕ) : ℝ) ≤ overhead 444 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
            have hL440 : ((L + 1 : ℕ) : ℝ) ≤ overhead 440 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 :=
              hL1.trans (mul_le_mul_of_nonneg_right (overhead_mono (by norm_num)) (sq_nonneg _))
            push_cast at hL440 ⊢
            calc _ ≤ 2 * (overhead 440 n * (SqrtTwelveRate.Y n : ℝ) ^ 2) := by linarith only [hMlen_br_ov, hL440]
              _ ≤ overhead 4 n * (overhead 440 n * (SqrtTwelveRate.Y n : ℝ) ^ 2) := mul_le_mul_of_nonneg_right (h2_ov.trans (overhead_mono (by norm_num))) (mul_nonneg (overhead_pos 440 n).le (sq_nonneg _))
              _ = overhead 444 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by rw [← mul_assoc, overhead_mul]; norm_num
          have hL2 : (((L + 1) ^ 2 : ℕ) : ℝ) ≤ overhead 774 n * (SqrtTwelveRate.Y n : ℝ) ^ 4 := by
            rw [Nat.cast_pow]
            calc _ ≤ (overhead 387 n * (SqrtTwelveRate.Y n : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hL1 2
              _ = overhead 774 n * (SqrtTwelveRate.Y n : ℝ) ^ 4 := by rw [mul_pow, overhead_pow]; ring_nf
          have hY6_8 : (SqrtTwelveRate.Y n : ℝ) ^ 6 ≤ outerOps n := Y_pow_le_outerOps hn4 (by decide)
          rw [Nat.cast_mul]
          calc _ ≤ (overhead 444 n * (SqrtTwelveRate.Y n : ℝ) ^ 2) * (overhead 774 n * (SqrtTwelveRate.Y n : ℝ) ^ 4) :=
                mul_le_mul hM1 hL2 (Nat.cast_nonneg _) (mul_nonneg (overhead_pos 444 n).le (sq_nonneg _))
            _ = overhead 1218 n * (SqrtTwelveRate.Y n : ℝ) ^ 6 := by have := overhead_mul 444 774 n; norm_num at this; rw [← this]; ring
            _ ≤ overhead 1548 n * outerOps n := mul_le_mul (overhead_mono (by norm_num)) hY6_8 (pow_nonneg (Nat.cast_nonneg _) 6) (overhead_pos _ _).le
        have hfac : (((Mlen_br + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4 : ℕ) : ℝ) ≤ overhead 1600 n * outerOps n := by
          push_cast at ht1 hL4 ⊢
          calc _ ≤ 2 * (overhead 1548 n * outerOps n) := by linarith only [ht1, hL4]
            _ ≤ overhead 52 n * (overhead 1548 n * outerOps n) := mul_le_mul_of_nonneg_right (h2_ov.trans (overhead_mono (by norm_num))) (mul_nonneg (overhead_pos _ _).le (outerOps_nonneg n))
            _ = overhead 1600 n * outerOps n := by rw [← mul_assoc, overhead_mul]; norm_num
        have hre : C_fb * ((Mlen_br + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B_tot + (encode ()).width + 2) ^ k_fb =
            ((Mlen_br + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (C_fb * (D_unit ctx B_tot + (encode ()).width + 2) ^ k_fb) := by ring
        rw [hre, Nat.cast_mul]
        exact (mul_le_mul hfac hfb_pow (Nat.cast_nonneg _) (mul_nonneg (overhead_pos 1600 n).le (outerOps_nonneg n))).trans_eq
          (by rw [mul_comm (overhead 1600 n * outerOps n), ← mul_assoc, overhead_mul])
      have hP_oo : overhead qCpoly n ≤ overhead (qCpoly + 1600) n * outerOps n :=
        (overhead_mono (by linarith only)).trans (le_mul_of_one_le_right (overhead_pos _ _).le hOO1)
      have hMlen_oo : (Mlen_br : ℝ) * overhead qCpoly n ≤ overhead (qCpoly + 1600) n * outerOps n :=
        (mul_le_mul_of_nonneg_right (hMlen_br_ov.trans (mul_le_mul_of_nonneg_left hY2_8 (overhead_pos _ _).le)) (overhead_pos _ _).le).trans
          (by rw [mul_comm (overhead 440 n * outerOps n), ← mul_assoc, overhead_mul]; exact mul_le_mul_of_nonneg_right (overhead_mono (by norm_num)) (outerOps_nonneg n))
      have hL_oo : (L : ℝ) * overhead qCpoly n ≤ overhead (qCpoly + 1600) n * outerOps n :=
        (mul_le_mul_of_nonneg_right (hL_ov.trans (mul_le_mul_of_nonneg_left hY2_8 (overhead_pos _ _).le)) (overhead_pos _ _).le).trans
          (by rw [mul_comm (overhead 386 n * outerOps n), ← mul_assoc, overhead_mul]; exact mul_le_mul_of_nonneg_right (overhead_mono (by norm_num)) (outerOps_nonneg n))
      have h300 : 300 * (overhead (qCpoly + 1600) n * outerOps n) ≤ overhead (qCpoly + 1700) n * outerOps n := by
        have h := (nat_const_le_overhead hn4 (k := 300) (by decide)).trans (overhead_mono (by norm_num : (5 : ℝ) ≤ 100))
        calc _ ≤ overhead 100 n * (overhead (qCpoly + 1600) n * outerOps n) := mul_le_mul_of_nonneg_right h (mul_nonneg (overhead_pos _ _).le (outerOps_nonneg n))
          _ = overhead (qCpoly + 1700) n * outerOps n := by rw [← mul_assoc, overhead_mul]; ring_nf
      have hM_mul : (Mlen_br : ℝ) * (6 * (elemWidthBound ctx : ℝ) + 6) ≤ 12 * ((Mlen_br : ℝ) * overhead qCpoly n) := by
        nlinarith only [Nat.cast_nonneg (α := ℝ) Mlen_br, hel_p, h1_poly]
      have hL_mul : (L : ℝ) * (6 * (rowWidthBound ctx : ℝ) + 6) ≤ 12 * ((L : ℝ) * overhead qCpoly n) := by
        nlinarith only [Nat.cast_nonneg (α := ℝ) L, hrw_p, h1_poly]
      have hp_pf_e : (((encode ((X_query q, (εIdx, st.1)), steps.length)).width : ℝ) + 2) ^ k_pf ≤ overhead qCpoly n := hp_pf'
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at *
      linarith only [hfb_time, hp_pf_e, hp_wu', hp_uu', hDu_p, hsaveE_p, hcB_p, hM_mul, hL_mul, hMlen_oo, hL_oo, hP_oo, h300, h1_poly, hOO1]
  all_goals
    simp only [List.length_append, Tree.bits_length, arrayBits_reverse_length, hlen_mF, hlen_rF, hlen_mB, hlen_rB, rJ]
    have ha1 : L * (2 * rowWidthBound ctx + 1) + 1 = arrayWidthBound ctx L := rfl
    have hm1 : Mlen_br * (2 * elemWidthBound ctx + 1) + 1 = memWidthBound ctx Mlen_br := rfl
    have hS6' : (Mlen_br : ℝ) * (2 * (elemWidthBound ctx : ℝ) + 1) + 1 ≤ overhead (qCpoly + 1430) n * scan n := by
      simpa [memWidthBound, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using hS6
    have hjF_e : ((encode ((X_query q, (εIdx, st.1)), steps.length)).width : ℝ) ≤ overhead qCpoly n := hjF_ov.trans h130_p
    have hp_pf_e : (((encode ((X_query q, (εIdx, st.1)), steps.length)).width : ℝ) + 2) ^ k_pf ≤ overhead qCpoly n := hp_pf'
    try rw [ha1]; try rw [hm1]
    simp only [Nat.cast_add, Nat.cast_max, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat,
      real_max_add, real_add_max, max_le_iff]
    repeat' apply And.intro
    all_goals linarith only [hS1, hS2, hS3, hS4, hS5, hS6, hS6', hfb_pow', hp_pf_e, hp_wu', hp_uu', hel_p, hrw_p, hDu_p, hsaveE_p,
      hjF_e, hcF_120.trans ((overhead_mono (by norm_num)).trans h130_p), hcB_p, hucB_p,
      hP_sc, h100, h1_poly, hSc1,
      Nat.cast_nonneg (α := ℝ) s.length, Nat.cast_nonneg (α := ℝ) u.length]

set_option maxHeartbeats 800000 in
/-- Complete single-branch execution (`branchBodyProg`): composes Stage A + `j`-loop + Stage C! -/
private lemma branchBody_runs (q : QueryInput)
    {z₂ : Fin 2 → (Primary.projected q.val.1.val.val).1.K} (hz₂ : Chart.Seeds z₂ 0)
    (εIdx : ℕ) (hε : εIdx < 2 ^ queryS q.val.1)
    (rs_tot : List Row) (s u : Word)
    (hv_tot : ValidState (queryCtx q.val.1) (queryL q.val.1) (queryBTot q.val.1) (queryInitCtrl q.val.1) rs_tot) :
    let D := q.val.1
    let n := ECIdentity.Rate.bits D.val.val.q
    let rs' := (runBranchStepFn q (εIdx, rs_tot)).2
    ValidState (queryCtx D) (queryL D) (queryBTot D) (queryInitCtrl D) rs' ∧
    branchBodyProg.Runs (bSTot s u n - 4) (bLNode n) (bS0Tot n)
      (io ((X_eps (q, εIdx)).bits ++ (arrayBits (rs_tot.map encode) ++ s)) u) (io [] [])
      (io ((X_eps (q, εIdx + 1)).bits ++ (arrayBits (rs'.map encode) ++ s)) u) (io [] [])
      (bGBr n) (bNBr n) := by
  intro D n rs'
  set ctx := queryCtx D; set L := queryL D; set Mlen_br := queryMlenBr D; set B_tot := queryBTot D
  set c0 := queryInitCtrl D; set steps := queryOddSteps D
  have hn900 : 900 ≤ n := (outerQ0_spec D.val.property).2.1
  have hn4 : 4 ≤ n := by omega
  have hn1 : 1 < n := by omega
  have hscales := rate_scales_ge_one hn4
  have hOO1 := hscales.1; have hSc1 := hscales.2.1
  have h1_poly : (1 : ℝ) ≤ overhead qCpoly n := one_le_overhead qCpoly_nonneg
  obtain ⟨_, hMlen_le_Btot, _, _, _⟩ := qParams_valid D
  have hBtot_le_Mden : B_tot ≤ seriesMemLen (queryS D - 1) L (3 ^ (queryS D - 1)) := queryBTot_le_Mden D
  have hL_ov : (L : ℝ) ≤ overhead 386 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := queryL_le_overhead hn900
  have hMlen_br_ov : (Mlen_br : ℝ) ≤ overhead 440 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 :=
    (by exact_mod_cast hMlen_le_Btot.trans hBtot_le_Mden : _ ≤ _).trans (seriesMemLen_le_overhead hn900)
  have hArrW_p := qArrW_bound D 0 L (zero_le_ov50 n)
    (hL_ov.trans (mul_le_mul_of_nonneg_right (overhead_mono (by norm_num)) (sq_nonneg _)))
  have hMemW_br_p := (qArrW_bound D 0 Mlen_br (zero_le_ov50 n)
    (hMlen_br_ov.trans (mul_le_mul_of_nonneg_right (overhead_mono (by norm_num)) (sq_nonneg _)))).2
  have hctx_p := qCtx_w_bound D 0 (zero_le_ov50 n)
  simp only [zero_add, pow_one] at hArrW_p hMemW_br_p hctx_p
  have hDu_p_ov : (D_unit ctx B_tot : ℝ) ≤ overhead 120 n :=
    (by exact_mod_cast D_unit_mono (ctx := ctx) ((le_max_left B_tot _).trans (le_max_left _ _)) : _ ≤ _).trans hctx_p.1
  have hidx := qIdx_bounds D
  -- Phase A:
  obtain ⟨hv_j0, hPrepA⟩ := prepStageA_runs q hz₂ εIdx hε rs_tot s u hv_tot
  generalize hrs1_eq : (runScanFn 0 0 0 0 (c0, rs_tot)).2 = rs_tot1 at hv_j0 hPrepA
  generalize hmb1_eq : (branchPrepStageFn (mkBranchScalarInput D εIdx,
    (c0, List.replicate (queryL D) (mkZeroRow (queryCtx D)),
         List.replicate (queryMlenBr D) (rZero (queryCtx D).2.length)))).2.2.2 = mem_br1 at hv_j0 hPrepA
  let st_j0 : MemState := (c0, rs_tot1, mem_br1)
  have hst_j0_valid : ValidMemState ctx L B_tot Mlen_br st_j0 := hv_j0
  let jAt : ℕ → ℕ × MemState := fun j => (runJStepFn q)^[j] (0, st_j0)
  have hrs'_eq : rs' = (finalizeBranchFn ((), (jAt steps.length).2)).2.2.1 := by
    dsimp only [rs', runBranchStepFn, jAt, st_j0]
    rw [← hrs1_eq, ← hmb1_eq]
  rw [hrs'_eq]
  clear hrs'_eq hrs1_eq hmb1_eq rs'
  have hj_inv : ∀ j ≤ steps.length, (jAt j).1 = j ∧ ValidMemState ctx L B_tot Mlen_br (jAt j).2 := by
    intro j hj; induction j with
    | zero => exact ⟨rfl, hst_j0_valid⟩
    | succ j ih =>
      obtain ⟨h1, hv⟩ := ih (by omega)
      rw [show jAt (j + 1) = runJStepFn q (jAt j) from Function.iterate_succ_apply' _ _ _]
      rcases hjk : jAt j with ⟨j', stj⟩
      rw [hjk] at h1 hv; dsimp only at h1; subst j'
      exact ⟨rfl, (jBody_runs q εIdx j hε hj stj s u hv).1⟩
  let jHdr : ℕ → Tree := fun j => X_j ((q, εIdx, (jAt j).2.1), j)
  let jRest : ℕ → Word := fun j => arrayBits ((jAt j).2.2.2.map encode) ++ (arrayBits ((jAt j).2.2.1.map encode) ++ s)
  have hj_cond : ∀ j ≤ steps.length,
      SpaceRuns jCondM (io ((jHdr j).bits ++ jRest j) u)
        (io ((Tree.pair (encode (decide (j < steps.length))) (jHdr j)).bits ++ jRest j) u)
        (bPPoly n) (bSTot s u n - 12) := fun j hj => by
    have hraw := Classical.choose_spec (Classical.choose_spec (P_spaceRuns_tight P_jCond)) ((q, εIdx, (jAt j).2.1), j) (jRest j) u
    have hv_j := (hj_inv j hj).2
    have hc_ov : ((encode (jAt j).2.1).width : ℝ) ≤ overhead 120 n :=
      (by exact_mod_cast (width_encode_ctrl_le hv_j.1.1).trans (ctrlWidth_le_dunit ctx B_tot) : _ ≤ _).trans hDu_p_ov
    have hw : ((jHdr j).width : ℝ) ≤ overhead 130 n := by
      have hp : (jHdr j).width = ((X_query q).width + ((encode εIdx).width + (encode (jAt j).2.1).width + 1) + 1) + (encode j).width + 1 := rfl
      have h12 : overhead 12 n ≤ overhead 120 n := overhead_mono (by norm_num)
      have h1 : (1 : ℝ) ≤ overhead 120 n := one_le_overhead (by norm_num)
      have h7 : (7 : ℝ) ≤ overhead 10 n := (nat_const_le_overhead hn4 (k := 7) (by decide)).trans (overhead_mono (by norm_num))
      rw [hp]; push_cast
      calc _ ≤ 7 * overhead 120 n := by linarith only [X_query_width_le_overhead q, hidx.1 εIdx hε.le, hidx.2.1 j hj, hc_ov, h12, h1]
        _ ≤ overhead 10 n * overhead 120 n := mul_le_mul_of_nonneg_right h7 (overhead_pos _ _).le
        _ = overhead 130 n := by rw [overhead_mul]; norm_num
    have hp := qPoly_le (C_c := 1) (e := k_jc) hn900 one_le_qCConst (hw.trans (overhead_mono (by linarith only [qCw0_ge_200]))) k_jc_le_qKMax
    simp only [one_mul] at hp
    have hp' : (((X_j ((q, εIdx, (jAt j).2.1), j)).width : ℝ) + 2) ^ k_jc ≤ overhead qCpoly n := by
      simpa [jHdr, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hp
    have h130_p : overhead 130 n ≤ overhead qCpoly n := overhead_mono (by linarith only [qCpoly_ge_900])
    have hArrW_1 : (arrayWidthBound ctx L : ℝ) ≤ overhead 1430 n * scan n := hArrW_p.1
    have hMemW_1 : (memWidthBound ctx Mlen_br : ℝ) ≤ overhead 1430 n * scan n := hMemW_br_p
    have hw' : ((X_j ((q, εIdx, (jAt j).2.1), j)).width : ℝ) ≤ overhead qCpoly n :=
      hw.trans h130_p
    have hrl : ((jRest j).length : ℝ) ≤ (memWidthBound ctx Mlen_br : ℝ) + (arrayWidthBound ctx L : ℝ) + (s.length : ℝ) := by
      have h1 := arrayBits_mem_length_le hv_j.2.1 hv_j.2.2.1; have h2 := arrayBits_rows_length_le hv_j.1.2.1 hv_j.1.2.2
      simp only [jRest, List.length_append]; exact_mod_cast (show _ ≤ _ by omega)
    have hP_sc : overhead qCpoly n ≤ overhead (qCpoly + 1430) n * scan n :=
      (overhead_mono (by linarith only)).trans (le_mul_of_one_le_right (overhead_pos _ _).le hSc1)
    have h1430 : overhead 1430 n * scan n ≤ overhead (qCpoly + 1430) n * scan n := ov_1430_le_add n
    have h100_sc : 100 * (overhead (qCpoly + 1430) n * scan n) ≤ overhead (qCpoly + 2000) n * scan n := by
      have h := (nat_const_le_overhead hn4 (k := 100) (by decide)).trans (overhead_mono (by norm_num : (5 : ℝ) ≤ 570))
      calc _ ≤ overhead 570 n * (overhead (qCpoly + 1430) n * scan n) := mul_le_mul_of_nonneg_right h (mul_nonneg (overhead_pos _ _).le (scan_nonneg n))
        _ = overhead (qCpoly + 2000) n * scan n := by rw [← mul_assoc, overhead_mul]; ring_nf
    refine hraw.mono (Nat.le_floor hp) (qS_sub_le ?_)
    push_cast
    simp only [real_max_add, max_le_iff]
    repeat' apply And.intro
    all_goals linarith only [hrl, hArrW_1, hMemW_1, hp', hw', hP_sc, h1430, h100_sc, h1_poly, hSc1,
      Nat.cast_nonneg (α := ℝ) s.length, Nat.cast_nonneg (α := ℝ) u.length]
  have hJWhile := ctrlWhileTZ_runs_rest jCondM jBodyProg jHdr jRest
    (fun j => decide (j < steps.length)) u
    steps.length (bPPoly n) (bSTot s u n - 12) (bGJ n) (bNJ n) (bSTot s u n - 12) (bLNode n) (bS0Tot n)
    (fun j hj => decide_eq_true hj) (decide_eq_false (lt_irrefl _)) hj_cond
    (fun j hj => by
      have hinv := hj_inv j hj.le
      have hsucc : (jAt (j + 1)).2 = (runJStepFn q (j, (jAt j).2)).2 := by
        rw [show jAt (j + 1) = runJStepFn q (jAt j) from Function.iterate_succ_apply' _ _ _]
        conv_lhs => rw [show jAt j = (j, (jAt j).2) from Prod.ext hinv.1 rfl]
      simpa only [jHdr, jRest, hsucc] using (jBody_runs q εIdx j hε hj (jAt j).2 s u hinv.2).2)
  obtain ⟨hv_rs', hStageC⟩ := stageC_runs q εIdx hε (jAt steps.length).2 s u (hj_inv steps.length le_rfl).2
  change (TwoZoneProg.liftR prepStageAM).Runs (bSTot s u n - 4) (bLNode n) (bS0Tot n) _ _ _ _
    (Nat.floor (overhead (qCpoly + 1700) n * outerOps n)) 0 at hPrepA
  change (TwoZoneProg.liftR stageCAndCleanM).Runs (bSTot s u n - 4) (bLNode n) (bS0Tot n) _ _ _ _
    (Nat.floor (overhead (qCpoly + 1700) n * outerOps n)) 0 at hStageC
  have hJlen_ov : (steps.length : ℝ) ≤ overhead 10 n := by
    have h1 : steps.length ≤ 2 * dComp n := EllipticNetSphere.oddSteps_length _ _ _ _
    have h1r : (steps.length : ℝ) ≤ 2 * (dComp n : ℝ) := by exact_mod_cast h1
    have hd4 : (dComp n : ℝ) ≤ 4 * √(n : ℝ) := dComp_eq hn1 ▸ d_le_four_sqrt hn4
    have h8 : (8 : ℝ) ≤ overhead 8 n := (nat_const_le_overhead hn4 (k := 8) (by decide)).trans (overhead_mono (by norm_num))
    calc (steps.length : ℝ) ≤ 8 * √(n : ℝ) := by linarith only [h1r, hd4]
      _ ≤ overhead 8 n * overhead 2 n := mul_le_mul h8 (sqrt_le_overhead_two hn4) (Real.sqrt_nonneg _) (overhead_pos _ _).le
      _ = overhead 10 n := by rw [overhead_mul]; norm_num
  have hbS := bSTot_ge_100 s u hn4
  refine ⟨hv_rs', (TwoZoneProg.seq_runs hPrepA (TwoZoneProg.seq_runs hJWhile hStageC)).mono (by omega) (by simp) (by simp) ?_ ?_⟩
  · apply Nat.le_floor
    have hPA_r : ((Nat.floor (overhead (qCpoly + 1700) n * outerOps n) : ℕ) : ℝ) ≤ overhead (2 * qCpoly + 6100) n * outerOps n :=
      (Nat.floor_le (by positivity [overhead_pos (qCpoly + 1700) n, outerOps_nonneg n])).trans
        (mul_le_mul_of_nonneg_right (overhead_mono (by linarith only [qCpoly_nonneg])) (outerOps_nonneg n))
    have hGj_r : (bGJ n : ℝ) ≤ overhead (2 * qCpoly + 6100) n * outerOps n := Nat.floor_le (by positivity [overhead_pos (2 * qCpoly + 6100) n, outerOps_nonneg n])
    have hPp_r : (bPPoly n : ℝ) ≤ overhead (2 * qCpoly + 6100) n * outerOps n :=
      (Nat.floor_le (overhead_pos _ _).le).trans ((overhead_mono (by linarith only [qCpoly_nonneg])).trans (le_mul_of_one_le_right (overhead_pos _ _).le hOO1))
    have h1_oo : (1 : ℝ) ≤ overhead (2 * qCpoly + 6100) n * outerOps n :=
      one_le_mul_of_one_le_of_one_le (one_le_overhead (by linarith only [qCpoly_nonneg])) hOO1
    have h1_10 : (1 : ℝ) ≤ overhead 10 n := one_le_overhead (by norm_num)
    have hA_le : overhead (2 * qCpoly + 6100) n * outerOps n ≤ overhead 10 n * (overhead (2 * qCpoly + 6100) n * outerOps n) :=
      le_mul_of_one_le_left (mul_nonneg (overhead_pos _ _).le (outerOps_nonneg n)) h1_10
    have h100 : 100 * (overhead 10 n * (overhead (2 * qCpoly + 6100) n * outerOps n)) ≤ overhead (2 * qCpoly + 6200) n * outerOps n := by
      have h := (nat_const_le_overhead hn4 (k := 100) (by decide)).trans (overhead_mono (by norm_num : (5 : ℝ) ≤ 90))
      calc _ ≤ overhead 90 n * (overhead 10 n * (overhead (2 * qCpoly + 6100) n * outerOps n)) :=
            mul_le_mul_of_nonneg_right h (by positivity [overhead_pos 10 n, overhead_pos (2 * qCpoly + 6100) n, outerOps_nonneg n])
        _ = overhead (2 * qCpoly + 6200) n * outerOps n := by simp only [← mul_assoc, overhead_mul]; ring_nf
    have hmul_j : (steps.length : ℝ) * ((bGJ n : ℝ) + (bPPoly n : ℝ) + 6) ≤
        overhead 10 n * (8 * (overhead (2 * qCpoly + 6100) n * outerOps n)) :=
      mul_le_mul hJlen_ov (by linarith only [hGj_r, hPp_r, h1_oo]) (by positivity) (overhead_pos _ _).le
    push_cast; linarith only [h100, hmul_j, hA_le, hPA_r, hPp_r, h1_oo]
  · simp only [zero_add, add_zero]
    apply Nat.le_floor
    have hNj_r : (bNJ n : ℝ) ≤ overhead 1310 n * nodes n := Nat.floor_le (by positivity [overhead_pos 1310 n, nodes_nonneg n])
    rw [Nat.cast_mul]
    calc (steps.length : ℝ) * (bNJ n : ℝ)
        ≤ overhead 10 n * (overhead 1310 n * nodes n) := mul_le_mul hJlen_ov hNj_r (Nat.cast_nonneg _) (overhead_pos _ _).le
      _ = overhead 1320 n * nodes n := by rw [← mul_assoc, overhead_mul]; norm_num

end StageRuns

/-! ## Section 3: Master Exported Theorem `queryProg_spec` -/

section MasterSpec

set_option maxHeartbeats 800000 in
/-- **Master Single-Query Outer VM Specification (`queryProg_spec`)**:
Matches the exact contract expected by `Sqrt12/OuterMachine.lean`! -/
theorem queryProg_spec :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (D : BigInput)
        {z₂ : Fin 2 → (Primary.projected D.val.val).1.K} (hz₂ : Chart.Seeds z₂ 0)
        (isLog : Bool) (k₀ : ℕ) (center : ℤ) (H_sh : ℤ) (s u : Word),
        k₀ ≤ aComp (ECIdentity.Rate.bits D.val.val.q) →
        0 ≤ H_sh →
        H_sh ≤ ECIdentity.Shell.budget (aComp (ECIdentity.Rate.bits D.val.val.q))
          (BComp (ECIdentity.Rate.bits D.val.val.q) : ℤ) →
        center.natAbs < (BComp (ECIdentity.Rate.bits D.val.val.q)) ^
          (2 * aComp (ECIdentity.Rate.bits D.val.val.q) + 4) →
        let n := ECIdentity.Rate.bits D.val.val.q
        let hit : Bool := decide (ECIdentity.Shell.sumAt
          (chainWeight ((bigChartInput D).frame hz₂) (YComp n) (dComp n)
            (Primary.projected D.val.val).2 (if isLog then Chart.Input.second else 0))
          (BComp n : ℤ) k₀ center H_sh ≠ 0)
        ∃ G S N₀ L₀ S₀ : ℕ,
          queryProg.Runs S L₀ S₀
            (io ((encode (X_big D, (isLog, k₀, center, H_sh))).bits ++ s) u) (io [] [])
            (io ((encode hit).bits ++ s) u) (io [] [])
            G N₀ ∧
          (G : ℝ) ≤ overhead C n * outerOps n ∧
          (S : ℝ) ≤ ((s.length + u.length : ℕ) : ℝ) + overhead C n * scan n ∧
          (N₀ : ℝ) ≤ overhead C n * nodes n ∧
          (L₀ : ℝ) ≤ overhead C n * nodeTime n ∧
          (S₀ : ℝ) ≤ overhead C n := by
  refine ⟨qCout, by have := qCpoly_nonneg; dsimp only [qCout]; linarith,
    fun D {z₂} hz₂ isLog k₀ center H_sh s u hk₀ hH0 hHle hcen => ?_⟩
  let q : QueryInput := ⟨(D, (isLog, k₀, center, H_sh)), ⟨hk₀, hH0, hHle, hcen⟩⟩
  set n := ECIdentity.Rate.bits D.val.val.q
  set ctx := queryCtx D; set s_col := queryS D; set L := queryL D; set B_tot := queryBTot D; set c0 := queryInitCtrl D
  have hn900 : 900 ≤ n := (outerQ0_spec D.val.property).2.1
  have hn4 : 4 ≤ n := by omega
  have hn1 : 1 < n := by omega
  have hscales := rate_scales_ge_one hn4
  have hOO1 := hscales.1; have hSc1 := hscales.2.1
  have h2_ov : (2 : ℝ) ≤ overhead 1 n := two_le_overhead le_rfl (by omega)
  have h1_poly : (1 : ℝ) ≤ overhead qCpoly n := one_le_overhead qCpoly_nonneg
  obtain ⟨hctx_v, _, hL_le_Btot, _, hc0_v⟩ := qParams_valid D
  have hL_ov : (L : ℝ) ≤ overhead 386 n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := queryL_le_overhead hn900
  have hArrW_p := qArrW_bound D 0 L (zero_le_ov50 n)
    (hL_ov.trans (mul_le_mul_of_nonneg_right (overhead_mono (by norm_num)) (sq_nonneg _)))
  have hctx_p := qCtx_w_bound D 0 (zero_le_ov50 n)
  simp only [zero_add, pow_one] at hArrW_p hctx_p
  have hDu_120 : (D_unit ctx B_tot : ℝ) ≤ overhead 120 n :=
    (by exact_mod_cast D_unit_mono (ctx := ctx) ((le_max_left B_tot _).trans (le_max_left _ _)) : _ ≤ _).trans hctx_p.1
  have hidx := qIdx_bounds D
  set rs0 := List.replicate L (mkZeroRow ctx)
  have hv_rs0 : ValidState ctx L B_tot c0 rs0 :=
    ⟨hc0_v, List.length_replicate, fun r hr => by rw [List.mem_replicate] at hr; rw [hr.2]; exact validRow_mkZeroRow hctx_v⟩
  let brAt : ℕ → ℕ × List Row := fun k => (runBranchStepFn q)^[k] (0, rs0)
  have hbr_inv : ∀ k ≤ 2 ^ s_col, (brAt k).1 = k ∧ ValidState ctx L B_tot c0 (brAt k).2 := by
    intro k hk; induction k with
    | zero => exact ⟨rfl, hv_rs0⟩
    | succ k ih =>
      obtain ⟨h1, hv⟩ := ih (by omega)
      rw [show brAt (k + 1) = runBranchStepFn q (brAt k) from Function.iterate_succ_apply' _ _ _]
      rcases hbk : brAt k with ⟨k', rsk⟩
      rw [hbk] at h1 hv; dsimp only at h1; subst k'
      exact ⟨rfl, (branchBody_runs q hz₂ k hk rsk s u hv).1⟩
  let brHdr : ℕ → Tree := fun k => X_eps (q, k)
  let brRest : ℕ → Word := fun k => arrayBits ((brAt k).2.map encode) ++ s
  have hP_sc : overhead qCpoly n ≤ overhead (qCpoly + 1430) n * scan n :=
    (overhead_mono (by linarith only)).trans (le_mul_of_one_le_right (overhead_pos _ _).le hSc1)
  have h1430 : overhead 1430 n * scan n ≤ overhead (qCpoly + 1430) n * scan n := ov_1430_le_add n
  have h100_sc : 100 * (overhead (qCpoly + 1430) n * scan n) ≤ overhead (qCpoly + 2000) n * scan n := by
    have h := (nat_const_le_overhead hn4 (k := 100) (by decide)).trans (overhead_mono (by norm_num : (5 : ℝ) ≤ 570))
    calc _ ≤ overhead 570 n * (overhead (qCpoly + 1430) n * scan n) := mul_le_mul_of_nonneg_right h (mul_nonneg (overhead_pos _ _).le (scan_nonneg n))
      _ = overhead (qCpoly + 2000) n * scan n := by rw [← mul_assoc, overhead_mul]; ring_nf
  have h130_p : overhead 130 n ≤ overhead qCpoly n := overhead_mono (by linarith only [qCpoly_ge_900])
  have hbrHdr_ov : ∀ k ≤ 2 ^ s_col, ((brHdr k).width : ℝ) ≤ overhead 16 n := fun k hk => by
    have hp : (brHdr k).width = (X_query q).width + (encode k).width + 1 := rfl
    have h1 : (1 : ℝ) ≤ overhead 12 n := one_le_overhead (by norm_num)
    have h3 : (3 : ℝ) ≤ overhead 4 n := const_le_overhead_four hn4 (k := 3) (by decide)
    rw [hp]; push_cast
    calc _ ≤ 3 * overhead 12 n := by linarith only [X_query_width_le_overhead q, hidx.1 k hk, h1]
      _ ≤ overhead 4 n * overhead 12 n := mul_le_mul_of_nonneg_right h3 (overhead_pos _ _).le
      _ = overhead 16 n := by rw [overhead_mul]; norm_num
  have hbr_cond : ∀ k ≤ 2 ^ s_col,
      SpaceRuns epsCondM (io ((brHdr k).bits ++ brRest k) u)
        (io ((Tree.pair (encode (decide (k < 2 ^ s_col))) (brHdr k)).bits ++ brRest k) u)
        (bPPoly n) (bSTot s u n - 4) := fun k hk => by
    have hraw := Classical.choose_spec (Classical.choose_spec (P_spaceRuns_tight P_epsCond)) (q, k) (brRest k) u
    have hw := hbrHdr_ov k hk
    have hp := qPoly_le (C_c := 1) (e := k_ec) hn900 one_le_qCConst (hw.trans (overhead_mono (by linarith only [qCw0_ge_200]))) k_ec_le_qKMax
    simp only [one_mul] at hp
    have hp' : (((X_eps (q, k)).width : ℝ) + 2) ^ k_ec ≤ overhead qCpoly n := by
      simpa [brHdr, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hp
    have hw' : ((X_eps (q, k)).width : ℝ) ≤ overhead qCpoly n :=
      hw.trans ((overhead_mono (by norm_num)).trans h130_p)
    have hv_k := (hbr_inv k hk).2
    have hrl : ((brRest k).length : ℝ) ≤ (arrayWidthBound ctx L : ℝ) + (s.length : ℝ) := by
      have h1 := arrayBits_rows_length_le hv_k.2.1 hv_k.2.2
      simp only [brRest, List.length_append]; exact_mod_cast (show _ ≤ _ by omega)
    have hArrW_1 : (arrayWidthBound ctx L : ℝ) ≤ overhead 1430 n * scan n := hArrW_p.1
    refine hraw.mono (Nat.le_floor hp) (qS_sub_le ?_)
    push_cast
    simp only [real_max_add, max_le_iff]
    repeat' apply And.intro
    all_goals linarith only [hrl, hArrW_1, hp', hw', hP_sc, h1430, h100_sc, h1_poly, hSc1,
      Nat.cast_nonneg (α := ℝ) s.length, Nat.cast_nonneg (α := ℝ) u.length]
  have hEpsWhile := ctrlWhileTZ_runs_rest epsCondM branchBodyProg brHdr brRest
    (fun k => decide (k < 2 ^ s_col)) u
    (2 ^ s_col) (bPPoly n) (bSTot s u n - 4) (bGBr n) (bNBr n) (bSTot s u n - 4) (bLNode n) (bS0Tot n)
    (fun k hk => decide_eq_true hk) (decide_eq_false (lt_irrefl _)) hbr_cond
    (fun k hk => by
      have hinv := hbr_inv k hk.le
      have hsucc : (brAt (k + 1)).2 = (runBranchStepFn q (k, (brAt k).2)).2 := by
        rw [show brAt (k + 1) = runBranchStepFn q (brAt k) from Function.iterate_succ_apply' _ _ _]
        conv_lhs => rw [show brAt k = (k, (brAt k).2) from Prod.ext hinv.1 rfl]
      simpa only [brHdr, brRest, hsucc] using (branchBody_runs q hz₂ k hk (brAt k).2 s u hinv.2).2)
  -- Phase 0 (`initM`) & Phase 2 (`finM`):
  have hi1 := Classical.choose_spec (Classical.choose_spec (P_spaceRuns_tight P_qInit)) q s u
  have hi2 := unpairTag_space (brHdr 0) (encode (L, encode (mkZeroRow ctx))) s u
  have hi3 := stash_space (brHdr 0) ((encode (L, encode (mkZeroRow ctx))).bits ++ s) u
  have hi4 := Classical.choose_spec (Classical.choose_spec allocArray_space) L (encode (mkZeroRow ctx)) s ((brHdr 0).bits ++ u)
  rw [show List.replicate L (encode (mkZeroRow ctx)) = rs0.map encode by simp [rs0]] at hi4
  have hi5 := restore_space (brHdr 0) (brRest 0) u
  have hInit := TwoZoneProg.liftR_runs (inner := innerMachine) (l := io [] []) (L₀ := bLNode n)
    (seq_space hi1 (seq_space hi2 (seq_space hi3 (seq_space hi4 hi5))))
  have hv_F := (hbr_inv (2 ^ s_col) le_rfl).2
  have hf1 := Classical.choose_spec (Classical.choose_spec (P_spaceRuns_tight P_qFinPrep)) (q, 2 ^ s_col) (brRest (2 ^ s_col)) u
  have hf2 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec evalAtOneNeZeroFn_spaceRuns))
    ctx L B_tot c0 (brAt (2 ^ s_col)).2 s u hv_F
  have hFin := TwoZoneProg.liftR_runs (inner := innerMachine) (l := io [] []) (L₀ := bLNode n) (seq_space hf1 hf2)
  rw [show evalAtOneNeZeroFn (c0, (brAt (2 ^ s_col)).2) = _ from runQueryBool_agrees q hz₂] at hFin
  have hAll := TwoZoneProg.seq_runs hInit (TwoZoneProg.seq_runs hEpsWhile hFin)
  have hzr_w : (encode (mkZeroRow ctx)).width ≤ rowWidthBound ctx := width_encode_row_le (validRow_mkZeroRow hctx_v)
  have hrw_120 : (rowWidthBound ctx : ℝ) ≤ overhead 120 n :=
    (by exact_mod_cast (show rowWidthBound ctx ≤ D_unit ctx B_tot by unfold D_unit; omega) : _ ≤ _).trans hDu_120
  have hL_sz_120 : (L.size : ℝ) ≤ overhead 120 n :=
    (by exact_mod_cast (show L.size ≤ D_unit ctx B_tot by
      have hsz : L.size ≤ B_tot.size := Nat.size_le_size hL_le_Btot
      unfold D_unit ctrlWidthBound numIRegs; omega) : _ ≤ _).trans hDu_120
  have hp_qi := qPoly_le (C_c := 1) (e := k_qi) hn900 one_le_qCConst ((X_query_width_le_overhead q).trans (overhead_mono (by linarith only [qCw0_ge_200]))) k_qi_le_qKMax
  have hp_fp := qPoly_le (C_c := 1) (e := k_fp) hn900 one_le_qCConst ((hbrHdr_ov (2 ^ s_col) le_rfl).trans (overhead_mono (by linarith only [qCw0_ge_200]))) k_fp_le_qKMax
  have hp_al : ((C_al * (L.size + (encode (mkZeroRow ctx)).width + 2) ^ k_al : ℕ) : ℝ) ≤ overhead qCpoly n :=
    qPoly_le hn900 C_al_le_qCConst (by
      have h1 : ((encode (mkZeroRow ctx)).width : ℝ) ≤ overhead 120 n := (Nat.cast_le.mpr hzr_w).trans hrw_120
      push_cast
      calc _ ≤ 2 * overhead 120 n := by linarith only [hL_sz_120, h1]
        _ ≤ overhead 10 n * overhead 120 n := mul_le_mul_of_nonneg_right (h2_ov.trans (overhead_mono (by norm_num))) (overhead_pos _ _).le
        _ = overhead 130 n := by rw [overhead_mul]; norm_num
        _ ≤ overhead (qCw0 + 15) n := overhead_mono (by linarith only [qCw0_ge_200])) k_al_le_qKMax
  have hp_ev : ((C_ev * (D_unit ctx B_tot + 2) ^ k_ev : ℕ) : ℝ) ≤ overhead qCpoly n :=
    qPoly_le hn900 C_ev_le_qCConst (hDu_120.trans (overhead_mono (by linarith only [qCw0_ge_200]))) k_ev_le_qKMax
  simp only [one_mul] at hp_qi hp_fp
  refine ⟨bGTot n, bSTot s u n, bN0Tot n, bLNode n, bS0Tot n, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `queryProg.Runs`
    refine hAll.mono ?_ (by simp) (by simp [width_io_two]) ?_ ?_
    · -- Space `≤ bSTot s u n`
      have hbS := bSTot_ge_100 s u hn4
      have hS0 : ∀ x : ℕ, (x : ℝ) + (0 : ℕ) ≤ ((s.length + u.length : ℕ) : ℝ) + overhead (qCpoly + 2000) n * scan n → x ≤ bSTot s u n :=
        fun x hx => by simpa [bSTot] using qS_sub_le (pad := 0) hx
      have hmax_r : ∀ x y : ℕ, (x : ℝ) + (0 : ℕ) ≤ ((s.length + u.length : ℕ) : ℝ) + overhead (qCpoly + 2000) n * scan n →
          (y : ℝ) + (0 : ℕ) ≤ ((s.length + u.length : ℕ) : ℝ) + overhead (qCpoly + 2000) n * scan n →
          ((max x y : ℕ) : ℝ) + (0 : ℕ) ≤ ((s.length + u.length : ℕ) : ℝ) + overhead (qCpoly + 2000) n * scan n := fun x y hx hy => by
        rw [Nat.cast_max, real_max_add]; exact max_le hx hy
      have hXq_p : ((X_query q).width : ℝ) ≤ overhead qCpoly n := (X_query_width_le_overhead q).trans ((overhead_mono (by norm_num)).trans h130_p)
      have hbr0_p : ((brHdr 0).width : ℝ) ≤ overhead qCpoly n := (hbrHdr_ov 0 (Nat.zero_le _)).trans ((overhead_mono (by norm_num)).trans h130_p)
      have hbrF_p : ((X_eps (q, 2 ^ s_col)).width : ℝ) ≤ overhead qCpoly n := (hbrHdr_ov (2 ^ s_col) le_rfl).trans ((overhead_mono (by norm_num)).trans h130_p)
      have hLr_p : ((encode (L, encode (mkZeroRow ctx))).width : ℝ) ≤ 4 * overhead qCpoly n := by
        change (((encode L).width + (encode (mkZeroRow ctx)).width + 1 : ℕ) : ℝ) ≤ _; rw [width_encode_nat]; push_cast
        have h1 := hL_sz_120.trans ((overhead_mono (by norm_num)).trans h130_p)
        have h2 := ((Nat.cast_le.mpr hzr_w).trans hrw_120).trans ((overhead_mono (by norm_num)).trans h130_p)
        linarith only [h1, h2, h1_poly]
      have hr0_l := arrayBits_rows_length_le hv_rs0.2.1 hv_rs0.2.2
      have hrF_l := arrayBits_rows_length_le hv_F.2.1 hv_F.2.2
      have hL_al : L * (2 * (encode (mkZeroRow ctx)).width + 1) + 1 ≤ arrayWidthBound ctx L :=
        Nat.add_le_add_right (Nat.mul_le_mul_left L (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hzr_w) 1)) 1
      have hp_qi' : (((X_query q).width : ℝ) + 2) ^ k_qi ≤ overhead qCpoly n := by simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hp_qi
      have hp_fp' : (((X_eps (q, 2 ^ s_col)).width : ℝ) + 2) ^ k_fp ≤ overhead qCpoly n := by simpa [brHdr, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hp_fp
      have hp_al' : (C_al : ℝ) * ((L.size : ℝ) + ((encode (mkZeroRow ctx)).width : ℝ) + 2) ^ k_al ≤ overhead qCpoly n := by simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hp_al
      have hp_ev' : (C_ev : ℝ) * ((D_unit ctx B_tot : ℝ) + 2) ^ k_ev ≤ overhead qCpoly n := by simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hp_ev
      have h1 : ((arrayBits (rs0.map encode)).length : ℝ) ≤ overhead (qCpoly + 1430) n * scan n := (Nat.cast_le.mpr hr0_l).trans (hArrW_p.1.trans h1430)
      have h2 : ((arrayBits ((brAt (2 ^ s_col)).2.map encode)).length : ℝ) ≤ overhead (qCpoly + 1430) n * scan n := (Nat.cast_le.mpr hrF_l).trans (hArrW_p.1.trans h1430)
      have h3 : ((L * (2 * (encode (mkZeroRow ctx)).width + 1) + 1 : ℕ) : ℝ) ≤ overhead (qCpoly + 1430) n * scan n := (Nat.cast_le.mpr hL_al).trans (hArrW_p.1.trans h1430)
      have h4 : (arrayWidthBound ctx L : ℝ) ≤ overhead (qCpoly + 1430) n * scan n := hArrW_p.1.trans h1430
      refine max_le ?_ (max_le (by omega) ?_)
      · -- `initM` space
        have h1' : ((arrayBits ((brAt 0).2.map encode)).length : ℝ) ≤ overhead (qCpoly + 1430) n * scan n := h1
        have h3' : (L : ℝ) * (2 * ((encode (mkZeroRow ctx)).width : ℝ) + 1) + 1 ≤ overhead (qCpoly + 1430) n * scan n := by
          simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using h3
        apply hS0
        repeat' (with_reducible apply hmax_r)
        all_goals
          try dsimp only [brRest]
          repeat' rw [List.length_append]
          repeat' rw [Tree.bits_length]
          simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_max, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
          repeat' rw [real_max_add]
          repeat' rw [real_add_max]
          repeat' rw [real_max_add]
          repeat' rw [max_le_iff]
          repeat' apply And.intro
          all_goals linarith only [h1, h1', h3, h3', hp_qi', hp_al', hXq_p, hbr0_p, hLr_p, hP_sc, h100_sc, h1_poly, hSc1,
            Nat.cast_nonneg (α := ℝ) s.length, Nat.cast_nonneg (α := ℝ) u.length]
      · -- `finM` space (`max hf1 hf2`)
        apply hS0; apply hmax_r
        · simp only [List.length_append, brRest, Nat.cast_zero, add_zero,
            Nat.cast_add, Nat.cast_max, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, real_max_add, max_le_iff]
          constructor <;> linarith only [h2, hp_fp', hbrF_p, hP_sc, h100_sc, h1_poly, hSc1,
            Nat.cast_nonneg (α := ℝ) s.length, Nat.cast_nonneg (α := ℝ) u.length]
        · have h5 : ((arrayWidthBound ctx L + max s.length u.length + C_ev * (D_unit ctx B_tot + 2) ^ k_ev : ℕ) : ℝ) =
              (arrayWidthBound ctx L : ℝ) + max (s.length : ℝ) (u.length : ℝ) + ((C_ev * (D_unit ctx B_tot + 2) ^ k_ev : ℕ) : ℝ) := by
            push_cast; rfl
          rw [Nat.cast_zero, add_zero, h5, real_add_max, real_max_add, max_le_iff, Nat.cast_add]
          constructor <;> linarith only [h4, hp_ev, hP_sc, h100_sc, h1_poly, hSc1,
            Nat.cast_nonneg (α := ℝ) s.length, Nat.cast_nonneg (α := ℝ) u.length]
    · -- Time `≤ bGTot n`
      apply Nat.le_floor
      have h2s := two_pow_s_le_overhead hn900
      have hGbr_r : (bGBr n : ℝ) ≤ overhead (2 * qCpoly + 6200) n * outerOps n := Nat.floor_le (by positivity [overhead_pos (2 * qCpoly + 6200) n, outerOps_nonneg n])
      have hPp_r : (bPPoly n : ℝ) ≤ overhead (2 * qCpoly + 6200) n * outerOps n :=
        (Nat.floor_le (overhead_pos _ _).le).trans ((overhead_mono (by linarith only [qCpoly_nonneg])).trans (le_mul_of_one_le_right (overhead_pos _ _).le hOO1))
      have h1_oo : (1 : ℝ) ≤ overhead (2 * qCpoly + 6200) n * outerOps n :=
        one_le_mul_of_one_le_of_one_le (one_le_overhead (by linarith only [qCpoly_nonneg])) hOO1
      have hP_oo : overhead qCpoly n ≤ overhead (2 * qCpoly + 6200) n * outerOps n :=
        (overhead_mono (by linarith only [qCpoly_nonneg])).trans (le_mul_of_one_le_right (overhead_pos _ _).le hOO1)
      have hY2_8 : (SqrtTwelveRate.Y n : ℝ) ^ 2 ≤ outerOps n := by
        unfold outerOps; exact pow_le_pow_right₀ (by unfold SqrtTwelveRate.Y; exact_mod_cast Nat.one_le_pow _ _ (by have := EllipticNetSphere.B_ge_five hn1; omega)) (by decide)
      have hL1_oo : ((L + 1 : ℕ) : ℝ) * overhead qCpoly n ≤ overhead (2 * qCpoly + 6200) n * outerOps n := by
        have hL1 : ((L + 1 : ℕ) : ℝ) ≤ overhead 387 n * outerOps n := by
          have h1 : (1 : ℝ) ≤ overhead 386 n * outerOps n := one_le_mul_of_one_le_of_one_le (one_le_overhead (by norm_num)) hOO1
          push_cast
          calc _ ≤ 2 * (overhead 386 n * outerOps n) := by have := hL_ov.trans (mul_le_mul_of_nonneg_left hY2_8 (overhead_pos _ _).le); linarith
            _ ≤ overhead 1 n * (overhead 386 n * outerOps n) := mul_le_mul_of_nonneg_right h2_ov (mul_nonneg (overhead_pos _ _).le (outerOps_nonneg n))
            _ = overhead 387 n * outerOps n := by rw [← mul_assoc, overhead_mul]; norm_num
        calc _ ≤ (overhead 387 n * outerOps n) * overhead qCpoly n := mul_le_mul_of_nonneg_right hL1 (overhead_pos _ _).le
          _ = overhead (qCpoly + 387) n * outerOps n := by rw [mul_comm (overhead 387 n * outerOps n), ← mul_assoc, overhead_mul]
          _ ≤ overhead (2 * qCpoly + 6200) n * outerOps n := mul_le_mul_of_nonneg_right (overhead_mono (by linarith only [qCpoly_nonneg])) (outerOps_nonneg n)
      have hAl_oo : ((C_al * (L + 1) * (L.size + (encode (mkZeroRow ctx)).width + 2) ^ k_al : ℕ) : ℝ) ≤ overhead (2 * qCpoly + 6200) n * outerOps n := by
        have hre : C_al * (L + 1) * (L.size + (encode (mkZeroRow ctx)).width + 2) ^ k_al = (L + 1) * (C_al * (L.size + (encode (mkZeroRow ctx)).width + 2) ^ k_al) := by ring
        rw [hre, Nat.cast_mul]; exact (mul_le_mul_of_nonneg_left hp_al (Nat.cast_nonneg _)).trans hL1_oo
      have hEv_oo : ((C_ev * (L + 1) * (D_unit ctx B_tot + 2) ^ k_ev : ℕ) : ℝ) ≤ overhead (2 * qCpoly + 6200) n * outerOps n := by
        have hre : C_ev * (L + 1) * (D_unit ctx B_tot + 2) ^ k_ev = (L + 1) * (C_ev * (D_unit ctx B_tot + 2) ^ k_ev) := by ring
        rw [hre, Nat.cast_mul]; exact (mul_le_mul_of_nonneg_left hp_ev (Nat.cast_nonneg _)).trans hL1_oo
      have h1_15 : (1 : ℝ) ≤ overhead 15 n := one_le_overhead (by norm_num)
      have hA_le : overhead (2 * qCpoly + 6200) n * outerOps n ≤ overhead 15 n * (overhead (2 * qCpoly + 6200) n * outerOps n) :=
        le_mul_of_one_le_left (mul_nonneg (overhead_pos _ _).le (outerOps_nonneg n)) h1_15
      have h100 : 100 * (overhead 15 n * (overhead (2 * qCpoly + 6200) n * outerOps n)) ≤ overhead (2 * qCpoly + 6300) n * outerOps n := by
        have h := (nat_const_le_overhead hn4 (k := 100) (by decide)).trans (overhead_mono (by norm_num : (5 : ℝ) ≤ 85))
        calc _ ≤ overhead 85 n * (overhead 15 n * (overhead (2 * qCpoly + 6200) n * outerOps n)) :=
              mul_le_mul_of_nonneg_right h (by positivity [overhead_pos 15 n, overhead_pos (2 * qCpoly + 6200) n, outerOps_nonneg n])
          _ = overhead (2 * qCpoly + 6300) n * outerOps n := by simp only [← mul_assoc, overhead_mul]; ring_nf
      have hmul_e : ((2 ^ s_col : ℕ) : ℝ) * ((bGBr n : ℝ) + (bPPoly n : ℝ) + 6) ≤
          overhead 15 n * (8 * (overhead (2 * qCpoly + 6200) n * outerOps n)) :=
        mul_le_mul h2s (by linarith only [hGbr_r, hPp_r, h1_oo]) (by positivity) (overhead_pos _ _).le
      have hbr0_p : ((brHdr 0).width : ℝ) ≤ overhead qCpoly n := (hbrHdr_ov 0 (Nat.zero_le _)).trans ((overhead_mono (by norm_num)).trans h130_p)
      have hp_fp' : (((X_eps (q, 2 ^ s_col)).width : ℝ) + 2) ^ k_fp ≤ overhead qCpoly n := by
        simpa [brHdr, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hp_fp
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at *
      linarith only [h100, hmul_e, hA_le, hAl_oo, hEv_oo, hp_qi, hp_fp', hbr0_p, hPp_r, hP_oo, h1_oo]
    · -- Inner calls `≤ bN0Tot n`
      simp only [zero_add, add_zero]
      apply Nat.le_floor
      have hNbr_r : (bNBr n : ℝ) ≤ overhead 1320 n * nodes n := Nat.floor_le (by positivity [overhead_pos 1320 n, nodes_nonneg n])
      rw [Nat.cast_mul]
      calc ((2 ^ s_col : ℕ) : ℝ) * (bNBr n : ℝ)
          ≤ overhead 15 n * (overhead 1320 n * nodes n) := mul_le_mul (two_pow_s_le_overhead hn900) hNbr_r (Nat.cast_nonneg _) (overhead_pos _ _).le
        _ = overhead 1335 n * nodes n := by rw [← mul_assoc, overhead_mul]; norm_num
        _ ≤ overhead 1350 n * nodes n := mul_le_mul_of_nonneg_right (overhead_mono (by norm_num)) (nodes_nonneg n)
  · exact (Nat.floor_le (by positivity [overhead_pos (2 * qCpoly + 6300) n, outerOps_nonneg n])).trans
      (mul_le_mul_of_nonneg_right (overhead_mono (by dsimp only [qCout]; linarith only [qCpoly_nonneg])) (outerOps_nonneg n))
  · dsimp only [bSTot]; push_cast
    have h1 : (Nat.floor (overhead (qCpoly + 2000) n * scan n) : ℝ) ≤ overhead qCout n * scan n :=
      (Nat.floor_le (by positivity [overhead_pos (qCpoly + 2000) n, scan_nonneg n])).trans
        (mul_le_mul_of_nonneg_right (overhead_mono (by dsimp only [qCout]; linarith only [qCpoly_nonneg])) (scan_nonneg n))
    linarith only [h1]
  · exact (Nat.floor_le (by positivity [overhead_pos 1350 n, nodes_nonneg n])).trans
      (mul_le_mul_of_nonneg_right (overhead_mono (by dsimp only [qCout]; linarith only [qCpoly_nonneg])) (nodes_nonneg n))
  · exact (Nat.floor_le (by positivity [overhead_pos innerBudgetsCL0 n, nodeTime_nonneg n])).trans
      (mul_le_mul_of_nonneg_right (overhead_mono (by
        dsimp only [qCout]; linarith [innerCL0_le_qCw0, qCw0_le_qCpoly, qCpoly_nonneg])) (nodeTime_nonneg n))
  · exact (Nat.floor_le (overhead_pos _ _).le).trans
      (overhead_mono (by dsimp only [qCout]; linarith only [qCpoly_nonneg]))

end MasterSpec

end Sqrt12.OuterQueryVM

#print axioms Sqrt12.OuterQueryVM.queryProg_spec
