import Sqrt12.OuterBranchVM
import Sqrt12.OuterQueryGroupVM1
import Sqrt12.OuterQueryBuildPT
import Mathlib.Tactic

/-!
# Outer Single-Query Semantics, `TwoZoneProg` Assembly, & Algebraic Correctness (`OuterQueryAlg`)

Defines the single-query two-zone program `queryProg : TwoZoneProg InnerMachine.innerMachine`,
its pure functional semantics `runQueryBool`, `ValidMemState` preservation (`runGroupFn_valid`),
inner-call node budget dispatch (`buildGroupRunCtx_node_budgets`), and exact algebraic correctness
(`runQueryBool_agrees`).

Resource bounds & the exported `queryProg_spec` theorem live in `Sqrt12/OuterQueryVM.lean`.
-/

namespace Sqrt12.OuterQueryAlg

open Finset BigOperators Polynomial PowerSeries
open ECSolve ECSolve.Primary ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT ECSolve.TraceCRT.BinaryPT.StackVM
open ECSolve.TraceCRT.BinaryPT.SingleTape
open ECIdentity ECIdentity.Rate ECIdentity.Sector ECIdentity.Uniqueness
open SqrtTwelveRate
open Sqrt12.TwoZoneTape Sqrt12.TwoZoneDSL Sqrt12.PTKit Sqrt12.ParamsPT Sqrt12.SeriesOps Sqrt12.ChartSeedLinear
open Sqrt12.PadicLift Sqrt12.EllipticNetSphere Sqrt12.TateSphereBridge
open Sqrt12.NodeTypes Sqrt12.QuadFormBuild Sqrt12.GroupLayout Sqrt12.NodeInputBridge
open Sqrt12.SphereGroupExp Sqrt12.SphereGroupBridge Sqrt12.SphereRecovery
open Sqrt12.CurveNetBridge Sqrt12.CurveNetBridgePT Sqrt12.CurveSetupPT Sqrt12.BranchPrepPT
open Sqrt12.ArrayScanVM Sqrt12.OuterArrayVM Sqrt12.DenomMemoVM
open Sqrt12.InnerMachine Sqrt12.OuterParams Sqrt12.OuterBudgets Sqrt12.OuterPrepPT
open Sqrt12.OuterGroupPT Sqrt12.OuterNodeBuildPT Sqrt12.OuterFieldBridge
open Sqrt12.OuterVMKit Sqrt12.OuterBranchVM1 Sqrt12.OuterBranchVM2 Sqrt12.OuterBranchVM
open Sqrt12.OuterNodeEvalVM Sqrt12.OuterQueryHelpers Sqrt12.OuterQueryGroupVM Sqrt12.OuterQueryBuildPT

/-! ## Section 1: Pure Outer Query Semantics & `TwoZoneProg` Assembly -/

section OuterQueryDef

/-- Canonical `(p, fRem)` ring context for a `BigInput`. -/
def queryCtx (D : BigInput) : RingCtx :=
  let B_pres := (Primary.projected D.val.val).1.presentation
  (B_pres.p, fRemOfPres B_pres)

/-- Canonical sphere column count `s = sphereCols a d g`. -/
def queryS (D : BigInput) : ℕ :=
  let n := ECIdentity.Rate.bits D.val.val.q
  sphereCols (aComp n) (dComp n) (gComp n)

/-- Canonical series array length `L = outerKDeg n + 1`. -/
def queryL (D : BigInput) : ℕ :=
  outerKDeg (ECIdentity.Rate.bits D.val.val.q) + 1

/-- Canonical per-branch memory length `Mlen_br = totalBranchSlots s * L`. -/
def queryMlenBr (D : BigInput) : ℕ :=
  totalBranchSlots (queryS D) * queryL D

/-- Canonical controller register bound `B_tot = seriesMemLen (s - 1) L 0`. -/
def queryBTot (D : BigInput) : ℕ :=
  seriesMemLen (queryS D - 1) (queryL D) 0

/-- Canonical initial controller `mkInitCtrl ctx L (s - 1) 0`. -/
def queryInitCtrl (D : BigInput) : Ctrl :=
  mkInitCtrl (queryCtx D) (queryL D) (queryS D - 1) 0

/-- Canonical odd-step decomposition list for `M`. -/
def queryOddSteps (D : BigInput) : List (ℕ × ℕ) :=
  let n := ECIdentity.Rate.bits D.val.val.q
  oddSteps (YComp n) (dComp n) 0 (Primary.projected D.val.val).2

/-- Number of sector choices `(g + 2) ^ (h_j + 1)` at chain step `j`. -/
def querySigmaCount (D : BigInput) (j : ℕ) : ℕ :=
  let n := ECIdentity.Rate.bits D.val.val.q
  (gComp n + 2) ^ (((queryOddSteps D).getD j (1, 0)).2 + 1)

/-- Pure one-step `σIdx` loop update over `(σIdx, (c_tot, rs_tot, mem_br))`. -/
noncomputable def runSigmaStepFn (q : QueryInput) (j : ℕ)
    (st : ℕ × MemState) : ℕ × MemState :=
  let σIdx := st.1
  let grc := buildGroupRunCtx q.val.1 q.val.2 j σIdx
  let res := runGroupFn grc st.2.1 st.2.2.1 st.2.2.2
  (σIdx + 1, (res.1, res.2.1, res.2.2))

/-- Pure one-step `j` loop update over `(j, (c_tot, rs_tot, mem_br))`. -/
noncomputable def runJStepFn (q : QueryInput) (st : ℕ × MemState) : ℕ × MemState :=
  let j := st.1
  let st' := (runSigmaStepFn q j)^[querySigmaCount q.val.1 j] (0, st.2)
  (j + 1, st'.2)

/-- Pure one-step `εIdx` branch update over `(εIdx, rs_tot)` (column `1` accumulates `totalJet`). -/
noncomputable def runBranchStepFn (q : QueryInput) (st : ℕ × List Row) : ℕ × List Row :=
  let D := q.val.1
  let εIdx := st.1
  let rs_tot0 := st.2
  let ctx := queryCtx D
  let L := queryL D
  let Mlen_br := queryMlenBr D
  let c0 := queryInitCtrl D
  let rs_tot1 := (runScanFn 0 0 0 0 (c0, rs_tot0)).2
  let b := mkBranchScalarInput D εIdx
  let mem_br0 := List.replicate Mlen_br (rZero ctx.2.length)
  let rs_work0 := List.replicate L (mkZeroRow ctx)
  let mem_br1 := (branchPrepStageFn (b, (c0, rs_work0, mem_br0))).2.2.2
  let st_j := (runJStepFn q)^[(queryOddSteps D).length] (0, (c0, rs_tot1, mem_br1))
  let st_fin := (finalizeBranchFn ((), st_j.2)).2
  (εIdx + 1, st_fin.2.1)

/-- Complete pure outer query function returning `hit : Bool` directly from `q : QueryInput`. -/
noncomputable def runQueryBool (q : QueryInput) : Bool :=
  let D := q.val.1
  let rs0 := List.replicate (queryL D) (mkZeroRow (queryCtx D))
  let stF := (runBranchStepFn q)^[2 ^ queryS D] (0, rs0)
  evalAtOneNeZeroFn (queryInitCtrl D, stF.2)

/-! ### `BinaryPT.P` Loop & Tape-Wiring Primitives -/

abbrev EpsState := QueryInput × ℕ
def X_eps (p : EpsState) : Tree := encode (X_query p.1, p.2)

abbrev JState := (QueryInput × ℕ × Ctrl) × ℕ
def X_j (p : JState) : Tree := encode ((X_query p.1.1, (p.1.2.1, p.1.2.2)), p.2)

abbrev SigState :=
  { p : ((QueryInput × ℕ × Ctrl) × ℕ) × ℕ // p.1.2 < (queryOddSteps p.1.1.1.val.1).length }
def X_sig (p : SigState) : Tree :=
  encode (((X_query p.val.1.1.1, (p.val.1.1.2.1, p.val.1.1.2.2)), p.val.1.2), p.val.2)

abbrev AfterZeroState := (QueryInput × ℕ) × Ctrl
def X_az (p : AfterZeroState) : Tree := encode ((X_query p.1.1, p.1.2), p.2)

private lemma P_queryCtx_and_params {I : Type} {X : I → Tree} {q : I → QueryInput}
    (hq : TraceCRT.BinaryPT.Sub X_query X q) :
    P X (fun i => queryCtx (q i).val.1) ∧
    Small X (fun i => (queryCtx (q i).val.1).2.length) ∧
    P X (fun i => queryS (q i).val.1) ∧
    Small X (fun i => queryS (q i).val.1) ∧
    P X (fun i => queryL (q i).val.1) ∧
    P X (fun i => queryMlenBr (q i).val.1) ∧
    P X (fun i => queryInitCtrl (q i).val.1) ∧
    P X (fun i => queryOddSteps (q i).val.1) := by
  have hD : TraceCRT.BinaryPT.Sub X_big X (fun i => (q i).val.1) := sub_X_big_of_query.pull hq
  have hproj := (P_X_pad_projected.pull sub_X_big).pull hD
  have hV := hproj.fst; have hM := hproj.snd
  have hF := InputBits.presentation hV
  have hp := InputBits.prime hF
  have hfRem := P_fRemOfPres hF
  have hctx : P X (fun i => queryCtx (q i).val.1) := hp.pair hfRem
  have hrem_sm : Small X (fun i => (queryCtx (q i).val.1).2.length) := hfRem.length_small
  have hs := (P_X_pad_s.pull sub_X_big).pull hD
  have hss := (small_X_pad_s.pull sub_X_big).pull hD
  have hb0 := OuterVMKit.P_mkBranchScalarInput hD (P.const X 0)
  have hK : P X (fun i => outerKDeg (ECIdentity.Rate.bits (q i).val.1.val.val.q)) :=
    P.of_raw hb0.raw.left.left.right.right.right.left
  have hL : P X (fun i => queryL (q i).val.1) := hK.nadd (P.const X 1)
  have htb : P X (fun i => totalBranchSlots (queryS (q i).val.1)) := by
    have hbw : P X (fun i => branchWorkSlots (queryS (q i).val.1)) :=
      (((P.const X 11).nadd ((P.const X 4).nmul hs)).nadd (hs.nmul hs)).congr fun _ => rfl
    have hgc : P X (fun i => groupUnitCount (queryS (q i).val.1)) :=
      (((P.const X 2).nadd ((P.const X 2).nmul hs)).nadd (hs.nmul hs)).congr fun _ => rfl
    exact hbw.nadd ((P.const X 2).nmul hgc)
  have hMlen : P X (fun i => queryMlenBr (q i).val.1) := htb.nmul hL
  have hc0 : P X (fun i => queryInitCtrl (q i).val.1) :=
    P_mkInitCtrl hctx hrem_sm hL (hs.nsub (P.const X 1)) (P.const X 0)
  have hd := (P_X_pad_d.pull sub_X_big).pull hD
  have hY := (P_X_pad_Y.pull sub_X_big).pull hD
  have hsm_bits := (small_X_pad_bits.pull sub_X_big).pull hD
  have hsd : Small X (fun i => dComp (ECIdentity.Rate.bits (q i).val.1.val.val.q)) :=
    hsm_bits.mono fun i => by
      have hn900 := (outerQ0_spec (q i).val.1.val.property).2.1
      rw [dComp_eq (by omega)]
      have h1 := d_le_four_sqrt (by omega : 4 ≤ ECIdentity.Rate.bits (q i).val.1.val.val.q)
      have hsq : (30 : ℝ) ≤ √(ECIdentity.Rate.bits (q i).val.1.val.val.q : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn900
      have : 4 * √(ECIdentity.Rate.bits (q i).val.1.val.val.q : ℝ) ≤
          (ECIdentity.Rate.bits (q i).val.1.val.val.q : ℝ) := by
        nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ECIdentity.Rate.bits (q i).val.1.val.val.q)]
      exact_mod_cast h1.trans this
  have hsteps : P X (fun i => queryOddSteps (q i).val.1) := P_oddSteps hY hd hsd hM
  exact ⟨hctx, hrem_sm, hs, hss, hL, hMlen, hc0, hsteps⟩

theorem P_qInit :
    P X_query (fun q : QueryInput => ((X_query q, (0 : ℕ)), (queryL q.val.1, encode (mkZeroRow (queryCtx q.val.1))))) := by
  have hq : TraceCRT.BinaryPT.Sub X_query X_query id := P.input X_query
  obtain ⟨hctx, hrem_sm, _, _, hL, _, _, _⟩ := P_queryCtx_and_params hq
  have hz : P X_query (fun q => encode (mkZeroRow (queryCtx q.val.1))) :=
    P.of_raw (P_mkZeroRow hctx hrem_sm).raw
  exact ((P.input X_query).pair (P.const X_query (0 : ℕ))).pair (hL.pair hz)

theorem P_epsCond :
    P X_eps (fun p : EpsState => (decide (p.2 < 2 ^ queryS p.1.val.1), X_eps p)) := by
  have hq : TraceCRT.BinaryPT.Sub X_query X_eps (fun p => p.1) := P.of_raw (P.input X_eps).raw.left
  have hε : P X_eps (fun p : EpsState => p.2) := P.of_raw (P.input X_eps).raw.right
  obtain ⟨_, _, hs, hss, _, _, _, _⟩ := P_queryCtx_and_params hq
  exact (hε.nlt ((P.const X_eps 2).npow hs hss)).pair (P.input X_eps)

theorem P_brPrepZero :
    P X_eps (fun p : EpsState => (X_eps p, queryInitCtrl p.1.val.1)) := by
  have hq : TraceCRT.BinaryPT.Sub X_query X_eps (fun p => p.1) := P.of_raw (P.input X_eps).raw.left
  obtain ⟨_, _, _, _, _, _, hc0, _⟩ := P_queryCtx_and_params hq
  exact (P.input X_eps).pair hc0

theorem P_brAfterZero :
    P X_az (fun p : AfterZeroState =>
      (X_eps p.1, (queryMlenBr p.1.1.val.1, encode (rZero (queryCtx p.1.1.val.1).2.length)))) := by
  have hq : TraceCRT.BinaryPT.Sub X_query X_az (fun p => p.1.1) := P.of_raw (P.input X_az).raw.left.left
  obtain ⟨hctx, hrem_sm, _, _, _, hMlen, _, _⟩ := P_queryCtx_and_params hq
  have hrz : P X_az (fun p => encode (rZero (queryCtx p.1.1.val.1).2.length)) :=
    P.of_raw (OuterVMKit.P_rZero hctx.snd.length hrem_sm).raw
  exact (P.of_raw (P.input X_az).raw.left).pair (hMlen.pair hrz)

theorem P_brPrepStageA :
    P X_eps (fun p : EpsState => (X_eps p, (queryL p.1.val.1, encode (mkZeroRow (queryCtx p.1.val.1))))) := by
  have hq : TraceCRT.BinaryPT.Sub X_query X_eps (fun p => p.1) := P.of_raw (P.input X_eps).raw.left
  obtain ⟨hctx, hrem_sm, _, _, hL, _, _, _⟩ := P_queryCtx_and_params hq
  have hzr : P X_eps (fun p => encode (mkZeroRow (queryCtx p.1.val.1))) :=
    P.of_raw (P_mkZeroRow hctx hrem_sm).raw
  exact (P.input X_eps).pair (hL.pair hzr)

theorem P_brStartStageA :
    P X_eps (fun p : EpsState => (X_eps p, (mkBranchScalarInput p.1.val.1 p.2, queryInitCtrl p.1.val.1))) := by
  have hq : TraceCRT.BinaryPT.Sub X_query X_eps (fun p => p.1) := P.of_raw (P.input X_eps).raw.left
  have hε : P X_eps (fun p : EpsState => p.2) := P.of_raw (P.input X_eps).raw.right
  have hD : TraceCRT.BinaryPT.Sub X_big X_eps (fun p => p.1.val.1) := sub_X_big_of_query.pull hq
  obtain ⟨_, _, _, _, _, _, hc0, _⟩ := P_queryCtx_and_params hq
  exact (P.input X_eps).pair ((OuterVMKit.P_mkBranchScalarInput hD hε).pair hc0)

theorem P_brEnterJ :
    P X_eps (fun p : EpsState => X_j ((p.1, p.2, queryInitCtrl p.1.val.1), 0)) := by
  have hq : TraceCRT.BinaryPT.Sub X_query X_eps (fun p => p.1) := P.of_raw (P.input X_eps).raw.left
  have hε : P X_eps (fun p : EpsState => p.2) := P.of_raw (P.input X_eps).raw.right
  obtain ⟨_, _, _, _, _, _, hc0, _⟩ := P_queryCtx_and_params hq
  exact P.of_raw ((hq.pair (hε.pair hc0)).pair (P.const X_eps (0 : ℕ))).raw

theorem P_jCond :
    P X_j (fun p : JState => (decide (p.2 < (queryOddSteps p.1.1.val.1).length), X_j p)) := by
  have hq : TraceCRT.BinaryPT.Sub X_query X_j (fun p => p.1.1) := P.of_raw (P.input X_j).raw.left.left
  have hj : P X_j (fun p : JState => p.2) := P.of_raw (P.input X_j).raw.right
  obtain ⟨_, _, _, _, _, _, _, hsteps⟩ := P_queryCtx_and_params hq
  exact (hj.nlt hsteps.length).pair (P.input X_j)

theorem P_jEnterSig :
    P X_j (fun p : JState => encode (X_j p, (0 : ℕ))) :=
  P.of_raw ((P.input X_j).pair (P.const X_j (0 : ℕ))).raw

theorem P_sigCond :
    P X_sig (fun p : SigState => (decide (p.val.2 < querySigmaCount p.val.1.1.1.val.1 p.val.1.2), X_sig p)) := by
  have hq : TraceCRT.BinaryPT.Sub X_query X_sig (fun p => p.val.1.1.1) := P.of_raw (P.input X_sig).raw.left.left.left
  have hj : P X_sig (fun p : SigState => p.val.1.2) := P.of_raw (P.input X_sig).raw.left.right
  have hσ : P X_sig (fun p : SigState => p.val.2) := P.of_raw (P.input X_sig).raw.right
  have hD : TraceCRT.BinaryPT.Sub X_big X_sig (fun p => p.val.1.1.1.val.1) := sub_X_big_of_query.pull hq
  obtain ⟨_, _, _, _, _, _, _, hsteps⟩ := P_queryCtx_and_params hq
  have hg := (P_X_pad_g.pull sub_X_big).pull hD
  have hsm_bits := (small_X_pad_bits.pull sub_X_big).pull hD
  have hsd : Small X_sig (fun p => dComp (ECIdentity.Rate.bits p.val.1.1.1.val.1.val.val.q)) :=
    hsm_bits.mono fun p => by
      have hn900 := (outerQ0_spec p.val.1.1.1.val.1.val.property).2.1
      rw [dComp_eq (by omega)]
      have h1 := d_le_four_sqrt (by omega : 4 ≤ ECIdentity.Rate.bits p.val.1.1.1.val.1.val.val.q)
      have hsq : (30 : ℝ) ≤ √(ECIdentity.Rate.bits p.val.1.1.1.val.1.val.val.q : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn900
      have : 4 * √(ECIdentity.Rate.bits p.val.1.1.1.val.1.val.val.q : ℝ) ≤
          (ECIdentity.Rate.bits p.val.1.1.1.val.1.val.val.q : ℝ) := by
        nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ECIdentity.Rate.bits p.val.1.1.1.val.1.val.val.q)]
      exact_mod_cast h1.trans this
  have hstep : P X_sig (fun p => (queryOddSteps p.val.1.1.1.val.1).getD p.val.1.2 (1, 0)) :=
    ((hsteps.get? hj).getD (P.const X_sig (1, 0))).congr fun _ => List.getD_eq_getElem?_getD.symm
  have hhj := hstep.snd
  have hshj : Small X_sig (fun p => ((queryOddSteps p.val.1.1.1.val.1).getD p.val.1.2 (1, 0)).2) :=
    hsd.mono fun p => by
      set n := ECIdentity.Rate.bits p.val.1.1.1.val.1.val.val.q
      have hn900 : 900 ≤ n := (outerQ0_spec p.val.1.1.1.val.1.val.property).2.1
      have hn1 : 1 < n := by omega
      have hY1 : 1 < YComp n := by
        rw [YComp_eq hn1]; unfold SqrtTwelveRate.Y
        have hB5 := B_ge_five hn1
        have hg1 : 1 ≤ SqrtTwelveRate.g n := by
          unfold SqrtTwelveRate.g; have := a_ge_one hn1; have := tuning.dim_pos hn1
          exact Nat.one_le_iff_ne_zero.mpr (by positivity)
        exact lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) _)
      have hlt : p.val.1.2 < (queryOddSteps p.val.1.1.1.val.1).length := p.property
      rw [List.getD_eq_getElem _ _ hlt]
      have hbd := (oddSteps_props hY1 _ 0 _ (List.getElem_mem hlt)).2.2.2.2.le
      simpa only [zero_add] using hbd
  have hcnt : P X_sig (fun p => querySigmaCount p.val.1.1.1.val.1 p.val.1.2) :=
    (hg.nadd (P.const X_sig 2)).npow (hhj.nadd (P.const X_sig 1)) hshj.succ
  exact (hσ.nlt hcnt).pair (P.input X_sig)

theorem P_sigPrepGrp :
    P X_sig (fun p : SigState =>
      (((X_query p.val.1.1.1, p.val.1.1.2.1), (p.val.1.2, p.val.2 + 1)),
       (buildGroupRunCtx p.val.1.1.1.val.1 p.val.1.1.1.val.2 p.val.1.2 p.val.2, p.val.1.1.2.2))) := by
  have hq : TraceCRT.BinaryPT.Sub X_query X_sig (fun p => p.val.1.1.1) := P.of_raw (P.input X_sig).raw.left.left.left
  have hε : P X_sig (fun p : SigState => p.val.1.1.2.1) := P.of_raw (P.input X_sig).raw.left.left.right.left
  have hc : P X_sig (fun p : SigState => p.val.1.1.2.2) := P.of_raw (P.input X_sig).raw.left.left.right.right
  have hj : P X_sig (fun p : SigState => p.val.1.2) := P.of_raw (P.input X_sig).raw.left.right
  have hσ : P X_sig (fun p : SigState => p.val.2) := P.of_raw (P.input X_sig).raw.right
  have hgrc := P_buildGroupRunCtx hq hj hσ (fun p => p.property)
  exact ((hq.pair hε).pair (hj.pair (hσ.nadd (P.const X_sig 1)))).pair (hgrc.pair hc)

theorem P_sigPostGrp :
    P (fun p : ((Tree × ℕ) × (ℕ × ℕ)) × Ctrl => encode p)
      (fun p => (((p.1.1.1, (p.1.1.2, p.2)), p.1.2.1), p.1.2.2)) := by
  have h := P.input (fun p : ((Tree × ℕ) × (ℕ × ℕ)) × Ctrl => encode p)
  exact ((h.fst.fst.fst.pair (h.fst.fst.snd.pair h.snd)).pair h.fst.snd.fst).pair h.fst.snd.snd

theorem P_jStepNext :
    P (fun p : ((Tree × (ℕ × Ctrl)) × ℕ) × ℕ => encode p)
      (fun p => (p.1.1, p.1.2 + 1)) := by
  have h := P.input (fun p : ((Tree × (ℕ × Ctrl)) × ℕ) × ℕ => encode p)
  exact h.fst.fst.pair (h.fst.snd.nadd (P.const _ 1))

theorem P_brPrepFin :
    P (fun p : (Tree × (ℕ × Ctrl)) × ℕ => encode p)
      (fun p => ((p.1.1, p.1.2.1 + 1), p.1.2.2)) := by
  have h := P.input (fun p : (Tree × (ℕ × Ctrl)) × ℕ => encode p)
  exact (h.fst.fst.pair (h.fst.snd.fst.nadd (P.const _ 1))).pair h.fst.snd.snd

theorem P_brWrapUnit :
    P (fun c : Ctrl => encode c) (fun c => ((), c)) :=
  (P.const _ ()).pair (P.input _)

theorem P_brUnwrapUnit :
    P (fun p : Unit × Ctrl => encode p) (fun p => p.2) :=
  (P.input _).snd

theorem P_qFinPrep :
    P X_eps (fun p : EpsState => queryInitCtrl p.1.val.1) := by
  have hq : TraceCRT.BinaryPT.Sub X_query X_eps (fun p => p.1) := P.of_raw (P.input X_eps).raw.left
  exact (P_queryCtx_and_params hq).2.2.2.2.2.2.1

-- Extracted tight `StackVM.Machine` instances for every glue step:
noncomputable def qInitM : StackVM.Machine := Classical.choose (P_spaceRuns_tight P_qInit)
noncomputable def epsCondM : StackVM.Machine := Classical.choose (P_spaceRuns_tight P_epsCond)
noncomputable def brPrepZeroM : StackVM.Machine := Classical.choose (P_spaceRuns_tight P_brPrepZero)
noncomputable def brAfterZeroM : StackVM.Machine := Classical.choose (P_spaceRuns_tight P_brAfterZero)
noncomputable def brPrepStageAM : StackVM.Machine := Classical.choose (P_spaceRuns_tight P_brPrepStageA)
noncomputable def brStartStageAM : StackVM.Machine := Classical.choose (P_spaceRuns_tight P_brStartStageA)
noncomputable def brEnterJM : StackVM.Machine := Classical.choose (P_spaceRuns_tight P_brEnterJ)
noncomputable def jCondM : StackVM.Machine := Classical.choose (P_spaceRuns_tight P_jCond)
noncomputable def jEnterSigM : StackVM.Machine := Classical.choose (P_spaceRuns_tight P_jEnterSig)
noncomputable def sigCondM : StackVM.Machine := Classical.choose (P_spaceRuns_tight P_sigCond)
noncomputable def sigPrepGrpM : StackVM.Machine := Classical.choose (P_spaceRuns_tight P_sigPrepGrp)
noncomputable def sigPostGrpM : StackVM.Machine := Classical.choose (P_spaceRuns_tight P_sigPostGrp)
noncomputable def jStepNextM : StackVM.Machine := Classical.choose (P_spaceRuns_tight P_jStepNext)
noncomputable def brPrepFinM : StackVM.Machine := Classical.choose (P_spaceRuns_tight P_brPrepFin)
noncomputable def brWrapUnitM : StackVM.Machine := Classical.choose (P_spaceRuns_tight P_brWrapUnit)
noncomputable def brUnwrapUnitM : StackVM.Machine := Classical.choose (P_spaceRuns_tight P_brUnwrapUnit)
noncomputable def qFinPrepM : StackVM.Machine := Classical.choose (P_spaceRuns_tight P_qFinPrep)
noncomputable def zeroCol0M : StackVM.Machine := Classical.choose (Realizes.runScan 0 0 0 0)
noncomputable def finalizeBranchM : StackVM.Machine := Classical.choose memStep_finalizeBranch.rel
noncomputable def evalAtOneNeZeroM : StackVM.Machine := Classical.choose evalAtOneNeZeroFn_spaceRuns

/-- Inner `σIdx`-loop body: build `GroupRunCtx`, run `OuterQueryGroupVM.runGroupProg`, repack header. -/
noncomputable def sigmaBodyProg : TwoZoneProg innerMachine :=
  (TwoZoneProg.liftR (sigPrepGrpM.seq (unpairTag.seq stash))).seq
    (runGroupProg.seq
      (TwoZoneProg.liftR (restore.seq (pairTag.seq sigPostGrpM))))

/-- Middle `j`-loop body: run the `σIdx`-loop over all sector choices, then advance `j ↦ j + 1`. -/
noncomputable def jBodyProg : TwoZoneProg innerMachine :=
  (TwoZoneProg.liftR jEnterSigM).seq
    ((ctrlWhileTZ sigCondM sigmaBodyProg).seq
      (TwoZoneProg.liftR jStepNextM))

/-- Stage A preparation machine (zero col `0`, allocate `mem_br` & `rs_work`, run `branchPrepOnMemMachine`, cleanup). -/
noncomputable def prepStageAM : StackVM.Machine :=
  brPrepZeroM.seq (unpairTag.seq (stash.seq (zeroCol0M.seq (restore.seq (pairTag.seq
    (brAfterZeroM.seq (unpairTag.seq (stash.seq (allocArrayMachine.seq (restore.seq
      (brPrepStageAM.seq (unpairTag.seq (stash.seq (allocArrayMachine.seq (restore.seq
        (brStartStageAM.seq (unpairTag.seq (stash.seq (branchPrepOnMemMachine.seq
          (discard.seq (discardArrayMachine.seq (restore.seq brEnterJM))))))))))))))))))))))

/-- Stage C finalization & cleanup machine (swap `mem_br`/`rs_tot`, run `finalizeBranchM`, discard `mem_br`). -/
noncomputable def stageCAndCleanM : StackVM.Machine :=
  brPrepFinM.seq (unpairTag.seq (stash.seq (swapTwoArrM.seq (brWrapUnitM.seq
    (finalizeBranchM.seq (brUnwrapUnitM.seq (hideArrM.seq
      (discard.seq (discardArrayMachine.seq (arrayRevFromAux.seq restore))))))))))

/-- Outer `εIdx`-branch body combining Stage A, the `(j, σIdx)` loops, and Stage C. -/
noncomputable def branchBodyProg : TwoZoneProg innerMachine :=
  (TwoZoneProg.liftR prepStageAM).seq
    ((ctrlWhileTZ jCondM jBodyProg).seq
      (TwoZoneProg.liftR stageCAndCleanM))

/-- Complete single-query two-zone program transforming `X_query q ++ s` into `encode hit ++ s`! -/
noncomputable def queryProg : TwoZoneProg innerMachine :=
  let initM : StackVM.Machine :=
    qInitM.seq (unpairTag.seq (stash.seq (allocArrayMachine.seq restore)))
  let finM : StackVM.Machine :=
    qFinPrepM.seq evalAtOneNeZeroM
  (TwoZoneProg.liftR initM).seq
    ((ctrlWhileTZ epsCondM branchBodyProg).seq
      (TwoZoneProg.liftR finM))

end OuterQueryDef

/-! ## Section 2: `ValidMemState` Preservation & Node-Budget Dispatch -/

section OuterQueryValid

lemma zeroCol0_agrees {ctx : RingCtx} {K B : ℕ} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs) :
    let res := runScanFn 0 0 0 0 (c, rs)
    let fLift := ctxPoly ctx.1 ctx.2
    ValidState ctx (K + 1) B res.1 res.2 ∧
    evalColSeries fLift ctx 0 K res.2 = seriesZero ∧
    evalColSeries fLift ctx 1 K res.2 = evalColSeries fLift ctx 1 K rs := by
  intro res fLift
  have hvp := ValidPres.runScan 0 0 0 0 ctx (K + 1) B c rs hv
  refine ⟨hvp, ?_, ?_⟩
  · funext k
    unfold evalColSeries seriesZero
    rw [runScanFn_readEntry_zero hv k.isLt (by unfold numSlots; omega), evalElem_rZero]
  · funext k
    unfold evalColSeries
    rw [runScanFn_readEntry_ne hv k.isLt (by unfold numSlots; omega) (by decide : (1 : ℕ) ≠ 0) (by omega)]

private lemma accStep_valid {p e_w L N B_nd B_tot k : ℕ} {fRem : RingElem}
    {c_nd c_tot : Ctrl} {rs_nd rs_tot : List Row}
    (hv_nd : ValidState (p ^ (e_w + 1), fRem) N B_nd c_nd rs_nd)
    (hv_tot : ValidState (p, fRem) L B_tot c_tot rs_tot)
    (_hk_L : k < L) (hk_N : k < N) (hk_Bnd : k ≤ B_nd) (hk_Btot : k ≤ B_tot)
    (hcol2_p : ValidElem (p, fRem) (readEntry (p ^ (e_w + 1), fRem) rs_nd k 2)) :
    let res := accPolyStepFn (k, (c_nd, rs_nd), (c_tot, rs_tot))
    res.1 = k + 1 ∧
    ValidState (p ^ (e_w + 1), fRem) N B_nd res.2.1.1 res.2.1.2 ∧
    res.2.1.2 = rs_nd ∧
    ValidState (p, fRem) L B_tot res.2.2.1 res.2.2.2 ∧
    getIReg res.2.2.1 5 = getIReg c_tot 5 ∧
    getIReg res.2.2.1 9 = getIReg c_tot 9 := by
  have hv_nd1 : ValidState (p ^ (e_w + 1), fRem) N B_nd (setIReg c_nd 2 k) rs_nd :=
    ⟨validCtrl_setIReg (k := 2) hv_nd.1 (by decide) hk_Bnd, hv_nd.2⟩
  have hr2_nd : getIReg (setIReg c_nd 2 k) 2 = k :=
    getIReg_set_eq hv_nd.1.2.2.2.1 (by unfold numIRegs; omega)
  have hrd_v := ValidPres.runScan 10 2 2 0 (p ^ (e_w + 1), fRem) N B_nd _ rs_nd hv_nd1
  have hrd_rows : (runScanFn 10 2 2 0 (setIReg c_nd 2 k, rs_nd)).2 = rs_nd :=
    runScanFn_rows_eq (Or.inl rfl) _ _
  have hval_eq : getSReg (runScanFn 10 2 2 0 (setIReg c_nd 2 k, rs_nd)).1 0 =
      readEntry (p ^ (e_w + 1), fRem) rs_nd k 2 := by
    have h := runScanFn_readAt (a := 2) (b := 2) (c := 0) hv_nd1
      (by unfold numIRegs; omega) (by decide) (by unfold numSRegs; omega) (by rw [hr2_nd]; exact hk_N)
    rwa [hr2_nd] at h
  let c_tot0 := setSReg (setIReg c_tot 2 k) 0 (getSReg (runScanFn 10 2 2 0 (setIReg c_nd 2 k, rs_nd)).1 0)
  have hct0_v : ValidState (p, fRem) L B_tot c_tot0 rs_tot :=
    ⟨validCtrl_setSReg (k := 0) (validCtrl_setIReg (k := 2) hv_tot.1 (by decide) hk_Btot)
      (by rw [hval_eq]; exact hcol2_p), hv_tot.2⟩
  have hct1_v := ValidPres.runScan 12 0 2 0 (p, fRem) L B_tot c_tot0 rs_tot hct0_v
  have h5_tot : getIReg (runScanFn 12 0 2 0 (c_tot0, rs_tot)).1 5 = getIReg c_tot 5 := by
    rw [runScanFn_getIReg_ne 12 0 2 0 hct0_v (by unfold numIRegs; omega) (by decide)]
    change getIReg (setIReg c_tot 2 k) 5 = getIReg c_tot 5
    exact getIReg_set_ne hv_tot.1.2.2.2.1 (by unfold numIRegs; omega) (by decide)
  have h9_tot : getIReg (runScanFn 12 0 2 0 (c_tot0, rs_tot)).1 9 = getIReg c_tot 9 := by
    rw [runScanFn_getIReg_ne 12 0 2 0 hct0_v (by unfold numIRegs; omega) (by decide)]
    change getIReg (setIReg c_tot 2 k) 9 = getIReg c_tot 9
    exact getIReg_set_ne hv_tot.1.2.2.2.1 (by unfold numIRegs; omega) (by decide)
  exact ⟨rfl, hrd_v, hrd_rows, hct1_v, h5_tot, h9_tot⟩

set_option maxHeartbeats 800000 in
/-- Pure `ValidMemState` preservation of `runGroupFn` (requiring no algebraic hypotheses). -/
theorem runGroupFn_valid {B_tot Mlen_br : ℕ} {grc : GroupRunCtx} (hok : grc.Ok)
    {c_tot : Ctrl} {rs_tot : List Row} {mem_br : List RingElem}
    (hv : ValidMemState (grc.p, grc.fRem) (grc.K_deg + 1) B_tot Mlen_br (c_tot, rs_tot, mem_br))
    (hK_Btot : grc.K_deg ≤ B_tot) :
    let res := runGroupFn grc c_tot rs_tot mem_br
    ValidMemState (grc.p, grc.fRem) (grc.K_deg + 1) B_tot Mlen_br (res.1, res.2.1, res.2.2) := by
  let ctx_p : RingCtx := (grc.p, grc.fRem)
  let ctx_w : RingCtx := (grc.p ^ (grc.e_w + 1), grc.fRem)
  let L := grc.K_deg + 1
  let N := grc.N
  let B_nd := max N (max grc.p (grc.p ^ grc.e_w))
  have hp_pos : 0 < grc.p := by have := hok.1; omega
  have hctx_w : ValidRingCtx ctx_w := validRingCtx_lift hv.1.1.2.1
  rcases eb1 : groupUnitsFn (grc.gui, (liftCtxCtrl ctx_w.1 c_tot, List.replicate L (mkZeroRow ctx_w), mem_br)) with ⟨gui_b1, st_b1⟩
  have hst_b1 : ValidMemState ctx_w L B_tot Mlen_br st_b1 := by
    have hvp := (groupUnitsFn_nodeMemStep.vp ctx_w L B_tot Mlen_br (encode grc.gui).width grc.gui
      (liftCtxCtrl ctx_w.1 c_tot, List.replicate L (mkZeroRow ctx_w), mem_br)
      ⟨⟨(validMemState_liftCtx (e := grc.e_w) hv).1.1, by simp, fun row hrow => by
          rw [List.mem_replicate] at hrow; rw [hrow.2]; exact validRow_mkZeroRow hctx_w⟩,
        (validMemState_liftCtx (e := grc.e_w) hv).2.1, (validMemState_liftCtx (e := grc.e_w) hv).2.2.1,
        (validMemState_liftCtx (e := grc.e_w) hv).2.2.2⟩ le_rfl).1
    rwa [eb1] at hvp
  let ndAt : ℕ → ℕ × (Ctrl × List Row) × MemState := fun r =>
    (nodeEvalWriteStepFn grc)^[r] (0, (mkInitCtrl ctx_w N grc.p 0, List.replicate N (mkZeroRow ctx_w)), st_b1)
  have hnd_v : ∀ r ≤ N,
      (ndAt r).1 = r ∧ ValidState ctx_w N B_nd (ndAt r).2.1.1 (ndAt r).2.1.2 ∧ ValidMemState ctx_w L B_tot Mlen_br (ndAt r).2.2 := by
    intro r hr; induction r with
    | zero =>
      refine ⟨rfl, ⟨validCtrl_mkInitCtrl hctx_w (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)) (Nat.zero_le _),
        by simp [ndAt], fun row hrow => by
          simp only [ndAt, Function.iterate_zero_apply] at hrow
          rw [List.mem_replicate] at hrow; rw [hrow.2]; exact validRow_mkZeroRow hctx_w⟩, hst_b1⟩
    | succ r ihr =>
      obtain ⟨hr1, hv1, hv2⟩ := ihr (by omega)
      have hstep : ndAt (r + 1) = nodeEvalWriteStepFn grc (ndAt r) := Function.iterate_succ_apply' _ _ _
      rw [hstep]; unfold nodeEvalWriteStepFn; rw [hr1]; dsimp only
      have hev := evalNodeBasesFn_valid (inp := mkGroupNodeEvalInput grc r) hv2
      have hlam_v : ValidElem ctx_w (mkGroupNodeEvalInput grc r).lam :=
        ⟨by change (nodeDigits grc.p grc.m r).length = grc.fRem.length; rw [nodeDigits_length]; exact hok.2.2.2.2.2.1.symm,
         fun x hx => nodeDigits_lt_pow hp_pos x hx⟩
      let mc_r := mkGroupMaskCtx grc (evalNodeBasesFn ((mkGroupNodeEvalInput grc r, []), (ndAt r).2.2)).1.2
      have hval_v : ValidElem ctx_w (maskLoopFn mc_r) := by
        have hst_m : ∀ t, (maskStepFn^[t] (mc_r, (0, rZero grc.m))).1 = mc_r ∧
            ValidElem ctx_w ((maskStepFn^[t] (mc_r, (0, rZero grc.m))).2.2) := by
          intro t; induction t with
          | zero =>
            rw [Function.iterate_zero_apply]
            exact ⟨rfl, by rw [← hok.2.2.2.2.2.1]; exact rZero_valid hctx_w.1⟩
          | succ t iht =>
            obtain ⟨hmc1, hve⟩ := iht
            rw [Function.iterate_succ_apply']
            set ms_t := maskStepFn^[t] (mc_r, (0, rZero grc.m))
            unfold maskStepFn; rw [hmc1]; dsimp only
            refine ⟨rfl, ?_⟩
            split_ifs
            · exact rAdd_valid hctx_w.1 hve.1
            · exact hve
        exact (hst_m _).2
      exact ⟨rfl, (nodeRowWrite_valid hv1 (le_trans (Nat.le_of_lt hr) (le_max_left _ _)) hlam_v hval_v).2.2, hev.2.2.2⟩
  obtain ⟨_, hv_ndF, hv_wkF⟩ := hnd_v N le_rfl
  let cn_lag0 := setIReg (ndAt N).2.1.1 5 grc.p
  have hv_lag0 : ValidState ctx_w N B_nd cn_lag0 (ndAt N).2.1.2 :=
    ⟨validCtrl_setIReg (k := 5) hv_ndF.1 (by decide) ((le_max_left _ _).trans (le_max_right _ _)), hv_ndF.2⟩
  rcases hlag_eq : lagrangePolyFn 0 1 2 3 (cn_lag0, (ndAt N).2.1.2) with ⟨cn_lag, rs_lag⟩
  have hlg_v : ValidState ctx_w N B_nd cn_lag rs_lag := by
    have h := validPres_lagrangePoly 0 1 2 3 ctx_w N B_nd cn_lag0 (ndAt N).2.1.2 hv_lag0
    rwa [hlag_eq] at h
  let cn_ld0 := setIReg (setIReg (setIReg cn_lag 5 grc.p) 6 (grc.p ^ grc.e_w)) 7 grc.dInv
  have hld_c0 : ValidState ctx_w N B_nd cn_ld0 rs_lag :=
    ⟨validCtrl_setIReg (k := 7)
      (validCtrl_setIReg (k := 6)
        (validCtrl_setIReg (k := 5) hlg_v.1 (by decide) ((le_max_left _ _).trans (le_max_right _ _)))
        (by decide) ((le_max_right _ _).trans (le_max_right _ _)))
      (by decide) (le_trans hok.2.2.2.2.2.2.2.1.le ((le_max_left _ _).trans (le_max_right _ _))),
     hlg_v.2.1, hlg_v.2.2⟩
  rcases hld_eq : lateDivFn 2 (cn_ld0, rs_lag) with ⟨cn_ld, rs_ld⟩
  have hld_v : ValidState ctx_w N B_nd cn_ld rs_ld := by
    have h := validPres_lateDiv 2 ctx_w N B_nd cn_ld0 rs_lag hld_c0
    rwa [hld_eq] at h
  set afterLD : Ctrl × List Row := (cn_ld, rs_ld)
  have hld_col2_p : ∀ k < N, ValidElem ctx_p (readEntry ctx_w afterLD.2 k 2) := fun k hk => by
    have h := lateDivFn_readEntry_valid_p (src := 2) hp_pos hld_c0 (by unfold numSlots; omega)
      (by rw [getIReg_set_ne (by simp [setIReg, hlg_v.1.2.2.2.1]) (by unfold numIRegs; omega) (by decide),
              getIReg_set_ne (by simp [setIReg, hlg_v.1.2.2.2.1]) (by unfold numIRegs; omega) (by decide),
              getIReg_set_eq hlg_v.1.2.2.2.1 (by unfold numIRegs; omega)])
      (by rw [getIReg_set_ne (by simp [setIReg, hlg_v.1.2.2.2.1]) (by unfold numIRegs; omega) (by decide),
              getIReg_set_eq (by simp [setIReg, hlg_v.1.2.2.2.1]) (by unfold numIRegs; omega)])
      (getIReg_set_eq (by simp [setIReg, hlg_v.1.2.2.2.1]) (by unfold numIRegs; omega)) hk
    rwa [hld_eq] at h
  let accAt : ℕ → ℕ × (Ctrl × List Row) × (Ctrl × List Row) := fun t => accPolyStepFn^[t] (0, afterLD, (c_tot, rs_tot))
  have hacc_v : ∀ t ≤ L,
      (accAt t).1 = t ∧
      ValidState ctx_w N B_nd (accAt t).2.1.1 (accAt t).2.1.2 ∧
      (accAt t).2.1.2 = afterLD.2 ∧
      ValidState ctx_p L B_tot (accAt t).2.2.1 (accAt t).2.2.2 ∧
      getIReg (accAt t).2.2.1 5 = getIReg c_tot 5 ∧
      getIReg (accAt t).2.2.1 9 = getIReg c_tot 9 := by
    intro t ht; induction t with
    | zero => exact ⟨rfl, hld_v, rfl, hv.1, rfl, rfl⟩
    | succ t iht =>
      obtain ⟨ht1, h1, hrs1, h2, h5, h9⟩ := iht (by omega)
      have hstep_eq : accAt (t + 1) = accPolyStepFn (accAt t) := Function.iterate_succ_apply' _ _ _
      rw [hstep_eq]
      have hstep := accStep_valid (p := grc.p) (e_w := grc.e_w) (L := L) (N := N) (B_nd := B_nd)
        (B_tot := B_tot) (k := t) (fRem := grc.fRem) h1 h2 ht (lt_of_lt_of_le ht hok.2.2.2.2.1)
        (le_trans (lt_of_lt_of_le ht hok.2.2.2.2.1).le (le_max_left _ _)) (by dsimp only [L] at ht; omega)
        (by rw [hrs1]; exact hld_col2_p t (lt_of_lt_of_le ht hok.2.2.2.2.1))
      rw [show accAt t = (t, ((accAt t).2.1.1, (accAt t).2.1.2), ((accAt t).2.2.1, (accAt t).2.2.2)) from Prod.ext ht1 rfl]
      exact ⟨hstep.1, hstep.2.1, hstep.2.2.1.trans hrs1, hstep.2.2.2.1, hstep.2.2.2.2.1.trans h5, hstep.2.2.2.2.2.trans h9⟩
  obtain ⟨_, _, _, hv_acc, h5, h9⟩ := hacc_v L le_rfl
  have hfin_eq : runGroupFn grc c_tot rs_tot mem_br =
      ((accAt L).2.2.1, (accAt L).2.2.2, (ndAt N).2.2.2.2.map (rModP grc.p)) := by
    unfold runGroupFn; dsimp only; rw [eb1]; dsimp only
    change (let afterLag := lagrangePolyFn 0 1 2 3 (cn_lag0, (ndAt N).2.1.2);
      let cn_ld0 := setIReg (setIReg (setIReg afterLag.1 5 grc.p) 6 (grc.p ^ grc.e_w)) 7 grc.dInv;
      let afterLD := lateDivFn 2 (cn_ld0, afterLag.2);
      let afterAcc := accPolyStepFn^[L] (0, afterLD, (c_tot, rs_tot));
      (afterAcc.2.2.1, afterAcc.2.2.2, (ndAt N).2.2.2.2.map (rModP grc.p))) = _
    rw [hlag_eq]; dsimp only
    change (let afterLD := lateDivFn 2 (cn_ld0, rs_lag);
      let afterAcc := accPolyStepFn^[L] (0, afterLD, (c_tot, rs_tot));
      (afterAcc.2.2.1, afterAcc.2.2.2, (ndAt N).2.2.2.2.map (rModP grc.p))) = _
    rw [hld_eq]
  dsimp only; rw [hfin_eq]
  exact ⟨hv_acc, by simp [hv_wkF.2.1], fun e he => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he
      refine ⟨by simp [rModP, (hv_wkF.2.2.1 y hy).1]; rfl, fun x hx => ?_⟩
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx; exact Nat.mod_lt z hp_pos,
    by rw [h5, h9]; exact hv.2.2.2⟩

set_option maxHeartbeats 800000 in
/-- Pure `ValidMemState` preservation across `groupUnitsFn` and `r` steps of `nodeEvalWriteStepFn`,
discharging BOTH `MaskCtx.Ok` and the `(W_node, L_node, S0_node)` inner-call budgets for every `r < grc.N`! -/
theorem buildGroupRunCtx_node_budgets (q : QueryInput) {j σIdx : ℕ}
    (hj : j < (queryOddSteps q.val.1).length)
    {B_tot Mlen_br : ℕ} {c_tot : Ctrl} {rs_tot : List Row} {mem_br : List RingElem}
    (hv : ValidMemState (queryCtx q.val.1) (queryL q.val.1) B_tot Mlen_br (c_tot, rs_tot, mem_br)) :
    let n := ECIdentity.Rate.bits q.val.1.val.val.q
    let grc := buildGroupRunCtx q.val.1 q.val.2 j σIdx
    let ctx_w : RingCtx := (grc.p ^ (grc.e_w + 1), grc.fRem)
    let L := grc.K_deg + 1
    let N := grc.N
    ∀ r < N,
      let st_b1 := (groupUnitsFn (grc.gui, (liftCtxCtrl ctx_w.1 c_tot, List.replicate L (mkZeroRow ctx_w), mem_br))).2
      let st_r := ((nodeEvalWriteStepFn grc)^[r] (0, (mkInitCtrl ctx_w N grc.p 0, List.replicate N (mkZeroRow ctx_w)), st_b1)).2.2
      let pairs_r := (evalNodeBasesFn ((mkGroupNodeEvalInput grc r, []), st_r)).1.2
      let mc_r := mkGroupMaskCtx grc pairs_r
      mc_r.Ok ∧
      ∀ mask < 2 ^ grc.gd.σCodes.length, tauMaskValidCodes grc.gd.σCodes mask = true →
        let inp := buildNodeInput grc.gd.toSpec grc.p grc.e_w grc.m grc.fRem (rOne ctx_w.1 grc.m)
          mc_r.basePairs (decodeTauMask grc.gd.toSpec.σ.length mask)
        ((encode inp).width : ℝ) ≤ overhead innerBudgetsCW n ∧
        (innerTime inp : ℝ) ≤ overhead innerBudgetsCL0 n * nodeTime n ∧
        (innerSpace inp : ℝ) ≤ overhead innerBudgetsCS0 n := by
  intro n grc ctx_w L N r _
  obtain ⟨hok, _, _, _, _⟩ := buildGroupRunCtx_ok q (σIdx := σIdx) hj
  have hctx_w : ValidRingCtx ctx_w := validRingCtx_lift hv.1.1.2.1
  have hv_w0 : ValidMemState ctx_w L B_tot Mlen_br
      (liftCtxCtrl ctx_w.1 c_tot, List.replicate L (mkZeroRow ctx_w), mem_br) := by
    have hvl := validMemState_liftCtx (e := grc.e_w) hv
    exact ⟨⟨hvl.1.1, by simp, fun row hrow => by
      rw [List.mem_replicate] at hrow; rw [hrow.2]; exact validRow_mkZeroRow hctx_w⟩,
      hvl.2.1, hvl.2.2.1, hvl.2.2.2⟩
  rcases eb1 : groupUnitsFn (grc.gui, (liftCtxCtrl ctx_w.1 c_tot, List.replicate L (mkZeroRow ctx_w), mem_br)) with ⟨gui_b1, st_b1⟩
  have hv_b1 : ValidMemState ctx_w L B_tot Mlen_br st_b1 := by
    have h := (groupUnitsFn_nodeMemStep.vp ctx_w L B_tot Mlen_br (encode grc.gui).width grc.gui _ hv_w0 le_rfl).1
    rwa [eb1] at h
  have hv_r : ∀ t, ValidMemState ctx_w L B_tot Mlen_br
      ((nodeEvalWriteStepFn grc)^[t] (0, (mkInitCtrl ctx_w N grc.p 0, List.replicate N (mkZeroRow ctx_w)), st_b1)).2.2 := by
    intro t; induction t with
    | zero => exact hv_b1
    | succ t iht =>
      rw [Function.iterate_succ_apply']
      unfold nodeEvalWriteStepFn; dsimp only
      exact (evalNodeBasesFn_valid (inp := mkGroupNodeEvalInput grc _) iht).2.2.2
  rcases er : (nodeEvalWriteStepFn grc)^[r] (0, (mkInitCtrl ctx_w N grc.p 0, List.replicate N (mkZeroRow ctx_w)), st_b1) with ⟨r', nd_r, st_r⟩
  have hv_st_r : ValidMemState ctx_w L B_tot Mlen_br st_r := by
    have h := hv_r r; rwa [er] at h
  have hev := evalNodeBasesFn_valid (inp := mkGroupNodeEvalInput grc r) hv_st_r
  have hlen : (evalNodeBasesFn ((mkGroupNodeEvalInput grc r, []), st_r)).1.2.length =
      (univBasisQF grc.gd.toSpec.dim).length := by
    rw [hev.2.1]
    change grc.cEList.length = (univBasisQF grc.gd.toSpec.dim).length
    exact hok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  dsimp only; rw [er]; dsimp only
  exact buildGroupRunCtx_mask_budgets q hj _ hlen hev.2.2.1

end OuterQueryValid

/-! ## Section 3: Exact Algebraic Correctness (`runQueryBool_agrees`) -/

section OuterQueryAlgebra

private lemma seriesConst_eq_truncSeries_C {R : Type*} [CommRing R] {K : ℕ} (c : R) :
    seriesConst (K := K) c = truncSeries K (PowerSeries.C c) := by
  funext k
  unfold seriesConst truncSeries
  cases k.val <;> simp [PowerSeries.coeff_C]

private lemma decodeEpsFn_eq_decodeTauMask (s εIdx : ℕ) :
    decodeEpsFn s εIdx = decodeTauMask s εIdx := by
  funext i
  unfold decodeEpsFn decodeTauMask
  simp [Nat.testBit_eq_decide_div_mod_eq]

private lemma toPowerSeries_constantCoeff_eq_zero {R : Type*} [CommRing R] {K : ℕ}
    (tr : TruncSeries R K) (h0 : tr ⟨0, Nat.zero_lt_succ K⟩ = 0) :
    (toPowerSeries tr).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_toPowerSeries, dif_pos (Nat.zero_lt_succ K)]
  exact h0

private lemma cut_liftTrunc_seriesAdd {R : Type*} [CommRing R] {K : ℕ} (a b : TruncSeries R K) :
    cut R K (toPowerSeries (seriesAdd a b)) = cut R K (toPowerSeries a) + cut R K (toPowerSeries b) := by
  rw [← map_add, ← truncSeries_eq_iff_cut, truncSeries_toPowerSeries, ← seriesAdd_agrees,
      truncSeries_toPowerSeries, truncSeries_toPowerSeries]

private lemma cut_liftTrunc_seriesMul {R : Type*} [CommRing R] {K : ℕ} (a b : TruncSeries R K) :
    cut R K (toPowerSeries (seriesMul a b)) = cut R K (toPowerSeries a) * cut R K (toPowerSeries b) := by
  rw [← map_mul, ← truncSeries_eq_iff_cut, truncSeries_toPowerSeries, ← seriesMul_agrees,
      truncSeries_toPowerSeries, truncSeries_toPowerSeries]

private lemma cut_liftTrunc_seriesZero {R : Type*} [CommRing R] {K : ℕ} :
    cut R K (toPowerSeries (seriesZero (R := R) (K := K))) = 0 := by
  rw [← map_zero (cut R K), ← truncSeries_eq_iff_cut, truncSeries_toPowerSeries, truncSeries_zero]

private lemma rep_cut_liftTrunc {K : Type*} [Field K] {K_deg : ℕ} (tr : TruncSeries K K_deg) :
    ECIdentity.Flatten.rep (cut K K_deg (toPowerSeries tr)) = toPoly tr := by
  apply ECIdentity.Flatten.rep_unique
  · exact toPoly_natDegree_le tr
  · change cut K K_deg ((toPoly tr : K[X]) : K⟦X⟧) = cut K K_deg (toPowerSeries tr)
    rfl

private lemma sphereStepOrdVecs_evalZ {a d g A B Y M k₀ J_sh K_deg V_top : ℕ}
    (hB : A ^ 2 + 1 = B)
    (sh : Fin (sphereCols a d g) → ℕ) (center : ℤ) (isLog : Bool)
    (j : Fin (oddSteps Y d 0 M).length) (σ : List (SectorChoice g))
    (μ : Fin (sphereGroupSpec d g A Y M k₀ J_sh K_deg V_top j σ).h₀)
    (z : Fin (sphereGroupSpec d g A Y M k₀ J_sh K_deg V_top j σ).dim → ℤ)
    (i : Fin (sphereCols a d g)) :
    let G := sphereGroupSpec d g A Y M k₀ J_sh K_deg V_top j σ
    let x : Fin k₀ → ℤ := fun k => z ⟨k.val, G.sphereVar_lt k.isLt⟩
    (sphereStepOrdVecs a d g A Y M k₀ J_sh K_deg V_top sh center isLog j σ μ i).evalZ G.dim z =
      (if μ.val = 0 then
        sphereOrdVec a d g B Y k₀ sh center isLog (oddChainEndpoints Y d M (j.val + 1)) 1 x +
        sphereOrdVec a d g B Y k₀ sh center isLog (oddChainEndpoints Y d M j.val) 1 x
      else
        sphereOrdVec a d g B Y k₀ sh center isLog
          (oddChainEndpoints Y d M ((sphereRestList Y d M j.val).getD ((μ.val - 1) / 2) 0)) 1 x) i := by
  intro G x
  have hk₀ : k₀ ≤ G.dim := by
    by_cases h0 : k₀ = 0
    · omega
    · have h := G.sphereVar_lt (show k₀ - 1 < k₀ by omega)
      unfold GroupSpec.sphereVar at h; omega
  unfold sphereStepOrdVecs; dsimp only
  split_ifs with h0
  · rw [affAdd_evalZ, hB, sphereOrdVecAff_evalZ hk₀, sphereOrdVecAff_evalZ hk₀]; rfl
  · rw [hB, sphereOrdVecAff_evalZ hk₀]

set_option maxHeartbeats 600000 in
private lemma sphereStepQuotVecs_evalZ {a d g A B Y M k₀ J_sh K_deg V_top : ℕ}
    (hB : A ^ 2 + 1 = B)
    (sh : Fin (sphereCols a d g) → ℕ) (center : ℤ) (isLog : Bool)
    (j : Fin (oddSteps Y d 0 M).length) (σ : List (SectorChoice g))
    (hσ_len : σ.length = ((oddSteps Y d 0 M)[j.val]'j.isLt).2 + 1)
    (ν : Fin (sphereGroupSpec d g A Y M k₀ J_sh K_deg V_top j σ).σ.length) :
    let G := sphereGroupSpec d g A Y M k₀ J_sh K_deg V_top j σ
    (sphereStepQuotVecs a d g A Y M k₀ J_sh K_deg V_top sh center isLog j σ ν).1 = G.b_cone.getD ν.val 1 ∧
    ∀ (z : Fin G.dim → ℤ) (i : Fin (sphereCols a d g)),
      let x : Fin k₀ → ℤ := fun k => z ⟨k.val, G.sphereVar_lt k.isLt⟩
      let r := if ν.val = 0 then ((oddSteps Y d 0 M)[j.val]'j.isLt).2 else ν.val - 1
      ((sphereStepQuotVecs a d g A Y M k₀ J_sh K_deg V_top sh center isLog j σ ν).2 i).evalZ G.dim z =
        (if hr : r < d then sphereQuotVec a d g B k₀ sh center isLog ⟨r, hr⟩ x else 0) i := by
  intro G
  have hk₀ : k₀ ≤ G.dim := by
    by_cases h0 : k₀ = 0
    · omega
    · have h := G.sphereVar_lt (show k₀ - 1 < k₀ by omega)
      unfold GroupSpec.sphereVar at h; omega
  constructor
  · unfold sphereStepQuotVecs G sphereGroupSpec; dsimp only
    cases hν : ν.val with
    | zero => simp
    | succ m =>
      have hm : m < ((oddSteps Y d 0 M)[j.val]'j.isLt).2 := by
        have hlt := ν.isLt; change ν.val < σ.length at hlt; omega
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, List.getD_cons_succ]
      rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact hm), List.getElem_replicate]
  · intro z i x r
    unfold sphereStepQuotVecs; dsimp only
    by_cases h0 : ν.val = 0
    · simp only [h0, ↓reduceIte, r]
      by_cases hr : ((oddSteps Y d 0 M)[j.val]'j.isLt).2 < d
      · simp only [hr, ↓reduceDIte, hB]; exact sphereQuotVecAff_evalZ hk₀ _ _ _ _ _ _
      · simp only [hr, ↓reduceDIte]; exact affZero_evalZ _ _
    · simp only [h0, ↓reduceIte, r]
      by_cases hr : ν.val - 1 < d
      · simp only [hr, ↓reduceDIte, hB]; exact sphereQuotVecAff_evalZ hk₀ _ _ _ _ _ _
      · simp only [hr, ↓reduceDIte]; exact affZero_evalZ _ _

private lemma groupTExpQF_activeDom_le (G : GroupSpec) (M₀ : ℕ)
    (hg : 1 ≤ G.g) (hA : Even G.A) (hK : 0 < G.K_deg) :
    ∀ z ∈ groupActiveDom G M₀,
      ((groupTExpQF G).evalZ G.dim z).toNat ≤ groupEMax G (G.boundC M₀) := fun z hz => by
  unfold groupActiveDom at hz
  exact groupTExpQF_toNat_le_groupEMax G hg hA hK (G.boundC M₀)
    ((mem_targetBox_iff G.dim (G.boundC M₀) z).mp (Finset.mem_filter.mp hz).1)

private lemma groupCanonicalSeries_map_reduce_trunc
    {p e s U V K_deg : ℕ} [Fact p.Prime]
    {f_p : (ZMod p)[X]} [Fact (Irreducible f_p)]
    {fL : (ZMod (p ^ (e + 1)))[X]} (hfL : fL.Monic) (hl : fL.map (redCoeff p e) = f_p)
    (G₀ : GroupSpec)
    (o₀ : Fin G₀.h₀ → (Fin G₀.k₀ → ℤ) → (Fin s → ℤ))
    (q₀ : Fin G₀.σ.length → (Fin G₀.k₀ → ℤ) → (Fin s → ℤ))
    (g₀ lam₀ : (PowerSeries (AdjoinRoot f_p))ˣ)
    (U₀ Ax₀ bx₀ : Fin s → (PowerSeries (AdjoinRoot f_p))ˣ)
    (Ay₀ by₀ : Fin s → Fin s → (PowerSeries (AdjoinRoot f_p))ˣ) :
    PowerSeries.trunc (K_deg + 1)
      ((groupCanonicalSeries G₀ U V o₀ q₀
        (liftUnitSeries (K := K_deg) hfL hl g₀)
        (liftUnitSeries (K := K_deg) hfL hl lam₀)
        (fun i => liftUnitSeries (K := K_deg) hfL hl (U₀ i))
        (fun i => liftUnitSeries (K := K_deg) hfL hl (Ax₀ i))
        (fun i => liftUnitSeries (K := K_deg) hfL hl (bx₀ i))
        (fun i₁ i₂ => liftUnitSeries (K := K_deg) hfL hl (Ay₀ i₁ i₂))
        (fun i₁ i₂ => liftUnitSeries (K := K_deg) hfL hl (by₀ i₁ i₂))).map (reduce hl)) =
    PowerSeries.trunc (K_deg + 1)
      (groupCanonicalSeries G₀ U V o₀ q₀ g₀ lam₀ U₀ Ax₀ bx₀ Ay₀ by₀) := by
  have hhom : ∀ {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
      (φ : PowerSeries R₁ →+* R₂)
      (g₁ lam₁ : (PowerSeries R₁)ˣ) (U₁ Ax₁ bx₁ : Fin s → (PowerSeries R₁)ˣ)
      (Ay₁ by₁ : Fin s → Fin s → (PowerSeries R₁)ˣ),
      let uφ := Units.map φ.toMonoidHom
      φ (groupCanonicalSeries G₀ U V o₀ q₀ g₁ lam₁ U₁ Ax₁ bx₁ Ay₁ by₁) =
        ∑ x ∈ ECIdentity.Shell.shell G₀.k₀ (G₀.J_sh : ℤ),
          (∏ μ : Fin G₀.h₀,
            let v := o₀ μ x
            ((ECIdentity.Scales.thetaScale v (uφ g₁) (fun i => uφ (U₁ i)) (fun i => uφ (Ax₁ i)) (fun i₁ i₂ => uφ (Ay₁ i₁ i₂)) *
              ECIdentity.Scales.mixed v (fun i => uφ (bx₁ i)) (fun i₁ i₂ => uφ (by₁ i₁ i₂)) : R₂ˣ) : R₂) *
            ∑ l ∈ ECIdentity.Boxes.spanIdx G₀.K_deg,
              ECIdentity.Boxes.zp (-1 : R₂ˣ) l * (φ PowerSeries.X) ^ ECIdentity.Duplication.degree l *
                ECIdentity.Boxes.zp (ECIdentity.Scales.argument v (fun i => uφ (U₁ i))) l) *
          (∏ ν : Fin G₀.σ.length,
            let b := G₀.b_cone.getD ν.val 1
            let v := q₀ ν x
            ((ECIdentity.Scales.quotientScale (b : ℤ) v (uφ g₁) (fun i => uφ (U₁ i)) (fun i => uφ (Ax₁ i)) (fun i₁ i₂ => uφ (Ay₁ i₁ i₂)) *
              ECIdentity.Scales.mixed v (fun i => uφ (bx₁ i)) (fun i₁ i₂ => uφ (by₁ i₁ i₂)) ^ ((b : ℤ) ^ 2 - 1) *
              (uφ lam₁)⁻¹ : R₂ˣ) : R₂) *
            ∑ l ∈ ECIdentity.Boxes.spanIdx U, ∑ nv ∈ ECIdentity.Cone.window U, ∑ w ∈ ECIdentity.Cone.window V,
              sectorTerm G₀.K_deg (G₀.B : ℤ) G₀.g (G₀.σ[ν.val]'ν.isLt) (φ PowerSeries.X)
                (ECIdentity.Scales.argument v (fun i => uφ (U₁ i))) b l nv (w - (b : ℤ) * l)) := by
    intro R₁ R₂ _ _ φ g₁ lam₁ U₁ Ax₁ bx₁ Ay₁ by₁ uφ
    have hzp1 : ∀ m : ℤ, φ (ECIdentity.Boxes.zp (-1 : (PowerSeries R₁)ˣ) m) = ECIdentity.Boxes.zp (-1 : R₂ˣ) m := fun m => by
      rw [zp_map]
      have hm1 : uφ (-1 : (PowerSeries R₁)ˣ) = -1 := by
        apply Units.ext; change φ (-1) = -1; rw [map_neg, map_one]
      rw [hm1]
    unfold groupCanonicalSeries
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, map_prod, map_prod]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.prod_congr rfl fun μ _ => ?_
      dsimp only; rw [map_mul, map_sum]
      refine congrArg₂ (· * ·) ?_ ?_
      · change ((uφ (ECIdentity.Scales.thetaScale _ g₁ U₁ Ax₁ Ay₁ * ECIdentity.Scales.mixed _ bx₁ by₁) : R₂ˣ) : R₂) = _
        rw [map_mul, thetaScale_map_units, mixed_map_units]
      · refine Finset.sum_congr rfl fun l _ => ?_
        simp only [map_mul, map_pow, hzp1, zp_map, argument_map_units]; rfl
    · refine Finset.prod_congr rfl fun ν _ => ?_
      dsimp only; rw [map_mul]
      refine congrArg₂ (· * ·) ?_ ?_
      · change ((uφ (ECIdentity.Scales.quotientScale _ _ g₁ U₁ Ax₁ Ay₁ * ECIdentity.Scales.mixed _ bx₁ by₁ ^ _ * lam₁⁻¹) : R₂ˣ) : R₂) = _
        rw [map_mul, map_mul, quotientScale_map_units, map_zpow, mixed_map_units, map_inv]
      · simp_rw [map_sum]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun nv _ => Finset.sum_congr rfl fun w _ => ?_
        unfold sectorTerm
        simp only [map_mul, map_pow, map_intCast, hzp1, zp_map, argument_map_units]; rfl
  let K := AdjoinRoot f_p
  let φR := (cut K K_deg).comp (PowerSeries.map (reduce hl))
  have hφ_u : ∀ u : (PowerSeries K)ˣ,
      Units.map φR.toMonoidHom (liftUnitSeries (K := K_deg) hfL hl u) =
        Units.map (cut K K_deg).toMonoidHom u := fun u =>
    Units.ext (map_reduce_liftUnitSeries_cut hfL hl u)
  have hφ_X : φR PowerSeries.X = cut K K_deg PowerSeries.X := by simp [φR, PowerSeries.map_X]
  have hred_map : cut K K_deg ((groupCanonicalSeries G₀ U V o₀ q₀
        (liftUnitSeries (K := K_deg) hfL hl g₀)
        (liftUnitSeries (K := K_deg) hfL hl lam₀)
        (fun i => liftUnitSeries (K := K_deg) hfL hl (U₀ i))
        (fun i => liftUnitSeries (K := K_deg) hfL hl (Ax₀ i))
        (fun i => liftUnitSeries (K := K_deg) hfL hl (bx₀ i))
        (fun i₁ i₂ => liftUnitSeries (K := K_deg) hfL hl (Ay₀ i₁ i₂))
        (fun i₁ i₂ => liftUnitSeries (K := K_deg) hfL hl (by₀ i₁ i₂))).map (reduce hl)) =
      cut K K_deg (groupCanonicalSeries G₀ U V o₀ q₀ g₀ lam₀ U₀ Ax₀ bx₀ Ay₀ by₀) := by
    change φR _ = _
    rw [hhom φR, hhom (cut K K_deg)]
    simp only [hφ_u, hφ_X]
  ext deg
  rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc]
  split_ifs with hdeg
  · exact (ECIdentity.TateAddition.cut_eq_iff K_deg _ _).mp hred_map deg hdeg
  · rfl

set_option maxHeartbeats 2400000 in
/-- **Exact Algebraic Correctness of `runQueryBool`**:
For any valid `q : QueryInput` and any `hz₂ : Chart.Seeds z₂ 0`, `runQueryBool q` equals
`decide (ECIdentity.Shell.sumAt (chainWeight ((bigChartInput D).frame hz₂) Y d M ...) B k₀ center H_sh ≠ 0)`! -/
theorem runQueryBool_agrees (q : QueryInput)
    {z₂ : Fin 2 → (Primary.projected q.val.1.val.val).1.K} (hz₂ : Chart.Seeds z₂ 0) :
    let D := q.val.1
    let n := ECIdentity.Rate.bits D.val.val.q
    runQueryBool q = decide (ECIdentity.Shell.sumAt
      (chainWeight ((bigChartInput D).frame hz₂) (YComp n) (dComp n)
        (Primary.projected D.val.val).2 (if q.val.2.1 then Chart.Input.second else 0))
      (BComp n : ℤ) q.val.2.2.1 q.val.2.2.2.1 q.val.2.2.2.2 ≠ 0) := by
  intro D n
  set V := (Primary.projected D.val.val).1
  set M := (Primary.projected D.val.val).2
  set B_pres := V.presentation
  set ctx := queryCtx D
  set a := aComp n; set d := dComp n; set g := gComp n; set A := AComp n; set B := BComp n; set Y := YComp n
  set s := queryS D; set K_deg := outerKDeg n; set L := queryL D
  set Mlen_br := queryMlenBr D; set B_tot := queryBTot D
  set f_p := ctxPoly B_pres.p (fRemOfPres B_pres)
  letI : Fact B_pres.p.Prime := ⟨B_pres.prime_p⟩
  letI : Fact (Irreducible f_p) := fRemOfPres_irreducible B_pres
  set K := AdjoinRoot f_p
  set C := bigChartInput D
  set T := bigSphereFamily D hz₂
  set b_col := bigSphereBases D hz₂
  set D₀ := ExplicitDenom.denomCommon (ExplicitDenom.familyRingData T) T.o (List.finRange s) (sphereNz C a d g B Y)
  have hspec := outerQ0_spec D.val.property
  have hnone := smallOrderAndLog_none D.val.property D.property
  have hready := (hnone.2.1.route M V.Q).ready
  have hn900 : 900 ≤ n := hspec.2.1
  have hn4 : 4 ≤ n := by omega
  have hn1 : 1 < n := by omega
  have hs_pos : 0 < s := sphereCols_pos a d g
  have hK_pos : 0 < K_deg := outerKDeg_pos n
  have hctx_v : ValidRingCtx ctx := ⟨B_pres.prime_p.pos, fRemOfPres_lt B_pres⟩
  have hMlen_le_Btot : Mlen_br ≤ B_tot := by
    have h1 := totalBranchSlots_le_seriesNumSlots s hs_pos
    have h2 := Nat.mul_le_mul_right L h1
    dsimp only [Mlen_br, queryMlenBr, B_tot, queryBTot, s, L] at h2 ⊢
    unfold seriesMemLen seriesNzBase; omega
  have hL_le_Btot : L ≤ B_tot := by
    have h1 : 1 ≤ totalBranchSlots s := by unfold totalBranchSlots branchWorkSlots; omega
    exact (Nat.le_mul_of_pos_left L h1).trans hMlen_le_Btot
  have hs1_le_Btot : s - 1 ≤ B_tot := by
    have h1 : s - 1 ≤ totalBranchSlots s := by unfold totalBranchSlots branchWorkSlots; omega
    exact h1.trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos K_deg)).trans hMlen_le_Btot)
  have hc0_v : ValidCtrl ctx L B_tot (queryInitCtrl D) :=
    validCtrl_mkInitCtrl hctx_v hL_le_Btot hs1_le_Btot (Nat.zero_le _)
  have hc0_cap : ctrlMemCap (queryInitCtrl D) = B_tot := by
    simp [ctrlMemCap, queryInitCtrl, mkInitCtrl, getIReg, B_tot, queryBTot]
  have hY_gt1 : 1 < Y := by
    change 1 < YComp n; rw [YComp_eq hn1]; unfold SqrtTwelveRate.Y
    have := B_ge_five hn1
    have hg1 : 1 ≤ SqrtTwelveRate.g n := by
      unfold SqrtTwelveRate.g; have := a_ge_one hn1; have := tuning.dim_pos hn1
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) _)
  have hY_odd : Odd Y := by
    change Odd (YComp n); rw [YComp_eq hn1]; unfold SqrtTwelveRate.Y; exact (B_odd hn1).pow
  have hg_pos : 1 ≤ g := by
    change 1 ≤ gComp n; rw [gComp_eq hn1]; unfold SqrtTwelveRate.g
    have := a_ge_one hn1; have := tuning.dim_pos hn1
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hA_even : Even A := by
    change Even (AComp n); rw [AComp_eq hn1]; unfold SqrtTwelveRate.A
    have hk1 : 1 ≤ SqrtTwelveRate.k n := by
      have hB5 := B_ge_five hn1
      exact Nat.one_le_iff_ne_zero.mpr fun h0 => by
        unfold SqrtTwelveRate.B SqrtTwelveRate.A at hB5; rw [h0] at hB5; norm_num at hB5
    exact Even.pow_of_ne_zero even_two (by omega)
  have hA_pos : 1 ≤ A := by
    change 1 ≤ AComp n; rw [AComp_eq hn1]; unfold SqrtTwelveRate.A; exact Nat.one_le_two_pow
  let sh := sphereShifts C a d g B Y
  let A_end := oddChainEndpoints Y d M
  let branchJet (ε : Fin s → Bool) : ECIdentity.Flatten.Jet K K_deg :=
    cut K K_deg (Project.weight T.y₀ T.Y ε) *
      (cut K K_deg ((D₀.2 ε) ^ outerE0 n) *
        ∑ j : Fin (queryOddSteps D).length,
          cut K K_deg
            (∑ x ∈ ECIdentity.Shell.shell q.val.2.2.1 q.val.2.2.2.2,
              let v_ord (r : ℕ) := sphereOrdVec a d g B Y q.val.2.2.1 sh q.val.2.2.2.1 q.val.2.1 (A_end r) 1 x
              let v_top := v_ord (j.val + 1) + v_ord j.val
              let v_q (r : ℕ) := if hr : r < d then sphereQuotVec a d g B q.val.2.2.1 sh q.val.2.2.2.1 q.val.2.1 ⟨r, hr⟩ x else 0
              let extS := sphereExtScalar b_col Y d M j v_ord v_top v_q
              (stepSummand T.frame Y d M j v_ord v_top v_q (T.vars.C extS)).2 ε))
  have hbranch_step : ∀ (εIdx : ℕ) (rs_tot : List Row),
      ValidState ctx L B_tot (queryInitCtrl D) rs_tot →
      let rs' := (runBranchStepFn q (εIdx, rs_tot)).2
      ValidState ctx L B_tot (queryInitCtrl D) rs' ∧
      cut K K_deg (toPowerSeries (evalColSeries f_p ctx 1 K_deg rs')) =
        cut K K_deg (toPowerSeries (evalColSeries f_p ctx 1 K_deg rs_tot)) +
          branchJet (decodeEpsFn s εIdx) := by
    intro εIdx rs_tot hv_tot
    set ε := decodeEpsFn s εIdx
    set P_br := T.path ε
    set hs_br := T.seed ε
    set M_br := P_br.main hs_br
    set pb := ECSolve.Expand.pathBases P_br hs_br (fun i : Fin 0 => i.elim0)
    set c1Inv : K := (PowerSeries.coeff 1 M_br.t)⁻¹
    set S_tr := seriesRev (truncSeries K_deg M_br.t) c1Inv
    set S_t := liftTrunc S_tr
    have hS0 : S_t.constantCoeff = 0 :=
      liftTrunc_constantCoeff_eq_zero S_tr (seriesRevAux_zero (truncSeries K_deg M_br.t) c1Inv K_deg)
    let revU := Units.map (substRingHom hS0).toMonoidHom
    let cU := Units.map (PowerSeries.C (R := K)).toMonoidHom
    have ht1_ne : PowerSeries.coeff 1 M_br.t ≠ 0 :=
      buildSphereFamilyLinear_t_coeff_one_ne_zero C hz₂ (hready.smooth V.smooth) hready.base_long
        a d g B Y (bigInput_hord D) (bigInput_hq D) ε
    have ht1 : ∀ _ : 1 < K_deg + 1, PowerSeries.coeff 1 M_br.t * c1Inv = 1 := fun _ =>
      mul_inv_cancel₀ ht1_ne
    have hz0 := zeroCol0_agrees hv_tot
    set rs_tot1 := (runScanFn 0 0 0 0 (queryInitCtrl D, rs_tot)).2
    have hv_tot1 : ValidState ctx L B_tot (queryInitCtrl D) rs_tot1 := ⟨hc0_v, hz0.1.2.1, hz0.1.2.2⟩
    set b := mkBranchScalarInput D εIdx
    set mem_br0 := List.replicate Mlen_br (rZero ctx.2.length)
    set rs_work0 := List.replicate L (mkZeroRow ctx)
    have hv_br0 : ValidMemState ctx L B_tot Mlen_br (queryInitCtrl D, rs_work0, mem_br0) :=
      validMemState_mkInit hctx_v hL_le_Btot hs1_le_Btot (Nat.zero_le _) le_rfl
    have he0_le : b.e₀ ≤ seriesMemLen (b.s - 1) (K_deg + 1) (3 ^ (b.s - 1)) := by
      have h1 : outerE0 n ≤ K_deg := le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) (le_max_right _ _)
      have h2 : K_deg + 1 ≤ seriesMemLen (s - 1) (K_deg + 1) (3 ^ (s - 1)) := by
        have hpos : 1 ≤ seriesNumSlots (s - 1) (3 ^ (s - 1)) := by
          unfold seriesNumSlots seriesOffDP seriesOffRow seriesOffAxis; omega
        unfold seriesMemLen seriesNzBase; have := Nat.le_mul_of_pos_left (K_deg + 1) hpos; omega
      change outerE0 n ≤ seriesMemLen (s - 1) (K_deg + 1) (3 ^ (s - 1))
      exact le_trans h1 (by omega)
    have hbw_le : branchWorkSlots b.s * L ≤ Mlen_br := by
      unfold Mlen_br queryMlenBr totalBranchSlots; exact Nat.mul_le_mul_right L (Nat.le_add_right _ _)
    rcases eA : branchPrepStageFn (b, (queryInitCtrl D, rs_work0, mem_br0)) with ⟨xA, stA⟩
    have hA_raw := branchPrepOnMem_agrees D εIdx hz₂ hK_pos he0_le hv_br0 hbw_le
      (by rw [hc0_cap]; exact hbw_le.trans hMlen_le_Btot)
    obtain ⟨_, hv_stA, _, htsA, hwtA, hd0A, hrgA, hrlA, _, _, _, _, _, _, hcolsA, hpairsA⟩ := hA_raw
    have eA' : branchPrepStageFn (mkBranchScalarInput D εIdx, (queryInitCtrl D, rs_work0, mem_br0)) = (xA, stA) := eA
    rw [eA'] at hv_stA htsA hwtA hd0A hrgA hrlA hcolsA hpairsA
    set mem_br1 := stA.2.2
    have hstageA_v : ValidMemState ctx L B_tot Mlen_br (queryInitCtrl D, rs_tot1, mem_br1) :=
      ⟨hv_tot1, hv_stA.2.1, hv_stA.2.2.1, hv_br0.2.2.2⟩
    have hrev_comp : ∀ u : (PowerSeries K)ˣ,
        seriesComp (truncSeries K_deg u.val) S_tr = truncSeries K_deg (revU u).val := fun u => by
      have h1 := SeriesOps.seriesComp_agrees (K := K_deg) u.val S_t hS0
      rw [truncSeries_liftTrunc] at h1
      simpa [revU, substRingHom, PowerSeries.coe_substAlgHom] using h1
    have hbx_val : ∀ i : Fin s,
        ValidElem ctx ((mkGroupUnitsInput (mkBranchScalarInput D 0)).bx.getD i.val []) ∧
        seriesConst (evalElem f_p ((mkGroupUnitsInput (mkBranchScalarInput D 0)).bx.getD i.val [])) =
          truncSeries K_deg (cU (b_col.x i)).val := fun i => by
      have hget : (mkGroupUnitsInput (mkBranchScalarInput D 0)).bx.getD i.val [] =
          elemToRingElem B_pres (C.evalW (ECIdentity.Digits.shift (rawCol B Y (e1Cols a d g) d) ⟨0, hs_pos⟩ sh i)) := by
        unfold mkGroupUnitsInput mkBranchScalarInput; dsimp only
        rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn]; rfl
      rw [hget]
      refine ⟨⟨by rw [elemToRingElem_length, show ctx.2.length = B_pres.degree from fRemOfPres_length B_pres],
          elemToRingElem_lt B_pres _⟩, ?_⟩
      rw [evalElem_elemToRingElem, C.evalW_eq hz₂, seriesConst_eq_truncSeries_C]
      exact congrArg (truncSeries K_deg) (congrArg PowerSeries.C (b_col.single i).symm)
    have hby_val : ∀ i j : Fin s, i < j →
        ValidElem ctx (((mkGroupUnitsInput (mkBranchScalarInput D 0)).byMat.getD i.val []).getD j.val []) ∧
        seriesConst (evalElem f_p (((mkGroupUnitsInput (mkBranchScalarInput D 0)).byMat.getD i.val []).getD j.val [])) =
          truncSeries K_deg (cU (b_col.y i j)).val := fun i j hij => by
      have hget : ((mkGroupUnitsInput (mkBranchScalarInput D 0)).byMat.getD i.val []).getD j.val [] =
          elemToRingElem B_pres (C.evalW (ECIdentity.Digits.shift (rawCol B Y (e1Cols a d g) d) ⟨0, hs_pos⟩ sh i +
            ECIdentity.Digits.shift (rawCol B Y (e1Cols a d g) d) ⟨0, hs_pos⟩ sh j)) := by
        have hby_def : (mkGroupUnitsInput (mkBranchScalarInput D 0)).byMat =
            List.ofFn (fun i' : Fin s => List.ofFn (fun j' : Fin s =>
              elemToRingElem B_pres (if i' < j' then
                C.evalW (ECIdentity.Digits.shift (rawCol B Y (e1Cols a d g) d) ⟨0, hs_pos⟩ sh i' +
                  ECIdentity.Digits.shift (rawCol B Y (e1Cols a d g) d) ⟨0, hs_pos⟩ sh j')
              else 1))) := rfl
        conv_lhs =>
          arg 1
          rw [hby_def, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn]
        rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact j.isLt), List.getElem_ofFn, if_pos hij]
      rw [hget]
      refine ⟨⟨by rw [elemToRingElem_length, show ctx.2.length = B_pres.degree from fRemOfPres_length B_pres],
          elemToRingElem_lt B_pres _⟩, ?_⟩
      rw [evalElem_elemToRingElem, C.evalW_eq hz₂, seriesConst_eq_truncSeries_C]
      exact congrArg (truncSeries K_deg) (congrArg PowerSeries.C (b_col.pair i j hij).symm)
    have hj_loop : ∀ j ≤ (queryOddSteps D).length,
        let st := (runJStepFn q)^[j] (0, (queryInitCtrl D, rs_tot1, mem_br1))
        st.1 = j ∧
        ValidMemState ctx L B_tot Mlen_br st.2 ∧
        ctrlMemCap st.2.1 = B_tot ∧
        (∀ sl < branchWorkSlots s, memSeriesTrunc ctx K_deg sl st.2.2.2 = memSeriesTrunc ctx K_deg sl mem_br1) ∧
        evalColSeries f_p ctx 1 K_deg st.2.2.1 = evalColSeries f_p ctx 1 K_deg rs_tot ∧
        cut K K_deg (toPowerSeries (seriesComp (evalColSeries f_p ctx 0 K_deg st.2.2.1) (truncSeries K_deg M_br.t))) =
          ∑ idx ∈ Finset.range j,
            if hidx : idx < (queryOddSteps D).length then
              cut K K_deg
                (∑ x ∈ ECIdentity.Shell.shell q.val.2.2.1 q.val.2.2.2.2,
                  let v_ord (r : ℕ) := sphereOrdVec a d g B Y q.val.2.2.1 sh q.val.2.2.2.1 q.val.2.1 (A_end r) 1 x
                  let v_top := v_ord (idx + 1) + v_ord idx
                  let v_q (r : ℕ) := if hr : r < d then sphereQuotVec a d g B q.val.2.2.1 sh q.val.2.2.2.1 q.val.2.1 ⟨r, hr⟩ x else 0
                  let extS := sphereExtScalar b_col Y d M ⟨idx, hidx⟩ v_ord v_top v_q
                  (stepSummand T.frame Y d M ⟨idx, hidx⟩ v_ord v_top v_q (T.vars.C extS)).2 ε)
            else 0 := by
      intro j hj; induction j with
      | zero =>
        simp only [Function.iterate_zero_apply, Finset.range_zero, Finset.sum_empty]
        refine ⟨trivial, hstageA_v, hc0_cap, fun _ _ => trivial, hz0.2.2, ?_⟩
        have hz0_col0 : evalColSeries f_p ctx 0 K_deg rs_tot1 = seriesZero := hz0.2.1
        rw [hz0_col0]
        have hcomp0 : seriesComp (seriesZero (R := K) (K := K_deg)) (truncSeries K_deg M_br.t) = seriesZero := by
          have h1 := SeriesOps.seriesComp_agrees (K := K_deg) (0 : PowerSeries K) M_br.t (P_br.main hs_br).ht
          have h0s : PowerSeries.subst M_br.t (0 : PowerSeries K) = 0 := by
            simpa [substRingHom, PowerSeries.coe_substAlgHom] using map_zero (substRingHom (P_br.main hs_br).ht)
          rw [truncSeries_zero] at h1
          rw [h1, h0s, truncSeries_zero]
        rw [hcomp0, cut_liftTrunc_seriesZero]
      | succ j ih =>
        obtain ⟨hj1, hv_j, hcap_j, hbw_j, hcol1_j, hcol0_j⟩ := ih (by omega)
        have hj_lt : j < (queryOddSteps D).length := hj
        rw [Function.iterate_succ_apply']
        set st_j := (runJStepFn q)^[j] (0, (queryInitCtrl D, rs_tot1, mem_br1))
        let h_j := ((queryOddSteps D)[j]'hj_lt).2
        let recPoly (σ : Fin (h_j + 1) → SectorChoice g) : K[X] :=
          let G := sphereGroupSpec d g A Y M q.val.2.2.1 q.val.2.2.2.2.toNat K_deg (outerVTop n) ⟨j, hj_lt⟩ (List.ofFn σ)
          let rList := sphereRestList Y d M j
          let v_ord (r : ℕ) (x : Fin G.k₀ → ℤ) := sphereOrdVec a d g B Y q.val.2.2.1 sh q.val.2.2.2.1 q.val.2.1 (A_end r) 1 x
          let ordF (μ : Fin G.h₀) (x : Fin G.k₀ → ℤ) :=
            if μ.val = 0 then v_ord (j + 1) x + v_ord j x else v_ord (rList.getD ((μ.val - 1) / 2) 0) x
          let v_q (r : ℕ) (x : Fin G.k₀ → ℤ) := if hr : r < d then sphereQuotVec a d g B q.val.2.2.1 sh q.val.2.2.2.1 q.val.2.1 ⟨r, hr⟩ x else 0
          let quotF (ν : Fin G.σ.length) (x : Fin G.k₀ → ℤ) :=
            if ν.val = 0 then v_q h_j x else v_q (ν.val - 1) x
          let fLift0 := ctxPoly (B_pres.p ^ (0 + 1)) (fRemOfPres B_pres)
          let hfLift0 : fLift0.Monic := ctxPoly_monic _ _
          let hlift0 : fLift0.map (redCoeff B_pres.p 0) = f_p := ctxPoly_map_redCoeff_of_lt (fRemOfPres_lt B_pres)
          PowerSeries.trunc (K_deg + 1)
            ((groupCanonicalSeries G (outerU n) (outerV n) ordF quotF
              (liftUnitSeries (K := K_deg) hfLift0 hlift0 (revU pb.g))
              (liftUnitSeries (K := K_deg) hfLift0 hlift0 (revU pb.lam))
              (fun i => liftUnitSeries (K := K_deg) hfLift0 hlift0 (revU (pb.U i)))
              (fun i => liftUnitSeries (K := K_deg) hfLift0 hlift0 (revU (pb.x i)))
              (fun i => liftUnitSeries (K := K_deg) hfLift0 hlift0 (cU (b_col.x i)))
              (fun i₁ i₂ => liftUnitSeries (K := K_deg) hfLift0 hlift0 (revU (pb.y i₁ i₂)))
              (fun i₁ i₂ => liftUnitSeries (K := K_deg) hfLift0 hlift0 (cU (b_col.y i₁ i₂)))).map (reduce hlift0))
        have hσ_loop : ∀ k ≤ querySigmaCount D j,
            let st := (runSigmaStepFn q j)^[k] (0, st_j.2)
            st.1 = k ∧
            ValidMemState ctx L B_tot Mlen_br st.2 ∧
            ctrlMemCap st.2.1 = B_tot ∧
            (∀ sl < branchWorkSlots s, memSeriesTrunc ctx K_deg sl st.2.2.2 = memSeriesTrunc ctx K_deg sl mem_br1) ∧
            evalColSeries f_p ctx 1 K_deg st.2.2.1 = evalColSeries f_p ctx 1 K_deg rs_tot ∧
            evalColSeries f_p ctx 0 K_deg st.2.2.1 =
              seriesAdd (evalColSeries f_p ctx 0 K_deg st_j.2.2.1)
                (polyToTrunc K_deg (∑ idx ∈ Finset.range k, recPoly (decodeSectorFn g (h_j + 1) idx))) := by
          intro k hk; induction k with
          | zero =>
            simp only [Function.iterate_zero_apply, Finset.range_zero, Finset.sum_empty]
            refine ⟨trivial, hv_j, hcap_j, hbw_j, hcol1_j, ?_⟩
            funext m; unfold seriesAdd polyToTrunc; simp
          | succ k ihk =>
            obtain ⟨hk1, hv_k, hcap_k, hbw_k, hcol1_k, hcol0_k⟩ := ihk (by omega)
            rw [Function.iterate_succ_apply']
            set st_k := (runSigmaStepFn q j)^[k] (0, st_j.2)
            unfold runSigmaStepFn; rw [hk1]; dsimp only
            set grc := buildGroupRunCtx q.val.1 q.val.2 j k
            obtain ⟨hok_g, hN_lt_q, _, _, hcodes_lt⟩ := buildGroupRunCtx_ok q (σIdx := k) hj_lt
            obtain ⟨hG_eq, hexp_eq, hcE_eq⟩ := buildGroupRunCtx_expCols_eq D q.val.2 hj_lt k
            have hd_eq : dComp (ECIdentity.Rate.bits D.val.val.q) = SqrtTwelveRate.d n := dComp_eq hn1
            have hg_eq : gComp (ECIdentity.Rate.bits D.val.val.q) = SqrtTwelveRate.g n := gComp_eq hn1
            have hA_eq : AComp (ECIdentity.Rate.bits D.val.val.q) = SqrtTwelveRate.A n := AComp_eq hn1
            have hY_eq : YComp (ECIdentity.Rate.bits D.val.val.q) = SqrtTwelveRate.Y n := YComp_eq hn1
            have hj_lt' : j < (oddSteps (SqrtTwelveRate.Y n) (SqrtTwelveRate.d n) 0 M).length := by
              have h0 : j < (oddSteps (YComp (ECIdentity.Rate.bits D.val.val.q)) (dComp (ECIdentity.Rate.bits D.val.val.q)) 0 M).length := hj_lt
              rwa [hY_eq, hd_eq] at h0
            have hspec_bd := sphereGroupSpec_bounds (n := n) hn4 (aComp_eq n ▸ q.property.1) (M := M) (J_sh := q.val.2.2.2.2.toNat)
              ⟨j, hj_lt'⟩ (decodeSectorFn (SqrtTwelveRate.g n) _ k)
            have hbd_g : grc.gd.toSpec.numCoords ≤ 7 * SqrtTwelveRate.d n ∧
                sphereVTop grc.gd.toSpec.A grc.gd.toSpec.g grc.gd.toSpec.K_deg grc.gd.toSpec.numCoords ≤ grc.gd.toSpec.V_top := by
              have hspec_eq : ∀ {d₁ d₂ g₁ g₂ A₁ A₂ Y₁ Y₂ : ℕ} (hd : d₁ = d₂) (hg : g₁ = g₂) (hA : A₁ = A₂) (hY : Y₁ = Y₂)
                  (h₁ : j < (oddSteps Y₁ d₁ 0 M).length) (h₂ : j < (oddSteps Y₂ d₂ 0 M).length),
                  sphereGroupSpec d₁ g₁ A₁ Y₁ M q.val.2.2.1 q.val.2.2.2.2.toNat K_deg (outerVTop n) ⟨j, h₁⟩
                    (List.ofFn (decodeSectorFn g₁ (((oddSteps Y₁ d₁ 0 M)[j]'h₁).2 + 1) k)) =
                  sphereGroupSpec d₂ g₂ A₂ Y₂ M q.val.2.2.1 q.val.2.2.2.2.toNat K_deg (outerVTop n) ⟨j, h₂⟩
                    (List.ofFn (decodeSectorFn g₂ (((oddSteps Y₂ d₂ 0 M)[j]'h₂).2 + 1) k)) := by
                intro d₁ d₂ g₁ g₂ A₁ A₂ Y₁ Y₂ hd hg hA hY h₁ h₂; subst hd hg hA hY; rfl
              rw [hG_eq]
              have hG_cast := hspec_eq hd_eq hg_eq hA_eq hY_eq hj_lt hj_lt'
              rw [hG_cast]
              exact ⟨hspec_bd.2.2.1, hspec_bd.2.2.2.2⟩
            have hdw_sp := computeDwFactor_spec (p := B_pres.p) (n := n) hn4 grc.gd.toSpec (gComp_eq hn1) (AComp_eq hn1) (hbd_g.1.trans (by omega))
            have hstep_p := oddSteps_props hY_gt1 d 0 M (List.getElem_mem hj_lt)
            have hb_range : ∀ ν : Fin grc.gd.toSpec.σ.length,
                0 < grc.gd.toSpec.b_cone.getD ν.val 1 ∧ grc.gd.toSpec.b_cone.getD ν.val 1 ≤ Y := fun ν => by
              have hbl : grc.gd.toSpec.b_cone = ((queryOddSteps D)[j]'hj_lt).1 :: List.replicate h_j Y := by
                change ((queryOddSteps D).getD j (1, 0)).1 :: List.replicate ((queryOddSteps D).getD j (1, 0)).2 Y = _
                rw [List.getD_eq_getElem _ _ hj_lt]
              rw [hbl]
              cases hν : ν.val with
              | zero => simp; exact ⟨hstep_p.2.1, hstep_p.2.2.1.le⟩
              | succ m =>
                simp only [List.getD_cons_succ]
                by_cases hm : m < h_j
                · rw [List.getD_eq_getElem _ _ (by simp [hm]), List.getElem_replicate]; exact ⟨by omega, le_rfl⟩
                · rw [List.getD_eq_default _ _ (by simp; omega)]; exact ⟨by omega, by omega⟩
            have hE_max : ∀ z ∈ groupActiveDom grc.gd.toSpec (grc.p ^ (grc.e_w + 1)),
                ((groupTExpQF grc.gd.toSpec).evalZ grc.gd.toSpec.dim z).toNat ≤
                  groupEMax grc.gd.toSpec (grc.gd.toSpec.boundC (grc.p ^ (grc.e_w + 1))) :=
              groupTExpQF_activeDom_le grc.gd.toSpec (grc.p ^ (grc.e_w + 1))
                (by rw [hG_eq]; exact hg_pos) (by rw [hG_eq]; exact hA_even) (by rw [hG_eq]; exact hK_pos)
            let ordV : Fin grc.gd.toSpec.h₀ → Fin s → AffForm := fun μ =>
              sphereStepOrdVecs a d g A Y M q.val.2.2.1 q.val.2.2.2.2.toNat K_deg (outerVTop n)
                sh q.val.2.2.2.1 q.val.2.1 ⟨j, hj_lt⟩ (List.ofFn (decodeSectorFn g (h_j + 1) k))
                (Fin.cast (congrArg GroupSpec.h₀ hG_eq) μ)
            let quotV : Fin grc.gd.toSpec.σ.length → ℕ × (Fin s → AffForm) := fun ν =>
              sphereStepQuotVecs a d g A Y M q.val.2.2.1 q.val.2.2.2.2.toNat K_deg (outerVTop n)
                sh q.val.2.2.2.1 q.val.2.1 ⟨j, hj_lt⟩ (List.ofFn (decodeSectorFn g (h_j + 1) k))
                (Fin.cast (congrArg (fun G => G.σ.length) hG_eq) ν)
            let ordF_g : Fin grc.gd.toSpec.h₀ → (Fin grc.gd.toSpec.k₀ → ℤ) → (Fin s → ℤ) := fun μ x =>
              let x' : Fin q.val.2.2.1 → ℤ := fun t => x (Fin.cast (congrArg GroupSpec.k₀ hG_eq.symm) t)
              if μ.val = 0 then
                sphereOrdVec a d g B Y q.val.2.2.1 sh q.val.2.2.2.1 q.val.2.1 (A_end (j + 1)) 1 x' +
                sphereOrdVec a d g B Y q.val.2.2.1 sh q.val.2.2.2.1 q.val.2.1 (A_end j) 1 x'
              else
                sphereOrdVec a d g B Y q.val.2.2.1 sh q.val.2.2.2.1 q.val.2.1
                  (A_end ((sphereRestList Y d M j).getD ((μ.val - 1) / 2) 0)) 1 x'
            let quotF_g : Fin grc.gd.toSpec.σ.length → (Fin grc.gd.toSpec.k₀ → ℤ) → (Fin s → ℤ) := fun ν x =>
              let x' : Fin q.val.2.2.1 → ℤ := fun t => x (Fin.cast (congrArg GroupSpec.k₀ hG_eq.symm) t)
              let r := if ν.val = 0 then h_j else ν.val - 1
              if hr : r < d then sphereQuotVec a d g B q.val.2.2.1 sh q.val.2.2.2.1 q.val.2.1 ⟨r, hr⟩ x' else 0
            have hMaskOk_g : ∀ r < grc.N,
                let ctx_w : RingCtx := (grc.p ^ (grc.e_w + 1), grc.fRem)
                let st_b1 := (groupUnitsFn (grc.gui, (liftCtxCtrl ctx_w.1 st_k.2.1, List.replicate (grc.K_deg + 1) (mkZeroRow ctx_w), st_k.2.2.2))).2
                let st_r := ((nodeEvalWriteStepFn grc)^[r] (0, (mkInitCtrl ctx_w grc.N grc.p 0, List.replicate grc.N (mkZeroRow ctx_w)), st_b1)).2.2
                (mkGroupMaskCtx grc (evalNodeBasesFn ((mkGroupNodeEvalInput grc r, []), st_r)).1.2).Ok := by
              have hP : ∀ (g0 : GroupRunCtx) (hg0 : g0 = buildGroupRunCtx q.val.1 q.val.2 j k) (r : ℕ) (hr0 : r < g0.N),
                  let ctx_w : RingCtx := (g0.p ^ (g0.e_w + 1), g0.fRem)
                  let st_b1 := (groupUnitsFn (g0.gui, (liftCtxCtrl ctx_w.1 st_k.2.1, List.replicate (g0.K_deg + 1) (mkZeroRow ctx_w), st_k.2.2.2))).2
                  let st_r := ((nodeEvalWriteStepFn g0)^[r] (0, (mkInitCtrl ctx_w g0.N g0.p 0, List.replicate g0.N (mkZeroRow ctx_w)), st_b1)).2.2
                  (mkGroupMaskCtx g0 (evalNodeBasesFn ((mkGroupNodeEvalInput g0 r, []), st_r)).1.2).Ok := by
                intro g0 hg0; subst hg0; intro r hr0
                exact (buildGroupRunCtx_node_budgets q (σIdx := k) hj_lt
                  (c_tot := st_k.2.1) (rs_tot := st_k.2.2.1) (mem_br := st_k.2.2.2) hv_k r hr0).1
              exact fun r hr => hP grc rfl r hr
            letI : Fact grc.p.Prime := ⟨B_pres.prime_p⟩
            letI : Fact (Irreducible (ctxPoly grc.p grc.fRem)) := fRemOfPres_irreducible B_pres
            have hrun_g := runGroupFn_agrees (U := outerU n) (V := outerV n) grc hok_g
              st_k.2.1 st_k.2.2.1 st_k.2.2.2 hv_k (Nat.le_of_succ_le hL_le_Btot) le_rfl (by rw [hcap_k]; exact hMlen_le_Btot) hN_lt_q
              rfl rfl (by change (List.ofFn _).length = s; exact List.length_ofFn)
              hcodes_lt (by change 1 ≤ grc.gd.toSpec.g; rw [hG_eq]; exact hg_pos) (by change 1 ≤ grc.gd.toSpec.A; rw [hG_eq]; exact hA_pos) (by change Even grc.gd.toSpec.A; rw [hG_eq]; exact hA_even)
              (fun ν => (hb_range ν).1) (fun ν => (Nat.pow_le_pow_left (hb_range ν).2 2).trans (outerKDeg_ge_Y_sq n))
              hbd_g.2 rfl hdw_sp.1 hdw_sp.2.1 hdw_sp.2.2.1
              (outerU_tri_gt n) (fun ν => outerV_ge (hb_range ν).2)
              ordV quotV ordF_g quotF_g
              (fun μ z i => by
                have hcast : ∀ (G₁ : GroupSpec)
                    (h12 : G₁ = sphereGroupSpec d g A Y M q.val.2.2.1 q.val.2.2.2.2.toNat K_deg (outerVTop n) ⟨j, hj_lt⟩ (List.ofFn (decodeSectorFn g (h_j + 1) k)))
                    (μ : Fin G₁.h₀) (z : Fin G₁.dim → ℤ),
                    (sphereStepOrdVecs a d g A Y M q.val.2.2.1 q.val.2.2.2.2.toNat K_deg (outerVTop n)
                      sh q.val.2.2.2.1 q.val.2.1 ⟨j, hj_lt⟩ (List.ofFn (decodeSectorFn g (h_j + 1) k))
                      (Fin.cast (congrArg GroupSpec.h₀ h12) μ) i).evalZ G₁.dim z =
                    (let x' : Fin q.val.2.2.1 → ℤ := fun t => z ⟨(Fin.cast (congrArg GroupSpec.k₀ h12.symm) t).val, G₁.sphereVar_lt (Fin.cast (congrArg GroupSpec.k₀ h12.symm) t).isLt⟩
                     if μ.val = 0 then
                      sphereOrdVec a d g B Y q.val.2.2.1 sh q.val.2.2.2.1 q.val.2.1 (A_end (j + 1)) 1 x' +
                      sphereOrdVec a d g B Y q.val.2.2.1 sh q.val.2.2.2.1 q.val.2.1 (A_end j) 1 x'
                    else
                      sphereOrdVec a d g B Y q.val.2.2.1 sh q.val.2.2.2.1 q.val.2.1
                        (A_end ((sphereRestList Y d M j).getD ((μ.val - 1) / 2) 0)) 1 x') i := by
                  intro G₁ h12; subst h12; intro μ z
                  exact sphereStepOrdVecs_evalZ rfl sh q.val.2.2.2.1 q.val.2.1 ⟨j, hj_lt⟩ (List.ofFn (decodeSectorFn g (h_j + 1) k)) μ z i
                exact hcast grc.gd.toSpec hG_eq μ z)
              (fun ν => by
                have hcast : ∀ (G₁ : GroupSpec)
                    (h12 : G₁ = sphereGroupSpec d g A Y M q.val.2.2.1 q.val.2.2.2.2.toNat K_deg (outerVTop n) ⟨j, hj_lt⟩ (List.ofFn (decodeSectorFn g (h_j + 1) k)))
                    (ν : Fin G₁.σ.length),
                    (sphereStepQuotVecs a d g A Y M q.val.2.2.1 q.val.2.2.2.2.toNat K_deg (outerVTop n)
                      sh q.val.2.2.2.1 q.val.2.1 ⟨j, hj_lt⟩ (List.ofFn (decodeSectorFn g (h_j + 1) k))
                      (Fin.cast (congrArg (fun G => G.σ.length) h12) ν)).1 =
                    G₁.b_cone.getD ν.val 1 := by
                  intro G₁ h12; subst h12; intro ν
                  exact (sphereStepQuotVecs_evalZ rfl sh q.val.2.2.2.1 q.val.2.1 ⟨j, hj_lt⟩
                    (List.ofFn (decodeSectorFn g (h_j + 1) k)) List.length_ofFn ν).1
                exact hcast grc.gd.toSpec hG_eq ν)
              (fun ν z i => by
                have hcast : ∀ (G₁ : GroupSpec)
                    (h12 : G₁ = sphereGroupSpec d g A Y M q.val.2.2.1 q.val.2.2.2.2.toNat K_deg (outerVTop n) ⟨j, hj_lt⟩ (List.ofFn (decodeSectorFn g (h_j + 1) k)))
                    (ν : Fin G₁.σ.length) (z : Fin G₁.dim → ℤ),
                    ((sphereStepQuotVecs a d g A Y M q.val.2.2.1 q.val.2.2.2.2.toNat K_deg (outerVTop n)
                      sh q.val.2.2.2.1 q.val.2.1 ⟨j, hj_lt⟩ (List.ofFn (decodeSectorFn g (h_j + 1) k))
                      (Fin.cast (congrArg (fun G => G.σ.length) h12) ν)).2 i).evalZ G₁.dim z =
                    (let x' : Fin q.val.2.2.1 → ℤ := fun t => z ⟨(Fin.cast (congrArg GroupSpec.k₀ h12.symm) t).val, G₁.sphereVar_lt (Fin.cast (congrArg GroupSpec.k₀ h12.symm) t).isLt⟩
                     let r := if ν.val = 0 then h_j else ν.val - 1
                     if hr : r < d then sphereQuotVec a d g B q.val.2.2.1 sh q.val.2.2.2.1 q.val.2.1 ⟨r, hr⟩ x' else 0) i := by
                  intro G₁ h12; subst h12; intro ν z
                  exact (sphereStepQuotVecs_evalZ rfl sh q.val.2.2.2.1 q.val.2.1 ⟨j, hj_lt⟩
                    (List.ofFn (decodeSectorFn g (h_j + 1) k)) List.length_ofFn ν).2 z i
                exact hcast grc.gd.toSpec hG_eq ν z)
              (by
                rw [hexp_eq]
                have hcast : ∀ (G₁ : GroupSpec)
                    (h12 : G₁ = sphereGroupSpec d g A Y M q.val.2.2.1 q.val.2.2.2.2.toNat K_deg (outerVTop n) ⟨j, hj_lt⟩ (List.ofFn (decodeSectorFn g (h_j + 1) k))),
                    (groupUnitExpQFs (sphereGroupSpec d g A Y M q.val.2.2.1 q.val.2.2.2.2.toNat K_deg (outerVTop n) ⟨j, hj_lt⟩ (List.ofFn (decodeSectorFn g (h_j + 1) k)))
                      (sphereStepOrdVecs a d g A Y M q.val.2.2.1 q.val.2.2.2.2.toNat K_deg (outerVTop n)
                        sh q.val.2.2.2.1 q.val.2.1 ⟨j, hj_lt⟩ (List.ofFn (decodeSectorFn g (h_j + 1) k)))
                      (sphereStepQuotVecs a d g A Y M q.val.2.2.1 q.val.2.2.2.2.toNat K_deg (outerVTop n)
                        sh q.val.2.2.2.1 q.val.2.1 ⟨j, hj_lt⟩ (List.ofFn (decodeSectorFn g (h_j + 1) k)))).map
                      (quadBasisCoeffs (sphereGroupSpec d g A Y M q.val.2.2.1 q.val.2.2.2.2.toNat K_deg (outerVTop n) ⟨j, hj_lt⟩ (List.ofFn (decodeSectorFn g (h_j + 1) k))).dim) =
                    (groupUnitExpQFs G₁
                      (fun μ => sphereStepOrdVecs a d g A Y M q.val.2.2.1 q.val.2.2.2.2.toNat K_deg (outerVTop n)
                        sh q.val.2.2.2.1 q.val.2.1 ⟨j, hj_lt⟩ (List.ofFn (decodeSectorFn g (h_j + 1) k))
                        (Fin.cast (congrArg GroupSpec.h₀ h12) μ))
                      (fun ν => sphereStepQuotVecs a d g A Y M q.val.2.2.1 q.val.2.2.2.2.toNat K_deg (outerVTop n)
                        sh q.val.2.2.2.1 q.val.2.1 ⟨j, hj_lt⟩ (List.ofFn (decodeSectorFn g (h_j + 1) k))
                        (Fin.cast (congrArg (fun G => G.σ.length) h12) ν))).map (quadBasisCoeffs G₁.dim) := by
                  intro G₁ h12; subst h12; rfl
                exact hcast grc.gd.toSpec hG_eq)
              (by rw [hcE_eq, hG_eq])
              hE_max (by
                have hN_def : grc.N = 1 + groupEMax grc.gd.toSpec (grc.gd.toSpec.boundC (grc.p ^ (grc.e_w + 1))) +
                    3 * grc.K_deg * (univBasisQF grc.gd.toSpec.dim).length *
                      ((max (grc.gd.toSpec.boundC (grc.p ^ (grc.e_w + 1))) 1) ^ 2 + 1) := rfl
                omega)
              hMaskOk_g
              (revU pb.g) (revU pb.lam) (fun i => revU (pb.U i)) (fun i => revU (pb.x i))
              (fun i => cU (b_col.x i)) (fun i₁ i₂ => revU (pb.y i₁ i₂)) (fun i₁ i₂ => cU (b_col.y i₁ i₂))
              ((hbw_k bwRevG (by unfold bwRevG branchWorkSlots; omega)).trans (hrgA.trans (hrev_comp pb.g)))
              ((hbw_k bwRevLam (by unfold bwRevLam branchWorkSlots; omega)).trans (hrlA.trans (hrev_comp pb.lam)))
              (fun i => (hbw_k (bwRevU s i.val) (by unfold bwRevU branchWorkSlots; have hi : i.val < s := i.isLt; omega)).trans ((hcolsA i).2.2.1.trans (hrev_comp (pb.U i))))
              (fun i => (hbw_k (bwRevAx s i.val) (by unfold bwRevAx branchWorkSlots; have hi : i.val < s := i.isLt; omega)).trans ((hcolsA i).2.2.2.trans (hrev_comp (pb.x i))))
              (fun i₁ i₂ _ => (hbw_k (bwRevAy s i₁.val i₂.val) (by
                unfold bwRevAy branchWorkSlots; have h1 : i₁.val < s := i₁.isLt; have h2 : i₂.val < s := i₂.isLt
                have h3 : (i₁.val + 1) * s ≤ s * s := Nat.mul_le_mul_right s h1
                have h4 : (i₁.val + 1) * s = i₁.val * s + s := by ring
                omega)).trans
                ((hpairsA i₁ i₂).trans (hrev_comp (pb.y i₁ i₂))))
              hbx_val hby_val
            refine ⟨rfl, hrun_g.1, hrun_g.2.1.trans hcap_k, fun sl hsl => (hrun_g.2.2.1 sl hsl).trans (hbw_k sl hsl),
              hrun_g.2.2.2.1.trans hcol1_k, ?_⟩
            let fL_g := ctxPoly (B_pres.p ^ (grc.e_w + 1)) (fRemOfPres B_pres)
            let hfL_g : fL_g.Monic := ctxPoly_monic _ _
            let hl_g : fL_g.map (redCoeff B_pres.p grc.e_w) = f_p := ctxPoly_map_redCoeff_of_lt (fRemOfPres_lt B_pres)
            have hrun_col0 : evalColSeries f_p ctx 0 K_deg (runGroupFn grc st_k.2.1 st_k.2.2.1 st_k.2.2.2).2.1 =
                seriesAdd (evalColSeries f_p ctx 0 K_deg st_k.2.2.1) (polyToTrunc K_deg
                  (PowerSeries.trunc (K_deg + 1)
                    ((groupCanonicalSeries grc.gd.toSpec (outerU n) (outerV n) ordF_g quotF_g
                      (liftUnitSeries (K := K_deg) hfL_g hl_g (revU pb.g))
                      (liftUnitSeries (K := K_deg) hfL_g hl_g (revU pb.lam))
                      (fun i => liftUnitSeries (K := K_deg) hfL_g hl_g (revU (pb.U i)))
                      (fun i => liftUnitSeries (K := K_deg) hfL_g hl_g (revU (pb.x i)))
                      (fun i => liftUnitSeries (K := K_deg) hfL_g hl_g (cU (b_col.x i)))
                      (fun i₁ i₂ => liftUnitSeries (K := K_deg) hfL_g hl_g (revU (pb.y i₁ i₂)))
                      (fun i₁ i₂ => liftUnitSeries (K := K_deg) hfL_g hl_g (cU (b_col.y i₁ i₂)))).map
                        (reduce hl_g)))) :=
              hrun_g.2.2.2.2
            rw [hrun_col0, hcol0_k, Finset.sum_range_succ]
            -- Match `grc.gd.toSpec` + arbitrary `grc.e_w` with `recPoly (decodeSectorFn g (h_j + 1) k)` (at `e_w = 0`)
            -- using `map_reduce_liftUnitSeries_cut`:
            have hrec_eq :
                PowerSeries.trunc (K_deg + 1)
                  ((groupCanonicalSeries grc.gd.toSpec (outerU n) (outerV n) ordF_g quotF_g
                    (liftUnitSeries (K := K_deg) hfL_g hl_g (revU pb.g))
                    (liftUnitSeries (K := K_deg) hfL_g hl_g (revU pb.lam))
                    (fun i => liftUnitSeries (K := K_deg) hfL_g hl_g (revU (pb.U i)))
                    (fun i => liftUnitSeries (K := K_deg) hfL_g hl_g (revU (pb.x i)))
                    (fun i => liftUnitSeries (K := K_deg) hfL_g hl_g (cU (b_col.x i)))
                    (fun i₁ i₂ => liftUnitSeries (K := K_deg) hfL_g hl_g (revU (pb.y i₁ i₂)))
                    (fun i₁ i₂ => liftUnitSeries (K := K_deg) hfL_g hl_g (cU (b_col.y i₁ i₂)))).map
                      (reduce hl_g)) =
                recPoly (decodeSectorFn g (h_j + 1) k) := by
              rw [groupCanonicalSeries_map_reduce_trunc hfL_g hl_g grc.gd.toSpec ordF_g quotF_g]
              dsimp only [recPoly]
              rw [groupCanonicalSeries_map_reduce_trunc (ctxPoly_monic (B_pres.p ^ (0 + 1)) (fRemOfPres B_pres))
                    (ctxPoly_map_redCoeff_of_lt (e := 0) (fRemOfPres_lt B_pres))]
              have hcast : ∀ (G₁ G₂ : GroupSpec) (h12 : G₁ = G₂)
                  (o₁ : Fin G₁.h₀ → (Fin G₁.k₀ → ℤ) → (Fin s → ℤ))
                  (o₂ : Fin G₂.h₀ → (Fin G₂.k₀ → ℤ) → (Fin s → ℤ))
                  (q₁ : Fin G₁.σ.length → (Fin G₁.k₀ → ℤ) → (Fin s → ℤ))
                  (q₂ : Fin G₂.σ.length → (Fin G₂.k₀ → ℤ) → (Fin s → ℤ)),
                  (∀ μ x, o₁ μ x = o₂ (Fin.cast (congrArg GroupSpec.h₀ h12) μ)
                    (fun t => x (Fin.cast (congrArg GroupSpec.k₀ h12.symm) t))) →
                  (∀ ν x, q₁ ν x = q₂ (Fin.cast (congrArg (fun G => G.σ.length) h12) ν)
                    (fun t => x (Fin.cast (congrArg GroupSpec.k₀ h12.symm) t))) →
                  PowerSeries.trunc (K_deg + 1) (groupCanonicalSeries G₁ (outerU n) (outerV n) o₁ q₁
                    (revU pb.g) (revU pb.lam) (fun i => revU (pb.U i)) (fun i => revU (pb.x i))
                    (fun i => cU (b_col.x i)) (fun i₁ i₂ => revU (pb.y i₁ i₂)) (fun i₁ i₂ => cU (b_col.y i₁ i₂))) =
                  PowerSeries.trunc (K_deg + 1) (groupCanonicalSeries G₂ (outerU n) (outerV n) o₂ q₂
                    (revU pb.g) (revU pb.lam) (fun i => revU (pb.U i)) (fun i => revU (pb.x i))
                    (fun i => cU (b_col.x i)) (fun i₁ i₂ => revU (pb.y i₁ i₂)) (fun i₁ i₂ => cU (b_col.y i₁ i₂))) := by
                intro G₁ G₂ h12; subst h12; intro o₁ o₂ q₁ q₂ ho hq
                rw [show o₁ = o₂ from funext fun μ => funext fun x => ho μ x,
                    show q₁ = q₂ from funext fun ν => funext fun x => hq ν x]
              exact hcast grc.gd.toSpec _ hG_eq ordF_g _ quotF_g _
                (fun _ _ => rfl) (fun ν x => by dsimp only [quotF_g]; simp only [Fin.val_cast]; split_ifs with hν <;> exact dite_congr (by simp only [hν, ↓reduceIte]) (fun _ => rfl) (fun _ => rfl))
            rw [hrec_eq]
            funext m; unfold seriesAdd polyToTrunc; simp [add_assoc]
        obtain ⟨_, hv_σF, hcap_σF, hbw_σF, hcol1_σF, hcol0_σF⟩ := hσ_loop (querySigmaCount D j) le_rfl
        have hstep_j_eq : runJStepFn q st_j = (j + 1, ((runSigmaStepFn q j)^[querySigmaCount D j] (0, st_j.2)).2) := by
          unfold runJStepFn; rw [hj1]
        rw [hstep_j_eq]
        refine ⟨rfl, hv_σF, hcap_σF, hbw_σF, hcol1_σF, ?_⟩
        rw [hcol0_σF, Finset.sum_range_succ, dif_pos hj_lt, ← hcol0_j]
        have hcomp_add : ∀ a₁ a₂ : TruncSeries K K_deg,
            cut K K_deg (toPowerSeries (seriesComp (seriesAdd a₁ a₂) (truncSeries K_deg M_br.t))) =
              cut K K_deg (toPowerSeries (seriesComp a₁ (truncSeries K_deg M_br.t))) +
                cut K K_deg (toPowerSeries (seriesComp a₂ (truncSeries K_deg M_br.t))) := fun a₁ a₂ => by
          have ht0 := (P_br.main hs_br).ht
          have h1 := SeriesOps.seriesComp_agrees (K := K_deg) (toPowerSeries (seriesAdd a₁ a₂)) M_br.t ht0
          have h2 := SeriesOps.seriesComp_agrees (K := K_deg) (toPowerSeries a₁) M_br.t ht0
          have h3 := SeriesOps.seriesComp_agrees (K := K_deg) (toPowerSeries a₂) M_br.t ht0
          rw [truncSeries_toPowerSeries] at h1 h2 h3
          have hcut_tr : ∀ F : PowerSeries K, cut K K_deg (toPowerSeries (truncSeries K_deg F)) = cut K K_deg F := fun F => by
            rw [← truncSeries_eq_iff_cut, truncSeries_toPowerSeries]
          rw [h1, h2, h3, hcut_tr, hcut_tr, hcut_tr,
              ← substJet_cut K_deg ht0, ← substJet_cut K_deg ht0, ← substJet_cut K_deg ht0,
              ← map_add, cut_liftTrunc_seriesAdd]
        rw [hcomp_add]
        refine congrArg (cut K K_deg (toPowerSeries (seriesComp (evalColSeries f_p ctx 0 K_deg st_j.2.2.1) (truncSeries K_deg M_br.t))) + ·) ?_
        have hsum_σ :
            (∑ idx ∈ Finset.range (querySigmaCount D j), recPoly (decodeSectorFn g (h_j + 1) idx)) =
            ∑ σ : Fin (h_j + 1) → SectorChoice g, recPoly σ := by
          have hcnt_eq : querySigmaCount D j = (g + 2) ^ (h_j + 1) := by
            unfold querySigmaCount; rw [List.getD_eq_getElem _ _ hj_lt]
          rw [hcnt_eq]; exact (sum_sectorChoices_eq_range g (h_j + 1) recPoly).symm
        rw [hsum_σ]
        have hrev_j := sphereStep_branch_reverted_eq
          (hfLift := ctxPoly_monic (B_pres.p ^ (0 + 1)) (fRemOfPres B_pres))
          (hlift := ctxPoly_map_redCoeff_of_lt (e := 0) (fRemOfPres_lt B_pres))
          (hB_eq := rfl) hY_gt1 hY_odd hK_pos (outerU_tri_gt n) (outerV_ge le_rfl)
          (mapFrame (C.frame hz₂) (presEquiv B_pres)) sh q.val.2.2.2.1 q.val.2.1 b_col T
          ⟨j, hj_lt⟩ ε c1Inv ht1 recPoly (fun _ => rfl)
        have hJsh_eq : (q.val.2.2.2.2.toNat : ℤ) = q.val.2.2.2.2 := Int.toNat_of_nonneg q.property.2.1
        rw [hJsh_eq] at hrev_j
        have hlift_eq_br : ∀ tr : TruncSeries K K_deg, liftTrunc tr = toPowerSeries tr := fun tr => by
          ext m; rw [liftTrunc, PowerSeries.coeff_mk, coeff_toPowerSeries]; unfold coeffOrZero; rfl
        rw [← hlift_eq_br]; exact hrev_j
    rcases ej : (runJStepFn q)^[(queryOddSteps D).length] (0, (queryInitCtrl D, rs_tot1, mem_br1)) with ⟨jF, st_jF⟩
    have hj_fin := hj_loop (queryOddSteps D).length le_rfl
    dsimp only at hj_fin; rw [ej] at hj_fin
    obtain ⟨_, hv_jF, hcap_jF, hbw_jF, hcol1_jF, hcol0_jF⟩ := hj_fin
    rcases efin : finalizeBranchFn ((), st_jF) with ⟨uF, st_fin⟩
    have hfin := finalizeBranchFn_agrees hv_jF
      (by have h3 : 3 ≤ totalBranchSlots s := by unfold totalBranchSlots branchWorkSlots; omega
          exact (Nat.mul_le_mul_right L h3).trans le_rfl)
      (by rw [hcap_jF]; have h3 : 3 ≤ totalBranchSlots s := by unfold totalBranchSlots branchWorkSlots; omega
          exact (Nat.mul_le_mul_right L h3).trans hMlen_le_Btot)
    dsimp only at hfin; rw [efin] at hfin
    have hbw_ts := (hbw_jF bwTS (by unfold bwTS branchWorkSlots; omega)).trans htsA
    have hbw_wt := (hbw_jF bwWeight (by unfold bwWeight branchWorkSlots; omega)).trans hwtA
    have hbw_d0 := (hbw_jF bwD0Pow (by unfold bwD0Pow branchWorkSlots; omega)).trans hd0A
    have hbr_eq : (runBranchStepFn q (εIdx, rs_tot)).2 = st_fin.2.1 := by
      unfold runBranchStepFn; dsimp only
      have h1 : branchPrepStageFn (mkBranchScalarInput D εIdx, (queryInitCtrl D, rs_work0, mem_br0)) = (xA, stA) := eA
      rw [h1]; dsimp only
      have h2 : (runJStepFn q)^[(queryOddSteps D).length] (0, (queryInitCtrl D, rs_tot1, stA.2.2)) = (jF, st_jF) := ej
      rw [h2]; dsimp only; rw [efin]
    dsimp only; rw [hbr_eq]
    refine ⟨⟨hc0_v, hfin.1.1.2.1, hfin.1.1.2.2⟩, ?_⟩
    have hfin2 : evalColSeries f_p ctx 1 K_deg st_fin.2.1 =
        seriesAdd (evalColSeries f_p ctx 1 K_deg st_jF.2.1)
          (seriesMul
            (seriesMul
              (seriesComp (evalColSeries f_p ctx 0 K_deg st_jF.2.1) (memSeriesTrunc ctx K_deg bwTS st_jF.2.2))
              (memSeriesTrunc ctx K_deg bwD0Pow st_jF.2.2))
            (memSeriesTrunc ctx K_deg bwWeight st_jF.2.2)) :=
      hfin.2
    rw [hfin2, cut_liftTrunc_seriesAdd, hcol1_jF]
    refine congrArg (cut K K_deg (toPowerSeries (evalColSeries f_p ctx 1 K_deg rs_tot)) + ·) ?_
    have hbw_ts' : memSeriesTrunc ctx K_deg bwTS st_jF.2.2 = truncSeries K_deg M_br.t := hbw_ts
    have hbw_wt' : memSeriesTrunc ctx K_deg bwWeight st_jF.2.2 = truncSeries K_deg (Project.weight T.y₀ T.Y ε) := hbw_wt
    have hbw_d0' : memSeriesTrunc ctx K_deg bwD0Pow st_jF.2.2 = truncSeries K_deg ((D₀.2 ε) ^ outerE0 n) := hbw_d0
    dsimp only at hcol0_jF
    erw [cut_liftTrunc_seriesMul, cut_liftTrunc_seriesMul, hbw_ts', hbw_d0', hbw_wt', hcol0_jF]
    have hcut_tr : ∀ F : PowerSeries K, cut K K_deg (toPowerSeries (truncSeries K_deg F)) = cut K K_deg F := fun F => by
      rw [← truncSeries_eq_iff_cut, truncSeries_toPowerSeries]
    rw [hcut_tr, hcut_tr]
    have hsum_fin :
        (∑ idx ∈ Finset.range (queryOddSteps D).length,
          if hidx : idx < (queryOddSteps D).length then
            cut K K_deg
              (∑ x ∈ ECIdentity.Shell.shell q.val.2.2.1 q.val.2.2.2.2,
                let v_ord (r : ℕ) := sphereOrdVec a d g B Y q.val.2.2.1 sh q.val.2.2.2.1 q.val.2.1 (A_end r) 1 x
                let v_top := v_ord (idx + 1) + v_ord idx
                let v_q (r : ℕ) := if hr : r < d then sphereQuotVec a d g B q.val.2.2.1 sh q.val.2.2.2.1 q.val.2.1 ⟨r, hr⟩ x else 0
                let extS := sphereExtScalar b_col Y d M ⟨idx, hidx⟩ v_ord v_top v_q
                (stepSummand T.frame Y d M ⟨idx, hidx⟩ v_ord v_top v_q (T.vars.C extS)).2 ε)
          else 0) =
        ∑ j : Fin (queryOddSteps D).length,
          cut K K_deg
            (∑ x ∈ ECIdentity.Shell.shell q.val.2.2.1 q.val.2.2.2.2,
              let v_ord (r : ℕ) := sphereOrdVec a d g B Y q.val.2.2.1 sh q.val.2.2.2.1 q.val.2.1 (A_end r) 1 x
              let v_top := v_ord (j.val + 1) + v_ord j.val
              let v_q (r : ℕ) := if hr : r < d then sphereQuotVec a d g B q.val.2.2.1 sh q.val.2.2.2.1 q.val.2.1 ⟨r, hr⟩ x else 0
              let extS := sphereExtScalar b_col Y d M j v_ord v_top v_q
              (stepSummand T.frame Y d M j v_ord v_top v_q (T.vars.C extS)).2 ε) := by
      rw [← Fin.sum_univ_eq_sum_range (fun idx =>
        if hidx : idx < (queryOddSteps D).length then
          cut K K_deg
            (∑ x ∈ ECIdentity.Shell.shell q.val.2.2.1 q.val.2.2.2.2,
              let v_ord (r : ℕ) := sphereOrdVec a d g B Y q.val.2.2.1 sh q.val.2.2.2.1 q.val.2.1 (A_end r) 1 x
              let v_top := v_ord (idx + 1) + v_ord idx
              let v_q (r : ℕ) := if hr : r < d then sphereQuotVec a d g B q.val.2.2.1 sh q.val.2.2.2.1 q.val.2.1 ⟨r, hr⟩ x else 0
              let extS := sphereExtScalar b_col Y d M ⟨idx, hidx⟩ v_ord v_top v_q
              (stepSummand T.frame Y d M ⟨idx, hidx⟩ v_ord v_top v_q (T.vars.C extS)).2 ε)
        else 0)]
      exact Finset.sum_congr rfl fun j _ => by simp [j.isLt]; rfl
    rw [hsum_fin]; dsimp only [branchJet]; ring
  set rs0 := List.replicate L (mkZeroRow ctx)
  have hv_rs0 : ValidState ctx L B_tot (queryInitCtrl D) rs0 :=
    ⟨hc0_v, List.length_replicate, fun r hr => by rw [List.mem_replicate] at hr; rw [hr.2]; exact validRow_mkZeroRow hctx_v⟩
  have hε_loop : ∀ k ≤ 2 ^ s,
      let st := (runBranchStepFn q)^[k] (0, rs0)
      st.1 = k ∧
      ValidState ctx L B_tot (queryInitCtrl D) st.2 ∧
      cut K K_deg (toPowerSeries (evalColSeries f_p ctx 1 K_deg st.2)) =
        ∑ idx ∈ Finset.range k, branchJet (decodeEpsFn s idx) := by
    intro k hk; induction k with
    | zero =>
      simp only [Function.iterate_zero_apply, Finset.range_zero, Finset.sum_empty]
      refine ⟨trivial, hv_rs0, ?_⟩
      have hcol1_0 : evalColSeries f_p ctx 1 K_deg rs0 = seriesZero := by
        funext m; unfold evalColSeries seriesZero readEntry
        dsimp only [rs0]
        rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact m.isLt), List.getElem_replicate]
        unfold mkZeroRow getSlot
        rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; unfold numSlots; omega), List.getElem_replicate]
        exact evalElem_rZero f_p ctx.2.length
      rw [hcol1_0, cut_liftTrunc_seriesZero]
    | succ k ihk =>
      obtain ⟨hk1, hv_k, hjet_k⟩ := ihk (by omega)
      rw [Function.iterate_succ_apply', Finset.sum_range_succ]
      set st_k := (runBranchStepFn q)^[k] (0, rs0)
      have hst := hbranch_step k st_k.2 hv_k
      have h1 : (runBranchStepFn q st_k).1 = k + 1 := by unfold runBranchStepFn; rw [hk1]
      have h2 : (runBranchStepFn q st_k).2 = (runBranchStepFn q (k, st_k.2)).2 := by
        conv_lhs => rw [show st_k = (k, st_k.2) from Prod.ext hk1 rfl]
      dsimp only; rw [h2]; exact ⟨h1, hst.1, by rw [hst.2, hjet_k]⟩
  obtain ⟨_, hv_F, hjet_F⟩ := hε_loop (2 ^ s) le_rfl
  set stF := (runBranchStepFn q)^[2 ^ s] (0, rs0)
  have hsum_eps :
      (∑ idx ∈ Finset.range (2 ^ s), branchJet (decodeEpsFn s idx)) =
      ∑ ε : Fin s → Bool, branchJet ε := by
    rw [← Fin.sum_univ_eq_sum_range (fun idx => branchJet (decodeEpsFn s idx))]
    refine Fintype.sum_equiv (tauMaskEquiv s) _ _ fun i => ?_
    change branchJet (decodeEpsFn s i.val) = branchJet (decodeTauMask s i.val)
    rw [decodeEpsFn_eq_decodeTauMask]
  rw [hsum_eps] at hjet_F
  let U_br : Fin s → Bool → ECIdentity.Flatten.Jet K K_deg := fun i b => cut K K_deg (T.Y i b)
  let I_br : Fin s → ECIdentity.Flatten.Jet K K_deg := fun i => cut K K_deg (T.Y i true - T.Y i false)⁻¹
  have hI_br : ∀ i : Fin s, (U_br i true - U_br i false) * I_br i = 1 := fun i => by
    dsimp only [U_br, I_br]
    rw [← map_sub, ← map_mul]; erw [T.valid.cancel, map_one]
  have hwt_eq : ∀ ε : Fin s → Bool, Project.jetWeight K_deg T.y₀ U_br I_br ε = cut K K_deg (Project.weight T.y₀ T.Y ε) :=
    fun ε => T.valid.jetWeight_eq (fun _ _ => rfl) hI_br ε
  let recSum : (Fin s → Bool) → K[X] := fun ε =>
    let S_tr := seriesRev (truncSeries K_deg ((T.path ε).main (T.seed ε)).t)
      (PowerSeries.coeff 1 ((T.path ε).main (T.seed ε)).t)⁻¹
    let sumF : PowerSeries K :=
      ∑ j : Fin (queryOddSteps D).length,
        ∑ x ∈ ECIdentity.Shell.shell q.val.2.2.1 q.val.2.2.2.2,
          let v_ord (r : ℕ) := sphereOrdVec a d g B Y q.val.2.2.1 sh q.val.2.2.2.1 q.val.2.1 (A_end r) 1 x
          let v_top := v_ord (j.val + 1) + v_ord j.val
          let v_q (r : ℕ) := if hr : r < d then sphereQuotVec a d g B q.val.2.2.1 sh q.val.2.2.2.1 q.val.2.1 ⟨r, hr⟩ x else 0
          let extS := sphereExtScalar b_col Y d M j v_ord v_top v_q
          (stepSummand T.frame Y d M j v_ord v_top v_q (T.vars.C extS)).2 ε
    toPoly (seriesComp (truncSeries K_deg sumF) S_tr)
  have hlift_eq : ∀ a : TruncSeries K K_deg, liftTrunc a = toPowerSeries a := fun a => by
    ext k; rw [liftTrunc, PowerSeries.coeff_mk, coeff_toPowerSeries]; unfold coeffOrZero; rfl
  have hrecSum : ∀ ε : Fin s → Bool,
      cut K K_deg (liftTrunc (seriesComp (polyToTrunc K_deg (recSum ε))
          (truncSeries K_deg ((T.path ε).main (T.seed ε)).t))) =
        ∑ j : Fin (queryOddSteps D).length,
          cut K K_deg
            (∑ x ∈ ECIdentity.Shell.shell q.val.2.2.1 q.val.2.2.2.2,
              let v_ord (r : ℕ) := sphereOrdVec a d g B Y q.val.2.2.1 sh q.val.2.2.2.1 q.val.2.1 (A_end r) 1 x
              let v_top := v_ord (j.val + 1) + v_ord j.val
              let v_q (r : ℕ) := if hr : r < d then sphereQuotVec a d g B q.val.2.2.1 sh q.val.2.2.2.1 q.val.2.1 ⟨r, hr⟩ x else 0
              let extS := sphereExtScalar b_col Y d M j v_ord v_top v_q
              (stepSummand T.frame Y d M j v_ord v_top v_q (T.vars.C extS)).2 ε) := fun ε => by
    rw [hlift_eq]
    set t_S := ((T.path ε).main (T.seed ε)).t
    set c1I := (PowerSeries.coeff 1 t_S)⁻¹
    set S_tr := seriesRev (truncSeries K_deg t_S) c1I
    set S_t := liftTrunc S_tr
    let sumF : PowerSeries K :=
      ∑ j : Fin (queryOddSteps D).length,
        ∑ x ∈ ECIdentity.Shell.shell q.val.2.2.1 q.val.2.2.2.2,
          let v_ord (r : ℕ) := sphereOrdVec a d g B Y q.val.2.2.1 sh q.val.2.2.2.1 q.val.2.1 (A_end r) 1 x
          let v_top := v_ord (j.val + 1) + v_ord j.val
          let v_q (r : ℕ) := if hr : r < d then sphereQuotVec a d g B q.val.2.2.1 sh q.val.2.2.2.1 q.val.2.1 ⟨r, hr⟩ x else 0
          let extS := sphereExtScalar b_col Y d M j v_ord v_top v_q
          (stepSummand T.frame Y d M j v_ord v_top v_q (T.vars.C extS)).2 ε
    have ht0 : t_S.constantCoeff = 0 := ((T.path ε).main (T.seed ε)).ht
    have hS0 : S_t.constantCoeff = 0 := liftTrunc_constantCoeff_eq_zero S_tr (seriesRevAux_zero (truncSeries K_deg t_S) c1I K_deg)
    have ht1 : ∀ _ : 1 < K_deg + 1, PowerSeries.coeff 1 t_S * c1I = 1 := fun _ =>
      mul_inv_cancel₀ (buildSphereFamilyLinear_t_coeff_one_ne_zero C hz₂ (hready.smooth V.smooth) hready.base_long
        a d g B Y (bigInput_hord D) (bigInput_hq D) ε)
    have hpt : polyToTrunc K_deg (recSum ε) = seriesComp (truncSeries K_deg sumF) S_tr := by
      funext k; unfold polyToTrunc recSum; rw [coeff_toPoly, dif_pos k.isLt]
    rw [hpt]
    have hcut_tr : ∀ F : PowerSeries K, cut K K_deg (toPowerSeries (truncSeries K_deg F)) = cut K K_deg F := fun F =>
      (truncSeries_eq_iff_cut (R := K) (K := K_deg) _ _).mp (truncSeries_toPowerSeries _)
    have h1 := SeriesOps.seriesComp_agrees (K := K_deg)
      (toPowerSeries (seriesComp (truncSeries K_deg sumF) S_tr)) t_S ht0
    rw [truncSeries_toPowerSeries] at h1
    have h2 := SeriesOps.seriesComp_agrees (K := K_deg) sumF S_t hS0
    rw [truncSeries_liftTrunc] at h2
    rw [h1, hcut_tr, ← substJet_cut K_deg ht0, h2, hcut_tr, ← substJet_cut K_deg hS0,
        substJet_rev_cancel ht0 c1I ht1, map_sum]
  have hmaster := outer_query_recovery_eq D hz₂ q.val.2.1 q.val.2.2.1 q.val.2.2.2.1 q.val.2.2.2.2
    q.property.1 q.property.2.2.2 q.property.2.1 q.property.2.2.1 I_br hI_br recSum hrecSum
  have hjet_eq_master :
      cut K K_deg (toPowerSeries (evalColSeries f_p ctx 1 K_deg stF.2)) =
        ∑ ε : Fin s → Bool,
          Project.jetWeight K_deg T.y₀ U_br I_br ε *
            (cut K K_deg ((D₀.2 ε) ^ outerE0 n) *
              cut K K_deg (liftTrunc (seriesComp (polyToTrunc K_deg (recSum ε))
                (truncSeries K_deg ((T.path ε).main (T.seed ε)).t)))) := by
    rw [hjet_F]; exact Finset.sum_congr rfl fun ε _ => by rw [hwt_eq ε, hrecSum ε]
  have hrep_eq :
      ECIdentity.Flatten.rep (∑ ε : Fin s → Bool,
        Project.jetWeight K_deg T.y₀ U_br I_br ε *
          (cut K K_deg ((D₀.2 ε) ^ outerE0 n) *
            cut K K_deg (liftTrunc (seriesComp (polyToTrunc K_deg (recSum ε))
              (truncSeries K_deg ((T.path ε).main (T.seed ε)).t))))) =
      toPoly (evalColSeries f_p ctx 1 K_deg stF.2) := by
    rw [← hjet_eq_master, rep_cut_liftTrunc]
  dsimp only at hmaster
  change Polynomial.eval 1
    (ECIdentity.Flatten.rep (∑ ε : Fin s → Bool,
      Project.jetWeight K_deg T.y₀ U_br I_br ε *
        (cut K K_deg ((D₀.2 ε) ^ outerE0 n) *
          cut K K_deg (liftTrunc (seriesComp (polyToTrunc K_deg (recSum ε))
            (truncSeries K_deg ((T.path ε).main (T.seed ε)).t)))))) ≠ 0 ↔ _ at hmaster
  rw [hrep_eq] at hmaster
  have hev_ag := evalAtOneNeZeroFn_agrees hv_F
    (by rw [fRemOfPres_length B_pres]; exact B_pres.degree_pos)
  change evalAtOneNeZeroFn (queryInitCtrl D, stF.2) = _
  rw [hev_ag, hornerEval_eq_poly_eval]
  exact decide_eq_decide.mpr hmaster

end OuterQueryAlgebra

end Sqrt12.OuterQueryAlg

#print axioms Sqrt12.OuterQueryAlg.runGroupFn_valid
#print axioms Sqrt12.OuterQueryAlg.buildGroupRunCtx_node_budgets
#print axioms Sqrt12.OuterQueryAlg.runQueryBool_agrees
