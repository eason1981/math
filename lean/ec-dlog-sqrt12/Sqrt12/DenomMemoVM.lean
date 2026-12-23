import Sqrt12.DenomMemoPhaseB

namespace Sqrt12.DenomMemoVM

open scoped BigOperators Polynomial
open ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT ECSolve.TraceCRT.BinaryPT.StackVM
open ECSolve.TraceCRT.BinaryPT.SingleTape
open Sqrt12.TwoZoneTape Sqrt12.TwoZoneDSL Sqrt12.PTKit Sqrt12.PadicLift Sqrt12.SeriesOps
open Sqrt12.ArrayScanVM Sqrt12.OuterArrayVM
open Sqrt12.ExplicitDenom Sqrt12.CurveNetBridgePT

section DenomMemoSeriesVM
private def dpSp (c : Ctrl) := splitCodeFirstTwoCode (getIReg c 7)
private def dpF1 (c : Ctrl) := firstNonzeroCode (getIReg c 7)
private def dpI1 (c : Ctrl) : ℕ := min ((dpF1 c).2.1 + 1) (getIReg c 5)
private def dpP1Single (c : Ctrl) : Bool := (dpF1 c).2.2.1
private def dpI (c : Ctrl) : ℕ := min ((dpSp c).2.1 + 1) (getIReg c 5)
private def dpP1 (c : Ctrl) : Bool := (dpSp c).2.2.1
private def dpJ (c : Ctrl) : ℕ := min ((dpSp c).2.2.2.1 + 1) (getIReg c 5)
private def dpP2 (c : Ctrl) : Bool := (dpSp c).2.2.2.2.1
private def dpC1 (c : Ctrl) : ℕ := (dpSp c).2.2.2.2.2.1
private def dpC2 (c : Ctrl) : ℕ := (dpSp c).2.2.2.2.2.2.1
private def dpC12 (c : Ctrl) : ℕ := (dpSp c).2.2.2.2.2.2.2
private def dpF12 (c : Ctrl) := firstNonzeroCode (dpC12 c)
private def sreg0Nz (c : Ctrl) : Bool := decide ((getSReg c 0).getD 0 0 ≠ 0)

private lemma P_nmin {f g : Ctrl → ℕ}
    (hf : P (fun c : Ctrl => encode c) f) (hg : P (fun c : Ctrl => encode c) g) :
    P (fun c : Ctrl => encode c) (fun c => min (f c) (g c)) :=
  ((hf.nle hg).ite hf hg).congr fun c => by simp [Nat.min_def]

private lemma P_dpSp : P (fun c : Ctrl => encode c) dpSp :=
  P_splitCodeFirstTwoCode (P_getIReg P_self 7)
private lemma P_dpF1 : P (fun c : Ctrl => encode c) dpF1 :=
  P_firstNonzeroCode (P_getIReg P_self 7)
private lemma P_dpI1 : P (fun c : Ctrl => encode c) dpI1 :=
  P_nmin (P_dpF1.snd.fst.nadd (P.const _ 1)) (P_getIReg P_self 5)
private lemma P_dpP1Single : P (fun c : Ctrl => encode c) dpP1Single :=
  P_dpF1.snd.snd.fst
private lemma P_dpI : P (fun c : Ctrl => encode c) dpI :=
  P_nmin (P_dpSp.snd.fst.nadd (P.const _ 1)) (P_getIReg P_self 5)
private lemma P_dpP1 : P (fun c : Ctrl => encode c) dpP1 :=
  P_dpSp.snd.snd.fst
private lemma P_dpJ : P (fun c : Ctrl => encode c) dpJ :=
  P_nmin (P_dpSp.snd.snd.snd.fst.nadd (P.const _ 1)) (P_getIReg P_self 5)
private lemma P_dpP2 : P (fun c : Ctrl => encode c) dpP2 :=
  P_dpSp.snd.snd.snd.snd.fst
private lemma P_dpC1 : P (fun c : Ctrl => encode c) dpC1 :=
  P_dpSp.snd.snd.snd.snd.snd.fst
private lemma P_dpC2 : P (fun c : Ctrl => encode c) dpC2 :=
  P_dpSp.snd.snd.snd.snd.snd.snd.fst
private lemma P_dpC12 : P (fun c : Ctrl => encode c) dpC12 :=
  P_dpSp.snd.snd.snd.snd.snd.snd.snd
private lemma P_dpF12 : P (fun c : Ctrl => encode c) dpF12 :=
  P_firstNonzeroCode P_dpC12
private lemma P_sreg0Nz : P (fun c : Ctrl => encode c) sreg0Nz :=
  ((((P_getSReg P_self 0).listGetD (P.const _ 0) (P.const _ 0)).eq (P.const _ 0)).bnot).congr fun c => by
    unfold sreg0Nz; cases (getSReg c 0).getD 0 0 <;> rfl

/-- DP Case 0 (`!sp.1 ∧ !f1.1`): load `bpAxisFromTable axisTbl (-(2*m + 6) + kIdx)` into `pAcc1`. -/
def fillDPCase0Fn : MemState → MemState :=
  fun st =>
    if decide (2 * getIReg st.1 5 + 6 ≤ getIReg st.1 8) then
      loadPairCtrl pAcc1 (fun c => slotAxis (getIReg c 5) (getIReg c 8 - (2 * getIReg c 5 + 6))) st
    else
      (bpNegAoSFn pAcc1 ∘
        loadPairCtrl pAcc1 (fun c => slotAxis (getIReg c 5) ((2 * getIReg c 5 + 6) - getIReg c 8))) st

/-- DP Case 1 (`!sp.1 ∧ f1.1`): load `getRow i p k` into `pAcc1`. -/
def fillDPCase1Fn : MemState → MemState :=
  loadPairCtrl pAcc1 (fun c => slotRow (getIReg c 5) (dpI1 c) (dpP1Single c) (getIReg c 8 + 1))

/-- DP Case 2 (`sp.1 ∧ !f12.1`): compute `bpPairFromTables` into `pAcc1`. -/
def fillDPCase2Fn : MemState → MemState :=
  bpWardStepCoreMemFn
    (fun c => slotRow (getIReg c 5) (dpJ c) (dpP2 c) (getIReg c 5 + 5 + getIReg c 8 / 2 + getIReg c 8 % 2))
    (fun c => slotRow (getIReg c 5) (dpJ c) (dpP2 c) (getIReg c 5 + 3 + getIReg c 8 / 2))
    (fun c => slotRow (getIReg c 5) (dpI c) (dpP1 c) (getIReg c 5 + 4 + getIReg c 8 / 2 + getIReg c 8 % 2))
    (fun c => slotRow (getIReg c 5) (dpI c) (dpP1 c) (getIReg c 5 + 4 + getIReg c 8 / 2))
    (fun c => slotRow (getIReg c 5) (dpI c) (dpP1 c) (getIReg c 5 + 5 + getIReg c 8 / 2 + getIReg c 8 % 2))
    (fun c => slotRow (getIReg c 5) (dpI c) (dpP1 c) (getIReg c 5 + 3 + getIReg c 8 / 2))
    (fun c => slotRow (getIReg c 5) (dpJ c) (dpP2 c) (getIReg c 5 + 4 + getIReg c 8 / 2 + getIReg c 8 % 2))
    (fun c => slotRow (getIReg c 5) (dpJ c) (dpP2 c) (getIReg c 5 + 4 + getIReg c 8 / 2))
    (fun c => slotAxis (getIReg c 5) (getIReg c 8 % 2 + 1))
    (bpOneAoSFn pTmp1)
    (bpCrossMemFn dpI dpJ dpP1 dpP2)

/-- DP Case 3 branch for `tNat ∈ {1, 2}`: compute `bpWardStep` from DP table into `pAcc1`. -/
def fillDPCase3BranchFn (tNat : ℕ) : MemState → MemState :=
  bpWardStepCoreMemFn
    (fun c => slotRow (getIReg c 5) (dpJ c) (dpP2 c) (2 * getIReg c 5 + 7 + tNat))
    (fun c => slotDP (getIReg c 5) (dpC1 c) (getIReg c 8 - tNat))
    (fun c => slotDP (getIReg c 5) (dpC2 c) (getIReg c 8))
    (fun c => slotRow (getIReg c 5) (dpI c) (dpP1 c) (2 * getIReg c 5 + 7))
    (fun c => slotRow (getIReg c 5) (dpI c) (dpP1 c) (2 * getIReg c 5 + 7 + tNat))
    (fun c => slotDP (getIReg c 5) (dpC2 c) (getIReg c 8 - tNat))
    (fun c => slotDP (getIReg c 5) (dpC1 c) (getIReg c 8))
    (fun c => slotRow (getIReg c 5) (dpJ c) (dpP2 c) (2 * getIReg c 5 + 7))
    (fun c => slotAxis (getIReg c 5) tNat)
    (bpNegAoSFn pTmp1 ∘ loadPairCtrl pTmp1 (fun c => slotDP (getIReg c 5) (dpC12 c) (getIReg c 8 - tNat)))
    (bpCrossMemFn dpI dpJ dpP1 dpP2)

/-- DP Case 3 (`sp.1 ∧ f12.1`): read `tBit` from `mem[idxNzT]` and run `fillDPCase3BranchFn`. -/
def fillDPCase3Fn : MemState → MemState :=
  (fun st => if sreg0Nz st.1 then fillDPCase3BranchFn 1 st else fillDPCase3BranchFn 2 st) ∘
  readNzCtrl (fun c => idxNzT (getIReg c 5) (getIReg c 4) (getIReg c 9) (dpC12 c) (getIReg c 8))

/-- Full DP cell computation into `pAcc1` for `(code = ireg[7], kIdx = ireg[8])`. -/
def fillDPBodyFn : MemState → MemState :=
  fun st =>
    if !(dpSp st.1).1 then
      if !(dpF1 st.1).1 then fillDPCase0Fn st else fillDPCase1Fn st
    else
      if !(dpF12 st.1).1 then fillDPCase2Fn st else fillDPCase3Fn st

/-- Inner DP step: compute cell `(ireg[7], ireg[8])` and store at `slotDP m code kIdx`. -/
def fillDPInnerStepFn : MemState → MemState :=
  storePairCtrl pAcc1 (fun c => slotDP (getIReg c 5) (getIReg c 7) (getIReg c 8)) ∘ fillDPBodyFn

/-- Outer DP step: fill all `2*m + 13` entries of row `code = ireg[7]`. -/
def fillDPOuterStepFn : MemState → MemState :=
  forRegCapFn 8 (fun c => 2 * getIReg c 5 + 13) fillDPInnerStepFn

/-- Phase C: fill the entire `3^m × (2*m + 13)` DP table in `mem`. -/
def fillDPMemFn : MemState → MemState :=
  forRegCapFn 7 (fun c => getIReg c 9) fillDPOuterStepFn

lemma memValidPres_fillDPCase0 : MemValidPres fillDPCase0Fn :=
  MemValidPres.ctrlIf (fun c => decide (2 * getIReg c 5 + 6 ≤ getIReg c 8))
    (memValidPres_loadPairCtrl pAcc1 _)
    ((memValidPres_bpNegAoS pAcc1).rcomp (memValidPres_loadPairCtrl pAcc1 _))

lemma memValidPres_fillDPCase1 : MemValidPres fillDPCase1Fn :=
  memValidPres_loadPairCtrl pAcc1 _

lemma memValidPres_fillDPCase2 : MemValidPres fillDPCase2Fn :=
  memValidPres_bpWardStepCore _ _ _ _ _ _ _ _ _
    (memValidPres_bpOneAoS pTmp1) (memValidPres_bpCrossMem dpI dpJ dpP1 dpP2)

lemma memValidPres_fillDPCase3Branch (tNat : ℕ) : MemValidPres (fillDPCase3BranchFn tNat) :=
  memValidPres_bpWardStepCore _ _ _ _ _ _ _ _ _
    ((memValidPres_bpNegAoS pTmp1).rcomp (memValidPres_loadPairCtrl pTmp1 _))
    (memValidPres_bpCrossMem dpI dpJ dpP1 dpP2)

lemma memValidPres_fillDPCase3 : MemValidPres fillDPCase3Fn :=
  (MemValidPres.ctrlIf sreg0Nz (memValidPres_fillDPCase3Branch 1) (memValidPres_fillDPCase3Branch 2)).rcomp
    (memValidPres_readNzCtrl _)

lemma memValidPres_fillDPBody : MemValidPres fillDPBodyFn :=
  MemValidPres.ctrlIf (fun c => !(dpSp c).1)
    (MemValidPres.ctrlIf (fun c => !(dpF1 c).1) memValidPres_fillDPCase0 memValidPres_fillDPCase1)
    (MemValidPres.ctrlIf (fun c => !(dpF12 c).1) memValidPres_fillDPCase2 memValidPres_fillDPCase3)

lemma memValidPres_fillDPInnerStep : MemValidPres fillDPInnerStepFn :=
  (memValidPres_storePairCtrl pAcc1 _).rcomp memValidPres_fillDPBody

lemma memValidPres_fillDPOuterStep : MemValidPres fillDPOuterStepFn :=
  memValidPres_forRegCap (r := 8) (by decide) (by decide) (by decide) (fun c => 2 * getIReg c 5 + 13) memValidPres_fillDPInnerStep

lemma memValidPres_fillDPMem : MemValidPres fillDPMemFn :=
  memValidPres_forRegCap (r := 7) (by decide) (by decide) (by decide) (fun c => getIReg c 9) memValidPres_fillDPOuterStep

lemma memKeepIReg_fillDPCase3Branch (tNat : ℕ) : MemKeepIReg (fillDPCase3BranchFn tNat) :=
  memKeepIReg_bpWardStepCore _ _ _ _ _ _ _ _ _
    ((memValidPres_bpNegAoS pTmp1).rcomp (memValidPres_loadPairCtrl pTmp1 _))
    ((memKeepIReg_bpNegAoS pTmp1).rcomp (memValidPres_loadPairCtrl pTmp1 _) (memKeepIReg_loadPairCtrl pTmp1 _))
    (memValidPres_bpCrossMem dpI dpJ dpP1 dpP2)
    (memKeepIReg_bpCrossMem dpI dpJ dpP1 dpP2)

lemma memKeepIReg_fillDPInnerStep : MemKeepIReg fillDPInnerStepFn := by
  have k0 : MemKeepIReg fillDPCase0Fn :=
    MemKeepIReg.ctrlIf (fun c => decide (2 * getIReg c 5 + 6 ≤ getIReg c 8))
      (memKeepIReg_loadPairCtrl pAcc1 _)
      ((memKeepIReg_bpNegAoS pAcc1).rcomp (memValidPres_loadPairCtrl pAcc1 _) (memKeepIReg_loadPairCtrl pAcc1 _))
  have k1 : MemKeepIReg fillDPCase1Fn := memKeepIReg_loadPairCtrl pAcc1 _
  have k2 : MemKeepIReg fillDPCase2Fn :=
    memKeepIReg_bpWardStepCore _ _ _ _ _ _ _ _ _
      (memValidPres_bpOneAoS pTmp1) (memKeepIReg_bpOneAoS pTmp1)
      (memValidPres_bpCrossMem dpI dpJ dpP1 dpP2) (memKeepIReg_bpCrossMem dpI dpJ dpP1 dpP2)
  have k3 : MemKeepIReg fillDPCase3Fn :=
    (MemKeepIReg.ctrlIf sreg0Nz (memKeepIReg_fillDPCase3Branch 1) (memKeepIReg_fillDPCase3Branch 2)).rcomp
      (memValidPres_readNzCtrl _) (memKeepIReg_readNzCtrl _)
  have kB : MemKeepIReg fillDPBodyFn :=
    MemKeepIReg.ctrlIf (fun c => !(dpSp c).1)
      (MemKeepIReg.ctrlIf (fun c => !(dpF1 c).1) k0 k1)
      (MemKeepIReg.ctrlIf (fun c => !(dpF12 c).1) k2 k3)
  exact (memKeepIReg_storePairCtrl pAcc1 _).rcomp memValidPres_fillDPBody kB

lemma memRealizes_fillDPCase2 : MemRealizes fillDPCase2Fn 1 2 := by
  have h5 := P_getIReg P_self 5
  have h8 := P_getIReg P_self 8
  have h8d := h8.ndiv (P.const _ 2)
  have h8m := h8.nmod (P.const _ 2)
  have rOne : MemRealizes (bpOneAoSFn pTmp1) 1 2 :=
    (memRealizes_bpOneAoS pTmp1).mono (by decide) (by decide)
  exact memRealizes_bpWardStepCore
    (P_slotRow P_dpJ P_dpP2 (((h5.nadd (P.const _ 5)).nadd h8d).nadd h8m))
    (P_slotRow P_dpJ P_dpP2 ((h5.nadd (P.const _ 3)).nadd h8d))
    (P_slotRow P_dpI P_dpP1 (((h5.nadd (P.const _ 4)).nadd h8d).nadd h8m))
    (P_slotRow P_dpI P_dpP1 ((h5.nadd (P.const _ 4)).nadd h8d))
    (P_slotRow P_dpI P_dpP1 (((h5.nadd (P.const _ 5)).nadd h8d).nadd h8m))
    (P_slotRow P_dpI P_dpP1 ((h5.nadd (P.const _ 3)).nadd h8d))
    (P_slotRow P_dpJ P_dpP2 (((h5.nadd (P.const _ 4)).nadd h8d).nadd h8m))
    (P_slotRow P_dpJ P_dpP2 ((h5.nadd (P.const _ 4)).nadd h8d))
    (P_slotAxis (h8m.nadd (P.const _ 1)))
    rOne (memValidPres_bpOneAoS pTmp1)
    (memRealizes_bpCrossMem P_dpI P_dpJ P_dpP1 P_dpP2) (memValidPres_bpCrossMem dpI dpJ dpP1 dpP2)

lemma memRealizes_fillDPCase3Branch (tNat : ℕ) : MemRealizes (fillDPCase3BranchFn tNat) 1 2 := by
  have h5 := P_getIReg P_self 5
  have h8 := P_getIReg P_self 8
  have hKm := ((P.const _ 2).nmul h5).nadd (P.const _ 7)
  have hSub := h8.nsub (P.const _ tNat)
  have rF : MemRealizes (bpNegAoSFn pTmp1 ∘ loadPairCtrl pTmp1 (fun c => slotDP (getIReg c 5) (dpC12 c) (getIReg c 8 - tNat))) 1 2 :=
    ((memRealizes_bpNegAoS pTmp1).mono (by decide) (by decide)).rcomp
      (memValidPres_loadPairCtrl pTmp1 _) (memRealizes_loadPairCtrl pTmp1 (P_slotDP P_dpC12 hSub))
  exact memRealizes_bpWardStepCore
    (P_slotRow P_dpJ P_dpP2 (hKm.nadd (P.const _ tNat)))
    (P_slotDP P_dpC1 hSub) (P_slotDP P_dpC2 h8)
    (P_slotRow P_dpI P_dpP1 hKm)
    (P_slotRow P_dpI P_dpP1 (hKm.nadd (P.const _ tNat)))
    (P_slotDP P_dpC2 hSub) (P_slotDP P_dpC1 h8)
    (P_slotRow P_dpJ P_dpP2 hKm)
    (P_slotAxis (P.const _ tNat))
    rF ((memValidPres_bpNegAoS pTmp1).rcomp (memValidPres_loadPairCtrl pTmp1 _))
    (memRealizes_bpCrossMem P_dpI P_dpJ P_dpP1 P_dpP2) (memValidPres_bpCrossMem dpI dpJ dpP1 dpP2)

lemma memRealizes_fillDPInnerStep : MemRealizes fillDPInnerStepFn 1 2 := by
  have h5 := P_getIReg P_self 5
  have h7 := P_getIReg P_self 7
  have h8 := P_getIReg P_self 8
  have hK6 := ((P.const _ 2).nmul h5).nadd (P.const _ 6)
  have r0 : MemRealizes fillDPCase0Fn 1 2 :=
    MemRealizes.ctrlIf (hK6.nle h8)
      (memRealizes_loadPairCtrl pAcc1 (P_slotAxis (h8.nsub hK6)))
      (((memRealizes_bpNegAoS pAcc1).mono (by decide) (by decide)).rcomp
        (memValidPres_loadPairCtrl pAcc1 _)
        (memRealizes_loadPairCtrl pAcc1 (P_slotAxis (hK6.nsub h8))))
  have r1 : MemRealizes fillDPCase1Fn 1 2 :=
    memRealizes_loadPairCtrl pAcc1 (P_slotRow P_dpI1 P_dpP1Single (h8.nadd (P.const _ 1)))
  have r3 : MemRealizes fillDPCase3Fn 1 2 :=
    (MemRealizes.ctrlIf P_sreg0Nz (memRealizes_fillDPCase3Branch 1) (memRealizes_fillDPCase3Branch 2)).rcomp
      (memValidPres_readNzCtrl _)
      ((memRealizes_readNzCtrl (P_idxNzT P_dpC12 h8)).mono (by decide) (by decide))
  have rB : MemRealizes fillDPBodyFn 1 2 :=
    MemRealizes.ctrlIf P_dpSp.fst.bnot
      (MemRealizes.ctrlIf P_dpF1.fst.bnot r0 r1)
      (MemRealizes.ctrlIf P_dpF12.fst.bnot memRealizes_fillDPCase2 r3)
  exact (memRealizes_storePairCtrl pAcc1 (P_slotDP h7 h8)).rcomp memValidPres_fillDPBody rB

lemma fillDPMem_spaceRuns :
    ∃ M : StackVM.Machine, ∃ C k : ℕ,
      ∀ ctx L B Mlen st (s u : Word), ValidMemState ctx L B Mlen st →
        let stF := fillDPMemFn st
        SpaceRuns M
          (io ((encode st.1).bits ++ (arrayBits (st.2.1.map encode) ++ (arrayBits (st.2.2.map encode) ++ s))) u)
          (io ((encode stF.1).bits ++ (arrayBits (stF.2.1.map encode) ++ (arrayBits (stF.2.2.map encode) ++ s))) u)
          (C * (min (getIReg st.1 9) (ctrlMemCap st.1) + 1) *
            (min (2 * getIReg st.1 5 + 13) (ctrlMemCap st.1) + 1) * (Mlen + L + 1) ^ 1 * (L + 1) ^ 2 *
            D_unit ctx B ^ k)
          (arrayWidthBound ctx L + memWidthBound ctx Mlen + max s.length u.length + C * D_unit ctx B ^ k) := by
  have hInner : ∃ M_b : StackVM.Machine, ∃ C_b k_b : ℕ,
      ∀ ctx L B Mlen st (s u : Word), ValidMemState ctx L B Mlen st →
        let stF := fillDPOuterStepFn st
        SpaceRuns M_b
          (io ((encode st.1).bits ++ (arrayBits (st.2.1.map encode) ++ (arrayBits (st.2.2.map encode) ++ s))) u)
          (io ((encode stF.1).bits ++ (arrayBits (stF.2.1.map encode) ++ (arrayBits (stF.2.2.map encode) ++ s))) u)
          (C_b * (min (2 * getIReg st.1 5 + 13) (ctrlMemCap st.1) + 1) * (Mlen + L + 1) ^ 1 * (L + 1) ^ 2 *
            D_unit ctx B ^ k_b)
          (arrayWidthBound ctx L + memWidthBound ctx Mlen + max s.length u.length + C_b * D_unit ctx B ^ k_b) :=
    forRegCap_spaceRuns (r := 8) (by unfold numIRegs; omega) (by decide) (by decide) (by decide)
      (((P.const _ 2).nmul (P_getIReg P_self 5)).nadd (P.const _ 13))
      (fun c hlen => by dsimp only [zeroIRegFn]; rw [getIReg_set_ne hlen (by unfold numIRegs; omega) (by decide)])
      memRealizes_fillDPInnerStep memValidPres_fillDPInnerStep
      (fun ctx L B Mlen st hv => memKeepIReg_fillDPInnerStep ctx L B Mlen st hv 8 (by unfold numIRegs; omega)
        (by decide) (by decide) (by decide) (by decide) (by decide))
      (memKeepIReg_fillDPInnerStep.ctrlMemCap_eq memValidPres_fillDPInnerStep)
      (fun ctx L B Mlen st hv => by
        rw [memKeepIReg_fillDPInnerStep ctx L B Mlen st hv 5 (by unfold numIRegs; omega)
          (by decide) (by decide) (by decide) (by decide) (by decide)])
      (fun c v hlen => by rw [getIReg_set_ne hlen (by unfold numIRegs; omega) (by decide)])
  have hKeepOuter := forRegCap8_keep_ir (limFn := fun c => 2 * getIReg c 5 + 13)
    memValidPres_fillDPInnerStep memKeepIReg_fillDPInnerStep
  have hCapOuter : ∀ ctx L B Mlen st, ValidMemState ctx L B Mlen st →
      ctrlMemCap (fillDPOuterStepFn st).1 = ctrlMemCap st.1 := fun ctx L B Mlen st hv => by
    have hv' := memValidPres_fillDPOuterStep ctx L B Mlen st hv
    unfold ctrlMemCap fillDPOuterStepFn
    rw [hKeepOuter ctx L B Mlen st hv 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hKeepOuter ctx L B Mlen st hv 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        show getIReg (forRegCapFn 8 (fun c => 2 * getIReg c 5 + 13) fillDPInnerStepFn st).1 4 = L from hv'.1.1.2.2.2.2.2.1,
        show getIReg st.1 4 = L from hv.1.1.2.2.2.2.2.1]
  exact forRegCap_spaceRuns_mult (r := 7) (by unfold numIRegs; omega) (by decide) (by decide) (by decide)
    (limFn := fun c => getIReg c 9)
    (multFn := fun c => min (2 * getIReg c 5 + 13) (ctrlMemCap c) + 1)
    (P_getIReg P_self 9)
    (fun c hlen => by dsimp only [zeroIRegFn]; rw [getIReg_set_ne hlen (by unfold numIRegs; omega) (by decide)])
    (fun _ => Nat.succ_pos _)
    (fun c v hlen => by
      unfold ctrlMemCap
      rw [getIReg_set_ne hlen (by unfold numIRegs; omega) (by decide),
          getIReg_set_ne hlen (by unfold numIRegs; omega) (by decide),
          getIReg_set_ne hlen (by unfold numIRegs; omega) (by decide)])
    (body := fillDPOuterStepFn) memValidPres_fillDPOuterStep hInner
    (fun ctx L B Mlen st hv => hKeepOuter ctx L B Mlen st hv 7 (by unfold numIRegs; omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    hCapOuter
    (fun ctx L B Mlen st hv => by
      unfold fillDPOuterStepFn
      rw [hKeepOuter ctx L B Mlen st hv 9 (by unfold numIRegs; omega)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
    (fun ctx L B Mlen st hv => by
      have h5 := hKeepOuter ctx L B Mlen st hv 5 (by unfold numIRegs; omega)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hc := hCapOuter ctx L B Mlen st hv
      unfold fillDPOuterStepFn at hc ⊢
      rw [h5, hc])
    (fun c v hlen => by rw [getIReg_set_ne hlen (by unfold numIRegs; omega) (by decide)])

/-- Shared helper for Cases 2 & 3: `bpCrossMemFn dpI dpJ dpP1 dpP2` exactness. -/
private lemma dpCross_jet {ctx : RingCtx} {m K B Mlen code : ℕ} {st' : MemState}
    {rd : RingData (Fin (m + 1)) (JetR ctx K)}
    (hv' : ValidMemState ctx (K + 1) B Mlen st') (hdeg : 0 < ctx.2.length)
    (h5' : getIReg st'.1 5 = m) (h7' : getIReg st'.1 7 = code)
    (hRD' : MemHasRingData ctx m K st'.2.2 rd)
    (hOffAM : seriesOffAxis m * (K + 1) ≤ Mlen) (hOffAC : seriesOffAxis m * (K + 1) ≤ ctrlMemCap st'.1) :
    let res := bpCrossMemFn dpI dpJ dpP1 dpP2 st'
    let sp := splitCodeFirstTwoCode code
    ValidMemState ctx (K + 1) B Mlen res ∧ res.2.2 = st'.2.2 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg res.1 k = getIReg st'.1 k) ∧
    pairJet ctx K pTmp1 res.2.1 =
      bpCross rd ⟨min (sp.2.1 + 1) m, by omega⟩ ⟨min (sp.2.2.2.1 + 1) m, by omega⟩ sp.2.2.1 sp.2.2.2.2.1 ∧
    pairJet ctx K pAcc1 res.2.1 = pairJet ctx K pAcc1 st'.2.1 := by
  set sp := splitCodeFirstTwoCode code
  have hi1 : dpI st'.1 ≤ m := by dsimp only [dpI]; rw [h5']; omega
  have hi2 : dpJ st'.1 ≤ m := by dsimp only [dpJ]; rw [h5']; omega
  obtain ⟨hvC, hmC, hirC, hpC, hfrC⟩ := bpCrossMemFn_jet
    (idx1Fn := dpI) (idx2Fn := dpJ) (p1Fn := dpP1) (p2Fn := dpP2)
    hv' hdeg hRD' hi1 hi2
    (fun c hc => by
      dsimp only [dpJ, dpSp]
      rw [hc 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
          hc 7 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)])
    hOffAM hOffAC
  refine ⟨hvC, hmC, hirC, ?_, Prod.ext
    (hfrC pAcc1.1 (by unfold pAcc1 numSlots; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hfrC pAcc1.2 (by unfold pAcc1 numSlots; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))⟩
  have hi_eq : (⟨dpI st'.1, Nat.lt_succ_of_le hi1⟩ : Fin (m + 1)) = ⟨min (sp.2.1 + 1) m, by omega⟩ :=
    Fin.ext (by dsimp only [dpI, dpSp, sp]; rw [h5', h7'])
  have hj_eq : (⟨dpJ st'.1, Nat.lt_succ_of_le hi2⟩ : Fin (m + 1)) = ⟨min (sp.2.2.2.1 + 1) m, by omega⟩ :=
    Fin.ext (by dsimp only [dpJ, dpSp, sp]; rw [h5', h7'])
  have hp1_eq : dpP1 st'.1 = sp.2.2.1 := by dsimp only [dpP1, dpSp, sp]; rw [h7']
  have hp2_eq : dpP2 st'.1 = sp.2.2.2.2.1 := by dsimp only [dpP2, dpSp, sp]; rw [h7']
  exact hpC.trans (by rw [hi_eq, hj_eq, hp1_eq, hp2_eq])

/-- Shared helper for Case 3: `bpNegAoSFn pTmp1 ∘ loadPairCtrl pTmp1 (slotDP ... c12 ...)` exactness. -/
private lemma dpNegLoadC12_jet {ctx : RingCtx} {m K B Mlen code kIdx tNat : ℕ} {st' : MemState}
    {dpTbl : List (List (BddPair (JetR ctx K)))}
    (hv' : ValidMemState ctx (K + 1) B Mlen st')
    (h5' : getIReg st'.1 5 = m) (h7' : getIReg st'.1 7 = code) (h8' : getIReg st'.1 8 = kIdx)
    (hc12_lt : (splitCodeFirstTwoCode code).2.2.2.2.2.2.2 < code)
    (hcode : code < 3 ^ m) (hkIdx : kIdx < 2 * m + 13)
    (hBaseM : seriesNumSlots m (3 ^ m) * (K + 1) ≤ Mlen)
    (hBaseC : seriesNumSlots m (3 ^ m) * (K + 1) ≤ ctrlMemCap st'.1)
    (hDP : ∀ c < code, ∀ ki < 2 * m + 13,
      memPairJet ctx K (slotDP m c ki) st'.2.2 = (dpTbl.getD c []).getD ki bpOne) :
    let res := (bpNegAoSFn pTmp1 ∘ loadPairCtrl pTmp1 (fun c => slotDP (getIReg c 5) (dpC12 c) (getIReg c 8 - tNat))) st'
    ValidMemState ctx (K + 1) B Mlen res ∧ res.2.2 = st'.2.2 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg res.1 k = getIReg st'.1 k) ∧
    pairJet ctx K pTmp1 res.2.1 = bpNeg ((dpTbl.getD (splitCodeFirstTwoCode code).2.2.2.2.2.2.2 []).getD (kIdx - tNat) bpOne) ∧
    pairJet ctx K pAcc1 res.2.1 = pairJet ctx K pAcc1 st'.2.1 := by
  set c12 := (splitCodeFirstTwoCode code).2.2.2.2.2.2.2
  have hC12' : dpC12 st'.1 = c12 := by dsimp only [dpC12, dpSp, c12]; rw [h7']
  have hbd := slotDP_add_two_le_numSlots (hc12_lt.trans hcode) (show kIdx - tNat < 2 * m + 13 by omega)
  obtain ⟨s1, hs1⟩ := eq_step (loadPairCtrl pTmp1 (fun c => slotDP (getIReg c 5) (dpC12 c) (getIReg c 8 - tNat))) st'
  have e1 := loadPairCtrl_jet (p := pTmp1)
    (slotFn := fun c => slotDP (getIReg c 5) (dpC12 c) (getIReg c 8 - tNat))
    (by unfold pTmp1 numSlots; omega) (by unfold pTmp1 numSlots; omega) (by decide) hv'
    (by rw [h5', hC12', h8']; exact (Nat.mul_le_mul_right (K + 1) hbd).trans hBaseM)
    (by rw [h5', hC12', h8']; exact (Nat.mul_le_mul_right (K + 1) hbd).trans hBaseC)
  rw [hs1] at e1; obtain ⟨hv1, hm1, hir1, hp1, hfr1⟩ := e1
  obtain ⟨s2, hs2⟩ := eq_step (bpNegAoSFn pTmp1) s1
  have e2 := bpNegAoSFn_jet (p := pTmp1) (by decide) (by decide) (by decide) hv1
  rw [hs2] at e2; obtain ⟨hv2, hm2, hir2, hp2, hfr2⟩ := e2
  have hres : (bpNegAoSFn pTmp1 ∘ loadPairCtrl pTmp1 (fun c => slotDP (getIReg c 5) (dpC12 c) (getIReg c 8 - tNat))) st' = s2 := by
    dsimp only [Function.comp_apply]; rw [hs1, hs2]
  rw [hres]
  refine ⟨hv2, hm2.trans hm1,
    fun k hk a b c d e => (hir2 k hk a b).trans (hir1 k hk a b c d e), ?_,
    Prod.ext
      ((hfr2 0 (by unfold numSlots; omega) (by decide) (by decide)).trans
        (hfr1 0 (by unfold numSlots; omega) (by decide) (by decide)))
      ((hfr2 1 (by unfold numSlots; omega) (by decide) (by decide)).trans
        (hfr1 1 (by unfold numSlots; omega) (by decide) (by decide)))⟩
  rw [hp2, hp1]; rw [h5', hC12', h8', hDP c12 hc12_lt (kIdx - tNat) (by omega)]

/-- Helper: Case 2 exactness (`fillDPCase2Fn` = `bpPairFromTables`). -/
private lemma fillDPCase2Fn_jet {ctx : RingCtx} {m K B Mlen code kIdx : ℕ} {st : MemState}
    {rd : RingData (Fin (m + 1)) (JetR ctx K)}
    (hv : ValidMemState ctx (K + 1) B Mlen st) (hdeg : 0 < ctx.2.length)
    (hm : getIReg st.1 5 = m) (h7 : getIReg st.1 7 = code) (h8 : getIReg st.1 8 = kIdx)
    (hkIdx : kIdx < 2 * m + 13)
    (hM : seriesOffDP m * (K + 1) ≤ Mlen) (hC : seriesOffDP m * (K + 1) ≤ ctrlMemCap st.1)
    (hRD : MemHasRingData ctx m K st.2.2 rd)
    (hAx : ∀ k ≤ 2 * m + 7, memPairJet ctx K (slotAxis m k) st.2.2 = bpAxisNat rd k)
    (hRow : ∀ (i : Fin (m + 1)) (pos : Bool) (k : ℤ), k.natAbs ≤ 2 * m + 7 →
      memPairJet ctx K (slotRow m i.val pos (k + (2 * m + 7 : ℕ)).toNat) st.2.2 = bpRow rd i pos k) :
    let res := fillDPCase2Fn st
    let sp := splitCodeFirstTwoCode code
    let i : Fin (m + 1) := ⟨min (sp.2.1 + 1) m, by omega⟩
    let j : Fin (m + 1) := ⟨min (sp.2.2.2.1 + 1) m, by omega⟩
    let Kmax := 2 * m + 7
    let axisTbl := bpAxisTable rd Kmax
    let rowTbl := fun idx p => bpRowTable rd axisTbl idx p Kmax
    ValidMemState ctx (K + 1) B Mlen res ∧ res.2.2 = st.2.2 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg res.1 k = getIReg st.1 k) ∧
    pairJet ctx K pAcc1 res.2.1 =
      bpPairFromTables rd axisTbl rowTbl Kmax i j sp.2.2.1 sp.2.2.2.2.1 (-(2 * (m : ℤ) + 6) + (kIdx : ℤ)) := by
  set sp := splitCodeFirstTwoCode code
  set iFin : Fin (m + 1) := ⟨min (sp.2.1 + 1) m, by omega⟩
  set jFin : Fin (m + 1) := ⟨min (sp.2.2.2.1 + 1) m, by omega⟩
  set p1 := sp.2.2.1
  set p2 := sp.2.2.2.2.1
  set Kmax := 2 * m + 7
  set axisTbl := bpAxisTable rd Kmax
  set rowTbl := fun idx p => bpRowTable rd axisTbl idx p Kmax
  have hOffR_le : seriesOffRow m ≤ seriesOffDP m := by unfold seriesOffDP; omega
  have hOffA_le : seriesOffAxis m ≤ seriesOffDP m :=
    (show seriesOffAxis m ≤ seriesOffRow m by unfold seriesOffRow; omega).trans hOffR_le
  have hOffAM : seriesOffAxis m * (K + 1) ≤ Mlen := (Nat.mul_le_mul_right (K + 1) hOffA_le).trans hM
  have hOffAC : seriesOffAxis m * (K + 1) ≤ ctrlMemCap st.1 := (Nat.mul_le_mul_right (K + 1) hOffA_le).trans hC
  have hOffRM : seriesOffRow m * (K + 1) ≤ Mlen := (Nat.mul_le_mul_right (K + 1) hOffR_le).trans hM
  have hOffRC : seriesOffRow m * (K + 1) ≤ ctrlMemCap st.1 := (Nat.mul_le_mul_right (K + 1) hOffR_le).trans hC
  have hbd_r : ∀ (idx : ℕ) (pos : Bool) (rk : ℕ), idx ≤ m → rk < 4 * m + 15 →
      (slotRow m idx pos rk + 2) * (K + 1) ≤ Mlen ∧ (slotRow m idx pos rk + 2) * (K + 1) ≤ ctrlMemCap st.1 :=
    fun idx pos rk hidx hrk =>
      ⟨(Nat.mul_le_mul_right (K + 1) (slotRow_add_two_le_offDP pos hidx hrk)).trans hM,
       (Nat.mul_le_mul_right (K + 1) (slotRow_add_two_le_offDP pos hidx hrk)).trans hC⟩
  have hbd_a : ∀ k ≤ Kmax, (slotAxis m k + 2) * (K + 1) ≤ Mlen ∧ (slotAxis m k + 2) * (K + 1) ≤ ctrlMemCap st.1 :=
    fun k hk =>
      ⟨(Nat.mul_le_mul_right (K + 1) (slotAxis_add_two_le_offRow (by omega))).trans hOffRM,
       (Nat.mul_le_mul_right (K + 1) (slotAxis_add_two_le_offRow (by omega))).trans hOffRC⟩
  have hI_st : dpI st.1 = iFin.val := by dsimp only [dpI, dpSp, iFin, sp]; rw [hm, h7]
  have hJ_st : dpJ st.1 = jFin.val := by dsimp only [dpJ, dpSp, jFin, sp]; rw [hm, h7]
  have hP1_st : dpP1 st.1 = p1 := by dsimp only [dpP1, dpSp, p1, sp]; rw [h7]
  have hP2_st : dpP2 st.1 = p2 := by dsimp only [dpP2, dpSp, p2, sp]; rw [h7]
  have hcore := bpWardStepCoreMemFn_jet
    (fA := fun c => slotRow (getIReg c 5) (dpJ c) (dpP2 c) (getIReg c 5 + 5 + getIReg c 8 / 2 + getIReg c 8 % 2))
    (fB := fun c => slotRow (getIReg c 5) (dpJ c) (dpP2 c) (getIReg c 5 + 3 + getIReg c 8 / 2))
    (fC := fun c => slotRow (getIReg c 5) (dpI c) (dpP1 c) (getIReg c 5 + 4 + getIReg c 8 / 2 + getIReg c 8 % 2))
    (fD := fun c => slotRow (getIReg c 5) (dpI c) (dpP1 c) (getIReg c 5 + 4 + getIReg c 8 / 2))
    (fU := fun c => slotRow (getIReg c 5) (dpI c) (dpP1 c) (getIReg c 5 + 5 + getIReg c 8 / 2 + getIReg c 8 % 2))
    (fV := fun c => slotRow (getIReg c 5) (dpI c) (dpP1 c) (getIReg c 5 + 3 + getIReg c 8 / 2))
    (fW := fun c => slotRow (getIReg c 5) (dpJ c) (dpP2 c) (getIReg c 5 + 4 + getIReg c 8 / 2 + getIReg c 8 % 2))
    (fX := fun c => slotRow (getIReg c 5) (dpJ c) (dpP2 c) (getIReg c 5 + 4 + getIReg c 8 / 2))
    (fE := fun c => slotAxis (getIReg c 5) (getIReg c 8 % 2 + 1))
    (hfFn := bpOneAoSFn pTmp1) (hdFn := bpCrossMemFn dpI dpJ dpP1 dpP2)
    (hf := (bpOne : BddPair (JetR ctx K))) (hd := bpCross rd iFin jFin p1 p2) hv
    (fun c hc => by
      have h5' := hc 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      have h7' := hc 7 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      have h8' := hc 8 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      simp only [dpI, dpJ, dpP1, dpP2, dpSp, h5', h7', h8', and_self])
    ⟨by rw [hm, hJ_st, hP2_st, h8]; exact (hbd_r _ _ _ (by omega) (by omega)).1,
     by rw [hm, hJ_st, hP2_st, h8]; exact (hbd_r _ _ _ (by omega) (by omega)).2,
     by rw [hm, hJ_st, hP2_st, h8]; exact (hbd_r _ _ _ (by omega) (by omega)).1,
     by rw [hm, hJ_st, hP2_st, h8]; exact (hbd_r _ _ _ (by omega) (by omega)).2,
     by rw [hm, hI_st, hP1_st, h8]; exact (hbd_r _ _ _ (by omega) (by omega)).1,
     by rw [hm, hI_st, hP1_st, h8]; exact (hbd_r _ _ _ (by omega) (by omega)).2,
     by rw [hm, hI_st, hP1_st, h8]; exact (hbd_r _ _ _ (by omega) (by omega)).1,
     by rw [hm, hI_st, hP1_st, h8]; exact (hbd_r _ _ _ (by omega) (by omega)).2,
     by rw [hm, hI_st, hP1_st, h8]; exact (hbd_r _ _ _ (by omega) (by omega)).1,
     by rw [hm, hI_st, hP1_st, h8]; exact (hbd_r _ _ _ (by omega) (by omega)).2,
     by rw [hm, hI_st, hP1_st, h8]; exact (hbd_r _ _ _ (by omega) (by omega)).1,
     by rw [hm, hI_st, hP1_st, h8]; exact (hbd_r _ _ _ (by omega) (by omega)).2,
     by rw [hm, hJ_st, hP2_st, h8]; exact (hbd_r _ _ _ (by omega) (by omega)).1,
     by rw [hm, hJ_st, hP2_st, h8]; exact (hbd_r _ _ _ (by omega) (by omega)).2,
     by rw [hm, hJ_st, hP2_st, h8]; exact (hbd_r _ _ _ (by omega) (by omega)).1,
     by rw [hm, hJ_st, hP2_st, h8]; exact (hbd_r _ _ _ (by omega) (by omega)).2,
     by rw [hm, h8]; exact (hbd_a _ (by omega)).1,
     by rw [hm, h8]; exact (hbd_a _ (by omega)).2⟩
    (fun st' hv' _ _ => by
      obtain ⟨hv1, hm1, hir1, hp1, hfr1⟩ := bpOneAoSFn_jet (p := pTmp1) (by decide) (by decide) (by decide) hv' hdeg
      exact ⟨hv1, hm1, fun k hk a b _ _ _ => hir1 k hk a b, hp1,
        Prod.ext (hfr1 pAcc1.1 (by unfold pAcc1 numSlots; omega) (by decide) (by decide))
          (hfr1 pAcc1.2 (by unfold pAcc1 numSlots; omega) (by decide) (by decide))⟩)
    (fun st' hv' hm' hir' => by
      have h5' := (hir' 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hm
      have h7' := (hir' 7 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h7
      have hcap' : ctrlMemCap st'.1 = ctrlMemCap st.1 := by
        unfold ctrlMemCap
        rw [hir' 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
            hir' 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
            show getIReg st'.1 4 = K + 1 from hv'.1.1.2.2.2.2.2.1,
            show getIReg st.1 4 = K + 1 from hv.1.1.2.2.2.2.2.1]
      exact dpCross_jet hv' hdeg h5' h7' (by rw [hm']; exact hRD) hOffAM (by rw [hcap']; exact hOffAC))
  refine ⟨hcore.1, hcore.2.1, hcore.2.2.1, ?_⟩
  set k : ℤ := -(2 * (m : ℤ) + 6) + (kIdx : ℤ)
  set a : ℤ := k / 2
  set l : ℤ := k % 2
  have ha1 : (a + 1 + l + (Kmax : ℕ)).toNat = m + 5 + kIdx / 2 + kIdx % 2 := by omega
  have ha2 : (a - 1 + (Kmax : ℕ)).toNat = m + 3 + kIdx / 2 := by omega
  have ha3 : (a + l + (Kmax : ℕ)).toNat = m + 4 + kIdx / 2 + kIdx % 2 := by omega
  have ha4 : (a + (Kmax : ℕ)).toNat = m + 4 + kIdx / 2 := by omega
  have hl1 : l + 1 = ((kIdx % 2 + 1 : ℕ) : ℤ) := by omega
  have hRowTbl : ∀ (idx : Fin (m + 1)) (pos : Bool) (z : ℤ) (rk : ℕ),
      z.natAbs ≤ Kmax → (z + (Kmax : ℕ)).toNat = rk →
      memPairJet ctx K (slotRow m idx.val pos rk) st.2.2 = (rowTbl idx pos).getD (z + Kmax).toNat bpOne := by
    intro idx pos z rk hz hrk
    rw [← hrk, hRow idx pos z hz, (bpRowTable_spec rd idx pos Kmax).2 z hz]
  have hE : memPairJet ctx K (slotAxis (getIReg st.1 5) (getIReg st.1 8 % 2 + 1)) st.2.2 =
      bpAxisFromTable axisTbl (l + 1) := by
    rw [hm, h8, hAx (kIdx % 2 + 1) (by omega), bpAxisFromTable_eq rd (by omega), hl1]
    unfold bpAxis; rw [if_pos (by omega)]; exact congrArg (bpAxisNat rd) (by omega)
  have hA : memPairJet ctx K (slotRow (getIReg st.1 5) (dpJ st.1) (dpP2 st.1)
      (getIReg st.1 5 + 5 + getIReg st.1 8 / 2 + getIReg st.1 8 % 2)) st.2.2 =
      (rowTbl jFin p2).getD (a + 1 + l + Kmax).toNat bpOne := by
    rw [hm, hJ_st, hP2_st, h8]; exact hRowTbl jFin p2 (a + 1 + l) _ (by omega) ha1
  have hB : memPairJet ctx K (slotRow (getIReg st.1 5) (dpJ st.1) (dpP2 st.1)
      (getIReg st.1 5 + 3 + getIReg st.1 8 / 2)) st.2.2 =
      (rowTbl jFin p2).getD (a - 1 + Kmax).toNat bpOne := by
    rw [hm, hJ_st, hP2_st, h8]; exact hRowTbl jFin p2 (a - 1) _ (by omega) ha2
  have hC' : memPairJet ctx K (slotRow (getIReg st.1 5) (dpI st.1) (dpP1 st.1)
      (getIReg st.1 5 + 4 + getIReg st.1 8 / 2 + getIReg st.1 8 % 2)) st.2.2 =
      (rowTbl iFin p1).getD (a + l + Kmax).toNat bpOne := by
    rw [hm, hI_st, hP1_st, h8]; exact hRowTbl iFin p1 (a + l) _ (by omega) ha3
  have hD : memPairJet ctx K (slotRow (getIReg st.1 5) (dpI st.1) (dpP1 st.1)
      (getIReg st.1 5 + 4 + getIReg st.1 8 / 2)) st.2.2 =
      (rowTbl iFin p1).getD (a + Kmax).toNat bpOne := by
    rw [hm, hI_st, hP1_st, h8]; exact hRowTbl iFin p1 a _ (by omega) ha4
  have hU : memPairJet ctx K (slotRow (getIReg st.1 5) (dpI st.1) (dpP1 st.1)
      (getIReg st.1 5 + 5 + getIReg st.1 8 / 2 + getIReg st.1 8 % 2)) st.2.2 =
      (rowTbl iFin p1).getD (a + 1 + l + Kmax).toNat bpOne := by
    rw [hm, hI_st, hP1_st, h8]; exact hRowTbl iFin p1 (a + 1 + l) _ (by omega) ha1
  have hV : memPairJet ctx K (slotRow (getIReg st.1 5) (dpI st.1) (dpP1 st.1)
      (getIReg st.1 5 + 3 + getIReg st.1 8 / 2)) st.2.2 =
      (rowTbl iFin p1).getD (a - 1 + Kmax).toNat bpOne := by
    rw [hm, hI_st, hP1_st, h8]; exact hRowTbl iFin p1 (a - 1) _ (by omega) ha2
  have hW : memPairJet ctx K (slotRow (getIReg st.1 5) (dpJ st.1) (dpP2 st.1)
      (getIReg st.1 5 + 4 + getIReg st.1 8 / 2 + getIReg st.1 8 % 2)) st.2.2 =
      (rowTbl jFin p2).getD (a + l + Kmax).toNat bpOne := by
    rw [hm, hJ_st, hP2_st, h8]; exact hRowTbl jFin p2 (a + l) _ (by omega) ha3
  have hX : memPairJet ctx K (slotRow (getIReg st.1 5) (dpJ st.1) (dpP2 st.1)
      (getIReg st.1 5 + 4 + getIReg st.1 8 / 2)) st.2.2 =
      (rowTbl jFin p2).getD (a + Kmax).toNat bpOne := by
    rw [hm, hJ_st, hP2_st, h8]; exact hRowTbl jFin p2 a _ (by omega) ha4
  unfold bpPairFromTables; dsimp only
  change pairJet ctx K pAcc1 (bpWardStepCoreMemFn _ _ _ _ _ _ _ _ _ _ _ st).2.1 = _
  rw [hcore.2.2.2, hE, hA, hB, hC', hD, hU, hV, hW, hX]

/-- Helper: Case 3 branch exactness (`fillDPCase3BranchFn tNat` for `tNat ∈ {1, 2}`). -/
private lemma fillDPCase3BranchFn_jet {ctx : RingCtx} {m K B Mlen code kIdx tNat : ℕ} {st : MemState}
    {rd : RingData (Fin (m + 1)) (JetR ctx K)} {dpTbl : List (List (BddPair (JetR ctx K)))}
    (hv : ValidMemState ctx (K + 1) B Mlen st) (hdeg : 0 < ctx.2.length)
    (hm : getIReg st.1 5 = m) (h7 : getIReg st.1 7 = code) (h8 : getIReg st.1 8 = kIdx)
    (hcode : code < 3 ^ m) (hkIdx : kIdx < 2 * m + 13) (ht12 : tNat = 1 ∨ tNat = 2)
    (hsp_lt : (splitCodeFirstTwoCode code).2.2.2.2.2.1 < code ∧
      (splitCodeFirstTwoCode code).2.2.2.2.2.2.1 < code ∧
      (splitCodeFirstTwoCode code).2.2.2.2.2.2.2 < code)
    (hM : seriesMemLen m (K + 1) (3 ^ m) ≤ Mlen) (hC : seriesMemLen m (K + 1) (3 ^ m) ≤ ctrlMemCap st.1)
    (hRD : MemHasRingData ctx m K st.2.2 rd)
    (hAx : ∀ k ≤ 2 * m + 7, memPairJet ctx K (slotAxis m k) st.2.2 = bpAxisNat rd k)
    (hRow : ∀ (i : Fin (m + 1)) (pos : Bool) (k : ℤ), k.natAbs ≤ 2 * m + 7 →
      memPairJet ctx K (slotRow m i.val pos (k + (2 * m + 7 : ℕ)).toNat) st.2.2 = bpRow rd i pos k)
    (hDP : ∀ c < code, ∀ ki < 2 * m + 13,
      memPairJet ctx K (slotDP m c ki) st.2.2 = (dpTbl.getD c []).getD ki bpOne) :
    let res := fillDPCase3BranchFn tNat st
    let sp := splitCodeFirstTwoCode code
    let i : Fin (m + 1) := ⟨min (sp.2.1 + 1) m, by omega⟩
    let j : Fin (m + 1) := ⟨min (sp.2.2.2.1 + 1) m, by omega⟩
    let Kmax := 2 * m + 7
    let axisTbl := bpAxisTable rd Kmax
    let rowTbl := fun idx p => bpRowTable rd axisTbl idx p Kmax
    ValidMemState ctx (K + 1) B Mlen res ∧ res.2.2 = st.2.2 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg res.1 k = getIReg st.1 k) ∧
    pairJet ctx K pAcc1 res.2.1 =
      bpWardStep (bpCross rd i j sp.2.2.1 sp.2.2.2.2.1) (bpAxisFromTable axisTbl (tNat : ℤ))
        (bpNeg ((dpTbl.getD sp.2.2.2.2.2.2.2 []).getD (kIdx - tNat) bpOne))
        ((rowTbl j sp.2.2.2.2.1).getD ((tNat : ℤ) + Kmax).toNat bpOne)
        ((dpTbl.getD sp.2.2.2.2.2.1 []).getD (kIdx - tNat) bpOne)
        ((dpTbl.getD sp.2.2.2.2.2.2.1 []).getD kIdx bpOne)
        ((rowTbl i sp.2.2.1).getD ((0 : ℤ) + Kmax).toNat bpOne)
        ((rowTbl i sp.2.2.1).getD ((tNat : ℤ) + Kmax).toNat bpOne)
        (bpNeg ((dpTbl.getD sp.2.2.2.2.2.2.1 []).getD (kIdx - tNat) bpOne))
        ((dpTbl.getD sp.2.2.2.2.2.1 []).getD kIdx bpOne)
        ((rowTbl j sp.2.2.2.2.1).getD ((0 : ℤ) + Kmax).toNat bpOne) := by
  set sp := splitCodeFirstTwoCode code
  set iFin : Fin (m + 1) := ⟨min (sp.2.1 + 1) m, by omega⟩
  set jFin : Fin (m + 1) := ⟨min (sp.2.2.2.1 + 1) m, by omega⟩
  set p1 := sp.2.2.1; set p2 := sp.2.2.2.2.1
  set c1 := sp.2.2.2.2.2.1; set c2 := sp.2.2.2.2.2.2.1; set c12 := sp.2.2.2.2.2.2.2
  set Kmax := 2 * m + 7
  set axisTbl := bpAxisTable rd Kmax
  set rowTbl := fun idx p => bpRowTable rd axisTbl idx p Kmax
  have hBaseM : seriesNumSlots m (3 ^ m) * (K + 1) ≤ Mlen :=
    (show seriesNumSlots m (3 ^ m) * (K + 1) ≤ seriesMemLen m (K + 1) (3 ^ m) by
      unfold seriesMemLen seriesNzBase; omega).trans hM
  have hBaseC : seriesNumSlots m (3 ^ m) * (K + 1) ≤ ctrlMemCap st.1 :=
    (show seriesNumSlots m (3 ^ m) * (K + 1) ≤ seriesMemLen m (K + 1) (3 ^ m) by
      unfold seriesMemLen seriesNzBase; omega).trans hC
  have hOffD_le : seriesOffDP m ≤ seriesNumSlots m (3 ^ m) := by unfold seriesNumSlots; omega
  have hOffR_le : seriesOffRow m ≤ seriesOffDP m := by unfold seriesOffDP; omega
  have hOffA_le : seriesOffAxis m ≤ seriesOffRow m := by unfold seriesOffRow; omega
  have hOffAM : seriesOffAxis m * (K + 1) ≤ Mlen :=
    (Nat.mul_le_mul_right (K + 1) (hOffA_le.trans (hOffR_le.trans hOffD_le))).trans hBaseM
  have hOffAC : seriesOffAxis m * (K + 1) ≤ ctrlMemCap st.1 :=
    (Nat.mul_le_mul_right (K + 1) (hOffA_le.trans (hOffR_le.trans hOffD_le))).trans hBaseC
  have hOffRM : seriesOffRow m * (K + 1) ≤ Mlen :=
    (Nat.mul_le_mul_right (K + 1) (hOffR_le.trans hOffD_le)).trans hBaseM
  have hOffRC : seriesOffRow m * (K + 1) ≤ ctrlMemCap st.1 :=
    (Nat.mul_le_mul_right (K + 1) (hOffR_le.trans hOffD_le)).trans hBaseC
  have hOffDM : seriesOffDP m * (K + 1) ≤ Mlen := (Nat.mul_le_mul_right (K + 1) hOffD_le).trans hBaseM
  have hOffDC : seriesOffDP m * (K + 1) ≤ ctrlMemCap st.1 := (Nat.mul_le_mul_right (K + 1) hOffD_le).trans hBaseC
  have hbd_r : ∀ (idx : ℕ) (pos : Bool) (rk : ℕ), idx ≤ m → rk < 4 * m + 15 →
      (slotRow m idx pos rk + 2) * (K + 1) ≤ Mlen ∧ (slotRow m idx pos rk + 2) * (K + 1) ≤ ctrlMemCap st.1 :=
    fun idx pos rk hidx hrk =>
      ⟨(Nat.mul_le_mul_right (K + 1) (slotRow_add_two_le_offDP pos hidx hrk)).trans hOffDM,
       (Nat.mul_le_mul_right (K + 1) (slotRow_add_two_le_offDP pos hidx hrk)).trans hOffDC⟩
  have hbd_a : ∀ k ≤ Kmax, (slotAxis m k + 2) * (K + 1) ≤ Mlen ∧ (slotAxis m k + 2) * (K + 1) ≤ ctrlMemCap st.1 :=
    fun k hk =>
      ⟨(Nat.mul_le_mul_right (K + 1) (slotAxis_add_two_le_offRow (by omega))).trans hOffRM,
       (Nat.mul_le_mul_right (K + 1) (slotAxis_add_two_le_offRow (by omega))).trans hOffRC⟩
  have hbd_dp : ∀ c ki, c < 3 ^ m → ki < 2 * m + 13 →
      (slotDP m c ki + 2) * (K + 1) ≤ Mlen ∧ (slotDP m c ki + 2) * (K + 1) ≤ ctrlMemCap st.1 :=
    fun c ki hc hki =>
      ⟨(Nat.mul_le_mul_right (K + 1) (slotDP_add_two_le_numSlots hc hki)).trans hBaseM,
       (Nat.mul_le_mul_right (K + 1) (slotDP_add_two_le_numSlots hc hki)).trans hBaseC⟩
  have hI_st : dpI st.1 = iFin.val := by dsimp only [dpI, dpSp, iFin, sp]; rw [hm, h7]
  have hJ_st : dpJ st.1 = jFin.val := by dsimp only [dpJ, dpSp, jFin, sp]; rw [hm, h7]
  have hP1_st : dpP1 st.1 = p1 := by dsimp only [dpP1, dpSp, p1, sp]; rw [h7]
  have hP2_st : dpP2 st.1 = p2 := by dsimp only [dpP2, dpSp, p2, sp]; rw [h7]
  have hC1_st : dpC1 st.1 = c1 := by dsimp only [dpC1, dpSp, c1, sp]; rw [h7]
  have hC2_st : dpC2 st.1 = c2 := by dsimp only [dpC2, dpSp, c2, sp]; rw [h7]
  have hC12_st : dpC12 st.1 = c12 := by dsimp only [dpC12, dpSp, c12, sp]; rw [h7]
  have hcore := bpWardStepCoreMemFn_jet
    (fA := fun c => slotRow (getIReg c 5) (dpJ c) (dpP2 c) (2 * getIReg c 5 + 7 + tNat))
    (fB := fun c => slotDP (getIReg c 5) (dpC1 c) (getIReg c 8 - tNat))
    (fC := fun c => slotDP (getIReg c 5) (dpC2 c) (getIReg c 8))
    (fD := fun c => slotRow (getIReg c 5) (dpI c) (dpP1 c) (2 * getIReg c 5 + 7))
    (fU := fun c => slotRow (getIReg c 5) (dpI c) (dpP1 c) (2 * getIReg c 5 + 7 + tNat))
    (fV := fun c => slotDP (getIReg c 5) (dpC2 c) (getIReg c 8 - tNat))
    (fW := fun c => slotDP (getIReg c 5) (dpC1 c) (getIReg c 8))
    (fX := fun c => slotRow (getIReg c 5) (dpJ c) (dpP2 c) (2 * getIReg c 5 + 7))
    (fE := fun c => slotAxis (getIReg c 5) tNat)
    (hfFn := bpNegAoSFn pTmp1 ∘ loadPairCtrl pTmp1 (fun c => slotDP (getIReg c 5) (dpC12 c) (getIReg c 8 - tNat)))
    (hdFn := bpCrossMemFn dpI dpJ dpP1 dpP2)
    (hf := bpNeg ((dpTbl.getD c12 []).getD (kIdx - tNat) bpOne)) (hd := bpCross rd iFin jFin p1 p2) hv
    (fun c hc => by
      have h5' := hc 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      have h7' := hc 7 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      have h8' := hc 8 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      simp only [dpI, dpJ, dpP1, dpP2, dpC1, dpC2, dpSp, h5', h7', h8', and_self])
    ⟨by rw [hm, hJ_st, hP2_st]; exact (hbd_r _ _ _ (by omega) (by omega)).1,
     by rw [hm, hJ_st, hP2_st]; exact (hbd_r _ _ _ (by omega) (by omega)).2,
     by rw [hm, hC1_st, h8]; exact (hbd_dp _ _ (by omega) (by omega)).1,
     by rw [hm, hC1_st, h8]; exact (hbd_dp _ _ (by omega) (by omega)).2,
     by rw [hm, hC2_st, h8]; exact (hbd_dp _ _ (by omega) (by omega)).1,
     by rw [hm, hC2_st, h8]; exact (hbd_dp _ _ (by omega) (by omega)).2,
     by rw [hm, hI_st, hP1_st]; exact (hbd_r _ _ _ (by omega) (by omega)).1,
     by rw [hm, hI_st, hP1_st]; exact (hbd_r _ _ _ (by omega) (by omega)).2,
     by rw [hm, hI_st, hP1_st]; exact (hbd_r _ _ _ (by omega) (by omega)).1,
     by rw [hm, hI_st, hP1_st]; exact (hbd_r _ _ _ (by omega) (by omega)).2,
     by rw [hm, hC2_st, h8]; exact (hbd_dp _ _ (by omega) (by omega)).1,
     by rw [hm, hC2_st, h8]; exact (hbd_dp _ _ (by omega) (by omega)).2,
     by rw [hm, hC1_st, h8]; exact (hbd_dp _ _ (by omega) (by omega)).1,
     by rw [hm, hC1_st, h8]; exact (hbd_dp _ _ (by omega) (by omega)).2,
     by rw [hm, hJ_st, hP2_st]; exact (hbd_r _ _ _ (by omega) (by omega)).1,
     by rw [hm, hJ_st, hP2_st]; exact (hbd_r _ _ _ (by omega) (by omega)).2,
     by rw [hm]; exact (hbd_a _ (by omega)).1,
     by rw [hm]; exact (hbd_a _ (by omega)).2⟩
    (fun st' hv' hm' hir' => by
      have h5' := (hir' 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hm
      have h7' := (hir' 7 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h7
      have h8' := (hir' 8 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h8
      have hcap' : ctrlMemCap st'.1 = ctrlMemCap st.1 := by
        unfold ctrlMemCap
        rw [hir' 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
            hir' 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
            show getIReg st'.1 4 = K + 1 from hv'.1.1.2.2.2.2.2.1,
            show getIReg st.1 4 = K + 1 from hv.1.1.2.2.2.2.2.1]
      exact dpNegLoadC12_jet hv' h5' h7' h8' hsp_lt.2.2 hcode hkIdx hBaseM (by rw [hcap']; exact hBaseC)
        (by rw [hm']; exact hDP))
    (fun st' hv' hm' hir' => by
      have h5' := (hir' 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hm
      have h7' := (hir' 7 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h7
      have hcap' : ctrlMemCap st'.1 = ctrlMemCap st.1 := by
        unfold ctrlMemCap
        rw [hir' 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
            hir' 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
            show getIReg st'.1 4 = K + 1 from hv'.1.1.2.2.2.2.2.1,
            show getIReg st.1 4 = K + 1 from hv.1.1.2.2.2.2.2.1]
      exact dpCross_jet hv' hdeg h5' h7' (by rw [hm']; exact hRD) hOffAM (by rw [hcap']; exact hOffAC))
  refine ⟨hcore.1, hcore.2.1, hcore.2.2.1, ?_⟩
  have hRowTbl : ∀ (idx : Fin (m + 1)) (pos : Bool) (z : ℤ) (rk : ℕ),
      z.natAbs ≤ Kmax → (z + (Kmax : ℕ)).toNat = rk →
      memPairJet ctx K (slotRow m idx.val pos rk) st.2.2 = (rowTbl idx pos).getD (z + Kmax).toNat bpOne := by
    intro idx pos z rk hz hrk
    rw [← hrk, hRow idx pos z hz, (bpRowTable_spec rd idx pos Kmax).2 z hz]
  have hE : memPairJet ctx K (slotAxis (getIReg st.1 5) tNat) st.2.2 = bpAxisFromTable axisTbl (tNat : ℤ) := by
    rw [hm, hAx tNat (by omega), bpAxisFromTable_eq rd (by omega)]
    unfold bpAxis; rw [if_pos (by omega)]; rfl
  have hA : memPairJet ctx K (slotRow (getIReg st.1 5) (dpJ st.1) (dpP2 st.1) (2 * getIReg st.1 5 + 7 + tNat)) st.2.2 =
      (rowTbl jFin p2).getD ((tNat : ℤ) + Kmax).toNat bpOne := by
    rw [hm, hJ_st, hP2_st]; exact hRowTbl jFin p2 (tNat : ℤ) _ (by omega) (by omega)
  have hB : memPairJet ctx K (slotDP (getIReg st.1 5) (dpC1 st.1) (getIReg st.1 8 - tNat)) st.2.2 =
      (dpTbl.getD c1 []).getD (kIdx - tNat) bpOne := by
    rw [hm, hC1_st, h8]; exact hDP c1 hsp_lt.1 (kIdx - tNat) (by omega)
  have hC' : memPairJet ctx K (slotDP (getIReg st.1 5) (dpC2 st.1) (getIReg st.1 8)) st.2.2 =
      (dpTbl.getD c2 []).getD kIdx bpOne := by
    rw [hm, hC2_st, h8]; exact hDP c2 hsp_lt.2.1 kIdx hkIdx
  have hD : memPairJet ctx K (slotRow (getIReg st.1 5) (dpI st.1) (dpP1 st.1) (2 * getIReg st.1 5 + 7)) st.2.2 =
      (rowTbl iFin p1).getD ((0 : ℤ) + Kmax).toNat bpOne := by
    rw [hm, hI_st, hP1_st]; exact hRowTbl iFin p1 0 _ (by omega) (by omega)
  have hU : memPairJet ctx K (slotRow (getIReg st.1 5) (dpI st.1) (dpP1 st.1) (2 * getIReg st.1 5 + 7 + tNat)) st.2.2 =
      (rowTbl iFin p1).getD ((tNat : ℤ) + Kmax).toNat bpOne := by
    rw [hm, hI_st, hP1_st]; exact hRowTbl iFin p1 (tNat : ℤ) _ (by omega) (by omega)
  have hV : memPairJet ctx K (slotDP (getIReg st.1 5) (dpC2 st.1) (getIReg st.1 8 - tNat)) st.2.2 =
      (dpTbl.getD c2 []).getD (kIdx - tNat) bpOne := by
    rw [hm, hC2_st, h8]; exact hDP c2 hsp_lt.2.1 (kIdx - tNat) (by omega)
  have hW : memPairJet ctx K (slotDP (getIReg st.1 5) (dpC1 st.1) (getIReg st.1 8)) st.2.2 =
      (dpTbl.getD c1 []).getD kIdx bpOne := by
    rw [hm, hC1_st, h8]; exact hDP c1 hsp_lt.1 kIdx hkIdx
  have hX : memPairJet ctx K (slotRow (getIReg st.1 5) (dpJ st.1) (dpP2 st.1) (2 * getIReg st.1 5 + 7)) st.2.2 =
      (rowTbl jFin p2).getD ((0 : ℤ) + Kmax).toNat bpOne := by
    rw [hm, hJ_st, hP2_st]; exact hRowTbl jFin p2 0 _ (by omega) (by omega)
  change pairJet ctx K pAcc1 (bpWardStepCoreMemFn _ _ _ _ _ _ _ _ _ _ _ st).2.1 = _
  rw [hcore.2.2.2, hE, hA, hB, hC', hD, hU, hV, hW, hX]

/-- Helper: single DP cell exactness (`fillDPBodyFn` = `(bpBlockListRow ...).getD kIdx bpOne`). -/
private lemma fillDPBodyFn_jet {ctx : RingCtx} {m K B Mlen code kIdx : ℕ} {st : MemState}
    {rd : RingData (Fin (m + 1)) (JetR ctx K)}
    {nzGrid : List (List (Bool × Bool))} {dpTbl : List (List (BddPair (JetR ctx K)))}
    (hv : ValidMemState ctx (K + 1) B Mlen st) (hdeg : 0 < ctx.2.length)
    (hm : getIReg st.1 5 = m) (h7 : getIReg st.1 7 = code) (h8 : getIReg st.1 8 = kIdx)
    (h9 : getIReg st.1 9 = 3 ^ m)
    (hcode : code < 3 ^ m) (hkIdx : kIdx < 2 * m + 13)
    (hM : seriesMemLen m (K + 1) (3 ^ m) ≤ Mlen) (hC : seriesMemLen m (K + 1) (3 ^ m) ≤ ctrlMemCap st.1)
    (hRD : MemHasRingData ctx m K st.2.2 rd)
    (hAx : ∀ k ≤ 2 * m + 7, memPairJet ctx K (slotAxis m k) st.2.2 = bpAxisNat rd k)
    (hRow : ∀ (i : Fin (m + 1)) (pos : Bool) (k : ℤ), k.natAbs ≤ 2 * m + 7 →
      memPairJet ctx K (slotRow m i.val pos (k + (2 * m + 7 : ℕ)).toNat) st.2.2 = bpRow rd i pos k)
    (hDP : ∀ c < code, ∀ ki < 2 * m + 13,
      memPairJet ctx K (slotDP m c ki) st.2.2 = (dpTbl.getD c []).getD ki bpOne)
    (hNz : MemHasNzGrid ctx m K (3 ^ m) st.2.2 nzGrid) :
    let res := fillDPBodyFn st
    let Kmax := 2 * m + 7
    let axisTbl := bpAxisTable rd Kmax
    let rowTbl := fun idx p => bpRowTable rd axisTbl idx p Kmax
    ValidMemState ctx (K + 1) B Mlen res ∧ res.2.2 = st.2.2 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg res.1 k = getIReg st.1 k) ∧
    pairJet ctx K pAcc1 res.2.1 =
      (bpBlockListRow rd axisTbl rowTbl nzGrid dpTbl code).getD kIdx bpOne := by
  set Kmax := 2 * m + 7
  set axisTbl := bpAxisTable rd Kmax
  set rowTbl := fun idx p => bpRowTable rd axisTbl idx p Kmax
  have hBaseM : seriesNumSlots m (3 ^ m) * (K + 1) ≤ Mlen :=
    (show seriesNumSlots m (3 ^ m) * (K + 1) ≤ seriesMemLen m (K + 1) (3 ^ m) by
      unfold seriesMemLen seriesNzBase; omega).trans hM
  have hBaseC : seriesNumSlots m (3 ^ m) * (K + 1) ≤ ctrlMemCap st.1 :=
    (show seriesNumSlots m (3 ^ m) * (K + 1) ≤ seriesMemLen m (K + 1) (3 ^ m) by
      unfold seriesMemLen seriesNzBase; omega).trans hC
  have hOffD_le : seriesOffDP m ≤ seriesNumSlots m (3 ^ m) := by unfold seriesNumSlots; omega
  have hOffR_le : seriesOffRow m ≤ seriesOffDP m := by unfold seriesOffDP; omega
  have hOffDM : seriesOffDP m * (K + 1) ≤ Mlen := (Nat.mul_le_mul_right (K + 1) hOffD_le).trans hBaseM
  have hOffDC : seriesOffDP m * (K + 1) ≤ ctrlMemCap st.1 := (Nat.mul_le_mul_right (K + 1) hOffD_le).trans hBaseC
  have hOffRM : seriesOffRow m * (K + 1) ≤ Mlen := (Nat.mul_le_mul_right (K + 1) (hOffR_le.trans hOffD_le)).trans hBaseM
  have hOffRC : seriesOffRow m * (K + 1) ≤ ctrlMemCap st.1 := (Nat.mul_le_mul_right (K + 1) (hOffR_le.trans hOffD_le)).trans hBaseC
  have hrow_elem : (bpBlockListRow rd axisTbl rowTbl nzGrid dpTbl code).getD kIdx bpOne =
      let k : ℤ := -(2 * (m : ℤ) + 6) + (kIdx : ℤ)
      let sp := splitCodeFirstTwoCode code
      if !sp.1 then
        let f1 := firstNonzeroCode code
        if !f1.1 then bpAxisFromTable axisTbl k
        else (rowTbl ⟨min (f1.2.1 + 1) m, by omega⟩ f1.2.2.1).getD (k + Kmax).toNat bpOne
      else
        let i : Fin (m + 1) := ⟨min (sp.2.1 + 1) m, by omega⟩
        let j : Fin (m + 1) := ⟨min (sp.2.2.2.1 + 1) m, by omega⟩
        let f12 := firstNonzeroCode sp.2.2.2.2.2.2.2
        if !f12.1 then bpPairFromTables rd axisTbl rowTbl Kmax i j sp.2.2.1 sp.2.2.2.2.1 k
        else
          let tBit := ((nzGrid.getD sp.2.2.2.2.2.2.2 []).getD kIdx (false, false)).1
          let t : ℤ := if tBit then 1 else 2
          let tNat : ℕ := if tBit then 1 else 2
          let kSubIdx := kIdx - tNat
          bpWardStep (bpCross rd i j sp.2.2.1 sp.2.2.2.2.1) (bpAxisFromTable axisTbl t)
            (bpNeg ((dpTbl.getD sp.2.2.2.2.2.2.2 []).getD kSubIdx bpOne))
            ((rowTbl j sp.2.2.2.2.1).getD (t + Kmax).toNat bpOne)
            ((dpTbl.getD sp.2.2.2.2.2.1 []).getD kSubIdx bpOne)
            ((dpTbl.getD sp.2.2.2.2.2.2.1 []).getD kIdx bpOne)
            ((rowTbl i sp.2.2.1).getD ((0 : ℤ) + Kmax).toNat bpOne)
            ((rowTbl i sp.2.2.1).getD (t + Kmax).toNat bpOne)
            (bpNeg ((dpTbl.getD sp.2.2.2.2.2.2.1 []).getD kSubIdx bpOne))
            ((dpTbl.getD sp.2.2.2.2.2.1 []).getD kIdx bpOne)
            ((rowTbl j sp.2.2.2.2.1).getD ((0 : ℤ) + Kmax).toNat bpOne) := by
    rw [List.getD_eq_getElem _ _ (by simp [bpBlockListRow]; omega)]
    simp only [bpBlockListRow, List.getElem_map, List.getElem_range]
    rfl
  dsimp only; rw [hrow_elem]; dsimp only
  have hsp_st : (dpSp st.1).1 = (splitCodeFirstTwoCode code).1 := by dsimp only [dpSp]; rw [h7]
  have hf1_st : (dpF1 st.1).1 = (firstNonzeroCode code).1 := by dsimp only [dpF1]; rw [h7]
  have hf12_st : (dpF12 st.1).1 = (firstNonzeroCode (splitCodeFirstTwoCode code).2.2.2.2.2.2.2).1 := by
    dsimp only [dpF12, dpC12, dpSp]; rw [h7]
  unfold fillDPBodyFn; rw [hsp_st, hf1_st, hf12_st]
  cases hsp1 : (splitCodeFirstTwoCode code).1
  · simp only [Bool.not_false, ↓reduceIte]
    cases hf1 : (firstNonzeroCode code).1
    · simp only [Bool.not_false, ↓reduceIte]
      unfold fillDPCase0Fn
      by_cases hge : 2 * m + 6 ≤ kIdx
      · simp only [hm, h8, hge, decide_true, ↓reduceIte]
        have e0 := loadPairCtrl_jet (p := pAcc1)
          (slotFn := fun c => slotAxis (getIReg c 5) (getIReg c 8 - (2 * getIReg c 5 + 6)))
          (by unfold pAcc1 numSlots; omega) (by unfold pAcc1 numSlots; omega) (by decide) hv
          (by rw [hm, h8]; exact (Nat.mul_le_mul_right (K + 1) (slotAxis_add_two_le_offRow (by omega))).trans hOffRM)
          (by rw [hm, h8]; exact (Nat.mul_le_mul_right (K + 1) (slotAxis_add_two_le_offRow (by omega))).trans hOffRC)
        refine ⟨e0.1, e0.2.1, e0.2.2.1, ?_⟩
        rw [e0.2.2.2.1]; rw [hm, h8, hAx _ (by omega), bpAxisFromTable_eq rd (Kmax := 2 * m + 7) (by omega)]
        unfold bpAxis
        rw [if_pos (show (0 : ℤ) ≤ -(2 * (m : ℤ) + 6) + (kIdx : ℤ) by omega)]
        exact congrArg (bpAxisNat rd) (by omega)
      · simp only [hm, h8, hge, decide_false, Bool.false_eq_true, ↓reduceIte, Function.comp_apply]
        obtain ⟨s1, hs1⟩ := eq_step (loadPairCtrl pAcc1 (fun c => slotAxis (getIReg c 5) ((2 * getIReg c 5 + 6) - getIReg c 8))) st
        have e1 := loadPairCtrl_jet (p := pAcc1)
          (slotFn := fun c => slotAxis (getIReg c 5) ((2 * getIReg c 5 + 6) - getIReg c 8))
          (by unfold pAcc1 numSlots; omega) (by unfold pAcc1 numSlots; omega) (by decide) hv
          (by rw [hm, h8]; exact (Nat.mul_le_mul_right (K + 1) (slotAxis_add_two_le_offRow (by omega))).trans hOffRM)
          (by rw [hm, h8]; exact (Nat.mul_le_mul_right (K + 1) (slotAxis_add_two_le_offRow (by omega))).trans hOffRC)
        rw [hs1] at e1; obtain ⟨hv1, hm1, hir1, hp1, _⟩ := e1
        obtain ⟨s2, hs2⟩ := eq_step (bpNegAoSFn pAcc1) s1
        have e2 := bpNegAoSFn_jet (p := pAcc1) (by decide) (by decide) (by decide) hv1
        rw [hs2] at e2; obtain ⟨hv2, hm2, hir2, hp2, _⟩ := e2
        rw [hs1, hs2]
        refine ⟨hv2, hm2.trans hm1, fun k hk a b c d e => (hir2 k hk a b).trans (hir1 k hk a b c d e), ?_⟩
        rw [hp2, hp1]; rw [hm, h8, hAx _ (by omega), bpAxisFromTable_eq rd (Kmax := 2 * m + 7) (by omega)]
        unfold bpAxis
        rw [if_neg (show ¬ ((0 : ℤ) ≤ -(2 * (m : ℤ) + 6) + (kIdx : ℤ)) by omega)]
        exact congrArg bpNeg (congrArg (bpAxisNat rd) (by omega))
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have e1 := loadPairCtrl_jet (p := pAcc1)
        (slotFn := fun c => slotRow (getIReg c 5) (dpI1 c) (dpP1Single c) (getIReg c 8 + 1))
        (by unfold pAcc1 numSlots; omega) (by unfold pAcc1 numSlots; omega) (by decide) hv
        (by dsimp only [dpI1, dpF1]; rw [hm, h7, h8]
            exact (Nat.mul_le_mul_right (K + 1) (slotRow_add_two_le_offDP _ (by omega) (by omega))).trans hOffDM)
        (by dsimp only [dpI1, dpF1]; rw [hm, h7, h8]
            exact (Nat.mul_le_mul_right (K + 1) (slotRow_add_two_le_offDP _ (by omega) (by omega))).trans hOffDC)
      refine ⟨e1.1, e1.2.1, e1.2.2.1, ?_⟩
      change pairJet ctx K pAcc1 (loadPairCtrl pAcc1 _ st).2.1 = _
      rw [e1.2.2.2.1]; dsimp only [dpI1, dpP1Single, dpF1]; rw [hm, h7, h8]
      have hkt : (-(2 * (m : ℤ) + 6) + (kIdx : ℤ) + (Kmax : ℕ)).toNat = kIdx + 1 := by omega
      rw [← hkt, hRow ⟨min ((firstNonzeroCode code).2.1 + 1) m, by omega⟩ (firstNonzeroCode code).2.2.1 _ (by omega),
          (bpRowTable_spec rd _ _ Kmax).2 _ (by omega)]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hf12 : (firstNonzeroCode (splitCodeFirstTwoCode code).2.2.2.2.2.2.2).1
    · simp only [Bool.not_false, ↓reduceIte]
      exact fillDPCase2Fn_jet hv hdeg hm h7 h8 hkIdx hOffDM hOffDC hRD hAx hRow
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      -- Extract `c1 < code`, `c2 < code`, `c12 < code` from `splitCodeFirstTwoCode_spec`
      have hsp_lt : (splitCodeFirstTwoCode code).2.2.2.2.2.1 < code ∧
          (splitCodeFirstTwoCode code).2.2.2.2.2.2.1 < code ∧
          (splitCodeFirstTwoCode code).2.2.2.2.2.2.2 < code := by
        have hspec := splitCodeFirstTwoCode_spec hcode
        cases hsp : splitCodeFirstTwo (offAxes m) code with
        | none => rw [hsp] at hspec; rw [hspec] at hsp1; cases hsp1
        | some tup =>
          rcases tup with ⟨i, p₁, j, p₂, c1, c2, c12⟩
          rw [hsp] at hspec
          obtain ⟨_, _, _, _, _, _, hsp_eq⟩ := hspec
          obtain ⟨hlt1, hlt2, hlt12, _, _, _⟩ := splitCodeFirstTwo_spec (offAxes m) code hsp
          rw [hsp_eq]; exact ⟨hlt1, hlt2, hlt12⟩
      unfold fillDPCase3Fn; dsimp only [Function.comp_apply]
      obtain ⟨s1, hs1⟩ := eq_step (readNzCtrl (fun c => idxNzT (getIReg c 5) (getIReg c 4) (getIReg c 9) (dpC12 c) (getIReg c 8))) st
      have hT_bd := idxNzT_bounds (L := K + 1) (m := m) (p3 := 3 ^ m) (hsp_lt.2.2.trans hcode) hkIdx
      have e1 := readNzCtrl_spec (idxFn := fun c => idxNzT (getIReg c 5) (getIReg c 4) (getIReg c 9) (dpC12 c) (getIReg c 8)) hv
        (by dsimp only [dpC12, dpSp]; rw [hm, show getIReg st.1 4 = K + 1 from hv.1.1.2.2.2.2.2.1, h9, h7, h8]
            exact lt_of_lt_of_le hT_bd.2 hM)
        (by dsimp only [dpC12, dpSp]; rw [hm, show getIReg st.1 4 = K + 1 from hv.1.1.2.2.2.2.2.1, h9, h7, h8]
            exact Nat.le_of_lt (lt_of_lt_of_le hT_bd.2 hC))
      rw [hs1] at e1; obtain ⟨hv1, _, hm1, hsr1, hir1⟩ := e1
      rw [hs1]
      have h5_1 := (hir1 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide)).trans hm
      have h7_1 := (hir1 7 (by unfold numIRegs; omega) (by decide) (by decide) (by decide)).trans h7
      have h8_1 := (hir1 8 (by unfold numIRegs; omega) (by decide) (by decide) (by decide)).trans h8
      have h9_1 := (hir1 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide)).trans h9
      have hcap1 : ctrlMemCap s1.1 = ctrlMemCap st.1 := by
        unfold ctrlMemCap; rw [h5_1, h9_1, show getIReg s1.1 4 = K + 1 from hv1.1.1.2.2.2.2.2.1,
          hm, h9, show getIReg st.1 4 = K + 1 from hv.1.1.2.2.2.2.2.1]
      have htBit_eq : sreg0Nz s1.1 = ((nzGrid.getD (splitCodeFirstTwoCode code).2.2.2.2.2.2.2 []).getD kIdx (false, false)).1 := by
        have hidx_eq : idxNzT (getIReg st.1 5) (getIReg st.1 4) (getIReg st.1 9) (dpC12 st.1) (getIReg st.1 8) =
            idxNzT m (K + 1) (3 ^ m) (splitCodeFirstTwoCode code).2.2.2.2.2.2.2 kIdx := by
          dsimp only [dpC12, dpSp]; rw [hm, show getIReg st.1 4 = K + 1 from hv.1.1.2.2.2.2.2.1, h9, h7, h8]
        have hsr1' : getSReg s1.1 0 = st.2.2.getD (idxNzT m (K + 1) (3 ^ m) (splitCodeFirstTwoCode code).2.2.2.2.2.2.2 kIdx) (rZero ctx.2.length) := by
          rw [hsr1]; exact congrArg (fun idx => st.2.2.getD idx (rZero ctx.2.length)) hidx_eq
        exact (congrArg (fun e => decide (e.getD 0 0 ≠ 0)) hsr1').trans (hNz _ (hsp_lt.2.2.trans hcode) kIdx hkIdx).1
      rw [htBit_eq]
      cases htB : ((nzGrid.getD (splitCodeFirstTwoCode code).2.2.2.2.2.2.2 []).getD kIdx (false, false)).1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have eb := fillDPCase3BranchFn_jet (tNat := 2) hv1 hdeg h5_1 h7_1 h8_1 hcode hkIdx (Or.inr rfl)
          hsp_lt hM (by rw [hcap1]; exact hC) (by rw [hm1]; exact hRD) (by rw [hm1]; exact hAx)
          (by rw [hm1]; exact hRow) (by rw [hm1]; exact hDP)
        exact ⟨eb.1, eb.2.1.trans hm1,
          fun k hk a b c d e => (eb.2.2.1 k hk a b c d e).trans (hir1 k hk a b d), eb.2.2.2⟩
      · simp only [↓reduceIte]
        have eb := fillDPCase3BranchFn_jet (tNat := 1) hv1 hdeg h5_1 h7_1 h8_1 hcode hkIdx (Or.inl rfl)
          hsp_lt hM (by rw [hcap1]; exact hC) (by rw [hm1]; exact hRD) (by rw [hm1]; exact hAx)
          (by rw [hm1]; exact hRow) (by rw [hm1]; exact hDP)
        exact ⟨eb.1, eb.2.1.trans hm1,
          fun k hk a b c d e => (eb.2.2.1 k hk a b c d e).trans (hir1 k hk a b d), eb.2.2.2⟩

/-- Single DP row helper (`fillDPOuterStepFn_jet`): fills all `2*m + 13` entries of row `code`. -/
private lemma fillDPOuterStepFn_jet {ctx : RingCtx} {m K B Mlen code : ℕ} {si : MemState}
    {rd : RingData (Fin (m + 1)) (JetR ctx K)}
    {nzGrid : List (List (Bool × Bool))} {dpTbl : List (List (BddPair (JetR ctx K)))}
    (hcode : code < 3 ^ m)
    (hv_i : ValidMemState ctx (K + 1) B Mlen si) (hdeg : 0 < ctx.2.length)
    (hm_i : getIReg si.1 5 = m) (h7_i : getIReg si.1 7 = code) (h9_i : getIReg si.1 9 = 3 ^ m)
    (hM : seriesMemLen m (K + 1) (3 ^ m) ≤ Mlen) (hC : seriesMemLen m (K + 1) (3 ^ m) ≤ ctrlMemCap si.1)
    (hRD_i : MemHasRingData ctx m K si.2.2 rd)
    (hAx_i : ∀ k ≤ 2 * m + 7, memPairJet ctx K (slotAxis m k) si.2.2 = bpAxisNat rd k)
    (hRow_i : ∀ (i : Fin (m + 1)) (pos : Bool) (k : ℤ), k.natAbs ≤ 2 * m + 7 →
      memPairJet ctx K (slotRow m i.val pos (k + (2 * m + 7 : ℕ)).toNat) si.2.2 = bpRow rd i pos k)
    (hDP_i : ∀ c < code, ∀ ki < 2 * m + 13,
      memPairJet ctx K (slotDP m c ki) si.2.2 = (dpTbl.getD c []).getD ki bpOne)
    (hNz_i : MemHasNzGrid ctx m K (3 ^ m) si.2.2 nzGrid) :
    let so := fillDPOuterStepFn si
    let Kmax := 2 * m + 7
    let axisTbl := bpAxisTable rd Kmax
    let rowTbl := fun idx p => bpRowTable rd axisTbl idx p Kmax
    ValidMemState ctx (K + 1) B Mlen so ∧
    getIReg so.1 5 = m ∧ getIReg so.1 7 = code ∧ getIReg so.1 9 = 3 ^ m ∧
    ctrlMemCap so.1 = ctrlMemCap si.1 ∧
    MemHasRingData ctx m K so.2.2 rd ∧
    (∀ k ≤ 2 * m + 7, memPairJet ctx K (slotAxis m k) so.2.2 = bpAxisNat rd k) ∧
    (∀ (i : Fin (m + 1)) (pos : Bool) (k : ℤ), k.natAbs ≤ 2 * m + 7 →
      memPairJet ctx K (slotRow m i.val pos (k + (2 * m + 7 : ℕ)).toNat) so.2.2 = bpRow rd i pos k) ∧
    (∀ c < code, ∀ ki < 2 * m + 13,
      memPairJet ctx K (slotDP m c ki) so.2.2 = (dpTbl.getD c []).getD ki bpOne) ∧
    (∀ ki < 2 * m + 13,
      memPairJet ctx K (slotDP m code ki) so.2.2 =
        (bpBlockListRow rd axisTbl rowTbl nzGrid dpTbl code).getD ki bpOne) ∧
    MemHasNzGrid ctx m K (3 ^ m) so.2.2 nzGrid := by
  set Kmax := 2 * m + 7
  set axisTbl := bpAxisTable rd Kmax
  set rowTbl := fun idx p => bpRowTable rd axisTbl idx p Kmax
  have hBaseM : seriesNumSlots m (3 ^ m) * (K + 1) ≤ Mlen :=
    (show seriesNumSlots m (3 ^ m) * (K + 1) ≤ seriesMemLen m (K + 1) (3 ^ m) by
      unfold seriesMemLen seriesNzBase; omega).trans hM
  have hBaseC : seriesNumSlots m (3 ^ m) * (K + 1) ≤ ctrlMemCap si.1 :=
    (show seriesNumSlots m (3 ^ m) * (K + 1) ≤ seriesMemLen m (K + 1) (3 ^ m) by
      unfold seriesMemLen seriesNzBase; omega).trans hC
  have hOffD_le : seriesOffDP m ≤ seriesNumSlots m (3 ^ m) := by unfold seriesNumSlots; omega
  have hOffR_le : seriesOffRow m ≤ seriesOffDP m := by unfold seriesOffDP; omega
  have hOffA_le : seriesOffAxis m ≤ seriesOffRow m := by unfold seriesOffRow; omega
  have hOffAM : seriesOffAxis m * (K + 1) ≤ Mlen :=
    (Nat.mul_le_mul_right (K + 1) (hOffA_le.trans (hOffR_le.trans hOffD_le))).trans hBaseM
  have hOffRM : seriesOffRow m * (K + 1) ≤ Mlen :=
    (Nat.mul_le_mul_right (K + 1) (hOffR_le.trans hOffD_le)).trans hBaseM
  have hOffDM : seriesOffDP m * (K + 1) ≤ Mlen := (Nat.mul_le_mul_right (K + 1) hOffD_le).trans hBaseM
  have hlim_le : 2 * m + 13 ≤ ctrlMemCap si.1 := by
    have h1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
    have h2 : 2 * m + 13 ≤ seriesMemLen m (K + 1) (3 ^ m) := by
      unfold seriesMemLen seriesNzBase; nlinarith
    omega
  set sr0 : MemState := (zeroIRegFn 8 si.1, si.2.1, si.2.2)
  have hv_r0 := memValidPres_zeroIReg (r := 8) (by decide) (by decide) (by decide) ctx (K + 1) B Mlen si hv_i
  have hlen_i := hv_i.1.1.2.2.2.1
  have hcap_r0 : ctrlMemCap sr0.1 = ctrlMemCap si.1 := by
    unfold ctrlMemCap sr0 zeroIRegFn
    rw [getIReg_set_ne hlen_i (by unfold numIRegs; omega) (by decide),
        getIReg_set_ne hlen_i (by unfold numIRegs; omega) (by decide),
        getIReg_set_ne hlen_i (by unfold numIRegs; omega) (by decide)]
  let istep := forRegCapStep 8 fillDPInnerStepFn
  have hinner : ∀ n ≤ 2 * m + 13,
      let sn := istep^[n] sr0
      ValidMemState ctx (K + 1) B Mlen sn ∧
      getIReg sn.1 5 = m ∧ getIReg sn.1 7 = code ∧ getIReg sn.1 8 = n ∧ getIReg sn.1 9 = 3 ^ m ∧
      ctrlMemCap sn.1 = ctrlMemCap si.1 ∧
      MemHasRingData ctx m K sn.2.2 rd ∧
      (∀ k ≤ Kmax, memPairJet ctx K (slotAxis m k) sn.2.2 = bpAxisNat rd k) ∧
      (∀ (i : Fin (m + 1)) (pos : Bool) (k : ℤ), k.natAbs ≤ Kmax →
        memPairJet ctx K (slotRow m i.val pos (k + Kmax).toNat) sn.2.2 = bpRow rd i pos k) ∧
      (∀ c < code, ∀ ki < 2 * m + 13,
        memPairJet ctx K (slotDP m c ki) sn.2.2 = (dpTbl.getD c []).getD ki bpOne) ∧
      (∀ ki < n,
        memPairJet ctx K (slotDP m code ki) sn.2.2 =
          (bpBlockListRow rd axisTbl rowTbl nzGrid dpTbl code).getD ki bpOne) ∧
      MemHasNzGrid ctx m K (3 ^ m) sn.2.2 nzGrid := by
    intro n hn
    induction n with
    | zero =>
      exact ⟨hv_r0, (getIReg_set_ne hlen_i (by unfold numIRegs; omega) (by decide)).trans hm_i,
        (getIReg_set_ne hlen_i (by unfold numIRegs; omega) (by decide)).trans h7_i,
        getIReg_set_eq hlen_i (by unfold numIRegs; omega),
        (getIReg_set_ne hlen_i (by unfold numIRegs; omega) (by decide)).trans h9_i,
        hcap_r0, hRD_i, hAx_i, hRow_i, hDP_i, fun _ hlt => by omega, hNz_i⟩
    | succ n ih =>
      obtain ⟨hvn, hmn, h7n, h8n, h9n, hcapn, hRDn, hAxn, hRown, hDPn, hcur, hNzn⟩ := ih (by omega)
      set sn := istep^[n] sr0
      obtain ⟨s1, hs1⟩ := eq_step fillDPBodyFn sn
      have e1 := fillDPBodyFn_jet hvn hdeg hmn h7n h8n h9n hcode (by omega) hM (by rw [hcapn]; exact hC)
        hRDn hAxn hRown hDPn hNzn
      rw [hs1] at e1; obtain ⟨hv1, hm1, hir1, hp1⟩ := e1
      have h5_1 := (hir1 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hmn
      have h7_1 := (hir1 7 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h7n
      have h8_1 := (hir1 8 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h8n
      have h9_1 := (hir1 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h9n
      have hcap1 : ctrlMemCap s1.1 = ctrlMemCap si.1 := by
        unfold ctrlMemCap; rw [h5_1, h9_1, show getIReg s1.1 4 = K + 1 from hv1.1.1.2.2.2.2.2.1,
          hm_i, h9_i, show getIReg si.1 4 = K + 1 from hv_i.1.1.2.2.2.2.2.1]
      obtain ⟨s2, hs2⟩ := eq_step (storePairCtrl pAcc1 (fun c => slotDP (getIReg c 5) (getIReg c 7) (getIReg c 8))) s1
      have hbd_dst := slotDP_add_two_le_numSlots hcode (show n < 2 * m + 13 by omega)
      have e2 := storePairCtrl_jet (p := pAcc1) (slotFn := fun c => slotDP (getIReg c 5) (getIReg c 7) (getIReg c 8)) hv1
        (by rw [h5_1, h7_1, h8_1]; exact (Nat.mul_le_mul_right (K + 1) hbd_dst).trans hBaseM)
        (by rw [h5_1, h7_1, h8_1, hcap1]; exact (Nat.mul_le_mul_right (K + 1) hbd_dst).trans hBaseC)
      rw [hs2] at e2; obtain ⟨hv2, _, hir2, hst2, hpres2, hnz2⟩ := e2
      have hdst : slotDP (getIReg s1.1 5) (getIReg s1.1 7) (getIReg s1.1 8) = slotDP m code n := by
        rw [h5_1, h7_1, h8_1]
      rw [hdst] at hst2 hpres2 hnz2
      have hfill_eq : fillDPInnerStepFn sn = s2 := by
        dsimp only [fillDPInnerStepFn, Function.comp_apply]; rw [hs1, hs2]
      have hstep_eq : istep^[n + 1] sr0 = (setIRegCap 8 (fun c => getIReg c 8 + 1) s2.1, s2.2.1, s2.2.2) := by
        rw [forRegCapStep_iterate_succ 8 fillDPInnerStepFn n sr0]; change (setIRegCap 8 _ (fillDPInnerStepFn sn).1, _, _) = _; rw [hfill_eq]
      rw [hstep_eq]
      have hlen2 := hv2.1.1.2.2.2.1
      have h5_2 := (hir2 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h5_1
      have h7_2 := (hir2 7 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h7_1
      have h8_2 := (hir2 8 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h8_1
      have h9_2 := (hir2 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h9_1
      have hcap2 : ctrlMemCap s2.1 = ctrlMemCap si.1 := by
        unfold ctrlMemCap; rw [h5_2, h9_2, show getIReg s2.1 4 = K + 1 from hv2.1.1.2.2.2.2.2.1,
          hm_i, h9_i, show getIReg si.1 4 = K + 1 from hv_i.1.1.2.2.2.2.2.1]
      have hcap3 : ctrlMemCap (setIRegCap 8 (fun c => getIReg c 8 + 1) s2.1) = ctrlMemCap si.1 := by
        unfold ctrlMemCap setIRegCap
        rw [getIReg_set_ne hlen2 (by unfold numIRegs; omega) (by decide),
            getIReg_set_ne hlen2 (by unfold numIRegs; omega) (by decide),
            getIReg_set_ne hlen2 (by unfold numIRegs; omega) (by decide)]
        exact hcap2
      refine ⟨memValidPres_setIRegCap (r := 8) (by decide) (by decide) (by decide) _ ctx (K + 1) B Mlen s2 hv2,
        (getIReg_set_ne hlen2 (by unfold numIRegs; omega) (by decide)).trans h5_2,
        (getIReg_set_ne hlen2 (by unfold numIRegs; omega) (by decide)).trans h7_2, ?_,
        (getIReg_set_ne hlen2 (by unfold numIRegs; omega) (by decide)).trans h9_2,
        hcap3, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [setIRegCap]
        rw [getIReg_set_eq hlen2 (by unfold numIRegs; omega), h8_2, hcap2, Nat.min_eq_left (by omega)]
      · refine memHasRingData_preserved hRDn fun sl hsl => ?_
        rw [← hm1]
        have hne : sl ≠ slotDP m code n ∧ sl ≠ slotDP m code n + 1 := by
          have : seriesOffAxis m ≤ slotDP m code n := by unfold slotDP seriesOffDP seriesOffRow; omega
          omega
        exact hpres2 sl hne.1 hne.2 ((Nat.mul_le_mul_right (K + 1) hsl).trans hOffAM)
      · intro k hk
        have hdisj : slotAxis m k + 2 ≤ slotDP m code n ∨ slotDP m code n + 2 ≤ slotAxis m k := by
          left; exact (slotAxis_add_two_le_offRow (by omega)).trans (by unfold slotDP seriesOffDP; omega)
        rw [memPairJet_preserved hpres2 hdisj ((Nat.mul_le_mul_right (K + 1) (slotAxis_add_two_le_offRow (by omega))).trans hOffRM), hm1]
        exact hAxn k hk
      · intro i pos k hk
        have hdisj : slotRow m i.val pos (k + Kmax).toNat + 2 ≤ slotDP m code n ∨
            slotDP m code n + 2 ≤ slotRow m i.val pos (k + Kmax).toNat := by
          left; exact (slotRow_add_two_le_offDP pos (by omega) (by omega)).trans (by unfold slotDP; omega)
        rw [memPairJet_preserved hpres2 hdisj
          ((Nat.mul_le_mul_right (K + 1) (slotRow_add_two_le_offDP pos (by omega) (by omega))).trans hOffDM), hm1]
        exact hRown i pos k hk
      · intro c hc ki hki
        have hdisj := slotDP_disj (c1 := c) (c2 := code) hki (show n < 2 * m + 13 by omega) (Or.inl (Nat.ne_of_lt hc))
        have hbd := (Nat.mul_le_mul_right (K + 1) (slotDP_add_two_le_numSlots (hc.trans hcode) hki)).trans hBaseM
        rw [memPairJet_preserved hpres2 hdisj hbd, hm1]; exact hDPn c hc ki hki
      · intro ki hki
        by_cases heq : ki = n
        · subst heq; rw [hst2, hp1]
        · have hdisj := slotDP_disj (c1 := code) (c2 := code) (show ki < 2 * m + 13 by omega) (show n < 2 * m + 13 by omega) (Or.inr heq)
          have hbd := (Nat.mul_le_mul_right (K + 1) (slotDP_add_two_le_numSlots hcode (show ki < 2 * m + 13 by omega))).trans hBaseM
          rw [memPairJet_preserved hpres2 hdisj hbd, hm1]; exact hcur ki (by omega)
      · exact memHasNzGrid_preserved hNzn hM fun idx hidx hge => by
          have hle : (slotDP m code n + 2) * (K + 1) ≤ idx :=
            (Nat.mul_le_mul_right (K + 1) hbd_dst).trans hge
          rw [hnz2 idx hidx hle, hm1]
  obtain ⟨hvN, hmN, h7N, _, h9N, hcapN, hRDN, hAxN, hRowN, hDPN, hcurN, hNzN⟩ := hinner (2 * m + 13) le_rfl
  set sr1 := istep^[2 * m + 13] sr0
  have hres_eq : fillDPOuterStepFn si = (zeroIRegFn 8 sr1.1, sr1.2.1, sr1.2.2) := by
    unfold fillDPOuterStepFn forRegCapFn; dsimp only; rw [hm_i, Nat.min_eq_left hlim_le]
  rw [hres_eq]
  have hlen1 := hvN.1.1.2.2.2.1
  have hcapF : ctrlMemCap (zeroIRegFn 8 sr1.1) = ctrlMemCap si.1 := by
    unfold ctrlMemCap zeroIRegFn
    rw [getIReg_set_ne hlen1 (by unfold numIRegs; omega) (by decide),
        getIReg_set_ne hlen1 (by unfold numIRegs; omega) (by decide),
        getIReg_set_ne hlen1 (by unfold numIRegs; omega) (by decide)]
    exact hcapN
  exact ⟨memValidPres_zeroIReg (r := 8) (by decide) (by decide) (by decide) ctx (K + 1) B Mlen sr1 hvN,
    (getIReg_set_ne hlen1 (by unfold numIRegs; omega) (by decide)).trans hmN,
    (getIReg_set_ne hlen1 (by unfold numIRegs; omega) (by decide)).trans h7N,
    (getIReg_set_ne hlen1 (by unfold numIRegs; omega) (by decide)).trans h9N,
    hcapF, hRDN, hAxN, hRowN, hDPN, hcurN, hNzN⟩

/-- Phase C exactness: `fillDPMemFn` fills `slotDP m code kIdx` with
`((bpBlockListTable rd nzGrid).getD code []).getD kIdx bpOne` for all `code < 3^m, kIdx < 2*m + 13`. -/
lemma fillDPMem_jet {ctx : RingCtx} {m K B Mlen : ℕ} {st : MemState}
    {rd : RingData (Fin (m + 1)) (JetR ctx K)} {nzGrid : List (List (Bool × Bool))}
    (hv : ValidMemState ctx (K + 1) B Mlen st) (hdeg : 0 < ctx.2.length)
    (hm : getIReg st.1 5 = m) (h9 : getIReg st.1 9 = 3 ^ m)
    (hM : seriesMemLen m (K + 1) (3 ^ m) ≤ Mlen) (hC : seriesMemLen m (K + 1) (3 ^ m) ≤ ctrlMemCap st.1)
    (hRD : MemHasRingData ctx m K st.2.2 rd)
    (hAx : ∀ k ≤ 2 * m + 7, memPairJet ctx K (slotAxis m k) st.2.2 = bpAxisNat rd k)
    (hRow : ∀ (i : Fin (m + 1)) (pos : Bool) (k : ℤ), k.natAbs ≤ 2 * m + 7 →
      memPairJet ctx K (slotRow m i.val pos (k + (2 * m + 7 : ℕ)).toNat) st.2.2 = bpRow rd i pos k)
    (hNz : MemHasNzGrid ctx m K (3 ^ m) st.2.2 nzGrid) :
    let res := fillDPMemFn st
    ValidMemState ctx (K + 1) B Mlen res ∧
    getIReg res.1 5 = m ∧ getIReg res.1 9 = 3 ^ m ∧ ctrlMemCap res.1 = ctrlMemCap st.1 ∧
    (∀ code < 3 ^ m, ∀ kIdx < 2 * m + 13,
      memPairJet ctx K (slotDP m code kIdx) res.2.2 =
        ((bpBlockListTable rd nzGrid).getD code []).getD kIdx bpOne) ∧
    MemHasNzGrid ctx m K (3 ^ m) res.2.2 nzGrid := by
  set Kmax := 2 * m + 7
  set axisTbl := bpAxisTable rd Kmax
  set rowTbl := fun idx p => bpRowTable rd axisTbl idx p Kmax
  let stepL : List (List (BddPair (JetR ctx K))) → ℕ → List (List (BddPair (JetR ctx K))) :=
    fun dpTbl code => dpTbl ++ [bpBlockListRow rd axisTbl rowTbl nzGrid dpTbl code]
  have hlim_le : 3 ^ m ≤ ctrlMemCap st.1 := by
    have h1 : 3 ^ m ≤ seriesMemLen m (K + 1) (3 ^ m) := by
      unfold seriesMemLen seriesNzBase; nlinarith
    omega
  set st0 : MemState := (zeroIRegFn 7 st.1, st.2.1, st.2.2)
  have hv0 := memValidPres_zeroIReg (r := 7) (by decide) (by decide) (by decide) ctx (K + 1) B Mlen st hv
  have hlen0 := hv.1.1.2.2.2.1
  have hcap0 : ctrlMemCap st0.1 = ctrlMemCap st.1 := by
    unfold ctrlMemCap st0 zeroIRegFn
    rw [getIReg_set_ne hlen0 (by unfold numIRegs; omega) (by decide),
        getIReg_set_ne hlen0 (by unfold numIRegs; omega) (by decide),
        getIReg_set_ne hlen0 (by unfold numIRegs; omega) (by decide)]
  let ostep := forRegCapStep 7 fillDPOuterStepFn
  have houter : ∀ n ≤ 3 ^ m,
      let sn := ostep^[n] st0
      let tblN := (List.range n).foldl stepL []
      tblN.length = n ∧
      ValidMemState ctx (K + 1) B Mlen sn ∧
      getIReg sn.1 5 = m ∧ getIReg sn.1 7 = n ∧ getIReg sn.1 9 = 3 ^ m ∧
      ctrlMemCap sn.1 = ctrlMemCap st.1 ∧
      MemHasRingData ctx m K sn.2.2 rd ∧
      (∀ k ≤ Kmax, memPairJet ctx K (slotAxis m k) sn.2.2 = bpAxisNat rd k) ∧
      (∀ (i : Fin (m + 1)) (pos : Bool) (k : ℤ), k.natAbs ≤ Kmax →
        memPairJet ctx K (slotRow m i.val pos (k + Kmax).toNat) sn.2.2 = bpRow rd i pos k) ∧
      (∀ c < n, ∀ ki < 2 * m + 13,
        memPairJet ctx K (slotDP m c ki) sn.2.2 = (tblN.getD c []).getD ki bpOne) ∧
      MemHasNzGrid ctx m K (3 ^ m) sn.2.2 nzGrid := by
    intro n hn
    induction n with
    | zero =>
      exact ⟨rfl, hv0, (getIReg_set_ne hlen0 (by unfold numIRegs; omega) (by decide)).trans hm,
        getIReg_set_eq hlen0 (by unfold numIRegs; omega),
        (getIReg_set_ne hlen0 (by unfold numIRegs; omega) (by decide)).trans h9,
        hcap0, hRD, hAx, hRow, fun _ hlt => by omega, hNz⟩
    | succ n ih =>
      obtain ⟨hlN, hvn, hmn, h7n, h9n, hcapn, hRDn, hAxn, hRown, hDPn, hNzn⟩ := ih (by omega)
      set sn := ostep^[n] st0
      set prevL := (List.range n).foldl stepL []
      have hfold : (List.range (n + 1)).foldl stepL [] = stepL prevL n := by
        rw [List.range_succ, List.foldl_append]; rfl
      obtain ⟨hvo, hmo, h7o, h9o, hcapo, hRDo, hAxo, hRowo, hDPo, hcuro, hNzo⟩ :=
        fillDPOuterStepFn_jet (dpTbl := prevL) (by omega) hvn hdeg hmn h7n h9n hM
          (by rw [hcapn]; exact hC) hRDn hAxn hRown hDPn hNzn
      set so := fillDPOuterStepFn sn
      rw [show ostep^[n + 1] st0 = (setIRegCap 7 (fun c => getIReg c 7 + 1) so.1, so.2.1, so.2.2) from
        forRegCapStep_iterate_succ 7 fillDPOuterStepFn n st0, hfold]
      have hleno := hvo.1.1.2.2.2.1
      have hcapo' : ctrlMemCap (setIRegCap 7 (fun c => getIReg c 7 + 1) so.1) = ctrlMemCap st.1 := by
        unfold ctrlMemCap setIRegCap
        rw [getIReg_set_ne hleno (by unfold numIRegs; omega) (by decide),
            getIReg_set_ne hleno (by unfold numIRegs; omega) (by decide),
            getIReg_set_ne hleno (by unfold numIRegs; omega) (by decide)]
        exact hcapo.trans hcapn
      have hprev_len : prevL.length = n := hlN
      have hstep_len : (stepL prevL n).length = n + 1 := by
        dsimp only [stepL]; rw [List.length_append, List.length_singleton, hprev_len]
      refine ⟨hstep_len,
        memValidPres_setIRegCap (r := 7) (by decide) (by decide) (by decide) _ ctx (K + 1) B Mlen so hvo,
        (getIReg_set_ne hleno (by unfold numIRegs; omega) (by decide)).trans hmo, ?_,
        (getIReg_set_ne hleno (by unfold numIRegs; omega) (by decide)).trans h9o,
        hcapo', hRDo, hAxo, hRowo, ?_, hNzo⟩
      · dsimp only [setIRegCap]
        rw [getIReg_set_eq hleno (by unfold numIRegs; omega), h7o, hcapo, hcapn, Nat.min_eq_left (by omega)]
      · intro c hc ki hki
        by_cases hlt : c < n
        · rw [List.getD_eq_getElem (stepL prevL n) [] (by rw [hstep_len]; omega)]
          dsimp only [stepL]
          rw [List.getElem_append_left (by rw [hprev_len]; omega), ← List.getD_eq_getElem prevL [] (by rw [hprev_len]; omega)]
          exact hDPo c hlt ki hki
        · have hcn : c = n := by omega
          subst hcn
          rw [List.getD_eq_getElem (stepL prevL c) [] (by rw [hstep_len]; omega)]
          dsimp only [stepL]
          rw [List.getElem_append_right (by rw [hprev_len])]
          simp only [hprev_len, Nat.sub_self, List.getElem_cons_zero]
          exact hcuro ki hki
  obtain ⟨_, hvN, hmN, _, h9N, hcapN, _, _, _, hDPN, hNzN⟩ := houter (3 ^ m) le_rfl
  set st1 := ostep^[3 ^ m] st0
  have hres_eq : fillDPMemFn st = (zeroIRegFn 7 st1.1, st1.2.1, st1.2.2) := by
    unfold fillDPMemFn forRegCapFn; dsimp only; rw [h9, Nat.min_eq_left hlim_le]
  rw [hres_eq]
  have hlen1 := hvN.1.1.2.2.2.1
  have hcapF : ctrlMemCap (zeroIRegFn 7 st1.1) = ctrlMemCap st.1 := by
    unfold ctrlMemCap zeroIRegFn
    rw [getIReg_set_ne hlen1 (by unfold numIRegs; omega) (by decide),
        getIReg_set_ne hlen1 (by unfold numIRegs; omega) (by decide),
        getIReg_set_ne hlen1 (by unfold numIRegs; omega) (by decide)]
    exact hcapN
  exact ⟨memValidPres_zeroIReg (r := 7) (by decide) (by decide) (by decide) ctx (K + 1) B Mlen st1 hvN,
    (getIReg_set_ne hlen1 (by unfold numIRegs; omega) (by decide)).trans hmN,
    (getIReg_set_ne hlen1 (by unfold numIRegs; omega) (by decide)).trans h9N,
    hcapF, hDPN, hNzN⟩

/-! #### Phase D: Final Denominator Product Accumulation (`prodDenomMemFn`) -/

/-- Branch when `pBit = true`: `colDen := colDen * (pAcc1.1 * pAcc1.2)`. -/
def prodDenomMulTrueFn : MemState → MemState :=
  liftAoS (runScanFn 1 colDen colS1 0) ∘
  liftAoS (seriesMulFn colS1 colDen colS0 colMul) ∘
  liftAoS (seriesMulFn colS0 pAcc1.1 pAcc1.2 colMul)

/-- Branch when `pBit = false`: `colDen := colDen * pAcc1.1`. -/
def prodDenomMulFalseFn : MemState → MemState :=
  liftAoS (runScanFn 1 colDen colS1 0) ∘
  liftAoS (seriesMulFn colS1 colDen pAcc1.1 colMul)

/-- Inner product step for `(code = ireg[7], j = ireg[8])` (`kIdx = 2*m + j`). -/
def prodDenomInnerBodyFn : MemState → MemState :=
  (fun st => if sreg0Nz st.1 then prodDenomMulTrueFn st else prodDenomMulFalseFn st) ∘
  readNzCtrl (fun c => idxNzP (getIReg c 5) (getIReg c 4) (getIReg c 9) (getIReg c 7) (2 * getIReg c 5 + getIReg c 8)) ∘
  loadPairCtrl pAcc1 (fun c => slotDP (getIReg c 5) (getIReg c 7) (2 * getIReg c 5 + getIReg c 8))

/-- Outer product step: accumulate `j = 0 .. 12` for row `code = ireg[7]`. -/
def prodDenomOuterStepFn : MemState → MemState :=
  forRegCapFn 8 (fun _ => 13) prodDenomInnerBodyFn

/-- Product loop over `code = 0 .. 3^m - 1`. -/
def prodDenomLoopFn : MemState → MemState :=
  forRegCapFn 7 (fun c => getIReg c 9) prodDenomOuterStepFn

/-- Phase D: initialize `colDen := 1` and multiply all `3^m * 13` denominator factors. -/
def prodDenomMemFn : MemState → MemState :=
  prodDenomLoopFn ∘ liftAoS (runScanFn 18 colDen 1 0)

lemma memValidPres_prodDenomMulTrue : MemValidPres prodDenomMulTrueFn :=
  (memValidPres_runScan 1 colDen colS1 0).rcomp
    ((memValidPres_seriesMul colS1 colDen colS0 colMul).rcomp
      (memValidPres_seriesMul colS0 pAcc1.1 pAcc1.2 colMul))

lemma memValidPres_prodDenomMulFalse : MemValidPres prodDenomMulFalseFn :=
  (memValidPres_runScan 1 colDen colS1 0).rcomp
    (memValidPres_seriesMul colS1 colDen pAcc1.1 colMul)

lemma memValidPres_prodDenomInnerBody : MemValidPres prodDenomInnerBodyFn :=
  (MemValidPres.ctrlIf sreg0Nz memValidPres_prodDenomMulTrue memValidPres_prodDenomMulFalse).rcomp
    ((memValidPres_readNzCtrl _).rcomp (memValidPres_loadPairCtrl pAcc1 _))

lemma memValidPres_prodDenomOuterStep : MemValidPres prodDenomOuterStepFn :=
  memValidPres_forRegCap (r := 8) (by decide) (by decide) (by decide) (fun _ => 13) memValidPres_prodDenomInnerBody

lemma memValidPres_prodDenomLoop : MemValidPres prodDenomLoopFn :=
  memValidPres_forRegCap (r := 7) (by decide) (by decide) (by decide) (fun c => getIReg c 9) memValidPres_prodDenomOuterStep

lemma memValidPres_prodDenomMem : MemValidPres prodDenomMemFn :=
  memValidPres_prodDenomLoop.rcomp (memValidPres_runScan 18 colDen 1 0)

lemma memKeepIReg_prodDenomInnerBody : MemKeepIReg prodDenomInnerBodyFn := by
  have kT : MemKeepIReg prodDenomMulTrueFn :=
    (memKeepIReg_runScan 1 colDen colS1 0).rcomp
      ((memValidPres_seriesMul colS1 colDen colS0 colMul).rcomp (memValidPres_seriesMul colS0 pAcc1.1 pAcc1.2 colMul))
      ((memKeepIReg_seriesMul colS1 colDen colS0 colMul).rcomp (memValidPres_seriesMul colS0 pAcc1.1 pAcc1.2 colMul)
        (memKeepIReg_seriesMul colS0 pAcc1.1 pAcc1.2 colMul))
  have kF : MemKeepIReg prodDenomMulFalseFn :=
    (memKeepIReg_runScan 1 colDen colS1 0).rcomp (memValidPres_seriesMul colS1 colDen pAcc1.1 colMul)
      (memKeepIReg_seriesMul colS1 colDen pAcc1.1 colMul)
  have p1 := memValidPres_loadPairCtrl pAcc1
    (fun c => slotDP (getIReg c 5) (getIReg c 7) (2 * getIReg c 5 + getIReg c 8))
  have k1 := memKeepIReg_loadPairCtrl pAcc1
    (fun c => slotDP (getIReg c 5) (getIReg c 7) (2 * getIReg c 5 + getIReg c 8))
  have p2 := (memValidPres_readNzCtrl
    (fun c => idxNzP (getIReg c 5) (getIReg c 4) (getIReg c 9) (getIReg c 7) (2 * getIReg c 5 + getIReg c 8))).rcomp p1
  have k2 := (memKeepIReg_readNzCtrl
    (fun c => idxNzP (getIReg c 5) (getIReg c 4) (getIReg c 9) (getIReg c 7) (2 * getIReg c 5 + getIReg c 8))).rcomp p1 k1
  exact (MemKeepIReg.ctrlIf sreg0Nz kT kF).rcomp p2 k2

lemma memRealizes_prodDenomInnerBody : MemRealizes prodDenomInnerBodyFn 1 2 := by
  have h5 := P_getIReg P_self 5
  have h7 := P_getIReg P_self 7
  have h8 := P_getIReg P_self 8
  have hK := ((P.const _ 2).nmul h5).nadd h8
  have rCopy : MemRealizes (liftAoS (runScanFn 1 colDen colS1 0)) 1 2 :=
    (memRealizes_runScan 1 colDen colS1 0).mono (by decide) (by decide)
  have rT : MemRealizes prodDenomMulTrueFn 1 2 := by
    have r1 : MemRealizes (liftAoS (seriesMulFn colS0 pAcc1.1 pAcc1.2 colMul)) 1 2 :=
      (memRealizes_seriesMul colS0 pAcc1.1 pAcc1.2 colMul).mono (by decide) (by decide)
    have r2 : MemRealizes (liftAoS (seriesMulFn colS1 colDen colS0 colMul)) 1 2 :=
      (memRealizes_seriesMul colS1 colDen colS0 colMul).mono (by decide) (by decide)
    have p1 := memValidPres_seriesMul colS0 pAcc1.1 pAcc1.2 colMul
    have p2 := (memValidPres_seriesMul colS1 colDen colS0 colMul).rcomp p1
    exact rCopy.rcomp p2 (r2.rcomp p1 r1)
  have rF : MemRealizes prodDenomMulFalseFn 1 2 :=
    rCopy.rcomp (memValidPres_seriesMul colS1 colDen pAcc1.1 colMul)
      ((memRealizes_seriesMul colS1 colDen pAcc1.1 colMul).mono (by decide) (by decide))
  have p1 := memValidPres_loadPairCtrl pAcc1
    (fun c => slotDP (getIReg c 5) (getIReg c 7) (2 * getIReg c 5 + getIReg c 8))
  have r1 := memRealizes_loadPairCtrl pAcc1 (P_slotDP h7 hK)
  have p2 := (memValidPres_readNzCtrl
    (fun c => idxNzP (getIReg c 5) (getIReg c 4) (getIReg c 9) (getIReg c 7) (2 * getIReg c 5 + getIReg c 8))).rcomp p1
  have r2 := ((memRealizes_readNzCtrl (P_idxNzP h7 hK)).mono (by decide) (by decide)).rcomp p1 r1
  exact (MemRealizes.ctrlIf P_sreg0Nz rT rF).rcomp p2 r2

lemma prodDenomLoop_spaceRuns :
    ∃ M : StackVM.Machine, ∃ C k : ℕ,
      ∀ ctx L B Mlen st (s u : Word), ValidMemState ctx L B Mlen st →
        let stF := prodDenomLoopFn st
        SpaceRuns M
          (io ((encode st.1).bits ++ (arrayBits (st.2.1.map encode) ++ (arrayBits (st.2.2.map encode) ++ s))) u)
          (io ((encode stF.1).bits ++ (arrayBits (stF.2.1.map encode) ++ (arrayBits (stF.2.2.map encode) ++ s))) u)
          (C * (min (getIReg st.1 9) (ctrlMemCap st.1) + 1) *
            (min 13 (ctrlMemCap st.1) + 1) * (Mlen + L + 1) ^ 1 * (L + 1) ^ 2 *
            D_unit ctx B ^ k)
          (arrayWidthBound ctx L + memWidthBound ctx Mlen + max s.length u.length + C * D_unit ctx B ^ k) := by
  have hInner : ∃ M_b : StackVM.Machine, ∃ C_b k_b : ℕ,
      ∀ ctx L B Mlen st (s u : Word), ValidMemState ctx L B Mlen st →
        let stF := prodDenomOuterStepFn st
        SpaceRuns M_b
          (io ((encode st.1).bits ++ (arrayBits (st.2.1.map encode) ++ (arrayBits (st.2.2.map encode) ++ s))) u)
          (io ((encode stF.1).bits ++ (arrayBits (stF.2.1.map encode) ++ (arrayBits (stF.2.2.map encode) ++ s))) u)
          (C_b * (min 13 (ctrlMemCap st.1) + 1) * (Mlen + L + 1) ^ 1 * (L + 1) ^ 2 *
            D_unit ctx B ^ k_b)
          (arrayWidthBound ctx L + memWidthBound ctx Mlen + max s.length u.length + C_b * D_unit ctx B ^ k_b) :=
    forRegCap_spaceRuns (r := 8) (by unfold numIRegs; omega) (by decide) (by decide) (by decide)
      (P.const _ 13)
      (fun _ _ => rfl)
      memRealizes_prodDenomInnerBody memValidPres_prodDenomInnerBody
      (fun ctx L B Mlen st hv => memKeepIReg_prodDenomInnerBody ctx L B Mlen st hv 8 (by unfold numIRegs; omega)
        (by decide) (by decide) (by decide) (by decide) (by decide))
      (memKeepIReg_prodDenomInnerBody.ctrlMemCap_eq memValidPres_prodDenomInnerBody)
      (fun _ _ _ _ _ _ => rfl)
      (fun _ _ _ => rfl)
  have hKeepOuter := forRegCap8_keep_ir (limFn := fun _ => 13)
    memValidPres_prodDenomInnerBody memKeepIReg_prodDenomInnerBody
  have hCapOuter : ∀ ctx L B Mlen st, ValidMemState ctx L B Mlen st →
      ctrlMemCap (prodDenomOuterStepFn st).1 = ctrlMemCap st.1 := fun ctx L B Mlen st hv => by
    have hv' := memValidPres_prodDenomOuterStep ctx L B Mlen st hv
    unfold ctrlMemCap prodDenomOuterStepFn
    rw [hKeepOuter ctx L B Mlen st hv 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hKeepOuter ctx L B Mlen st hv 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        show getIReg (forRegCapFn 8 (fun _ => 13) prodDenomInnerBodyFn st).1 4 = L from hv'.1.1.2.2.2.2.2.1,
        show getIReg st.1 4 = L from hv.1.1.2.2.2.2.2.1]
  exact forRegCap_spaceRuns_mult (r := 7) (by unfold numIRegs; omega) (by decide) (by decide) (by decide)
    (limFn := fun c => getIReg c 9)
    (multFn := fun c => min 13 (ctrlMemCap c) + 1)
    (P_getIReg P_self 9)
    (fun c hlen => by dsimp only [zeroIRegFn]; rw [getIReg_set_ne hlen (by unfold numIRegs; omega) (by decide)])
    (fun _ => Nat.succ_pos _)
    (fun c v hlen => by
      unfold ctrlMemCap
      rw [getIReg_set_ne hlen (by unfold numIRegs; omega) (by decide),
          getIReg_set_ne hlen (by unfold numIRegs; omega) (by decide),
          getIReg_set_ne hlen (by unfold numIRegs; omega) (by decide)])
    (body := prodDenomOuterStepFn) memValidPres_prodDenomOuterStep hInner
    (fun ctx L B Mlen st hv => hKeepOuter ctx L B Mlen st hv 7 (by unfold numIRegs; omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    hCapOuter
    (fun ctx L B Mlen st hv => by
      unfold prodDenomOuterStepFn
      rw [hKeepOuter ctx L B Mlen st hv 9 (by unfold numIRegs; omega)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
    (fun ctx L B Mlen st hv => by
      rw [hCapOuter ctx L B Mlen st hv])
    (fun c v hlen => by rw [getIReg_set_ne hlen (by unfold numIRegs; omega) (by decide)])

lemma prodDenomMem_spaceRuns :
    ∃ M : StackVM.Machine, ∃ C k : ℕ,
      ∀ ctx L B Mlen st (s u : Word), ValidMemState ctx L B Mlen st →
        let stF := prodDenomMemFn st
        SpaceRuns M
          (io ((encode st.1).bits ++ (arrayBits (st.2.1.map encode) ++ (arrayBits (st.2.2.map encode) ++ s))) u)
          (io ((encode stF.1).bits ++ (arrayBits (stF.2.1.map encode) ++ (arrayBits (stF.2.2.map encode) ++ s))) u)
          (C * (min (getIReg st.1 9) (ctrlMemCap st.1) + 1) * (Mlen + L + 1) ^ 1 * (L + 1) ^ 2 *
            D_unit ctx B ^ k)
          (arrayWidthBound ctx L + memWidthBound ctx Mlen + max s.length u.length + C * D_unit ctx B ^ k) := by
  obtain ⟨M1, C1, k1, h1⟩ := (memRealizes_runScan 18 colDen 1 0).mono (dM' := 1) (dL' := 2) (by decide) (by decide)
  obtain ⟨M2, C2, k2, h2⟩ := prodDenomLoop_spaceRuns
  refine ⟨M1.seq M2, 14 * (C1 + C2) + 1, max k1 k2, fun ctx L B Mlen st s u hv => ?_⟩
  set st1 := liftAoS (runScanFn 18 colDen 1 0) st
  have hv1 := memValidPres_runScan 18 colDen 1 0 ctx L B Mlen st hv
  have h9_1 : getIReg st1.1 9 = getIReg st.1 9 :=
    runScanFn_getIReg_ne 18 colDen 1 0 hv.1 (by unfold numIRegs; omega) (by decide)
  have hcap_1 : ctrlMemCap st1.1 = ctrlMemCap st.1 := by
    unfold ctrlMemCap; dsimp only [st1, liftAoS]
    rw [runScanFn_getIReg_ne 18 colDen 1 0 hv.1 (by unfold numIRegs; omega) (by decide),
        runScanFn_getIReg_ne 18 colDen 1 0 hv.1 (by unfold numIRegs; omega) (by decide),
        runScanFn_getIReg_ne 18 colDen 1 0 hv.1 (by unfold numIRegs; omega) (by decide)]
  have hr1 := h1 ctx L B Mlen st s u hv
  have hr2 := h2 ctx L B Mlen st1 s u hv1
  rw [h9_1, hcap_1] at hr2
  have hDge : 1 ≤ D_unit ctx B := by have := D_unit_ge_two ctx B; omega
  have hk1 : D_unit ctx B ^ k1 ≤ D_unit ctx B ^ max k1 k2 := Nat.pow_le_pow_right hDge (le_max_left _ _)
  have hk2 : D_unit ctx B ^ k2 ≤ D_unit ctx B ^ max k1 k2 := Nat.pow_le_pow_right hDge (le_max_right _ _)
  have h14 : min 13 (ctrlMemCap st.1) + 1 ≤ 14 := by omega
  have hpos1 : 1 ≤ min (getIReg st.1 9) (ctrlMemCap st.1) + 1 := Nat.succ_pos _
  refine (seq_space hr1 hr2).mono ?_ ?_
  · have ht1 : C1 * (Mlen + L + 1) ^ 1 * (L + 1) ^ 2 * D_unit ctx B ^ k1 ≤
        C1 * (min (getIReg st.1 9) (ctrlMemCap st.1) + 1) * (Mlen + L + 1) ^ 1 * (L + 1) ^ 2 *
          D_unit ctx B ^ max k1 k2 := by
      have ha : C1 * (Mlen + L + 1) ^ 1 * (L + 1) ^ 2 ≤
          C1 * (min (getIReg st.1 9) (ctrlMemCap st.1) + 1) * (Mlen + L + 1) ^ 1 * (L + 1) ^ 2 := by
        have : C1 ≤ C1 * (min (getIReg st.1 9) (ctrlMemCap st.1) + 1) := Nat.le_mul_of_pos_right _ hpos1
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
      exact Nat.mul_le_mul ha hk1
    have ht2 : C2 * (min (getIReg st.1 9) (ctrlMemCap st.1) + 1) * (min 13 (ctrlMemCap st.1) + 1) *
          (Mlen + L + 1) ^ 1 * (L + 1) ^ 2 * D_unit ctx B ^ k2 ≤
        14 * C2 * (min (getIReg st.1 9) (ctrlMemCap st.1) + 1) * (Mlen + L + 1) ^ 1 * (L + 1) ^ 2 *
          D_unit ctx B ^ max k1 k2 := by
      have ha : C2 * (min (getIReg st.1 9) (ctrlMemCap st.1) + 1) * (min 13 (ctrlMemCap st.1) + 1) ≤
          14 * C2 * (min (getIReg st.1 9) (ctrlMemCap st.1) + 1) := by
        calc C2 * (min (getIReg st.1 9) (ctrlMemCap st.1) + 1) * (min 13 (ctrlMemCap st.1) + 1)
            ≤ C2 * (min (getIReg st.1 9) (ctrlMemCap st.1) + 1) * 14 := Nat.mul_le_mul_left _ h14
          _ = 14 * C2 * (min (getIReg st.1 9) (ctrlMemCap st.1) + 1) := by ring
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha)) hk2
    have hsum : C1 * (min (getIReg st.1 9) (ctrlMemCap st.1) + 1) * (Mlen + L + 1) ^ 1 * (L + 1) ^ 2 *
          D_unit ctx B ^ max k1 k2 +
        14 * C2 * (min (getIReg st.1 9) (ctrlMemCap st.1) + 1) * (Mlen + L + 1) ^ 1 * (L + 1) ^ 2 *
          D_unit ctx B ^ max k1 k2 ≤
        (14 * (C1 + C2) + 1) * (min (getIReg st.1 9) (ctrlMemCap st.1) + 1) * (Mlen + L + 1) ^ 1 *
          (L + 1) ^ 2 * D_unit ctx B ^ max k1 k2 := by
      have : C1 + 14 * C2 ≤ 14 * (C1 + C2) + 1 := by omega
      have hfactor : ∀ a b c : ℕ, a ≤ b → a * c ≤ b * c := fun _ _ _ h => Nat.mul_le_mul_right _ h
      have hre : (C1 + 14 * C2) * ((min (getIReg st.1 9) (ctrlMemCap st.1) + 1) *
          (Mlen + L + 1) ^ 1 * (L + 1) ^ 2 * D_unit ctx B ^ max k1 k2) ≤
          (14 * (C1 + C2) + 1) * ((min (getIReg st.1 9) (ctrlMemCap st.1) + 1) *
          (Mlen + L + 1) ^ 1 * (L + 1) ^ 2 * D_unit ctx B ^ max k1 k2) :=
        hfactor _ _ _ this
      linarith
    omega
  · have hs1 : C1 * D_unit ctx B ^ k1 ≤ (14 * (C1 + C2) + 1) * D_unit ctx B ^ max k1 k2 :=
      Nat.mul_le_mul (by omega) hk1
    have hs2 : C2 * D_unit ctx B ^ k2 ≤ (14 * (C1 + C2) + 1) * D_unit ctx B ^ max k1 k2 :=
      Nat.mul_le_mul (by omega) hk2
    omega

private lemma prodDenomInnerBodyFn_apply (st : MemState) :
    prodDenomInnerBodyFn st =
      let s2 := readNzCtrl
        (fun c => idxNzP (getIReg c 5) (getIReg c 4) (getIReg c 9) (getIReg c 7) (2 * getIReg c 5 + getIReg c 8))
        (loadPairCtrl pAcc1 (fun c => slotDP (getIReg c 5) (getIReg c 7) (2 * getIReg c 5 + getIReg c 8)) st)
      if sreg0Nz s2.1 then prodDenomMulTrueFn s2 else prodDenomMulFalseFn s2 := by
  simp only [prodDenomInnerBodyFn, Function.comp_apply]

/-- Helper: single inner product step exactness for `prodDenomInnerBodyFn`. -/
private lemma prodDenomInnerBodyFn_jet {ctx : RingCtx} {m K B Mlen code j : ℕ} {st : MemState}
    {nzGrid : List (List (Bool × Bool))} {dpTbl : List (List (BddPair (JetR ctx K)))}
    (hv : ValidMemState ctx (K + 1) B Mlen st)
    (hm : getIReg st.1 5 = m) (h7 : getIReg st.1 7 = code) (h8 : getIReg st.1 8 = j)
    (h9 : getIReg st.1 9 = 3 ^ m)
    (hcode : code < 3 ^ m) (hj : j < 13)
    (hM : seriesMemLen m (K + 1) (3 ^ m) ≤ Mlen) (hC : seriesMemLen m (K + 1) (3 ^ m) ≤ ctrlMemCap st.1)
    (hDP : ∀ c < 3 ^ m, ∀ ki < 2 * m + 13,
      memPairJet ctx K (slotDP m c ki) st.2.2 = (dpTbl.getD c []).getD ki bpOne)
    (hNz : MemHasNzGrid ctx m K (3 ^ m) st.2.2 nzGrid) :
    let res := prodDenomInnerBodyFn st
    let kIdx := 2 * m + j
    let p := (dpTbl.getD code []).getD kIdx bpOne
    let pBit := ((nzGrid.getD code []).getD kIdx (false, false)).2
    ValidMemState ctx (K + 1) B Mlen res ∧ res.2.2 = st.2.2 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg res.1 k = getIReg st.1 k) ∧
    colJet ctx K colDen res.2.1 = colJet ctx K colDen st.2.1 * (if pBit then p.1 * p.2 else p.1) := by
  set kIdx := 2 * m + j
  set p := (dpTbl.getD code []).getD kIdx bpOne
  set pBit := ((nzGrid.getD code []).getD kIdx (false, false)).2
  have hBaseM : seriesNumSlots m (3 ^ m) * (K + 1) ≤ Mlen :=
    (show seriesNumSlots m (3 ^ m) * (K + 1) ≤ seriesMemLen m (K + 1) (3 ^ m) by
      unfold seriesMemLen seriesNzBase; omega).trans hM
  have hBaseC : seriesNumSlots m (3 ^ m) * (K + 1) ≤ ctrlMemCap st.1 :=
    (show seriesNumSlots m (3 ^ m) * (K + 1) ≤ seriesMemLen m (K + 1) (3 ^ m) by
      unfold seriesMemLen seriesNzBase; omega).trans hC
  obtain ⟨s1, hs1⟩ := eq_step (loadPairCtrl pAcc1 (fun c => slotDP (getIReg c 5) (getIReg c 7) (2 * getIReg c 5 + getIReg c 8))) st
  have hbd_dp := slotDP_add_two_le_numSlots hcode (show kIdx < 2 * m + 13 by omega)
  have e1 := loadPairCtrl_jet (p := pAcc1)
    (slotFn := fun c => slotDP (getIReg c 5) (getIReg c 7) (2 * getIReg c 5 + getIReg c 8))
    (by unfold pAcc1 numSlots; omega) (by unfold pAcc1 numSlots; omega) (by decide) hv
    (by rw [hm, h7, h8]; exact (Nat.mul_le_mul_right (K + 1) hbd_dp).trans hBaseM)
    (by rw [hm, h7, h8]; exact (Nat.mul_le_mul_right (K + 1) hbd_dp).trans hBaseC)
  rw [hs1] at e1; obtain ⟨hv1, hm1, hir1, hp1, hfr1⟩ := e1
  have h5_1 := (hir1 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hm
  have h7_1 := (hir1 7 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h7
  have h8_1 := (hir1 8 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h8
  have h9_1 := (hir1 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h9
  have hcap1 : ctrlMemCap s1.1 = ctrlMemCap st.1 := by
    unfold ctrlMemCap; rw [h5_1, h9_1, show getIReg s1.1 4 = K + 1 from hv1.1.1.2.2.2.2.2.1,
      hm, h9, show getIReg st.1 4 = K + 1 from hv.1.1.2.2.2.2.2.1]
  have hp1_eq : pairJet ctx K pAcc1 s1.2.1 = p := by
    rw [hp1]; rw [hm, h7, h8]; exact hDP code hcode kIdx (by omega)
  have hden1 : colJet ctx K colDen s1.2.1 = colJet ctx K colDen st.2.1 :=
    hfr1 colDen (by unfold colDen numSlots; omega) (by decide) (by decide)
  obtain ⟨s2, hs2⟩ := eq_step (readNzCtrl (fun c => idxNzP (getIReg c 5) (getIReg c 4) (getIReg c 9) (getIReg c 7) (2 * getIReg c 5 + getIReg c 8))) s1
  have hP_bd := idxNzP_bounds (L := K + 1) hcode (show kIdx < 2 * m + 13 by omega)
  have e2 := readNzCtrl_spec (idxFn := fun c => idxNzP (getIReg c 5) (getIReg c 4) (getIReg c 9) (getIReg c 7) (2 * getIReg c 5 + getIReg c 8)) hv1
    (by rw [h5_1, show getIReg s1.1 4 = K + 1 from hv1.1.1.2.2.2.2.2.1, h9_1, h7_1, h8_1]
        exact lt_of_lt_of_le hP_bd.2 hM)
    (by rw [h5_1, show getIReg s1.1 4 = K + 1 from hv1.1.1.2.2.2.2.2.1, h9_1, h7_1, h8_1, hcap1]
        exact Nat.le_of_lt (lt_of_lt_of_le hP_bd.2 hC))
  rw [hs2] at e2; obtain ⟨hv2, hrs2, hm2, hsr2, hir2⟩ := e2
  have hpBit_eq : sreg0Nz s2.1 = pBit := by
    have hidx_eq : idxNzP (getIReg s1.1 5) (getIReg s1.1 4) (getIReg s1.1 9) (getIReg s1.1 7)
        (2 * getIReg s1.1 5 + getIReg s1.1 8) = idxNzP m (K + 1) (3 ^ m) code kIdx := by
      rw [h5_1, show getIReg s1.1 4 = K + 1 from hv1.1.1.2.2.2.2.2.1, h9_1, h7_1, h8_1]
    have hsr2' : getSReg s2.1 0 = st.2.2.getD (idxNzP m (K + 1) (3 ^ m) code kIdx) (rZero ctx.2.length) := by
      rw [hsr2, hm1]; exact congrArg (fun idx => st.2.2.getD idx (rZero ctx.2.length)) hidx_eq
    exact (congrArg (fun e => decide (e.getD 0 0 ≠ 0)) hsr2').trans (hNz code hcode kIdx (by omega)).2
  have h12 : readNzCtrl
      (fun c => idxNzP (getIReg c 5) (getIReg c 4) (getIReg c 9) (getIReg c 7) (2 * getIReg c 5 + getIReg c 8))
      (loadPairCtrl pAcc1 (fun c => slotDP (getIReg c 5) (getIReg c 7) (2 * getIReg c 5 + getIReg c 8)) st) = s2 := by
    rw [hs1, hs2]
  have hbody_eq : prodDenomInnerBodyFn st =
      if sreg0Nz s2.1 then prodDenomMulTrueFn s2 else prodDenomMulFalseFn s2 := by
    rw [prodDenomInnerBodyFn_apply]; dsimp only; rw [h12]
  rw [hbody_eq, hpBit_eq]
  have hp2_1 : colJet ctx K pAcc1.1 s2.2.1 = p.1 := by rw [hrs2]; exact congrArg Prod.fst hp1_eq
  have hp2_2 : colJet ctx K pAcc1.2 s2.2.1 = p.2 := by rw [hrs2]; exact congrArg Prod.snd hp1_eq
  have hden2 : colJet ctx K colDen s2.2.1 = colJet ctx K colDen st.2.1 := by rw [hrs2]; exact hden1
  cases hpB : pBit
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨s3, hs3⟩ := eq_step (liftAoS (seriesMulFn colS1 colDen pAcc1.1 colMul)) s2
    have e3 := colJet_seriesMul (dst := colS1) (a := colDen) (b := pAcc1.1) (scr := colMul) hv2
      (by unfold colS1 numSlots; omega) (by unfold colDen numSlots; omega) (by unfold pAcc1 numSlots; omega)
      (by unfold colMul numSlots; omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [hs3] at e3; obtain ⟨hv3, hm3, hir3, hc3, _⟩ := e3
    obtain ⟨s4, hs4⟩ := eq_step (liftAoS (runScanFn 1 colDen colS1 0)) s3
    have hv4 := memValidPres_runScan 1 colDen colS1 0 ctx (K + 1) B Mlen s3 hv3
    rw [hs4] at hv4
    have hfin : prodDenomMulFalseFn s2 = s4 := by
      dsimp only [prodDenomMulFalseFn, Function.comp_apply]; rw [hs3, hs4]
    rw [hfin]
    refine ⟨hv4, (show s4.2.2 = s3.2.2 by rw [← hs4]; rfl).trans (hm3.trans (hm2.trans hm1)),
      fun k hk a b c d e =>
        ((show getIReg s4.1 k = getIReg s3.1 k by rw [← hs4]; exact runScanFn_getIReg_ne 1 colDen colS1 0 hv3.1 hk a).trans
          ((hir3 k hk a b).trans ((hir2 k hk a b d).trans (hir1 k hk a b c d e)))), ?_⟩
    have hc4 : colJet ctx K colDen s4.2.1 = colJet ctx K colS1 s3.2.1 := by
      rw [← hs4]; dsimp only [liftAoS, colJet]
      rw [evalColSeries_runScan_copy hv3.1 (by unfold colDen numSlots; omega)]
    rw [hc4, hc3, hden2, hp2_1]
    dsimp only [pBit] at hpB; rw [hpB]; rfl
  · simp only [↓reduceIte]
    obtain ⟨s3, hs3⟩ := eq_step (liftAoS (seriesMulFn colS0 pAcc1.1 pAcc1.2 colMul)) s2
    have e3 := colJet_seriesMul (dst := colS0) (a := pAcc1.1) (b := pAcc1.2) (scr := colMul) hv2
      (by unfold colS0 numSlots; omega) (by unfold pAcc1 numSlots; omega) (by unfold pAcc1 numSlots; omega)
      (by unfold colMul numSlots; omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [hs3] at e3; obtain ⟨hv3, hm3, hir3, hc3, hfr3⟩ := e3
    obtain ⟨s4, hs4⟩ := eq_step (liftAoS (seriesMulFn colS1 colDen colS0 colMul)) s3
    have e4 := colJet_seriesMul (dst := colS1) (a := colDen) (b := colS0) (scr := colMul) hv3
      (by unfold colS1 numSlots; omega) (by unfold colDen numSlots; omega) (by unfold colS0 numSlots; omega)
      (by unfold colMul numSlots; omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [hs4] at e4; obtain ⟨hv4, hm4, hir4, hc4, _⟩ := e4
    obtain ⟨s5, hs5⟩ := eq_step (liftAoS (runScanFn 1 colDen colS1 0)) s4
    have hv5 := memValidPres_runScan 1 colDen colS1 0 ctx (K + 1) B Mlen s4 hv4
    rw [hs5] at hv5
    have hfin : prodDenomMulTrueFn s2 = s5 := by
      dsimp only [prodDenomMulTrueFn, Function.comp_apply]; rw [hs3, hs4, hs5]
    rw [hfin]
    refine ⟨hv5, (show s5.2.2 = s4.2.2 by rw [← hs5]; rfl).trans (hm4.trans (hm3.trans (hm2.trans hm1))),
      fun k hk a b c d e =>
        ((show getIReg s5.1 k = getIReg s4.1 k by rw [← hs5]; exact runScanFn_getIReg_ne 1 colDen colS1 0 hv4.1 hk a).trans
          ((hir4 k hk a b).trans ((hir3 k hk a b).trans ((hir2 k hk a b d).trans (hir1 k hk a b c d e))))), ?_⟩
    have hc5 : colJet ctx K colDen s5.2.1 = colJet ctx K colS1 s4.2.1 := by
      rw [← hs5]; dsimp only [liftAoS, colJet]
      rw [evalColSeries_runScan_copy hv4.1 (by unfold colDen numSlots; omega)]
    have hden3 : colJet ctx K colDen s3.2.1 = colJet ctx K colDen st.2.1 :=
      (hfr3 colDen (by unfold colDen numSlots; omega) (by decide) (by decide)).trans hden2
    rw [hc5, hc4, hden3, hc3, hp2_1, hp2_2]
    dsimp only [pBit] at hpB; rw [hpB]; rfl

/-- Phase D exactness: `prodDenomMemFn` computes `denomCommonFromListTable m nzGrid dpTbl` into `colDen`. -/
lemma prodDenomMem_jet {ctx : RingCtx} {m K B Mlen : ℕ} {st : MemState}
    {nzGrid : List (List (Bool × Bool))} {dpTbl : List (List (BddPair (JetR ctx K)))}
    (hv : ValidMemState ctx (K + 1) B Mlen st) (hdeg : 0 < ctx.2.length)
    (hm : getIReg st.1 5 = m) (h9 : getIReg st.1 9 = 3 ^ m)
    (hM : seriesMemLen m (K + 1) (3 ^ m) ≤ Mlen) (hC : seriesMemLen m (K + 1) (3 ^ m) ≤ ctrlMemCap st.1)
    (hDP : ∀ code < 3 ^ m, ∀ kIdx < 2 * m + 13,
      memPairJet ctx K (slotDP m code kIdx) st.2.2 = (dpTbl.getD code []).getD kIdx bpOne)
    (hNz : MemHasNzGrid ctx m K (3 ^ m) st.2.2 nzGrid) :
    let res := prodDenomMemFn st
    ValidMemState ctx (K + 1) B Mlen res ∧
    res.2.2 = st.2.2 ∧
    colJet ctx K colDen res.2.1 = denomCommonFromListTable m nzGrid dpTbl := by
  have h13_le : 13 ≤ ctrlMemCap st.1 := by
    have h1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
    have h2 : 13 ≤ seriesMemLen m (K + 1) (3 ^ m) := by unfold seriesMemLen seriesNzBase; nlinarith
    omega
  have hp3_le : 3 ^ m ≤ ctrlMemCap st.1 := by
    have h2 : 3 ^ m ≤ seriesMemLen m (K + 1) (3 ^ m) := by unfold seriesMemLen seriesNzBase; nlinarith
    omega
  -- Step 0: initialize `colDen := 1`
  set sInit := liftAoS (runScanFn 18 colDen 1 0) st
  have hvInit := memValidPres_runScan 18 colDen 1 0 ctx (K + 1) B Mlen st hv
  have hmInit : getIReg sInit.1 5 = m :=
    (runScanFn_getIReg_ne 18 colDen 1 0 hv.1 (by unfold numIRegs; omega) (by decide)).trans hm
  have h9Init : getIReg sInit.1 9 = 3 ^ m :=
    (runScanFn_getIReg_ne 18 colDen 1 0 hv.1 (by unfold numIRegs; omega) (by decide)).trans h9
  have hcapInit : ctrlMemCap sInit.1 = ctrlMemCap st.1 := by
    unfold ctrlMemCap; dsimp only [sInit, liftAoS]
    rw [runScanFn_getIReg_ne 18 colDen 1 0 hv.1 (by unfold numIRegs; omega) (by decide),
        runScanFn_getIReg_ne 18 colDen 1 0 hv.1 (by unfold numIRegs; omega) (by decide),
        runScanFn_getIReg_ne 18 colDen 1 0 hv.1 (by unfold numIRegs; omega) (by decide)]
  have hdenInit : colJet ctx K colDen sInit.2.1 = 1 := by
    dsimp only [sInit, liftAoS, colJet]
    rw [evalColSeries_runScan_constNat hv.1 (by unfold colDen numSlots; omega) hdeg,
        Nat.cast_one, cut_toPowerSeries_seriesConst_one]
  -- Helper: single row `code` inner loop over `j = 0 .. 12`
  have hRowProd : ∀ (si : MemState) (code : ℕ), code < 3 ^ m →
      ValidMemState ctx (K + 1) B Mlen si →
      getIReg si.1 5 = m → getIReg si.1 7 = code → getIReg si.1 9 = 3 ^ m →
      ctrlMemCap si.1 = ctrlMemCap st.1 → si.2.2 = st.2.2 →
      let so := prodDenomOuterStepFn si
      ValidMemState ctx (K + 1) B Mlen so ∧ so.2.2 = st.2.2 ∧
      getIReg so.1 5 = m ∧ getIReg so.1 7 = code ∧ getIReg so.1 9 = 3 ^ m ∧
      ctrlMemCap so.1 = ctrlMemCap st.1 ∧
      colJet ctx K colDen so.2.1 =
        (List.range 13).foldl (fun acc' j =>
          let kIdx := 2 * m + j
          let p := (dpTbl.getD code []).getD kIdx bpOne
          let pBit := ((nzGrid.getD code []).getD kIdx (false, false)).2
          acc' * (if pBit then p.1 * p.2 else p.1)) (colJet ctx K colDen si.2.1) := by
    intro si code hcode hvi hmi h7i h9i hcapi hmemi
    set sr0 : MemState := (zeroIRegFn 8 si.1, si.2.1, si.2.2)
    have hvr0 := memValidPres_zeroIReg (r := 8) (by decide) (by decide) (by decide) ctx (K + 1) B Mlen si hvi
    have hleni := hvi.1.1.2.2.2.1
    have hcapr0 : ctrlMemCap sr0.1 = ctrlMemCap st.1 := by
      unfold ctrlMemCap sr0 zeroIRegFn
      rw [getIReg_set_ne hleni (by unfold numIRegs; omega) (by decide),
          getIReg_set_ne hleni (by unfold numIRegs; omega) (by decide),
          getIReg_set_ne hleni (by unfold numIRegs; omega) (by decide)]
      exact hcapi
    let istep := forRegCapStep 8 prodDenomInnerBodyFn
    have hinner : ∀ n ≤ 13,
        let sn := istep^[n] sr0
        ValidMemState ctx (K + 1) B Mlen sn ∧ sn.2.2 = st.2.2 ∧
        getIReg sn.1 5 = m ∧ getIReg sn.1 7 = code ∧ getIReg sn.1 8 = n ∧ getIReg sn.1 9 = 3 ^ m ∧
        ctrlMemCap sn.1 = ctrlMemCap st.1 ∧
        colJet ctx K colDen sn.2.1 =
          (List.range n).foldl (fun acc' j =>
            let kIdx := 2 * m + j
            let p := (dpTbl.getD code []).getD kIdx bpOne
            let pBit := ((nzGrid.getD code []).getD kIdx (false, false)).2
            acc' * (if pBit then p.1 * p.2 else p.1)) (colJet ctx K colDen si.2.1) := by
      intro n hn
      induction n with
      | zero =>
        exact ⟨hvr0, hmemi, (getIReg_set_ne hleni (by unfold numIRegs; omega) (by decide)).trans hmi,
          (getIReg_set_ne hleni (by unfold numIRegs; omega) (by decide)).trans h7i,
          getIReg_set_eq hleni (by unfold numIRegs; omega),
          (getIReg_set_ne hleni (by unfold numIRegs; omega) (by decide)).trans h9i, hcapr0, rfl⟩
      | succ n ih =>
        obtain ⟨hvn, hmemn, hmn, h7n, h8n, h9n, hcapn, hdenn⟩ := ih (by omega)
        set sn := (forRegCapStep 8 prodDenomInnerBodyFn)^[n] sr0
        obtain ⟨sb, hsb⟩ := eq_step prodDenomInnerBodyFn sn
        have eb := prodDenomInnerBodyFn_jet hvn hmn h7n h8n h9n hcode (by omega)
          hM (by rw [hcapn]; exact hC) (by rw [hmemn]; exact hDP) (by rw [hmemn]; exact hNz)
        rw [hsb] at eb; obtain ⟨hvb, hmemb, hirb, hdenb⟩ := eb
        have hstep_eq : istep^[n + 1] sr0 = (setIRegCap 8 (fun c => getIReg c 8 + 1) sb.1, sb.2.1, sb.2.2) := by
          change (forRegCapStep 8 prodDenomInnerBodyFn)^[n + 1] sr0 = _
          rw [forRegCapStep_iterate_succ]; change (setIRegCap 8 _ (prodDenomInnerBodyFn sn).1, _, _) = _; rw [hsb]
        rw [hstep_eq, List.range_succ (n := n), List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hlenb := hvb.1.1.2.2.2.1
        have h5b := (hirb 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hmn
        have h7b := (hirb 7 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h7n
        have h8b := (hirb 8 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h8n
        have h9b := (hirb 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h9n
        have hcapb : ctrlMemCap sb.1 = ctrlMemCap st.1 := by
          unfold ctrlMemCap; rw [h5b, h9b, show getIReg sb.1 4 = K + 1 from hvb.1.1.2.2.2.2.2.1,
            hm, h9, show getIReg st.1 4 = K + 1 from hv.1.1.2.2.2.2.2.1]
        have hcapc : ctrlMemCap (setIRegCap 8 (fun c => getIReg c 8 + 1) sb.1) = ctrlMemCap st.1 := by
          unfold ctrlMemCap setIRegCap
          rw [getIReg_set_ne hlenb (by unfold numIRegs; omega) (by decide),
              getIReg_set_ne hlenb (by unfold numIRegs; omega) (by decide),
              getIReg_set_ne hlenb (by unfold numIRegs; omega) (by decide)]
          exact hcapb
        refine ⟨memValidPres_setIRegCap (r := 8) (by decide) (by decide) (by decide) _ ctx (K + 1) B Mlen sb hvb,
          hmemb.trans hmemn,
          (getIReg_set_ne hlenb (by unfold numIRegs; omega) (by decide)).trans h5b,
          (getIReg_set_ne hlenb (by unfold numIRegs; omega) (by decide)).trans h7b, ?_,
          (getIReg_set_ne hlenb (by unfold numIRegs; omega) (by decide)).trans h9b, hcapc, by rw [hdenb, hdenn]⟩
        dsimp only [setIRegCap]
        rw [getIReg_set_eq hlenb (by unfold numIRegs; omega), h8b, hcapb, Nat.min_eq_left (by omega)]
    have hN13 : ∀ k, k = 13 →
        let sr1 := istep^[k] sr0
        ValidMemState ctx (K + 1) B Mlen sr1 ∧ sr1.2.2 = st.2.2 ∧
        getIReg sr1.1 5 = m ∧ getIReg sr1.1 7 = code ∧ getIReg sr1.1 9 = 3 ^ m ∧
        ctrlMemCap sr1.1 = ctrlMemCap st.1 ∧
        colJet ctx K colDen sr1.2.1 =
          (List.range k).foldl (fun acc' j =>
            let kIdx := 2 * m + j
            let p := (dpTbl.getD code []).getD kIdx bpOne
            let pBit := ((nzGrid.getD code []).getD kIdx (false, false)).2
            acc' * (if pBit then p.1 * p.2 else p.1)) (colJet ctx K colDen si.2.1) := by
      intro k hk
      obtain ⟨hvN, hmemN, hmN, h7N, _, h9N, hcapN, hdenN⟩ := hinner k (by omega)
      exact ⟨hvN, hmemN, hmN, h7N, h9N, hcapN, hdenN⟩
    have hfinish : ∀ (k : ℕ) (sr1 : MemState), k = 13 → istep^[k] sr0 = sr1 →
        ValidMemState ctx (K + 1) B Mlen (zeroIRegFn 8 sr1.1, sr1.2.1, sr1.2.2) ∧
        (zeroIRegFn 8 sr1.1, sr1.2.1, sr1.2.2).2.2 = st.2.2 ∧
        getIReg (zeroIRegFn 8 sr1.1) 5 = m ∧ getIReg (zeroIRegFn 8 sr1.1) 7 = code ∧
        getIReg (zeroIRegFn 8 sr1.1) 9 = 3 ^ m ∧
        ctrlMemCap (zeroIRegFn 8 sr1.1) = ctrlMemCap st.1 ∧
        colJet ctx K colDen sr1.2.1 =
          (List.range 13).foldl (fun acc' j =>
            let kIdx := 2 * m + j
            let p := (dpTbl.getD code []).getD kIdx bpOne
            let pBit := ((nzGrid.getD code []).getD kIdx (false, false)).2
            acc' * (if pBit then p.1 * p.2 else p.1)) (colJet ctx K colDen si.2.1) := by
      intro k sr1 hk hsr
      have eN := hN13 k hk
      rw [hsr] at eN; obtain ⟨hvN, hmemN, hmN, h7N, h9N, hcapN, hdenN⟩ := eN
      have hlen1 := hvN.1.1.2.2.2.1
      have hcapF : ctrlMemCap (zeroIRegFn 8 sr1.1) = ctrlMemCap st.1 := by
        unfold ctrlMemCap zeroIRegFn
        rw [getIReg_set_ne hlen1 (by unfold numIRegs; omega) (by decide),
            getIReg_set_ne hlen1 (by unfold numIRegs; omega) (by decide),
            getIReg_set_ne hlen1 (by unfold numIRegs; omega) (by decide)]
        exact hcapN
      rw [hk] at hdenN
      exact ⟨memValidPres_zeroIReg (r := 8) (by decide) (by decide) (by decide) ctx (K + 1) B Mlen sr1 hvN,
        hmemN, (getIReg_set_ne hlen1 (by unfold numIRegs; omega) (by decide)).trans hmN,
        (getIReg_set_ne hlen1 (by unfold numIRegs; omega) (by decide)).trans h7N,
        (getIReg_set_ne hlen1 (by unfold numIRegs; omega) (by decide)).trans h9N, hcapF, hdenN⟩
    have hmin13 : min 13 (ctrlMemCap si.1) = 13 := by rw [hcapi, Nat.min_eq_left h13_le]
    exact hfinish (min 13 (ctrlMemCap si.1)) (istep^[min 13 (ctrlMemCap si.1)] sr0) hmin13 rfl
  -- Outer induction over `code = 0 .. 3^m`
  set st0 : MemState := (zeroIRegFn 7 sInit.1, sInit.2.1, sInit.2.2)
  have hv0 := memValidPres_zeroIReg (r := 7) (by decide) (by decide) (by decide) ctx (K + 1) B Mlen sInit hvInit
  have hlen0 := hvInit.1.1.2.2.2.1
  have hcap0 : ctrlMemCap st0.1 = ctrlMemCap st.1 := by
    unfold ctrlMemCap st0 zeroIRegFn
    rw [getIReg_set_ne hlen0 (by unfold numIRegs; omega) (by decide),
        getIReg_set_ne hlen0 (by unfold numIRegs; omega) (by decide),
        getIReg_set_ne hlen0 (by unfold numIRegs; omega) (by decide)]
    exact hcapInit
  let ostep := forRegCapStep 7 prodDenomOuterStepFn
  have houter : ∀ n ≤ 3 ^ m,
      let sn := ostep^[n] st0
      ValidMemState ctx (K + 1) B Mlen sn ∧ sn.2.2 = st.2.2 ∧
      getIReg sn.1 5 = m ∧ getIReg sn.1 7 = n ∧ getIReg sn.1 9 = 3 ^ m ∧
      ctrlMemCap sn.1 = ctrlMemCap st.1 ∧
      colJet ctx K colDen sn.2.1 =
        (List.range n).foldl (fun acc code =>
          (List.range 13).foldl (fun acc' j =>
            let kIdx := 2 * m + j
            let p := (dpTbl.getD code []).getD kIdx bpOne
            let pBit := ((nzGrid.getD code []).getD kIdx (false, false)).2
            acc' * (if pBit then p.1 * p.2 else p.1)) acc) 1 := by
    intro n hn
    induction n with
    | zero =>
      exact ⟨hv0, rfl, (getIReg_set_ne hlen0 (by unfold numIRegs; omega) (by decide)).trans hmInit,
        getIReg_set_eq hlen0 (by unfold numIRegs; omega),
        (getIReg_set_ne hlen0 (by unfold numIRegs; omega) (by decide)).trans h9Init, hcap0, hdenInit⟩
    | succ n ih =>
      obtain ⟨hvn, hmemn, hmn, h7n, h9n, hcapn, hdenn⟩ := ih (by omega)
      set sn := (forRegCapStep 7 prodDenomOuterStepFn)^[n] st0
      obtain ⟨so, hso⟩ := eq_step prodDenomOuterStepFn sn
      have eo := hRowProd sn n (by omega) hvn hmn h7n h9n hcapn hmemn
      rw [hso] at eo; obtain ⟨hvo, hmemo, hmo, h7o, h9o, hcapo, hdeno⟩ := eo
      have hstep_eq : ostep^[n + 1] st0 = (setIRegCap 7 (fun c => getIReg c 7 + 1) so.1, so.2.1, so.2.2) := by
        change (forRegCapStep 7 prodDenomOuterStepFn)^[n + 1] st0 = _
        rw [forRegCapStep_iterate_succ]; change (setIRegCap 7 _ (prodDenomOuterStepFn sn).1, _, _) = _; rw [hso]
      rw [hstep_eq, List.range_succ (n := n), List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hleno := hvo.1.1.2.2.2.1
      have hcapo' : ctrlMemCap (setIRegCap 7 (fun c => getIReg c 7 + 1) so.1) = ctrlMemCap st.1 := by
        unfold ctrlMemCap setIRegCap
        rw [getIReg_set_ne hleno (by unfold numIRegs; omega) (by decide),
            getIReg_set_ne hleno (by unfold numIRegs; omega) (by decide),
            getIReg_set_ne hleno (by unfold numIRegs; omega) (by decide)]
        exact hcapo
      refine ⟨memValidPres_setIRegCap (r := 7) (by decide) (by decide) (by decide) _ ctx (K + 1) B Mlen so hvo,
        hmemo, (getIReg_set_ne hleno (by unfold numIRegs; omega) (by decide)).trans hmo, ?_,
        (getIReg_set_ne hleno (by unfold numIRegs; omega) (by decide)).trans h9o, hcapo', by rw [hdeno, hdenn]⟩
      dsimp only [setIRegCap]
      rw [getIReg_set_eq hleno (by unfold numIRegs; omega), h7o, hcapo, Nat.min_eq_left (by omega)]
  obtain ⟨hvN, hmemN, _, _, _, _, hdenN⟩ := houter (3 ^ m) le_rfl
  set st1 := ostep^[3 ^ m] st0
  have hres_eq : prodDenomMemFn st = (zeroIRegFn 7 st1.1, st1.2.1, st1.2.2) := by
    unfold prodDenomMemFn prodDenomLoopFn forRegCapFn; dsimp only [Function.comp_apply]
    rw [h9Init, hcapInit, Nat.min_eq_left hp3_le]
  rw [hres_eq]
  exact ⟨memValidPres_zeroIReg (r := 7) (by decide) (by decide) (by decide) ctx (K + 1) B Mlen st1 hvN,
    hmemN, hdenN⟩

/-! ### 6D. Part 5 Main Exported Theorems (`denomCommonMemoSeries_VM`) -/

/-- Complete Part 5 two-array `(ctrl, aosRows, mem)` power-series memoized DP function:
1. Phase A (`fillAxisMemFn`): computes `axisTable` (`0..2*m+7`).
2. Phase B (`fillRowMemFn`): computes all `2*(m+1)` signed row tables (`±0..±(2*m+7)`).
3. Phase C (`fillDPMemFn`): fills the `3^m × (2*m+13)` DP table via `seriesMulFn`.
4. Phase D (`prodDenomMemFn`): accumulates the exact truncated power series into `colDen = 10`. -/
def denomCommonMemoSeriesFn : MemState → MemState :=
  prodDenomMemFn ∘ fillDPMemFn ∘ fillRowMemFn ∘ fillAxisMemFn

lemma memValidPres_denomCommonMemoSeries : MemValidPres denomCommonMemoSeriesFn :=
  memValidPres_prodDenomMem.rcomp
    (memValidPres_fillDPMem.rcomp (memValidPres_fillRowMem.rcomp memValidPres_fillAxisMem))

private lemma forRegCap7_keep_5_9_cap {limFn : Ctrl → ℕ} {body : MemState → MemState}
    (hp : MemValidPres body)
    (h5 : ∀ ctx L B Mlen st, ValidMemState ctx L B Mlen st → getIReg (body st).1 5 = getIReg st.1 5)
    (h9 : ∀ ctx L B Mlen st, ValidMemState ctx L B Mlen st → getIReg (body st).1 9 = getIReg st.1 9) :
    ∀ ctx L B Mlen st, ValidMemState ctx L B Mlen st →
      getIReg (forRegCapFn 7 limFn body st).1 5 = getIReg st.1 5 ∧
      getIReg (forRegCapFn 7 limFn body st).1 9 = getIReg st.1 9 ∧
      ctrlMemCap (forRegCapFn 7 limFn body st).1 = ctrlMemCap st.1 := by
  intro ctx L B Mlen st hv
  have hv0 := memValidPres_zeroIReg (r := 7) (by decide) (by decide) (by decide) ctx L B Mlen st hv
  have hlen := hv.1.1.2.2.2.1
  have hiter : ∀ n,
      let sn := (forRegCapStep 7 body)^[n] (zeroIRegFn 7 st.1, st.2.1, st.2.2)
      ValidMemState ctx L B Mlen sn ∧
      getIReg sn.1 5 = getIReg st.1 5 ∧ getIReg sn.1 9 = getIReg st.1 9 := by
    intro n; induction n with
    | zero =>
      exact ⟨hv0, getIReg_set_ne hlen (by unfold numIRegs; omega) (by decide),
        getIReg_set_ne hlen (by unfold numIRegs; omega) (by decide)⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      set sn := (forRegCapStep 7 body)^[n] (zeroIRegFn 7 st.1, st.2.1, st.2.2)
      have hvb := hp ctx L B Mlen sn ih.1
      refine ⟨memValidPres_forRegCapStep (by decide) (by decide) (by decide) hp ctx L B Mlen sn ih.1, ?_, ?_⟩
      · exact (getIReg_set_ne hvb.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide)).trans
          ((h5 ctx L B Mlen sn ih.1).trans ih.2.1)
      · exact (getIReg_set_ne hvb.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide)).trans
          ((h9 ctx L B Mlen sn ih.1).trans ih.2.2)
  obtain ⟨hv1, h5_1, h9_1⟩ := hiter (min (limFn st.1) (ctrlMemCap st.1))
  set st1 := (forRegCapStep 7 body)^[min (limFn st.1) (ctrlMemCap st.1)] (zeroIRegFn 7 st.1, st.2.1, st.2.2)
  have hvF := memValidPres_zeroIReg (r := 7) (by decide) (by decide) (by decide) ctx L B Mlen st1 hv1
  have h5F : getIReg (zeroIRegFn 7 st1.1) 5 = getIReg st.1 5 :=
    (getIReg_set_ne hv1.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide)).trans h5_1
  have h9F : getIReg (zeroIRegFn 7 st1.1) 9 = getIReg st.1 9 :=
    (getIReg_set_ne hv1.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide)).trans h9_1
  refine ⟨h5F, h9F, ?_⟩
  unfold ctrlMemCap forRegCapFn; dsimp only
  rw [h5F, h9F, show getIReg (zeroIRegFn 7 st1.1) 4 = L from hvF.1.1.2.2.2.2.2.1,
      show getIReg st.1 4 = L from hv.1.1.2.2.2.2.2.1]

private lemma D_unit_le_mul_D_ring (ctx : RingCtx) (B : ℕ) :
    D_unit ctx B ≤ 50 * D_ring ctx * (B.size + 1) := by
  have hDr : 3 ≤ D_ring ctx := D_ring_ge_three ctx
  have h1 : D_unit ctx B ≤ 36 * D_ring ctx + 10 * (B.size + 1) := by
    unfold D_unit ctrlWidthBound rowWidthBound D_ring numIRegs numSRegs numSlots; omega
  have ha : 36 * D_ring ctx ≤ 36 * D_ring ctx * (B.size + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hb : 10 * (B.size + 1) ≤ 14 * D_ring ctx * (B.size + 1) := by
    have : 10 ≤ 14 * D_ring ctx := by omega
    exact Nat.mul_le_mul_right _ this
  linarith

private lemma D_unit_pow_le_linear (ctx : RingCtx) (B k : ℕ) :
    D_unit ctx B ^ k ≤ 4 * (50 * (2 * k + 1)) ^ k * (B + 1) * D_ring ctx ^ k := by
  have h1 : D_unit ctx B ^ k ≤ (50 * D_ring ctx * (B.size + 1)) ^ k :=
    Nat.pow_le_pow_left (D_unit_le_mul_D_ring ctx B) k
  have h2 : (50 * D_ring ctx * (B.size + 1)) ^ k =
      50 ^ k * D_ring ctx ^ k * (B.size + 1) ^ k := by
    rw [mul_pow, mul_pow]
  have h3 := size_succ_pow_le_mul_succ k B
  calc D_unit ctx B ^ k
      ≤ 50 ^ k * D_ring ctx ^ k * (B.size + 1) ^ k := by rw [← h2]; exact h1
    _ ≤ 50 ^ k * D_ring ctx ^ k * (4 * (2 * k + 1) ^ k * (B + 1)) := Nat.mul_le_mul_left _ h3
    _ = 4 * (50 * (2 * k + 1)) ^ k * (B + 1) * D_ring ctx ^ k := by rw [mul_pow]; ring

/-- **Part 5 Complexity (`denomCommonMemoSeries_spaceRuns`)**:
Single universal `StackVM.Machine` executing `denomCommonMemoSeriesFn` in:
- **Time**: `≤ C_t * (3^(m+1) * (2*(m+1) + 13))^3 * (K + 1)^4 * D_ring ctx ^ k_t`
- **Space**: `≤ C_s * (3^(m+1) * (2*(m+1) + 13)) * (K + 1) * D_ring ctx ^ k_s + max s.length u.length`
(STRICTLY LINEAR in BOTH `3^(m+1) * (2*(m+1) + 13)` AND `K + 1`!). -/
theorem denomCommonMemoSeries_spaceRuns :
    ∃ M : StackVM.Machine, ∃ C_t k_t C_s k_s : ℕ,
      ∀ (ctx : RingCtx) (m K : ℕ) (st : MemState) (s u : Word),
        let Mlen := seriesMemLen m (K + 1) (3 ^ m)
        ValidMemState ctx (K + 1) Mlen Mlen st →
        getIReg st.1 5 = m →
        getIReg st.1 9 = 3 ^ m →
        let stF := denomCommonMemoSeriesFn st
        let N := 3 ^ (m + 1) * (2 * (m + 1) + 13)
        SpaceRuns M
          (io ((encode st.1).bits ++ (arrayBits (st.2.1.map encode) ++ (arrayBits (st.2.2.map encode) ++ s))) u)
          (io ((encode stF.1).bits ++ (arrayBits (stF.2.1.map encode) ++ (arrayBits (stF.2.2.map encode) ++ s))) u)
          (C_t * N ^ 3 * (K + 1) ^ 4 * D_ring ctx ^ k_t)
          (C_s * N * (K + 1) * D_ring ctx ^ k_s + max s.length u.length) := by
  obtain ⟨MA, CA, kA, hA⟩ := fillAxisMem_spaceRuns
  obtain ⟨MB, CB, kB, hB⟩ := fillRowMem_spaceRuns
  obtain ⟨MC, CC, kC, hC⟩ := fillDPMem_spaceRuns
  obtain ⟨MD, CD, kD, hD⟩ := prodDenomMem_spaceRuns
  set kM := max (max kA kB) (max kC kD)
  set Csum := CA + CB + CC + CD + 1
  set Cdu := 4 * (50 * (2 * kM + 1)) ^ kM
  refine ⟨MA.seq (MB.seq (MC.seq MD)), 1088 * Csum * Cdu + 1, kM, 100 + 16 * Csum * Cdu, kM + 1, ?_⟩
  intro ctx m K st s u Mlen hv hm h9
  obtain ⟨stA, hstA⟩ := eq_step fillAxisMemFn st
  have hkeepA := forRegCap7_keep_5_9_cap (limFn := fun c => 2 * getIReg c 5 + 8) memValidPres_fillAxisStep
    (fun ctx' L B Ml s' hv' => memKeepIReg_fillAxisStep ctx' L B Ml s' hv' 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide))
    (fun ctx' L B Ml s' hv' => memKeepIReg_fillAxisStep ctx' L B Ml s' hv' 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide))
    ctx (K + 1) Mlen Mlen st hv
  change getIReg (fillAxisMemFn st).1 5 = _ ∧ getIReg (fillAxisMemFn st).1 9 = _ ∧ ctrlMemCap (fillAxisMemFn st).1 = _ at hkeepA
  rw [hstA] at hkeepA
  have hvA := memValidPres_fillAxisMem ctx (K + 1) Mlen Mlen st hv; rw [hstA] at hvA
  obtain ⟨stB, hstB⟩ := eq_step fillRowMemFn stA
  have hkeepB := forRegCap7_keep_5_9_cap (limFn := fun c => 2 * (getIReg c 5 + 1)) memValidPres_fillRowOuterStep
    (fun ctx' L B Ml s' hv' => forRegCap8_keep_ir (limFn := fun c => 2 * getIReg c 5 + 8) memValidPres_fillRowInnerStep memKeepIReg_fillRowInnerStep
      ctx' L B Ml s' hv' 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (fun ctx' L B Ml s' hv' => forRegCap8_keep_ir (limFn := fun c => 2 * getIReg c 5 + 8) memValidPres_fillRowInnerStep memKeepIReg_fillRowInnerStep
      ctx' L B Ml s' hv' 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    ctx (K + 1) Mlen Mlen stA hvA
  change getIReg (fillRowMemFn stA).1 5 = _ ∧ getIReg (fillRowMemFn stA).1 9 = _ ∧ ctrlMemCap (fillRowMemFn stA).1 = _ at hkeepB
  rw [hstB] at hkeepB
  have hvB := memValidPres_fillRowMem ctx (K + 1) Mlen Mlen stA hvA; rw [hstB] at hvB
  obtain ⟨stC, hstC⟩ := eq_step fillDPMemFn stB
  have hkeepC := forRegCap7_keep_5_9_cap (limFn := fun c => getIReg c 9) memValidPres_fillDPOuterStep
    (fun ctx' L B Ml s' hv' => forRegCap8_keep_ir (limFn := fun c => 2 * getIReg c 5 + 13) memValidPres_fillDPInnerStep memKeepIReg_fillDPInnerStep
      ctx' L B Ml s' hv' 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (fun ctx' L B Ml s' hv' => forRegCap8_keep_ir (limFn := fun c => 2 * getIReg c 5 + 13) memValidPres_fillDPInnerStep memKeepIReg_fillDPInnerStep
      ctx' L B Ml s' hv' 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    ctx (K + 1) Mlen Mlen stB hvB
  change getIReg (fillDPMemFn stB).1 5 = _ ∧ getIReg (fillDPMemFn stB).1 9 = _ ∧ ctrlMemCap (fillDPMemFn stB).1 = _ at hkeepC
  rw [hstC] at hkeepC
  have hvC := memValidPres_fillDPMem ctx (K + 1) Mlen Mlen stB hvB; rw [hstC] at hvC
  obtain ⟨stD, hstD⟩ := eq_step prodDenomMemFn stC
  have hrA := hA ctx (K + 1) Mlen Mlen st s u hv; rw [hstA] at hrA
  have hrB := hB ctx (K + 1) Mlen Mlen stA s u hvA; rw [hstB] at hrB
  have hrC := hC ctx (K + 1) Mlen Mlen stB s u hvB; rw [hstC] at hrC
  have hrD := hD ctx (K + 1) Mlen Mlen stC s u hvC; rw [hstD] at hrD
  have hfin : denomCommonMemoSeriesFn st = stD := by
    dsimp only [denomCommonMemoSeriesFn, Function.comp_apply]; rw [hstA, hstB, hstC, hstD]
  dsimp only; rw [hfin]
  set N := 3 ^ (m + 1) * (2 * (m + 1) + 13)
  have hN_pos : 1 ≤ N := Nat.mul_pos (Nat.one_le_pow (m + 1) 3 (by decide)) (by omega)
  have hN0_le : 3 ^ m * (2 * m + 13) ≤ N := by
    dsimp only [N]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.le_succ m)) (by omega)
  have hMlen_le : Mlen ≤ 15 * N * (K + 1) :=
    (seriesMemLen_le_linear m (K + 1) (Nat.succ_pos K)).trans
      (Nat.mul_le_mul_right (K + 1) (Nat.mul_le_mul_left 15 hN0_le))
  have hMlen_add : Mlen + 1 ≤ 16 * N * (K + 1) := by
    have hpos : 1 ≤ N * (K + 1) := Nat.mul_pos hN_pos (Nat.succ_pos K)
    have hre : 16 * N * (K + 1) = 15 * N * (K + 1) + N * (K + 1) := by ring
    omega
  have hML1_le : (Mlen + (K + 1) + 1) ^ 1 ≤ 17 * N * (K + 1) := by
    rw [pow_one]
    have hK : K + 1 ≤ N * (K + 1) := Nat.le_mul_of_pos_left _ hN_pos
    have hpos : 1 ≤ N * (K + 1) := Nat.mul_pos hN_pos (Nat.succ_pos K)
    have hre : 17 * N * (K + 1) = 15 * N * (K + 1) + N * (K + 1) + N * (K + 1) := by ring
    omega
  have hL2_le : (K + 1 + 1) ^ 2 ≤ 4 * (K + 1) ^ 2 := by
    have : (K + 1 + 1) ^ 2 = (K + 1) ^ 2 + 2 * (K + 1) + 1 := by ring
    have h1 : 1 ≤ (K + 1) ^ 2 := Nat.one_le_pow 2 (K + 1) (Nat.succ_pos K)
    have h2 : K + 1 ≤ (K + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos K)
    omega
  have hDge : 1 ≤ D_unit ctx Mlen := by have := D_unit_ge_two ctx Mlen; omega
  have hDU_kM : D_unit ctx Mlen ^ kM ≤ 16 * Cdu * N * (K + 1) * D_ring ctx ^ kM := by
    calc D_unit ctx Mlen ^ kM
        ≤ Cdu * (Mlen + 1) * D_ring ctx ^ kM := D_unit_pow_le_linear ctx Mlen kM
      _ ≤ Cdu * (16 * N * (K + 1)) * D_ring ctx ^ kM :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left Cdu hMlen_add)
      _ = 16 * Cdu * N * (K + 1) * D_ring ctx ^ kM := by ring
  have hkA_le : D_unit ctx Mlen ^ kA ≤ D_unit ctx Mlen ^ kM :=
    Nat.pow_le_pow_right hDge ((le_max_left kA kB).trans (le_max_left _ _))
  have hkB_le : D_unit ctx Mlen ^ kB ≤ D_unit ctx Mlen ^ kM :=
    Nat.pow_le_pow_right hDge ((le_max_right kA kB).trans (le_max_left _ _))
  have hkC_le : D_unit ctx Mlen ^ kC ≤ D_unit ctx Mlen ^ kM :=
    Nat.pow_le_pow_right hDge ((le_max_left kC kD).trans (le_max_right _ _))
  have hkD_le : D_unit ctx Mlen ^ kD ≤ D_unit ctx Mlen ^ kM :=
    Nat.pow_le_pow_right hDge ((le_max_right kC kD).trans (le_max_right _ _))
  have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ']
  have hloopA : min (2 * getIReg st.1 5 + 8) (ctrlMemCap st.1) + 1 ≤ N := by
    have hle : min (2 * getIReg st.1 5 + 8) (ctrlMemCap st.1) + 1 ≤ 2 * (m + 1) + 13 := by rw [hm]; omega
    exact hle.trans (Nat.le_mul_of_pos_left _ (Nat.one_le_pow (m + 1) 3 (by decide)))
  have hloopB : (min (2 * (getIReg stA.1 5 + 1)) (ctrlMemCap stA.1) + 1) *
      (min (2 * getIReg stA.1 5 + 8) (ctrlMemCap stA.1) + 1) ≤ N := by
    have h5A : getIReg stA.1 5 = m := hkeepA.1.trans hm
    have ha : min (2 * (getIReg stA.1 5 + 1)) (ctrlMemCap stA.1) + 1 ≤ 3 ^ (m + 1) := by
      have hm3 := succ_le_three_pow m
      rw [h5A]; omega
    have hb : min (2 * getIReg stA.1 5 + 8) (ctrlMemCap stA.1) + 1 ≤ 2 * (m + 1) + 13 := by
      rw [h5A]; omega
    exact Nat.mul_le_mul ha hb
  have hloopC : (min (getIReg stB.1 9) (ctrlMemCap stB.1) + 1) *
      (min (2 * getIReg stB.1 5 + 13) (ctrlMemCap stB.1) + 1) ≤ N := by
    have h5B : getIReg stB.1 5 = m := hkeepB.1.trans (hkeepA.1.trans hm)
    have h9B : getIReg stB.1 9 = 3 ^ m := hkeepB.2.1.trans (hkeepA.2.1.trans h9)
    have ha : min (getIReg stB.1 9) (ctrlMemCap stB.1) + 1 ≤ 3 ^ (m + 1) := by
      have h1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
      rw [h9B]; omega
    have hb : min (2 * getIReg stB.1 5 + 13) (ctrlMemCap stB.1) + 1 ≤ 2 * (m + 1) + 13 := by
      rw [h5B]; omega
    exact Nat.mul_le_mul ha hb
  have hloopD : min (getIReg stC.1 9) (ctrlMemCap stC.1) + 1 ≤ N := by
    have h9C : getIReg stC.1 9 = 3 ^ m := hkeepC.2.1.trans (hkeepB.2.1.trans (hkeepA.2.1.trans h9))
    have h1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
    have ha : min (getIReg stC.1 9) (ctrlMemCap stC.1) + 1 ≤ 3 ^ (m + 1) := by rw [h9C]; omega
    exact ha.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hcoreT : N * (Mlen + (K + 1) + 1) ^ 1 * (K + 1 + 1) ^ 2 * D_unit ctx Mlen ^ kM ≤
      1088 * Cdu * N ^ 3 * (K + 1) ^ 4 * D_ring ctx ^ kM := by
    calc N * (Mlen + (K + 1) + 1) ^ 1 * (K + 1 + 1) ^ 2 * D_unit ctx Mlen ^ kM
        ≤ N * (17 * N * (K + 1)) * (4 * (K + 1) ^ 2) * (16 * Cdu * N * (K + 1) * D_ring ctx ^ kM) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left N hML1_le) hL2_le) hDU_kM
      _ = 1088 * Cdu * N ^ 3 * (K + 1) ^ 4 * D_ring ctx ^ kM := by ring
  have htime_phase : ∀ (Ci loop ki : ℕ), loop ≤ N → D_unit ctx Mlen ^ ki ≤ D_unit ctx Mlen ^ kM →
      Ci * loop * (Mlen + (K + 1) + 1) ^ 1 * (K + 1 + 1) ^ 2 * D_unit ctx Mlen ^ ki ≤
        Ci * (1088 * Cdu * N ^ 3 * (K + 1) ^ 4 * D_ring ctx ^ kM) := fun Ci loop ki hlp hki => by
    have ha : Ci * loop * (Mlen + (K + 1) + 1) ^ 1 * (K + 1 + 1) ^ 2 * D_unit ctx Mlen ^ ki =
        Ci * (loop * (Mlen + (K + 1) + 1) ^ 1 * (K + 1 + 1) ^ 2 * D_unit ctx Mlen ^ ki) := by ring
    rw [ha]
    refine Nat.mul_le_mul_left Ci ?_
    exact (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlp)) hki).trans hcoreT
  have hDr_ge : 3 ≤ D_ring ctx := D_ring_ge_three ctx
  have hDr_pow : D_ring ctx ^ kM ≤ D_ring ctx ^ (kM + 1) := by
    rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hDr_1 : D_ring ctx ≤ D_ring ctx ^ (kM + 1) := by
    have : D_ring ctx ^ 1 ≤ D_ring ctx ^ (kM + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using this
  have hArrW : arrayWidthBound ctx (K + 1) ≤ 55 * N * (K + 1) * D_ring ctx ^ (kM + 1) := by
    have h1 : arrayWidthBound ctx (K + 1) ≤ 55 * (K + 1) * D_ring ctx := by
      have hrw : 2 * rowWidthBound ctx + 1 ≤ 54 * D_ring ctx := by
        unfold rowWidthBound D_ring numSlots; omega
      have hmul : (K + 1) * (2 * rowWidthBound ctx + 1) ≤ (K + 1) * (54 * D_ring ctx) :=
        Nat.mul_le_mul_left _ hrw
      have h1le : 1 ≤ (K + 1) * D_ring ctx := Nat.mul_pos (Nat.succ_pos K) (by omega)
      have hre : 55 * (K + 1) * D_ring ctx = (K + 1) * (54 * D_ring ctx) + (K + 1) * D_ring ctx := by ring
      unfold arrayWidthBound; omega
    have h2 : 55 * (K + 1) * D_ring ctx ≤ 55 * N * (K + 1) * D_ring ctx ^ (kM + 1) := by
      have ha : 55 * (K + 1) ≤ 55 * N * (K + 1) := by
        calc 55 * (K + 1) ≤ 55 * (K + 1) * N := Nat.le_mul_of_pos_right _ hN_pos
          _ = 55 * N * (K + 1) := by ring
      exact Nat.mul_le_mul ha hDr_1
    exact h1.trans h2
  have hMemW : memWidthBound ctx Mlen ≤ 45 * N * (K + 1) * D_ring ctx ^ (kM + 1) := by
    have h1 : memWidthBound ctx Mlen ≤ 3 * Mlen * D_ring ctx := by
      have hMpos : 1 ≤ Mlen := by
        have h3p1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
        have : 1 ≤ 2 * 3 ^ m * (2 * m + 13) := Nat.mul_pos (by omega) (by omega)
        unfold Mlen seriesMemLen seriesNzBase; omega
      have h2e : 2 * elemWidthBound ctx + 1 ≤ 2 * D_ring ctx := by unfold D_ring; omega
      have hmul : Mlen * (2 * elemWidthBound ctx + 1) ≤ Mlen * (2 * D_ring ctx) :=
        Nat.mul_le_mul_left _ h2e
      have h1le : 1 ≤ Mlen * D_ring ctx := Nat.mul_pos hMpos (by omega)
      have hre : 3 * Mlen * D_ring ctx = Mlen * (2 * D_ring ctx) + Mlen * D_ring ctx := by ring
      unfold memWidthBound; omega
    have h2 : 3 * Mlen * D_ring ctx ≤ 45 * N * (K + 1) * D_ring ctx ^ (kM + 1) := by
      calc 3 * Mlen * D_ring ctx
          ≤ 3 * (15 * N * (K + 1)) * D_ring ctx ^ (kM + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 3 hMlen_le) hDr_1
        _ = 45 * N * (K + 1) * D_ring ctx ^ (kM + 1) := by ring
    exact h1.trans h2
  have hSpace_phase : ∀ (Ci ki : ℕ), Ci ≤ Csum → D_unit ctx Mlen ^ ki ≤ D_unit ctx Mlen ^ kM →
      arrayWidthBound ctx (K + 1) + memWidthBound ctx Mlen + max s.length u.length +
        Ci * D_unit ctx Mlen ^ ki ≤
      (100 + 16 * Csum * Cdu) * N * (K + 1) * D_ring ctx ^ (kM + 1) + max s.length u.length := fun Ci ki hCi hki => by
    have h3 : Ci * D_unit ctx Mlen ^ ki ≤ 16 * Csum * Cdu * N * (K + 1) * D_ring ctx ^ (kM + 1) := by
      calc Ci * D_unit ctx Mlen ^ ki
          ≤ Csum * (16 * Cdu * N * (K + 1) * D_ring ctx ^ kM) := Nat.mul_le_mul hCi (hki.trans hDU_kM)
        _ ≤ Csum * (16 * Cdu * N * (K + 1) * D_ring ctx ^ (kM + 1)) :=
            Nat.mul_le_mul_left Csum (Nat.mul_le_mul_left _ hDr_pow)
        _ = 16 * Csum * Cdu * N * (K + 1) * D_ring ctx ^ (kM + 1) := by ring
    have hre : (100 + 16 * Csum * Cdu) * N * (K + 1) * D_ring ctx ^ (kM + 1) =
        55 * N * (K + 1) * D_ring ctx ^ (kM + 1) + 45 * N * (K + 1) * D_ring ctx ^ (kM + 1) +
        16 * Csum * Cdu * N * (K + 1) * D_ring ctx ^ (kM + 1) := by ring
    omega
  refine (seq_space hrA (seq_space hrB (seq_space hrC hrD))).mono ?_ ?_
  · have htA := htime_phase CA _ kA hloopA hkA_le
    have htB := htime_phase CB _ kB (by
      simpa only [mul_assoc] using hloopB) hkB_le
    have htC := htime_phase CC _ kC (by
      simpa only [mul_assoc] using hloopC) hkC_le
    have htD := htime_phase CD _ kD hloopD hkD_le
    have hB_re : CB * (min (2 * (getIReg stA.1 5 + 1)) (ctrlMemCap stA.1) + 1) *
        (min (2 * getIReg stA.1 5 + 8) (ctrlMemCap stA.1) + 1) *
        (Mlen + (K + 1) + 1) ^ 1 * (K + 1 + 1) ^ 2 * D_unit ctx Mlen ^ kB =
      CB * ((min (2 * (getIReg stA.1 5 + 1)) (ctrlMemCap stA.1) + 1) *
        (min (2 * getIReg stA.1 5 + 8) (ctrlMemCap stA.1) + 1)) *
        (Mlen + (K + 1) + 1) ^ 1 * (K + 1 + 1) ^ 2 * D_unit ctx Mlen ^ kB := by ring
    have hC_re : CC * (min (getIReg stB.1 9) (ctrlMemCap stB.1) + 1) *
        (min (2 * getIReg stB.1 5 + 13) (ctrlMemCap stB.1) + 1) *
        (Mlen + (K + 1) + 1) ^ 1 * (K + 1 + 1) ^ 2 * D_unit ctx Mlen ^ kC =
      CC * ((min (getIReg stB.1 9) (ctrlMemCap stB.1) + 1) *
        (min (2 * getIReg stB.1 5 + 13) (ctrlMemCap stB.1) + 1)) *
        (Mlen + (K + 1) + 1) ^ 1 * (K + 1 + 1) ^ 2 * D_unit ctx Mlen ^ kC := by ring
    rw [hB_re, hC_re]
    have hsum : (CA + CB + CC + CD) * (1088 * Cdu * N ^ 3 * (K + 1) ^ 4 * D_ring ctx ^ kM) ≤
        (1088 * Csum * Cdu + 1) * N ^ 3 * (K + 1) ^ 4 * D_ring ctx ^ kM := by
      have h1 : (CA + CB + CC + CD) * (1088 * Cdu * N ^ 3 * (K + 1) ^ 4 * D_ring ctx ^ kM) ≤
          Csum * (1088 * Cdu * N ^ 3 * (K + 1) ^ 4 * D_ring ctx ^ kM) :=
        Nat.mul_le_mul_right _ (by dsimp only [Csum]; omega)
      have h2 : Csum * (1088 * Cdu * N ^ 3 * (K + 1) ^ 4 * D_ring ctx ^ kM) =
          (1088 * Csum * Cdu) * N ^ 3 * (K + 1) ^ 4 * D_ring ctx ^ kM := by ring
      have h3 : (1088 * Csum * Cdu) * N ^ 3 * (K + 1) ^ 4 * D_ring ctx ^ kM ≤
          (1088 * Csum * Cdu + 1) * N ^ 3 * (K + 1) ^ 4 * D_ring ctx ^ kM :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _)))
      exact h1.trans (h2 ▸ h3)
    have hdist : CA * (1088 * Cdu * N ^ 3 * (K + 1) ^ 4 * D_ring ctx ^ kM) +
        (CB * (1088 * Cdu * N ^ 3 * (K + 1) ^ 4 * D_ring ctx ^ kM) +
        (CC * (1088 * Cdu * N ^ 3 * (K + 1) ^ 4 * D_ring ctx ^ kM) +
         CD * (1088 * Cdu * N ^ 3 * (K + 1) ^ 4 * D_ring ctx ^ kM))) =
        (CA + CB + CC + CD) * (1088 * Cdu * N ^ 3 * (K + 1) ^ 4 * D_ring ctx ^ kM) := by ring
    omega
  · have hsA := hSpace_phase CA kA (by dsimp only [Csum]; omega) hkA_le
    have hsB := hSpace_phase CB kB (by dsimp only [Csum]; omega) hkB_le
    have hsC := hSpace_phase CC kC (by dsimp only [Csum]; omega) hkC_le
    have hsD := hSpace_phase CD kD (by dsimp only [Csum]; omega) hkD_le
    omega

/-- **Part 5 Exact Algebraic Agreement (`denomCommonMemoSeries_agrees`)**:
Evaluating column `colDen = 10` of `denomCommonMemoSeriesFn st` in `JetR ctx K` agrees EXACTLY
with `ECIdentity.Uniqueness.cut (AdjoinRoot (ctxPoly ctx.1 ctx.2)) K (ExplicitDenom.denomCommon rdPS 0 (List.finRange (m + 1)) nz)`! -/
theorem denomCommonMemoSeries_agrees {ctx : RingCtx} {m K : ℕ} {st : MemState}
    {rdPS : RingData (Fin (m + 1)) (PowerSeries (AdjoinRoot (ctxPoly ctx.1 ctx.2)))}
    {nz : (Fin (m + 1) → ℤ) → Bool} {nzGrid : List (List (Bool × Bool))}
    (hv : ValidMemState ctx (K + 1) (seriesMemLen m (K + 1) (3 ^ m)) (seriesMemLen m (K + 1) (3 ^ m)) st)
    (hdeg : 0 < ctx.2.length)
    (hm : getIReg st.1 5 = m) (h9 : getIReg st.1 9 = 3 ^ m)
    (hRD : MemHasRingData ctx m K st.2.2
      (rdPS.map (ECIdentity.Uniqueness.cut (AdjoinRoot (ctxPoly ctx.1 ctx.2)) K)))
    (hNz : MemHasNzGrid ctx m K (3 ^ m) st.2.2 nzGrid)
    (hNzM : NzGridMatches m nz nzGrid) :
    colJet ctx K colDen (denomCommonMemoSeriesFn st).2.1 =
      ECIdentity.Uniqueness.cut (AdjoinRoot (ctxPoly ctx.1 ctx.2)) K
        (ExplicitDenom.denomCommon rdPS 0 (List.finRange (m + 1)) nz) := by
  set Mlen := seriesMemLen m (K + 1) (3 ^ m)
  set rdJet := rdPS.map (ECIdentity.Uniqueness.cut (AdjoinRoot (ctxPoly ctx.1 ctx.2)) K)
  have hcap0 : ctrlMemCap st.1 = Mlen := by
    unfold ctrlMemCap Mlen
    rw [hm, h9, show getIReg st.1 4 = K + 1 from hv.1.1.2.2.2.2.2.1]
  have hOffR_le : seriesOffRow m ≤ seriesOffDP m := by unfold seriesOffDP; omega
  have hOffD_le : seriesOffDP m ≤ seriesNumSlots m (3 ^ m) := by unfold seriesNumSlots; omega
  have hNS_le : seriesNumSlots m (3 ^ m) * (K + 1) ≤ Mlen := by
    unfold Mlen seriesMemLen seriesNzBase; omega
  have hOffRM : seriesOffRow m * (K + 1) ≤ Mlen :=
    (Nat.mul_le_mul_right (K + 1) (hOffR_le.trans hOffD_le)).trans hNS_le
  have hOffDM : seriesOffDP m * (K + 1) ≤ Mlen :=
    (Nat.mul_le_mul_right (K + 1) hOffD_le).trans hNS_le
  -- Phase A
  obtain ⟨stA, hstA⟩ := eq_step fillAxisMemFn st
  have eA := fillAxisMem_jet hv hdeg hm hOffRM (by rw [hcap0]; exact hOffRM) hRD
  rw [hstA] at eA; obtain ⟨hvA, hmA, h9A, hcapA, hRDA, hAxA, hpresA⟩ := eA
  have hNzA : MemHasNzGrid ctx m K (3 ^ m) stA.2.2 nzGrid :=
    memHasNzGrid_preserved hNz le_rfl fun idx hidx hge =>
      hpresA idx hidx ((Nat.mul_le_mul_right (K + 1) (hOffR_le.trans hOffD_le)).trans hge)
  -- Phase B
  obtain ⟨stB, hstB⟩ := eq_step fillRowMemFn stA
  have eB := fillRowMem_jet hvA hdeg hmA hOffDM (by rw [hcapA, hcap0]; exact hOffDM) hRDA
    (fun k hk => (hAxA k hk).trans ((bpAxisTable_spec rdJet (2 * m + 7)).2 k hk))
  rw [hstB] at eB; obtain ⟨hvB, hmB, h9B, hcapB, hRDB, hAxB, hRowB, hpresB⟩ := eB
  have hNzB : MemHasNzGrid ctx m K (3 ^ m) stB.2.2 nzGrid :=
    memHasNzGrid_preserved hNzA le_rfl fun idx hidx hge =>
      hpresB idx hidx ((Nat.mul_le_mul_right (K + 1) hOffD_le).trans hge)
  -- Phase C
  obtain ⟨stC, hstC⟩ := eq_step fillDPMemFn stB
  have eC := fillDPMem_jet hvB hdeg hmB (h9B.trans (h9A.trans h9)) le_rfl (by rw [hcapB, hcapA, hcap0])
    hRDB hAxB hRowB hNzB
  rw [hstC] at eC; obtain ⟨hvC, hmC, h9C, hcapC, hDPC, hNzC⟩ := eC
  -- Phase D
  obtain ⟨stD, hstD⟩ := eq_step prodDenomMemFn stC
  have eD := prodDenomMem_jet hvC hdeg hmC h9C le_rfl (by rw [hcapC, hcapB, hcapA, hcap0]) hDPC hNzC
  rw [hstD] at eD; obtain ⟨_, _, hdenD⟩ := eD
  have hfin : denomCommonMemoSeriesFn st = stD := by
    dsimp only [denomCommonMemoSeriesFn, Function.comp_apply]; rw [hstA, hstB, hstC, hstD]
  rw [hfin, hdenD, denomCommonFromListTable_eq rdJet hNzM, ← ExplicitDenom.denomCommon_map]

/-- **Part 5 Combined Specification (`denomCommonMemoSeries_VM_spec`)**:
Single universal `StackVM.Machine` evaluating `CurveNetBridgePT.denomCommonMemo` over
truncated power series `TruncSeries K` via `seriesMulFn`, storing the `3^m * (2*m + 13)` DP table
of `BddPair (List RingElem)` in `mem`, with:
- **Time**: `≤ C_t * (3^(m+1) * (2*(m+1) + 13))^3 * (K + 1)^4 * D_ring ctx ^ k_t`
- **Space**: `≤ C_s * (3^(m+1) * (2*(m+1) + 13)) * (K + 1) * D_ring ctx ^ k_s + max s.length u.length`
  (STRICTLY LINEAR in BOTH `3^(m+1) * (2*(m+1) + 13)` and `K + 1`!)
- **Exact Agreement**: `colJet ctx K colDen stF.2.1 = cut R K (ExplicitDenom.denomCommon rdPS 0 (List.finRange (m + 1)) nz)`
  via `CurveNetBridgePT.denomCommonMemo_eq` and `ExplicitDenom.denomCommon_map`. -/
theorem denomCommonMemoSeries_VM_spec :
    ∃ M : StackVM.Machine, ∃ C_t k_t C_s k_s : ℕ,
      (∀ (ctx : RingCtx) (m K : ℕ) (st : MemState) (s u : Word),
        let Mlen := seriesMemLen m (K + 1) (3 ^ m)
        ValidMemState ctx (K + 1) Mlen Mlen st →
        getIReg st.1 5 = m →
        getIReg st.1 9 = 3 ^ m →
        let stF := denomCommonMemoSeriesFn st
        let N := 3 ^ (m + 1) * (2 * (m + 1) + 13)
        SpaceRuns M
          (io ((encode st.1).bits ++ (arrayBits (st.2.1.map encode) ++ (arrayBits (st.2.2.map encode) ++ s))) u)
          (io ((encode stF.1).bits ++ (arrayBits (stF.2.1.map encode) ++ (arrayBits (stF.2.2.map encode) ++ s))) u)
          (C_t * N ^ 3 * (K + 1) ^ 4 * D_ring ctx ^ k_t)
          (C_s * N * (K + 1) * D_ring ctx ^ k_s + max s.length u.length)) ∧
      (∀ (ctx : RingCtx) (m K : ℕ) (st : MemState)
         (rdPS : RingData (Fin (m + 1)) (PowerSeries (AdjoinRoot (ctxPoly ctx.1 ctx.2))))
         (nz : (Fin (m + 1) → ℤ) → Bool) (nzGrid : List (List (Bool × Bool))),
        ValidMemState ctx (K + 1) (seriesMemLen m (K + 1) (3 ^ m)) (seriesMemLen m (K + 1) (3 ^ m)) st →
        0 < ctx.2.length →
        getIReg st.1 5 = m →
        getIReg st.1 9 = 3 ^ m →
        MemHasRingData ctx m K st.2.2
          (rdPS.map (ECIdentity.Uniqueness.cut (AdjoinRoot (ctxPoly ctx.1 ctx.2)) K)) →
        MemHasNzGrid ctx m K (3 ^ m) st.2.2 nzGrid →
        NzGridMatches m nz nzGrid →
        colJet ctx K colDen (denomCommonMemoSeriesFn st).2.1 =
          ECIdentity.Uniqueness.cut (AdjoinRoot (ctxPoly ctx.1 ctx.2)) K
            (ExplicitDenom.denomCommon rdPS 0 (List.finRange (m + 1)) nz)) := by
  obtain ⟨M, C_t, k_t, C_s, k_s, hM⟩ := denomCommonMemoSeries_spaceRuns
  exact ⟨M, C_t, k_t, C_s, k_s, hM, fun ctx m K st rdPS nz nzGrid hv hdeg hm h9 hRD hNz hNzM =>
    denomCommonMemoSeries_agrees hv hdeg hm h9 hRD hNz hNzM⟩

end DenomMemoSeriesVM

end Sqrt12.DenomMemoVM

#print axioms Sqrt12.DenomMemoVM.realizes_seriesBinPow
#print axioms Sqrt12.DenomMemoVM.realizes_eulerCubeProd
#print axioms Sqrt12.DenomMemoVM.denomCommonMemoK_VM_spec
#print axioms Sqrt12.DenomMemoVM.denomCommonMemoSeries_VM_spec
