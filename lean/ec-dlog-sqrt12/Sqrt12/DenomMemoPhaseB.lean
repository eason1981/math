import Sqrt12.DenomMemoDP

namespace Sqrt12.DenomMemoVM

open scoped BigOperators Polynomial
open ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT ECSolve.TraceCRT.BinaryPT.StackVM
open ECSolve.TraceCRT.BinaryPT.SingleTape
open Sqrt12.TwoZoneTape Sqrt12.TwoZoneDSL Sqrt12.PTKit Sqrt12.PadicLift Sqrt12.SeriesOps
open Sqrt12.ArrayScanVM Sqrt12.OuterArrayVM
open Sqrt12.ExplicitDenom Sqrt12.CurveNetBridgePT

section DenomMemoSeriesVM

/-! #### Reusable Polynomial-Time Slot Address Builders (`P_slot*`) -/

lemma P_slotAxis {f : Ctrl → ℕ} (hf : P (fun c : Ctrl => encode c) f) :
    P (fun c : Ctrl => encode c) (fun c => slotAxis (getIReg c 5) (f c)) := by
  have h5 := P_getIReg P_self 5
  have hOff : P (fun c : Ctrl => encode c) (fun c => seriesOffAxis (getIReg c 5)) :=
    ((P.const _ 2).nmul h5).nadd (P.const _ 5)
  exact hOff.nadd ((P.const _ 2).nmul hf)

lemma P_slotRow {idxFn : Ctrl → ℕ} {posFn : Ctrl → Bool} {rkFn : Ctrl → ℕ}
    (hi : P (fun c : Ctrl => encode c) idxFn)
    (hp : P (fun c : Ctrl => encode c) posFn)
    (hr : P (fun c : Ctrl => encode c) rkFn) :
    P (fun c : Ctrl => encode c) (fun c => slotRow (getIReg c 5) (idxFn c) (posFn c) (rkFn c)) := by
  have h5 := P_getIReg P_self 5
  have hOffA : P (fun c : Ctrl => encode c) (fun c => seriesOffAxis (getIReg c 5)) :=
    ((P.const _ 2).nmul h5).nadd (P.const _ 5)
  have hOffR : P (fun c : Ctrl => encode c) (fun c => seriesOffRow (getIReg c 5)) :=
    hOffA.nadd ((P.const _ 2).nmul (((P.const _ 2).nmul h5).nadd (P.const _ 8)))
  have hBit : P (fun c : Ctrl => encode c) (fun c => if posFn c then (1 : ℕ) else 0) :=
    ((hp.eq (P.const _ true)).ite (P.const _ 1) (P.const _ 0)).congr fun c => by cases posFn c <;> simp
  have hRowIdx := ((P.const _ 2).nmul hi).nadd hBit
  have hRowLen := ((P.const _ 4).nmul h5).nadd (P.const _ 15)
  exact hOffR.nadd ((P.const _ 2).nmul ((hRowIdx.nmul hRowLen).nadd hr))

lemma P_slotDP {codeFn kIdxFn : Ctrl → ℕ}
    (hc : P (fun c : Ctrl => encode c) codeFn)
    (hk : P (fun c : Ctrl => encode c) kIdxFn) :
    P (fun c : Ctrl => encode c) (fun c => slotDP (getIReg c 5) (codeFn c) (kIdxFn c)) := by
  have h5 := P_getIReg P_self 5
  have hOffA : P (fun c : Ctrl => encode c) (fun c => seriesOffAxis (getIReg c 5)) :=
    ((P.const _ 2).nmul h5).nadd (P.const _ 5)
  have hOffR : P (fun c : Ctrl => encode c) (fun c => seriesOffRow (getIReg c 5)) :=
    hOffA.nadd ((P.const _ 2).nmul (((P.const _ 2).nmul h5).nadd (P.const _ 8)))
  have hOffD : P (fun c : Ctrl => encode c) (fun c => seriesOffDP (getIReg c 5)) :=
    hOffR.nadd ((((P.const _ 2).nmul (h5.nadd (P.const _ 1))).nmul (P.const _ 2)).nmul
      (((P.const _ 4).nmul h5).nadd (P.const _ 15)))
  have hSpan := ((P.const _ 2).nmul h5).nadd (P.const _ 13)
  exact hOffD.nadd ((P.const _ 2).nmul ((hc.nmul hSpan).nadd hk))

lemma P_idxNzT {codeFn kIdxFn : Ctrl → ℕ}
    (hc : P (fun c : Ctrl => encode c) codeFn)
    (hk : P (fun c : Ctrl => encode c) kIdxFn) :
    P (fun c : Ctrl => encode c)
      (fun c => idxNzT (getIReg c 5) (getIReg c 4) (getIReg c 9) (codeFn c) (kIdxFn c)) := by
  have h5 := P_getIReg P_self 5
  have h4 := P_getIReg P_self 4
  have h9 := P_getIReg P_self 9
  have hOffA : P (fun c : Ctrl => encode c) (fun c => seriesOffAxis (getIReg c 5)) :=
    ((P.const _ 2).nmul h5).nadd (P.const _ 5)
  have hOffR : P (fun c : Ctrl => encode c) (fun c => seriesOffRow (getIReg c 5)) :=
    hOffA.nadd ((P.const _ 2).nmul (((P.const _ 2).nmul h5).nadd (P.const _ 8)))
  have hOffD : P (fun c : Ctrl => encode c) (fun c => seriesOffDP (getIReg c 5)) :=
    hOffR.nadd ((((P.const _ 2).nmul (h5.nadd (P.const _ 1))).nmul (P.const _ 2)).nmul
      (((P.const _ 4).nmul h5).nadd (P.const _ 15)))
  have hSpan := ((P.const _ 2).nmul h5).nadd (P.const _ 13)
  have hNum : P (fun c : Ctrl => encode c) (fun c => seriesNumSlots (getIReg c 5) (getIReg c 9)) :=
    hOffD.nadd (((P.const _ 2).nmul h9).nmul hSpan)
  have hBase : P (fun c : Ctrl => encode c) (fun c => seriesNzBase (getIReg c 5) (getIReg c 4) (getIReg c 9)) :=
    hNum.nmul h4
  exact hBase.nadd ((P.const _ 2).nmul ((hc.nmul hSpan).nadd hk))

lemma P_idxNzP {codeFn kIdxFn : Ctrl → ℕ}
    (hc : P (fun c : Ctrl => encode c) codeFn)
    (hk : P (fun c : Ctrl => encode c) kIdxFn) :
    P (fun c : Ctrl => encode c)
      (fun c => idxNzP (getIReg c 5) (getIReg c 4) (getIReg c 9) (codeFn c) (kIdxFn c)) :=
  (P_idxNzT hc hk).nadd (P.const _ 1)

/-! #### Phase B: Signed Row Tables (`fillRowMemFn`) -/

private def rowIdxCtrl (c : Ctrl) : ℕ := getIReg c 7 / 2
private def rowPosCtrl (c : Ctrl) : Bool := decide (getIReg c 7 % 2 = 1)
private def rowKmaxCtrl (c : Ctrl) : ℕ := 2 * getIReg c 5 + 7

/-- Positive-half body for `d = getIReg c 8`: computes `bpRowStep ... (+d)` into `pAcc1`. -/
def fillRowPosBodyFn : MemState → MemState :=
  fun st =>
    if decide (getIReg st.1 8 ≤ 2) then
      (bpCopyAoSFn pAcc1 pTmp1 ∘
        bpSignedRowBaseMemFn rowIdxCtrl rowPosCtrl (fun c => 2 + getIReg c 8)) st
    else
      bpPairStepCoreMemFn
        (fun c => slotRow (getIReg c 5) (rowIdxCtrl c) (rowPosCtrl c) (rowKmaxCtrl c + getIReg c 8 / 2))
        (fun c => slotRow (getIReg c 5) (rowIdxCtrl c) (rowPosCtrl c) (rowKmaxCtrl c + getIReg c 8 / 2 + 1))
        (fun c => slotRow (getIReg c 5) (rowIdxCtrl c) (rowPosCtrl c) (rowKmaxCtrl c + getIReg c 8 / 2 - 1))
        (fun c => slotAxis (getIReg c 5) (getIReg c 8 - getIReg c 8 / 2))
        (fun c => slotAxis (getIReg c 5) (getIReg c 8 - getIReg c 8 / 2 + 1))
        (fun c => slotAxis (getIReg c 5) (getIReg c 8 - getIReg c 8 / 2 - 1))
        false
        (bpSignedRowBaseMemFn rowIdxCtrl rowPosCtrl
          (fun c => if getIReg c 8 % 2 = 0 then 2 else 1))
        st

/-- Negative-half body for `d = getIReg c 8`: computes `bpRowStep ... (-d)` into `pAcc1`. -/
def fillRowNegBodyFn : MemState → MemState :=
  fun st =>
    if decide (getIReg st.1 8 ≤ 2) then
      (bpCopyAoSFn pAcc1 pTmp1 ∘
        bpSignedRowBaseMemFn rowIdxCtrl rowPosCtrl (fun c => 2 - getIReg c 8)) st
    else
      bpPairStepCoreMemFn
        (fun c => slotRow (getIReg c 5) (rowIdxCtrl c) (rowPosCtrl c) (rowKmaxCtrl c - getIReg c 8 / 2))
        (fun c => slotRow (getIReg c 5) (rowIdxCtrl c) (rowPosCtrl c) (rowKmaxCtrl c - getIReg c 8 / 2 + 1))
        (fun c => slotRow (getIReg c 5) (rowIdxCtrl c) (rowPosCtrl c) (rowKmaxCtrl c - getIReg c 8 / 2 - 1))
        (fun c => slotAxis (getIReg c 5) (getIReg c 8 - getIReg c 8 / 2))
        (fun c => slotAxis (getIReg c 5) (getIReg c 8 - getIReg c 8 / 2 - 1))
        (fun c => slotAxis (getIReg c 5) (getIReg c 8 - getIReg c 8 / 2 + 1))
        true
        (bpSignedRowBaseMemFn rowIdxCtrl rowPosCtrl (fun c => 2 + getIReg c 8 % 2))
        st

/-- Phase B inner step (`d = getIReg c 8`): computes and stores both `+d` and `-d`. -/
def fillRowInnerStepFn : MemState → MemState :=
  storePairCtrl pAcc1 (fun c => slotRow (getIReg c 5) (rowIdxCtrl c) (rowPosCtrl c) (rowKmaxCtrl c - getIReg c 8)) ∘
  fillRowNegBodyFn ∘
  storePairCtrl pAcc1 (fun c => slotRow (getIReg c 5) (rowIdxCtrl c) (rowPosCtrl c) (rowKmaxCtrl c + getIReg c 8)) ∘
  fillRowPosBodyFn

/-- Phase B outer step (`iPos = getIReg c 7`): fills `bpRowTable` for `(idx, pos)`. -/
def fillRowOuterStepFn : MemState → MemState :=
  forRegCapFn 8 (fun c => 2 * getIReg c 5 + 8) fillRowInnerStepFn

/-- Phase B: fills all `2 * (m + 1)` signed row tables (`slotRow m idx pos rk`). -/
def fillRowMemFn : MemState → MemState :=
  forRegCapFn 7 (fun c => 2 * (getIReg c 5 + 1)) fillRowOuterStepFn

lemma memValidPres_fillRowPosBody : MemValidPres fillRowPosBodyFn :=
  MemValidPres.ctrlIf (fun c => decide (getIReg c 8 ≤ 2))
    ((memValidPres_bpCopyAoS pAcc1 pTmp1).rcomp (memValidPres_bpSignedRowBaseMem _ _ _))
    (memValidPres_bpPairStepCore _ _ _ _ _ _ false (memValidPres_bpSignedRowBaseMem _ _ _))

lemma memValidPres_fillRowNegBody : MemValidPres fillRowNegBodyFn :=
  MemValidPres.ctrlIf (fun c => decide (getIReg c 8 ≤ 2))
    ((memValidPres_bpCopyAoS pAcc1 pTmp1).rcomp (memValidPres_bpSignedRowBaseMem _ _ _))
    (memValidPres_bpPairStepCore _ _ _ _ _ _ true (memValidPres_bpSignedRowBaseMem _ _ _))

lemma memValidPres_fillRowInnerStep : MemValidPres fillRowInnerStepFn :=
  (memValidPres_storePairCtrl pAcc1 _).rcomp
    (memValidPres_fillRowNegBody.rcomp
      ((memValidPres_storePairCtrl pAcc1 _).rcomp memValidPres_fillRowPosBody))

lemma memValidPres_fillRowOuterStep : MemValidPres fillRowOuterStepFn :=
  memValidPres_forRegCap (by decide) (by decide) (by decide) _ memValidPres_fillRowInnerStep

lemma memValidPres_fillRowMem : MemValidPres fillRowMemFn :=
  memValidPres_forRegCap (by decide) (by decide) (by decide) _ memValidPres_fillRowOuterStep

lemma memKeepIReg_fillRowInnerStep : MemKeepIReg fillRowInnerStepFn := by
  have kPos : MemKeepIReg fillRowPosBodyFn :=
    MemKeepIReg.ctrlIf (fun c => decide (getIReg c 8 ≤ 2))
      ((memKeepIReg_bpCopyAoS pAcc1 pTmp1).rcomp (memValidPres_bpSignedRowBaseMem _ _ _)
        (memKeepIReg_bpSignedRowBaseMem _ _ _))
      (memKeepIReg_bpPairStepCore _ _ _ _ _ _ false
        (memValidPres_bpSignedRowBaseMem _ _ _) (memKeepIReg_bpSignedRowBaseMem _ _ _))
  have kNeg : MemKeepIReg fillRowNegBodyFn :=
    MemKeepIReg.ctrlIf (fun c => decide (getIReg c 8 ≤ 2))
      ((memKeepIReg_bpCopyAoS pAcc1 pTmp1).rcomp (memValidPres_bpSignedRowBaseMem _ _ _)
        (memKeepIReg_bpSignedRowBaseMem _ _ _))
      (memKeepIReg_bpPairStepCore _ _ _ _ _ _ true
        (memValidPres_bpSignedRowBaseMem _ _ _) (memKeepIReg_bpSignedRowBaseMem _ _ _))
  have p1 := memValidPres_fillRowPosBody
  have p2 := (memValidPres_storePairCtrl pAcc1
    (fun c => slotRow (getIReg c 5) (rowIdxCtrl c) (rowPosCtrl c) (rowKmaxCtrl c + getIReg c 8))).rcomp p1
  have p3 := memValidPres_fillRowNegBody.rcomp p2
  exact (memKeepIReg_storePairCtrl pAcc1 _).rcomp p3
    (kNeg.rcomp p2 ((memKeepIReg_storePairCtrl pAcc1 _).rcomp p1 kPos))

lemma memRealizes_fillRowInnerStep : MemRealizes fillRowInnerStepFn 1 2 := by
  have h5 := P_getIReg P_self 5
  have h7 := P_getIReg P_self 7
  have h8 := P_getIReg P_self 8
  have hIdx : P (fun c : Ctrl => encode c) rowIdxCtrl := h7.ndiv (P.const _ 2)
  have hPos : P (fun c : Ctrl => encode c) rowPosCtrl := (h7.nmod (P.const _ 2)).eq (P.const _ 1)
  have hKm : P (fun c : Ctrl => encode c) rowKmaxCtrl := ((P.const _ 2).nmul h5).nadd (P.const _ 7)
  have hA := h8.ndiv (P.const _ 2)
  have hB := h8.nsub hA
  have rCopy : MemRealizes (bpCopyAoSFn pAcc1 pTmp1) 1 2 :=
    (memRealizes_bpCopyAoS pAcc1 pTmp1).mono (by decide) (by decide)
  have rPos : MemRealizes fillRowPosBodyFn 1 2 :=
    MemRealizes.ctrlIf (h8.nle (P.const _ 2))
      (rCopy.rcomp (memValidPres_bpSignedRowBaseMem _ _ _)
        (memRealizes_bpSignedRowBaseMem hIdx hPos ((P.const _ 2).nadd h8)))
      (memRealizes_bpPairStepCore
        (P_slotRow hIdx hPos (hKm.nadd hA))
        (P_slotRow hIdx hPos ((hKm.nadd hA).nadd (P.const _ 1)))
        (P_slotRow hIdx hPos ((hKm.nadd hA).nsub (P.const _ 1)))
        (P_slotAxis hB) (P_slotAxis (hB.nadd (P.const _ 1))) (P_slotAxis (hB.nsub (P.const _ 1))) false
        (memRealizes_bpSignedRowBaseMem hIdx hPos
          (((h8.nmod (P.const _ 2)).eq (P.const _ 0)).ite (P.const _ 2) (P.const _ 1)))
        (memValidPres_bpSignedRowBaseMem _ _ _))
  have rNeg : MemRealizes fillRowNegBodyFn 1 2 :=
    MemRealizes.ctrlIf (h8.nle (P.const _ 2))
      (rCopy.rcomp (memValidPres_bpSignedRowBaseMem _ _ _)
        (memRealizes_bpSignedRowBaseMem hIdx hPos ((P.const _ 2).nsub h8)))
      (memRealizes_bpPairStepCore
        (P_slotRow hIdx hPos (hKm.nsub hA))
        (P_slotRow hIdx hPos ((hKm.nsub hA).nadd (P.const _ 1)))
        (P_slotRow hIdx hPos ((hKm.nsub hA).nsub (P.const _ 1)))
        (P_slotAxis hB) (P_slotAxis (hB.nsub (P.const _ 1))) (P_slotAxis (hB.nadd (P.const _ 1))) true
        (memRealizes_bpSignedRowBaseMem hIdx hPos ((P.const _ 2).nadd (h8.nmod (P.const _ 2))))
        (memValidPres_bpSignedRowBaseMem _ _ _))
  have p1 := memValidPres_fillRowPosBody
  have r2 := (memRealizes_storePairCtrl pAcc1 (P_slotRow hIdx hPos (hKm.nadd h8))).rcomp p1 rPos
  have p2 := (memValidPres_storePairCtrl pAcc1
    (fun c => slotRow (getIReg c 5) (rowIdxCtrl c) (rowPosCtrl c) (rowKmaxCtrl c + getIReg c 8))).rcomp p1
  have r3 := rNeg.rcomp p2 r2
  have p3 := memValidPres_fillRowNegBody.rcomp p2
  exact (memRealizes_storePairCtrl pAcc1 (P_slotRow hIdx hPos (hKm.nsub h8))).rcomp p3 r3

/-- Helper: `forRegCapFn 8` preserves `ireg[k]` for all `k ∉ {0, 1, 2, 3, 6, 8}` (so `4, 5, 7, 9`). -/
lemma forRegCap8_keep_ir {limFn : Ctrl → ℕ} {body : MemState → MemState}
    (hp : MemValidPres body) (hk : MemKeepIReg body) :
    ∀ ctx L B Mlen st, ValidMemState ctx L B Mlen st →
      ∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → k ≠ 8 →
        getIReg (forRegCapFn 8 limFn body st).1 k = getIReg st.1 k := by
  intro ctx L B Mlen st hv k hk_lt a b c d e h8
  have hv0 := memValidPres_zeroIReg (r := 8) (by decide) (by decide) (by decide) ctx L B Mlen st hv
  have h0 : getIReg (zeroIRegFn 8 st.1) k = getIReg st.1 k := getIReg_set_ne hv.1.1.2.2.2.1 hk_lt h8
  have hiter : ∀ n, ValidMemState ctx L B Mlen ((forRegCapStep 8 body)^[n] (zeroIRegFn 8 st.1, st.2.1, st.2.2)) ∧
      getIReg ((forRegCapStep 8 body)^[n] (zeroIRegFn 8 st.1, st.2.1, st.2.2)).1 k = getIReg st.1 k := by
    intro n; induction n with
    | zero => exact ⟨hv0, h0⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      set sn := (forRegCapStep 8 body)^[n] (zeroIRegFn 8 st.1, st.2.1, st.2.2)
      have hvb := hp ctx L B Mlen sn ih.1
      refine ⟨memValidPres_forRegCapStep (by decide) (by decide) (by decide) hp ctx L B Mlen sn ih.1, ?_⟩
      change getIReg (setIRegCap 8 _ (body sn).1) k = getIReg st.1 k
      exact (getIReg_set_ne hvb.1.1.2.2.2.1 hk_lt h8).trans ((hk ctx L B Mlen sn ih.1 k hk_lt a b c d e).trans ih.2)
  obtain ⟨hv1, hk1⟩ := hiter (min (limFn st.1) (ctrlMemCap st.1))
  exact (getIReg_set_ne hv1.1.1.2.2.2.1 hk_lt h8).trans hk1

lemma fillRowMem_spaceRuns :
    ∃ M : StackVM.Machine, ∃ C k : ℕ,
      ∀ ctx L B Mlen st (s u : Word), ValidMemState ctx L B Mlen st →
        let stF := fillRowMemFn st
        SpaceRuns M
          (io ((encode st.1).bits ++ (arrayBits (st.2.1.map encode) ++ (arrayBits (st.2.2.map encode) ++ s))) u)
          (io ((encode stF.1).bits ++ (arrayBits (stF.2.1.map encode) ++ (arrayBits (stF.2.2.map encode) ++ s))) u)
          (C * (min (2 * (getIReg st.1 5 + 1)) (ctrlMemCap st.1) + 1) *
            (min (2 * getIReg st.1 5 + 8) (ctrlMemCap st.1) + 1) * (Mlen + L + 1) ^ 1 * (L + 1) ^ 2 *
            D_unit ctx B ^ k)
          (arrayWidthBound ctx L + memWidthBound ctx Mlen + max s.length u.length + C * D_unit ctx B ^ k) := by
  have hInner : ∃ M_b : StackVM.Machine, ∃ C_b k_b : ℕ,
      ∀ ctx L B Mlen st (s u : Word), ValidMemState ctx L B Mlen st →
        let stF := fillRowOuterStepFn st
        SpaceRuns M_b
          (io ((encode st.1).bits ++ (arrayBits (st.2.1.map encode) ++ (arrayBits (st.2.2.map encode) ++ s))) u)
          (io ((encode stF.1).bits ++ (arrayBits (stF.2.1.map encode) ++ (arrayBits (stF.2.2.map encode) ++ s))) u)
          (C_b * (min (2 * getIReg st.1 5 + 8) (ctrlMemCap st.1) + 1) * (Mlen + L + 1) ^ 1 * (L + 1) ^ 2 *
            D_unit ctx B ^ k_b)
          (arrayWidthBound ctx L + memWidthBound ctx Mlen + max s.length u.length + C_b * D_unit ctx B ^ k_b) :=
    forRegCap_spaceRuns (r := 8) (by unfold numIRegs; omega) (by decide) (by decide) (by decide)
      (((P.const _ 2).nmul (P_getIReg P_self 5)).nadd (P.const _ 8))
      (fun c hlen => by dsimp only [zeroIRegFn]; rw [getIReg_set_ne hlen (by unfold numIRegs; omega) (by decide)])
      memRealizes_fillRowInnerStep memValidPres_fillRowInnerStep
      (fun ctx L B Mlen st hv => memKeepIReg_fillRowInnerStep ctx L B Mlen st hv 8 (by unfold numIRegs; omega)
        (by decide) (by decide) (by decide) (by decide) (by decide))
      (memKeepIReg_fillRowInnerStep.ctrlMemCap_eq memValidPres_fillRowInnerStep)
      (fun ctx L B Mlen st hv => by
        rw [memKeepIReg_fillRowInnerStep ctx L B Mlen st hv 5 (by unfold numIRegs; omega)
          (by decide) (by decide) (by decide) (by decide) (by decide)])
      (fun c v hlen => by rw [getIReg_set_ne hlen (by unfold numIRegs; omega) (by decide)])
  have hKeepOuter := forRegCap8_keep_ir (limFn := fun c => 2 * getIReg c 5 + 8)
    memValidPres_fillRowInnerStep memKeepIReg_fillRowInnerStep
  have hCapOuter : ∀ ctx L B Mlen st, ValidMemState ctx L B Mlen st →
      ctrlMemCap (fillRowOuterStepFn st).1 = ctrlMemCap st.1 := fun ctx L B Mlen st hv => by
    have hv' := memValidPres_fillRowOuterStep ctx L B Mlen st hv
    unfold ctrlMemCap fillRowOuterStepFn
    rw [hKeepOuter ctx L B Mlen st hv 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hKeepOuter ctx L B Mlen st hv 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        show getIReg (forRegCapFn 8 (fun c => 2 * getIReg c 5 + 8) fillRowInnerStepFn st).1 4 = L from hv'.1.1.2.2.2.2.2.1,
        show getIReg st.1 4 = L from hv.1.1.2.2.2.2.2.1]
  exact forRegCap_spaceRuns_mult (r := 7) (by unfold numIRegs; omega) (by decide) (by decide) (by decide)
    (limFn := fun c => 2 * (getIReg c 5 + 1))
    (multFn := fun c => min (2 * getIReg c 5 + 8) (ctrlMemCap c) + 1)
    ((P.const _ 2).nmul ((P_getIReg P_self 5).nadd (P.const _ 1)))
    (fun c hlen => by dsimp only [zeroIRegFn]; rw [getIReg_set_ne hlen (by unfold numIRegs; omega) (by decide)])
    (fun _ => Nat.succ_pos _)
    (fun c v hlen => by
      unfold ctrlMemCap
      rw [getIReg_set_ne hlen (by unfold numIRegs; omega) (by decide),
          getIReg_set_ne hlen (by unfold numIRegs; omega) (by decide),
          getIReg_set_ne hlen (by unfold numIRegs; omega) (by decide)])
    (body := fillRowOuterStepFn) memValidPres_fillRowOuterStep hInner
    (fun ctx L B Mlen st hv => hKeepOuter ctx L B Mlen st hv 7 (by unfold numIRegs; omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    hCapOuter
    (fun ctx L B Mlen st hv => by
      unfold fillRowOuterStepFn
      rw [hKeepOuter ctx L B Mlen st hv 5 (by unfold numIRegs; omega)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
    (fun ctx L B Mlen st hv => by
      have h5 := hKeepOuter ctx L B Mlen st hv 5 (by unfold numIRegs; omega)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hc := hCapOuter ctx L B Mlen st hv
      unfold fillRowOuterStepFn at hc ⊢
      rw [h5, hc])
    (fun c v hlen => by rw [getIReg_set_ne hlen (by unfold numIRegs; omega) (by decide)])

/-- Helper for `fillRowMem_jet`: exactness of `fillRowPosBodyFn` (`+n`). -/
private lemma fillRowPosBodyFn_jet {ctx : RingCtx} {m K B Mlen iPos n : ℕ} {st : MemState}
    {rd : RingData (Fin (m + 1)) (JetR ctx K)}
    (hv : ValidMemState ctx (K + 1) B Mlen st) (hdeg : 0 < ctx.2.length)
    (hiPos : iPos < 2 * (m + 1)) (hn : n ≤ 2 * m + 7)
    (hm : getIReg st.1 5 = m) (h7 : getIReg st.1 7 = iPos) (h8 : getIReg st.1 8 = n)
    (hM : seriesOffDP m * (K + 1) ≤ Mlen) (hC : seriesOffDP m * (K + 1) ≤ ctrlMemCap st.1)
    (hRD : MemHasRingData ctx m K st.2.2 rd)
    (hAx : ∀ k ≤ 2 * m + 7, memPairJet ctx K (slotAxis m k) st.2.2 = bpAxisNat rd k)
    (hRow : ∀ k : ℤ, k.natAbs < n →
      memPairJet ctx K (slotRow m (iPos / 2) (decide (iPos % 2 = 1)) (k + (2 * m + 7 : ℕ)).toNat) st.2.2 =
        bpRow rd ⟨iPos / 2, by omega⟩ (decide (iPos % 2 = 1)) k) :
    let res := fillRowPosBodyFn st
    ValidMemState ctx (K + 1) B Mlen res ∧ res.2.2 = st.2.2 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg res.1 k = getIReg st.1 k) ∧
    pairJet ctx K pAcc1 res.2.1 = bpRow rd ⟨iPos / 2, by omega⟩ (decide (iPos % 2 = 1)) (n : ℤ) := by
  set Kmax := 2 * m + 7
  set idx := iPos / 2
  set pos := decide (iPos % 2 = 1)
  set iFin : Fin (m + 1) := ⟨idx, by omega⟩
  have hOffR_le : seriesOffRow m ≤ seriesOffDP m := by unfold seriesOffDP; omega
  have hOffA_le : seriesOffAxis m ≤ seriesOffDP m :=
    (show seriesOffAxis m ≤ seriesOffRow m by unfold seriesOffRow; omega).trans hOffR_le
  have hOffAM : seriesOffAxis m * (K + 1) ≤ Mlen := (Nat.mul_le_mul_right (K + 1) hOffA_le).trans hM
  have hOffAC : seriesOffAxis m * (K + 1) ≤ ctrlMemCap st.1 := (Nat.mul_le_mul_right (K + 1) hOffA_le).trans hC
  have hOffRM : seriesOffRow m * (K + 1) ≤ Mlen := (Nat.mul_le_mul_right (K + 1) hOffR_le).trans hM
  have hOffRC : seriesOffRow m * (K + 1) ≤ ctrlMemCap st.1 := (Nat.mul_le_mul_right (K + 1) hOffR_le).trans hC
  have hbd_r : ∀ rk < 4 * m + 15, (slotRow m idx pos rk + 2) * (K + 1) ≤ Mlen ∧
      (slotRow m idx pos rk + 2) * (K + 1) ≤ ctrlMemCap st.1 := fun rk hrk =>
    ⟨(Nat.mul_le_mul_right (K + 1) (slotRow_add_two_le_offDP pos (by omega) hrk)).trans hM,
     (Nat.mul_le_mul_right (K + 1) (slotRow_add_two_le_offDP pos (by omega) hrk)).trans hC⟩
  have hbd_a : ∀ k ≤ Kmax, (slotAxis m k + 2) * (K + 1) ≤ Mlen ∧
      (slotAxis m k + 2) * (K + 1) ≤ ctrlMemCap st.1 := fun k hk =>
    ⟨(Nat.mul_le_mul_right (K + 1) (slotAxis_add_two_le_offRow (by omega))).trans hOffRM,
     (Nat.mul_le_mul_right (K + 1) (slotAxis_add_two_le_offRow (by omega))).trans hOffRC⟩
  unfold fillRowPosBodyFn
  by_cases h2 : n ≤ 2
  · simp only [h8, h2, decide_true, ↓reduceIte, Function.comp_apply]
    obtain ⟨sb, hsb⟩ := eq_step (bpSignedRowBaseMemFn rowIdxCtrl rowPosCtrl (fun c => 2 + getIReg c 8)) st
    have eb := bpSignedRowBaseMemFn_jet (idxFn := rowIdxCtrl) (posFn := rowPosCtrl)
      (shiftFn := fun c => 2 + getIReg c 8) hv hdeg hm hRD
      (by dsimp only [rowIdxCtrl]; rw [h7]; omega) (by rw [h8]; omega)
      (fun c hc => by dsimp only [rowIdxCtrl]; rw [hc 7 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)])
      hOffAM hOffAC
    rw [hsb] at eb; obtain ⟨hvb, hmb, hirb, hpb, _⟩ := eb
    obtain ⟨sc, hsc⟩ := eq_step (bpCopyAoSFn pAcc1 pTmp1) sb
    have ec := bpCopyAoSFn_jet (dst := pAcc1) (src := pTmp1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hvb
    rw [hsc] at ec; obtain ⟨hvc, hmc, hirc, hpc, _⟩ := ec
    rw [hsb, hsc]
    refine ⟨hvc, hmc.trans hmb, fun k hk a b c d e => (hirc k hk a b).trans (hirb k hk a b c d e), ?_⟩
    have hidx_eq : (⟨rowIdxCtrl st.1, by dsimp only [rowIdxCtrl]; rw [h7]; omega⟩ : Fin (m + 1)) = iFin :=
      Fin.ext (by dsimp only [rowIdxCtrl, iFin, idx]; rw [h7])
    have hpos_eq : rowPosCtrl st.1 = pos := by dsimp only [rowPosCtrl, pos]; rw [h7]
    have hsh_eq : (((fun c => 2 + getIReg c 8) st.1 : ℕ) : ℤ) - 2 = (n : ℤ) := by dsimp only; rw [h8]; omega
    have hbase : bpSignedRowBase rd ⟨rowIdxCtrl st.1, by dsimp only [rowIdxCtrl]; rw [h7]; omega⟩
        (rowPosCtrl st.1) ((((fun c => 2 + getIReg c 8) st.1 : ℕ) : ℤ) - 2) = bpRow rd iFin pos (n : ℤ) := by
      rw [hidx_eq, hpos_eq, hsh_eq]; unfold bpRow; rw [dif_pos (by omega)]
    exact (hpc.trans hpb).trans hbase
  · simp only [h8, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
    set aN := n / 2; set bN := n - aN
    have hcore := bpPairStepCoreMemFn_jet
      (fP := fun c => slotRow (getIReg c 5) (rowIdxCtrl c) (rowPosCtrl c) (rowKmaxCtrl c + getIReg c 8 / 2))
      (fP1 := fun c => slotRow (getIReg c 5) (rowIdxCtrl c) (rowPosCtrl c) (rowKmaxCtrl c + getIReg c 8 / 2 + 1))
      (fP2 := fun c => slotRow (getIReg c 5) (rowIdxCtrl c) (rowPosCtrl c) (rowKmaxCtrl c + getIReg c 8 / 2 - 1))
      (fQ := fun c => slotAxis (getIReg c 5) (getIReg c 8 - getIReg c 8 / 2))
      (fQ1 := fun c => slotAxis (getIReg c 5) (getIReg c 8 - getIReg c 8 / 2 + 1))
      (fQ2 := fun c => slotAxis (getIReg c 5) (getIReg c 8 - getIReg c 8 / 2 - 1))
      (negQ := false)
      (pivotFn := bpSignedRowBaseMemFn rowIdxCtrl rowPosCtrl (fun c => if getIReg c 8 % 2 = 0 then 2 else 1))
      (hd := bpSignedRowBase rd iFin pos ((aN : ℤ) - (bN : ℤ))) hv
      (fun c hc => by
        have h5' := hc 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)
        have h7' := hc 7 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)
        have h8' := hc 8 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)
        simp only [rowIdxCtrl, rowPosCtrl, rowKmaxCtrl, h5', h7', h8', and_self])
      ⟨by dsimp only [rowIdxCtrl, rowPosCtrl, rowKmaxCtrl]; rw [hm, h7, h8]; exact (hbd_r _ (by omega)).1,
       by dsimp only [rowIdxCtrl, rowPosCtrl, rowKmaxCtrl]; rw [hm, h7, h8]; exact (hbd_r _ (by omega)).2,
       by dsimp only [rowIdxCtrl, rowPosCtrl, rowKmaxCtrl]; rw [hm, h7, h8]; exact (hbd_r _ (by omega)).1,
       by dsimp only [rowIdxCtrl, rowPosCtrl, rowKmaxCtrl]; rw [hm, h7, h8]; exact (hbd_r _ (by omega)).2,
       by dsimp only [rowIdxCtrl, rowPosCtrl, rowKmaxCtrl]; rw [hm, h7, h8]; exact (hbd_r _ (by omega)).1,
       by dsimp only [rowIdxCtrl, rowPosCtrl, rowKmaxCtrl]; rw [hm, h7, h8]; exact (hbd_r _ (by omega)).2,
       by rw [hm, h8]; exact (hbd_a _ (by omega)).1,
       by rw [hm, h8]; exact (hbd_a _ (by omega)).2,
       by rw [hm, h8]; exact (hbd_a _ (by omega)).1,
       by rw [hm, h8]; exact (hbd_a _ (by omega)).2,
       by rw [hm, h8]; exact (hbd_a _ (by omega)).1,
       by rw [hm, h8]; exact (hbd_a _ (by omega)).2⟩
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
        obtain ⟨hvP, hmP, hirP, hpP, hfrP⟩ := bpSignedRowBaseMemFn_jet
          (idxFn := rowIdxCtrl) (posFn := rowPosCtrl)
          (shiftFn := fun c => if getIReg c 8 % 2 = 0 then 2 else 1)
          hv' hdeg h5' (by rw [hm']; exact hRD)
          (by dsimp only [rowIdxCtrl]; rw [h7']; omega) (by split_ifs <;> omega)
          (fun c hc => by dsimp only [rowIdxCtrl]; rw [hc 7 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)])
          hOffAM (by rw [hcap']; exact hOffAC)
        refine ⟨hvP, hmP, hirP, ?_, Prod.ext
          (hfrP pAcc1.1 (by unfold pAcc1 numSlots; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (hfrP pAcc1.2 (by unfold pAcc1 numSlots; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))⟩
        have hi_eq : (⟨rowIdxCtrl st'.1, by dsimp only [rowIdxCtrl]; rw [h7']; omega⟩ : Fin (m + 1)) = iFin :=
          Fin.ext (by dsimp only [rowIdxCtrl, iFin, idx]; rw [h7'])
        have hp_eq : rowPosCtrl st'.1 = pos := by dsimp only [rowPosCtrl, pos]; rw [h7']
        have hs_eq : (((if getIReg st'.1 8 % 2 = 0 then 2 else 1 : ℕ) : ℤ) - 2) = (aN : ℤ) - (bN : ℤ) := by
          rw [h8']; split_ifs <;> omega
        exact hpP.trans (by rw [hi_eq, hp_eq, hs_eq]))
    refine ⟨hcore.1, hcore.2.1, hcore.2.2.1, ?_⟩
    have hP0 : memPairJet ctx K (slotRow (getIReg st.1 5) (rowIdxCtrl st.1) (rowPosCtrl st.1) (rowKmaxCtrl st.1 + getIReg st.1 8 / 2)) st.2.2 =
        bpRow rd iFin pos (aN : ℤ) := by
      have ha := hRow (aN : ℤ) (by omega)
      have ht : ((aN : ℤ) + (Kmax : ℕ)).toNat = Kmax + aN := by omega
      rw [ht] at ha; dsimp only [rowIdxCtrl, rowPosCtrl, rowKmaxCtrl]; rw [hm, h7, h8]; exact ha
    have hP1 : memPairJet ctx K (slotRow (getIReg st.1 5) (rowIdxCtrl st.1) (rowPosCtrl st.1) (rowKmaxCtrl st.1 + getIReg st.1 8 / 2 + 1)) st.2.2 =
        bpRow rd iFin pos ((aN : ℤ) + 1) := by
      have ha := hRow ((aN : ℤ) + 1) (by omega)
      have ht : ((aN : ℤ) + 1 + (Kmax : ℕ)).toNat = Kmax + aN + 1 := by omega
      rw [ht] at ha; dsimp only [rowIdxCtrl, rowPosCtrl, rowKmaxCtrl]; rw [hm, h7, h8]; exact ha
    have hP2 : memPairJet ctx K (slotRow (getIReg st.1 5) (rowIdxCtrl st.1) (rowPosCtrl st.1) (rowKmaxCtrl st.1 + getIReg st.1 8 / 2 - 1)) st.2.2 =
        bpRow rd iFin pos ((aN : ℤ) - 1) := by
      have ha := hRow ((aN : ℤ) - 1) (by omega)
      have ht : ((aN : ℤ) - 1 + (Kmax : ℕ)).toNat = Kmax + aN - 1 := by omega
      rw [ht] at ha; dsimp only [rowIdxCtrl, rowPosCtrl, rowKmaxCtrl]; rw [hm, h7, h8]; exact ha
    have hQ0 : (if false = true then bpNeg (memPairJet ctx K (slotAxis (getIReg st.1 5) (getIReg st.1 8 - getIReg st.1 8 / 2)) st.2.2)
        else memPairJet ctx K (slotAxis (getIReg st.1 5) (getIReg st.1 8 - getIReg st.1 8 / 2)) st.2.2) =
        bpAxis rd (bN : ℤ) := by
      rw [if_neg Bool.false_ne_true, hm, h8, hAx bN (by omega)]; unfold bpAxis; rw [if_pos (by omega)]; rfl
    have hQ1 : (if false = true then bpNeg (memPairJet ctx K (slotAxis (getIReg st.1 5) (getIReg st.1 8 - getIReg st.1 8 / 2 + 1)) st.2.2)
        else memPairJet ctx K (slotAxis (getIReg st.1 5) (getIReg st.1 8 - getIReg st.1 8 / 2 + 1)) st.2.2) =
        bpAxis rd ((bN : ℤ) + 1) := by
      rw [if_neg Bool.false_ne_true, hm, h8, hAx (bN + 1) (by omega)]; unfold bpAxis; rw [if_pos (by omega)]
      exact congrArg (bpAxisNat rd) (by omega)
    have hQ2 : (if false = true then bpNeg (memPairJet ctx K (slotAxis (getIReg st.1 5) (getIReg st.1 8 - getIReg st.1 8 / 2 - 1)) st.2.2)
        else memPairJet ctx K (slotAxis (getIReg st.1 5) (getIReg st.1 8 - getIReg st.1 8 / 2 - 1)) st.2.2) =
        bpAxis rd ((bN : ℤ) - 1) := by
      rw [if_neg Bool.false_ne_true, hm, h8, hAx (bN - 1) (by omega)]; unfold bpAxis; rw [if_pos (by omega)]
      exact congrArg (bpAxisNat rd) (by omega)
    have hrow_unfold : bpRow rd iFin pos (n : ℤ) =
        bpPairStep (bpSignedRowBase rd iFin pos ((aN : ℤ) - (bN : ℤ)))
          (bpRow rd iFin pos (aN : ℤ)) (bpRow rd iFin pos ((aN : ℤ) + 1)) (bpRow rd iFin pos ((aN : ℤ) - 1))
          (bpAxis rd (bN : ℤ)) (bpAxis rd ((bN : ℤ) + 1)) (bpAxis rd ((bN : ℤ) - 1)) := by
      conv_lhs => unfold bpRow
      rw [dif_neg (by omega), if_neg (by omega : ¬ ((n : ℤ) < 0))]
      have ha_div : (n : ℤ) / 2 = (aN : ℤ) := by omega
      have hb_sub : (n : ℤ) - (aN : ℤ) = (bN : ℤ) := by omega
      dsimp only; rw [ha_div, hb_sub]
    rw [hcore.2.2.2, hP0, hP1, hP2, hQ0, hQ1, hQ2, ← hrow_unfold]

/-- Helper for `fillRowMem_jet`: exactness of `fillRowNegBodyFn` (`-n`). -/
private lemma fillRowNegBodyFn_jet {ctx : RingCtx} {m K B Mlen iPos n : ℕ} {st : MemState}
    {rd : RingData (Fin (m + 1)) (JetR ctx K)}
    (hv : ValidMemState ctx (K + 1) B Mlen st) (hdeg : 0 < ctx.2.length)
    (hiPos : iPos < 2 * (m + 1)) (hn : n ≤ 2 * m + 7)
    (hm : getIReg st.1 5 = m) (h7 : getIReg st.1 7 = iPos) (h8 : getIReg st.1 8 = n)
    (hM : seriesOffDP m * (K + 1) ≤ Mlen) (hC : seriesOffDP m * (K + 1) ≤ ctrlMemCap st.1)
    (hRD : MemHasRingData ctx m K st.2.2 rd)
    (hAx : ∀ k ≤ 2 * m + 7, memPairJet ctx K (slotAxis m k) st.2.2 = bpAxisNat rd k)
    (hRow : ∀ k : ℤ, k.natAbs < n →
      memPairJet ctx K (slotRow m (iPos / 2) (decide (iPos % 2 = 1)) (k + (2 * m + 7 : ℕ)).toNat) st.2.2 =
        bpRow rd ⟨iPos / 2, by omega⟩ (decide (iPos % 2 = 1)) k) :
    let res := fillRowNegBodyFn st
    ValidMemState ctx (K + 1) B Mlen res ∧ res.2.2 = st.2.2 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg res.1 k = getIReg st.1 k) ∧
    pairJet ctx K pAcc1 res.2.1 = bpRow rd ⟨iPos / 2, by omega⟩ (decide (iPos % 2 = 1)) (-(n : ℤ)) := by
  set Kmax := 2 * m + 7
  set idx := iPos / 2
  set pos := decide (iPos % 2 = 1)
  set iFin : Fin (m + 1) := ⟨idx, by omega⟩
  have hOffR_le : seriesOffRow m ≤ seriesOffDP m := by unfold seriesOffDP; omega
  have hOffA_le : seriesOffAxis m ≤ seriesOffDP m :=
    (show seriesOffAxis m ≤ seriesOffRow m by unfold seriesOffRow; omega).trans hOffR_le
  have hOffAM : seriesOffAxis m * (K + 1) ≤ Mlen := (Nat.mul_le_mul_right (K + 1) hOffA_le).trans hM
  have hOffAC : seriesOffAxis m * (K + 1) ≤ ctrlMemCap st.1 := (Nat.mul_le_mul_right (K + 1) hOffA_le).trans hC
  have hOffRM : seriesOffRow m * (K + 1) ≤ Mlen := (Nat.mul_le_mul_right (K + 1) hOffR_le).trans hM
  have hOffRC : seriesOffRow m * (K + 1) ≤ ctrlMemCap st.1 := (Nat.mul_le_mul_right (K + 1) hOffR_le).trans hC
  have hbd_r : ∀ rk < 4 * m + 15, (slotRow m idx pos rk + 2) * (K + 1) ≤ Mlen ∧
      (slotRow m idx pos rk + 2) * (K + 1) ≤ ctrlMemCap st.1 := fun rk hrk =>
    ⟨(Nat.mul_le_mul_right (K + 1) (slotRow_add_two_le_offDP pos (by omega) hrk)).trans hM,
     (Nat.mul_le_mul_right (K + 1) (slotRow_add_two_le_offDP pos (by omega) hrk)).trans hC⟩
  have hbd_a : ∀ k ≤ Kmax, (slotAxis m k + 2) * (K + 1) ≤ Mlen ∧
      (slotAxis m k + 2) * (K + 1) ≤ ctrlMemCap st.1 := fun k hk =>
    ⟨(Nat.mul_le_mul_right (K + 1) (slotAxis_add_two_le_offRow (by omega))).trans hOffRM,
     (Nat.mul_le_mul_right (K + 1) (slotAxis_add_two_le_offRow (by omega))).trans hOffRC⟩
  unfold fillRowNegBodyFn
  by_cases h2 : n ≤ 2
  · simp only [h8, h2, decide_true, ↓reduceIte, Function.comp_apply]
    obtain ⟨sb, hsb⟩ := eq_step (bpSignedRowBaseMemFn rowIdxCtrl rowPosCtrl (fun c => 2 - getIReg c 8)) st
    have eb := bpSignedRowBaseMemFn_jet (idxFn := rowIdxCtrl) (posFn := rowPosCtrl)
      (shiftFn := fun c => 2 - getIReg c 8) hv hdeg hm hRD
      (by dsimp only [rowIdxCtrl]; rw [h7]; omega) (by rw [h8]; omega)
      (fun c hc => by dsimp only [rowIdxCtrl]; rw [hc 7 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)])
      hOffAM hOffAC
    rw [hsb] at eb; obtain ⟨hvb, hmb, hirb, hpb, _⟩ := eb
    obtain ⟨sc, hsc⟩ := eq_step (bpCopyAoSFn pAcc1 pTmp1) sb
    have ec := bpCopyAoSFn_jet (dst := pAcc1) (src := pTmp1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hvb
    rw [hsc] at ec; obtain ⟨hvc, hmc, hirc, hpc, _⟩ := ec
    rw [hsb, hsc]
    refine ⟨hvc, hmc.trans hmb, fun k hk a b c d e => (hirc k hk a b).trans (hirb k hk a b c d e), ?_⟩
    have hidx_eq : (⟨rowIdxCtrl st.1, by dsimp only [rowIdxCtrl]; rw [h7]; omega⟩ : Fin (m + 1)) = iFin :=
      Fin.ext (by dsimp only [rowIdxCtrl, iFin, idx]; rw [h7])
    have hpos_eq : rowPosCtrl st.1 = pos := by dsimp only [rowPosCtrl, pos]; rw [h7]
    have hsh_eq : (((fun c => 2 - getIReg c 8) st.1 : ℕ) : ℤ) - 2 = -(n : ℤ) := by dsimp only; rw [h8]; omega
    have hbase : bpSignedRowBase rd ⟨rowIdxCtrl st.1, by dsimp only [rowIdxCtrl]; rw [h7]; omega⟩
        (rowPosCtrl st.1) ((((fun c => 2 - getIReg c 8) st.1 : ℕ) : ℤ) - 2) = bpRow rd iFin pos (-(n : ℤ)) := by
      rw [hidx_eq, hpos_eq, hsh_eq]; unfold bpRow; rw [dif_pos (by omega)]
    exact (hpc.trans hpb).trans hbase
  · simp only [h8, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
    set aN := n / 2; set bN := n - aN
    have hcore := bpPairStepCoreMemFn_jet
      (fP := fun c => slotRow (getIReg c 5) (rowIdxCtrl c) (rowPosCtrl c) (rowKmaxCtrl c - getIReg c 8 / 2))
      (fP1 := fun c => slotRow (getIReg c 5) (rowIdxCtrl c) (rowPosCtrl c) (rowKmaxCtrl c - getIReg c 8 / 2 + 1))
      (fP2 := fun c => slotRow (getIReg c 5) (rowIdxCtrl c) (rowPosCtrl c) (rowKmaxCtrl c - getIReg c 8 / 2 - 1))
      (fQ := fun c => slotAxis (getIReg c 5) (getIReg c 8 - getIReg c 8 / 2))
      (fQ1 := fun c => slotAxis (getIReg c 5) (getIReg c 8 - getIReg c 8 / 2 - 1))
      (fQ2 := fun c => slotAxis (getIReg c 5) (getIReg c 8 - getIReg c 8 / 2 + 1))
      (negQ := true)
      (pivotFn := bpSignedRowBaseMemFn rowIdxCtrl rowPosCtrl (fun c => 2 + getIReg c 8 % 2))
      (hd := bpSignedRowBase rd iFin pos ((-(aN : ℤ)) - (-(bN : ℤ)))) hv
      (fun c hc => by
        have h5' := hc 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)
        have h7' := hc 7 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)
        have h8' := hc 8 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)
        simp only [rowIdxCtrl, rowPosCtrl, rowKmaxCtrl, h5', h7', h8', and_self])
      ⟨by dsimp only [rowIdxCtrl, rowPosCtrl, rowKmaxCtrl]; rw [hm, h7, h8]; exact (hbd_r _ (by omega)).1,
       by dsimp only [rowIdxCtrl, rowPosCtrl, rowKmaxCtrl]; rw [hm, h7, h8]; exact (hbd_r _ (by omega)).2,
       by dsimp only [rowIdxCtrl, rowPosCtrl, rowKmaxCtrl]; rw [hm, h7, h8]; exact (hbd_r _ (by omega)).1,
       by dsimp only [rowIdxCtrl, rowPosCtrl, rowKmaxCtrl]; rw [hm, h7, h8]; exact (hbd_r _ (by omega)).2,
       by dsimp only [rowIdxCtrl, rowPosCtrl, rowKmaxCtrl]; rw [hm, h7, h8]; exact (hbd_r _ (by omega)).1,
       by dsimp only [rowIdxCtrl, rowPosCtrl, rowKmaxCtrl]; rw [hm, h7, h8]; exact (hbd_r _ (by omega)).2,
       by rw [hm, h8]; exact (hbd_a _ (by omega)).1,
       by rw [hm, h8]; exact (hbd_a _ (by omega)).2,
       by rw [hm, h8]; exact (hbd_a _ (by omega)).1,
       by rw [hm, h8]; exact (hbd_a _ (by omega)).2,
       by rw [hm, h8]; exact (hbd_a _ (by omega)).1,
       by rw [hm, h8]; exact (hbd_a _ (by omega)).2⟩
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
        obtain ⟨hvP, hmP, hirP, hpP, hfrP⟩ := bpSignedRowBaseMemFn_jet
          (idxFn := rowIdxCtrl) (posFn := rowPosCtrl)
          (shiftFn := fun c => 2 + getIReg c 8 % 2)
          hv' hdeg h5' (by rw [hm']; exact hRD)
          (by dsimp only [rowIdxCtrl]; rw [h7']; omega) (by omega)
          (fun c hc => by dsimp only [rowIdxCtrl]; rw [hc 7 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)])
          hOffAM (by rw [hcap']; exact hOffAC)
        refine ⟨hvP, hmP, hirP, ?_, Prod.ext
          (hfrP pAcc1.1 (by unfold pAcc1 numSlots; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (hfrP pAcc1.2 (by unfold pAcc1 numSlots; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))⟩
        have hi_eq : (⟨rowIdxCtrl st'.1, by dsimp only [rowIdxCtrl]; rw [h7']; omega⟩ : Fin (m + 1)) = iFin :=
          Fin.ext (by dsimp only [rowIdxCtrl, iFin, idx]; rw [h7'])
        have hp_eq : rowPosCtrl st'.1 = pos := by dsimp only [rowPosCtrl, pos]; rw [h7']
        have hs_eq : (((2 + getIReg st'.1 8 % 2 : ℕ) : ℤ) - 2) = (-(aN : ℤ)) - (-(bN : ℤ)) := by
          rw [h8']; omega
        exact hpP.trans (by rw [hi_eq, hp_eq, hs_eq]))
    refine ⟨hcore.1, hcore.2.1, hcore.2.2.1, ?_⟩
    have hP0 : memPairJet ctx K (slotRow (getIReg st.1 5) (rowIdxCtrl st.1) (rowPosCtrl st.1) (rowKmaxCtrl st.1 - getIReg st.1 8 / 2)) st.2.2 =
        bpRow rd iFin pos (-(aN : ℤ)) := by
      have ha := hRow (-(aN : ℤ)) (by omega)
      have ht : (-(aN : ℤ) + (Kmax : ℕ)).toNat = Kmax - aN := by omega
      rw [ht] at ha; dsimp only [rowIdxCtrl, rowPosCtrl, rowKmaxCtrl]; rw [hm, h7, h8]; exact ha
    have hP1 : memPairJet ctx K (slotRow (getIReg st.1 5) (rowIdxCtrl st.1) (rowPosCtrl st.1) (rowKmaxCtrl st.1 - getIReg st.1 8 / 2 + 1)) st.2.2 =
        bpRow rd iFin pos (-(aN : ℤ) + 1) := by
      have ha := hRow (-(aN : ℤ) + 1) (by omega)
      have ht : (-(aN : ℤ) + 1 + (Kmax : ℕ)).toNat = Kmax - aN + 1 := by omega
      rw [ht] at ha; dsimp only [rowIdxCtrl, rowPosCtrl, rowKmaxCtrl]; rw [hm, h7, h8]; exact ha
    have hP2 : memPairJet ctx K (slotRow (getIReg st.1 5) (rowIdxCtrl st.1) (rowPosCtrl st.1) (rowKmaxCtrl st.1 - getIReg st.1 8 / 2 - 1)) st.2.2 =
        bpRow rd iFin pos (-(aN : ℤ) - 1) := by
      have ha := hRow (-(aN : ℤ) - 1) (by omega)
      have ht : (-(aN : ℤ) - 1 + (Kmax : ℕ)).toNat = Kmax - aN - 1 := by omega
      rw [ht] at ha; dsimp only [rowIdxCtrl, rowPosCtrl, rowKmaxCtrl]; rw [hm, h7, h8]; exact ha
    have hQ0 : (if true = true then bpNeg (memPairJet ctx K (slotAxis (getIReg st.1 5) (getIReg st.1 8 - getIReg st.1 8 / 2)) st.2.2)
        else memPairJet ctx K (slotAxis (getIReg st.1 5) (getIReg st.1 8 - getIReg st.1 8 / 2)) st.2.2) =
        bpAxis rd (-(bN : ℤ)) := by
      rw [if_pos rfl, hm, h8, hAx bN (by omega)]
      unfold bpAxis; rw [if_neg (by omega)]; exact congrArg bpNeg (congrArg (bpAxisNat rd) (by omega))
    have hQ1 : (if true = true then bpNeg (memPairJet ctx K (slotAxis (getIReg st.1 5) (getIReg st.1 8 - getIReg st.1 8 / 2 - 1)) st.2.2)
        else memPairJet ctx K (slotAxis (getIReg st.1 5) (getIReg st.1 8 - getIReg st.1 8 / 2 - 1)) st.2.2) =
        bpAxis rd (-(bN : ℤ) + 1) := by
      rw [if_pos rfl, hm, h8, hAx (bN - 1) (by omega)]
      unfold bpAxis; rw [if_neg (by omega)]; exact congrArg bpNeg (congrArg (bpAxisNat rd) (by omega))
    have hQ2 : (if true = true then bpNeg (memPairJet ctx K (slotAxis (getIReg st.1 5) (getIReg st.1 8 - getIReg st.1 8 / 2 + 1)) st.2.2)
        else memPairJet ctx K (slotAxis (getIReg st.1 5) (getIReg st.1 8 - getIReg st.1 8 / 2 + 1)) st.2.2) =
        bpAxis rd (-(bN : ℤ) - 1) := by
      rw [if_pos rfl, hm, h8, hAx (bN + 1) (by omega)]
      unfold bpAxis; rw [if_neg (by omega)]; exact congrArg bpNeg (congrArg (bpAxisNat rd) (by omega))
    have hrow_unfold : bpRow rd iFin pos (-(n : ℤ)) =
        bpPairStep (bpSignedRowBase rd iFin pos ((-(aN : ℤ)) - (-(bN : ℤ))))
          (bpRow rd iFin pos (-(aN : ℤ))) (bpRow rd iFin pos (-(aN : ℤ) + 1)) (bpRow rd iFin pos (-(aN : ℤ) - 1))
          (bpAxis rd (-(bN : ℤ))) (bpAxis rd (-(bN : ℤ) + 1)) (bpAxis rd (-(bN : ℤ) - 1)) := by
      conv_lhs => unfold bpRow
      rw [dif_neg (by omega), if_pos (by omega : -(n : ℤ) < 0)]
      have ha_div : (-(n : ℤ) + 1) / 2 = -(aN : ℤ) := by omega
      have hb_sub : -(n : ℤ) - -(aN : ℤ) = -(bN : ℤ) := by omega
      dsimp only; rw [ha_div, hb_sub]
    rw [hcore.2.2.2, hP0, hP1, hP2, hQ0, hQ1, hQ2, ← hrow_unfold]

/-- Single inner step helper for `fillRowOuterStepFn_jet`: computes and stores `+n` and `-n`. -/
private lemma fillRowInnerStepFn_jet {ctx : RingCtx} {m K B Mlen iPos n : ℕ} {sn : MemState}
    {rd : RingData (Fin (m + 1)) (JetR ctx K)}
    (hiPos : iPos < 2 * (m + 1)) (hn : n ≤ 2 * m + 7)
    (hvn : ValidMemState ctx (K + 1) B Mlen sn) (hdeg : 0 < ctx.2.length)
    (hmn : getIReg sn.1 5 = m) (h7n : getIReg sn.1 7 = iPos) (h8n : getIReg sn.1 8 = n)
    (hM : seriesOffDP m * (K + 1) ≤ Mlen) (hC : seriesOffDP m * (K + 1) ≤ ctrlMemCap sn.1)
    (hRDn : MemHasRingData ctx m K sn.2.2 rd)
    (hAxn : ∀ k ≤ 2 * m + 7, memPairJet ctx K (slotAxis m k) sn.2.2 = bpAxisNat rd k)
    (hrown : ∀ k : ℤ, k.natAbs < n →
      memPairJet ctx K (slotRow m (iPos / 2) (decide (iPos % 2 = 1)) (k + (2 * m + 7 : ℕ)).toNat) sn.2.2 =
        bpRow rd ⟨iPos / 2, by omega⟩ (decide (iPos % 2 = 1)) k) :
    let s4 := fillRowInnerStepFn sn
    ValidMemState ctx (K + 1) B Mlen s4 ∧
    getIReg s4.1 5 = m ∧ getIReg s4.1 7 = iPos ∧ getIReg s4.1 8 = n ∧ getIReg s4.1 9 = getIReg sn.1 9 ∧
    ctrlMemCap s4.1 = ctrlMemCap sn.1 ∧
    MemHasRingData ctx m K s4.2.2 rd ∧
    (∀ k ≤ 2 * m + 7, memPairJet ctx K (slotAxis m k) s4.2.2 = bpAxisNat rd k) ∧
    (∀ k : ℤ, k.natAbs < n + 1 →
      memPairJet ctx K (slotRow m (iPos / 2) (decide (iPos % 2 = 1)) (k + (2 * m + 7 : ℕ)).toNat) s4.2.2 =
        bpRow rd ⟨iPos / 2, by omega⟩ (decide (iPos % 2 = 1)) k) ∧
    (∀ iPos' < 2 * (m + 1), iPos' ≠ iPos → ∀ rk < 4 * m + 15,
      memPairJet ctx K (slotRow m (iPos' / 2) (decide (iPos' % 2 = 1)) rk) s4.2.2 =
        memPairJet ctx K (slotRow m (iPos' / 2) (decide (iPos' % 2 = 1)) rk) sn.2.2) ∧
    (∀ idx' < Mlen, seriesOffDP m * (K + 1) ≤ idx' →
      s4.2.2.getD idx' (rZero ctx.2.length) = sn.2.2.getD idx' (rZero ctx.2.length)) := by
  set Kmax := 2 * m + 7
  set idx := iPos / 2
  set pos := decide (iPos % 2 = 1)
  set iFin : Fin (m + 1) := ⟨idx, by omega⟩
  have hidx_le : idx ≤ m := by omega
  have hOffR_le : seriesOffRow m ≤ seriesOffDP m := by unfold seriesOffDP; omega
  have hOffA_le : seriesOffAxis m ≤ seriesOffDP m :=
    (show seriesOffAxis m ≤ seriesOffRow m by unfold seriesOffRow; omega).trans hOffR_le
  have hOffAM : seriesOffAxis m * (K + 1) ≤ Mlen := (Nat.mul_le_mul_right (K + 1) hOffA_le).trans hM
  have hOffRM : seriesOffRow m * (K + 1) ≤ Mlen := (Nat.mul_le_mul_right (K + 1) hOffR_le).trans hM
  have hbd_r : ∀ rk < 4 * m + 15, (slotRow m idx pos rk + 2) * (K + 1) ≤ Mlen ∧
      (slotRow m idx pos rk + 2) * (K + 1) ≤ ctrlMemCap sn.1 := fun rk hrk =>
    ⟨(Nat.mul_le_mul_right (K + 1) (slotRow_add_two_le_offDP pos hidx_le hrk)).trans hM,
     (Nat.mul_le_mul_right (K + 1) (slotRow_add_two_le_offDP pos hidx_le hrk)).trans hC⟩
  have hbd_a : ∀ k ≤ Kmax, (slotAxis m k + 2) * (K + 1) ≤ Mlen := fun k hk =>
    (Nat.mul_le_mul_right (K + 1) (slotAxis_add_two_le_offRow (by omega))).trans hOffRM
  have hpos_bit : 2 * idx + (if pos then 1 else 0) = iPos := by
    by_cases h : iPos % 2 = 1 <;> simp [idx, pos, h] <;> omega
  have hslot_disj : ∀ (iPos' : ℕ) (rk1 rk2 : ℕ), iPos' ≠ iPos → rk1 < 4 * m + 15 → rk2 < 4 * m + 15 →
      slotRow m (iPos' / 2) (decide (iPos' % 2 = 1)) rk1 + 2 ≤ slotRow m idx pos rk2 ∨
      slotRow m idx pos rk2 + 2 ≤ slotRow m (iPos' / 2) (decide (iPos' % 2 = 1)) rk1 := by
    intro iPos' rk1 rk2 hne hr1 hr2
    have hpb' : 2 * (iPos' / 2) + (if decide (iPos' % 2 = 1) then 1 else 0) = iPos' := by
      by_cases h : iPos' % 2 = 1 <;> simp [h] <;> omega
    unfold slotRow; rw [hpb', hpos_bit]
    by_cases hlt : iPos' < iPos
    · left; have : iPos' * (4 * m + 15) + rk1 + 1 ≤ iPos * (4 * m + 15) := by nlinarith
      omega
    · right; have hgt : iPos + 1 ≤ iPos' := by omega
      have : iPos * (4 * m + 15) + rk2 + 1 ≤ iPos' * (4 * m + 15) := by nlinarith
      omega
  obtain ⟨s1, hs1⟩ := eq_step fillRowPosBodyFn sn
  have e1 := fillRowPosBodyFn_jet hvn hdeg hiPos hn hmn h7n h8n hM hC hRDn hAxn hrown
  rw [hs1] at e1; obtain ⟨hv1, hm1, hir1, hp1⟩ := e1
  have hm1_5 := (hir1 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hmn
  have h7_1 := (hir1 7 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h7n
  have h8_1 := (hir1 8 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h8n
  have h9_1 := hir1 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hcap1 : ctrlMemCap s1.1 = ctrlMemCap sn.1 := by
    unfold ctrlMemCap; rw [hm1_5, h9_1, show getIReg s1.1 4 = K + 1 from hv1.1.1.2.2.2.2.2.1,
      ← hmn, show getIReg sn.1 4 = K + 1 from hvn.1.1.2.2.2.2.2.1]
  obtain ⟨s2, hs2⟩ := eq_step (storePairCtrl pAcc1
    (fun c => slotRow (getIReg c 5) (rowIdxCtrl c) (rowPosCtrl c) (rowKmaxCtrl c + getIReg c 8))) s1
  have e2 := storePairCtrl_jet (p := pAcc1)
    (slotFn := fun c => slotRow (getIReg c 5) (rowIdxCtrl c) (rowPosCtrl c) (rowKmaxCtrl c + getIReg c 8)) hv1
    (by dsimp only [rowIdxCtrl, rowPosCtrl, rowKmaxCtrl]; rw [hm1_5, h7_1, h8_1]; exact (hbd_r _ (by omega)).1)
    (by dsimp only [rowIdxCtrl, rowPosCtrl, rowKmaxCtrl]; rw [hm1_5, h7_1, h8_1, hcap1]; exact (hbd_r _ (by omega)).2)
  rw [hs2] at e2; obtain ⟨hv2, _, hir2, hst2, hpres2, hnz2⟩ := e2
  have hdst2 : slotRow (getIReg s1.1 5) (rowIdxCtrl s1.1) (rowPosCtrl s1.1) (rowKmaxCtrl s1.1 + getIReg s1.1 8) =
      slotRow m idx pos (Kmax + n) := by
    dsimp only [rowIdxCtrl, rowPosCtrl, rowKmaxCtrl]; rw [hm1_5, h7_1, h8_1]
  rw [hdst2] at hst2 hpres2 hnz2
  have hm2_5 := (hir2 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hm1_5
  have h7_2 := (hir2 7 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h7_1
  have h8_2 := (hir2 8 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h8_1
  have h9_2 := (hir2 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h9_1
  have hcap2 : ctrlMemCap s2.1 = ctrlMemCap sn.1 := by
    unfold ctrlMemCap; rw [hm2_5, h9_2, show getIReg s2.1 4 = K + 1 from hv2.1.1.2.2.2.2.2.1,
      ← hmn, show getIReg sn.1 4 = K + 1 from hvn.1.1.2.2.2.2.2.1]
  have hRD2 : MemHasRingData ctx m K s2.2.2 rd := memHasRingData_preserved hRDn fun sl hsl => by
    rw [← hm1]
    have hne : sl ≠ slotRow m idx pos (Kmax + n) ∧ sl ≠ slotRow m idx pos (Kmax + n) + 1 := by
      unfold slotRow seriesOffRow; omega
    exact hpres2 sl hne.1 hne.2 ((Nat.mul_le_mul_right (K + 1) hsl).trans hOffAM)
  have hAx2 : ∀ k ≤ Kmax, memPairJet ctx K (slotAxis m k) s2.2.2 = bpAxisNat rd k := fun k hk => by
    have hdisj : slotAxis m k + 2 ≤ slotRow m idx pos (Kmax + n) ∨
        slotRow m idx pos (Kmax + n) + 2 ≤ slotAxis m k := by
      left; exact (slotAxis_add_two_le_offRow (by omega)).trans (by unfold slotRow; omega)
    rw [memPairJet_preserved hpres2 hdisj (hbd_a k hk), hm1]; exact hAxn k hk
  have hrow2 : ∀ k : ℤ, k.natAbs < n →
      memPairJet ctx K (slotRow m idx pos (k + Kmax).toNat) s2.2.2 = bpRow rd iFin pos k := fun k hk => by
    have hdisj : slotRow m idx pos (k + Kmax).toNat + 2 ≤ slotRow m idx pos (Kmax + n) ∨
        slotRow m idx pos (Kmax + n) + 2 ≤ slotRow m idx pos (k + Kmax).toNat := by
      unfold slotRow; omega
    rw [memPairJet_preserved hpres2 hdisj (hbd_r _ (by omega)).1, hm1]; exact hrown k hk
  obtain ⟨s3, hs3⟩ := eq_step fillRowNegBodyFn s2
  have e3 := fillRowNegBodyFn_jet hv2 hdeg hiPos hn hm2_5 h7_2 h8_2 hM (by rw [hcap2]; exact hC) hRD2 hAx2 hrow2
  rw [hs3] at e3; obtain ⟨hv3, hm3, hir3, hp3⟩ := e3
  have hm3_5 := (hir3 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hm2_5
  have h7_3 := (hir3 7 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h7_2
  have h8_3 := (hir3 8 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h8_2
  have h9_3 := (hir3 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h9_2
  have hcap3 : ctrlMemCap s3.1 = ctrlMemCap sn.1 := by
    unfold ctrlMemCap; rw [hm3_5, h9_3, show getIReg s3.1 4 = K + 1 from hv3.1.1.2.2.2.2.2.1,
      ← hmn, show getIReg sn.1 4 = K + 1 from hvn.1.1.2.2.2.2.2.1]
  obtain ⟨s4, hs4⟩ := eq_step (storePairCtrl pAcc1
    (fun c => slotRow (getIReg c 5) (rowIdxCtrl c) (rowPosCtrl c) (rowKmaxCtrl c - getIReg c 8))) s3
  have e4 := storePairCtrl_jet (p := pAcc1)
    (slotFn := fun c => slotRow (getIReg c 5) (rowIdxCtrl c) (rowPosCtrl c) (rowKmaxCtrl c - getIReg c 8)) hv3
    (by dsimp only [rowIdxCtrl, rowPosCtrl, rowKmaxCtrl]; rw [hm3_5, h7_3, h8_3]; exact (hbd_r _ (by omega)).1)
    (by dsimp only [rowIdxCtrl, rowPosCtrl, rowKmaxCtrl]; rw [hm3_5, h7_3, h8_3, hcap3]; exact (hbd_r _ (by omega)).2)
  rw [hs4] at e4; obtain ⟨hv4, _, hir4, hst4, hpres4, hnz4⟩ := e4
  have hdst4 : slotRow (getIReg s3.1 5) (rowIdxCtrl s3.1) (rowPosCtrl s3.1) (rowKmaxCtrl s3.1 - getIReg s3.1 8) =
      slotRow m idx pos (Kmax - n) := by
    dsimp only [rowIdxCtrl, rowPosCtrl, rowKmaxCtrl]; rw [hm3_5, h7_3, h8_3]
  rw [hdst4] at hst4 hpres4 hnz4
  have hfill_eq : fillRowInnerStepFn sn = s4 := by
    dsimp only [fillRowInnerStepFn, Function.comp_apply]; rw [hs1, hs2, hs3, hs4]
  rw [hfill_eq]
  have hm4_5 := (hir4 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hm3_5
  have h7_4 := (hir4 7 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h7_3
  have h8_4 := (hir4 8 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h8_3
  have h9_4 := (hir4 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h9_3
  have hcap4 : ctrlMemCap s4.1 = ctrlMemCap sn.1 := by
    unfold ctrlMemCap; rw [hm4_5, h9_4, show getIReg s4.1 4 = K + 1 from hv4.1.1.2.2.2.2.2.1,
      ← hmn, show getIReg sn.1 4 = K + 1 from hvn.1.1.2.2.2.2.2.1]
  refine ⟨hv4, hm4_5, h7_4, h8_4, h9_4, hcap4, ?_, ?_, ?_, ?_, ?_⟩
  · refine memHasRingData_preserved hRD2 fun sl hsl => ?_
    rw [← hm3]
    have hne : sl ≠ slotRow m idx pos (Kmax - n) ∧ sl ≠ slotRow m idx pos (Kmax - n) + 1 := by
      unfold slotRow seriesOffRow; omega
    exact hpres4 sl hne.1 hne.2 ((Nat.mul_le_mul_right (K + 1) hsl).trans hOffAM)
  · intro k hk
    have hdisj : slotAxis m k + 2 ≤ slotRow m idx pos (Kmax - n) ∨
        slotRow m idx pos (Kmax - n) + 2 ≤ slotAxis m k := by
      left; exact (slotAxis_add_two_le_offRow (by omega)).trans (by unfold slotRow; omega)
    rw [memPairJet_preserved hpres4 hdisj (hbd_a k hk), hm3]; exact hAx2 k hk
  · intro k hk
    by_cases hneg : (k + Kmax).toNat = Kmax - n
    · rw [hneg, hst4, hp3]; exact congrArg (bpRow rd iFin pos) (by omega)
    · have hdisj : slotRow m idx pos (k + Kmax).toNat + 2 ≤ slotRow m idx pos (Kmax - n) ∨
          slotRow m idx pos (Kmax - n) + 2 ≤ slotRow m idx pos (k + Kmax).toNat := by
        unfold slotRow; omega
      rw [memPairJet_preserved hpres4 hdisj (hbd_r _ (by omega)).1, hm3]
      by_cases hpos' : (k + Kmax).toNat = Kmax + n
      · rw [hpos', hst2, hp1]; exact congrArg (bpRow rd iFin pos) (by omega)
      · exact hrow2 k (by omega)
  · intro iPos' hiPos' hne rk hrk
    have hbd' : (slotRow m (iPos' / 2) (decide (iPos' % 2 = 1)) rk + 2) * (K + 1) ≤ Mlen :=
      (Nat.mul_le_mul_right (K + 1) (slotRow_add_two_le_offDP _ (by omega) hrk)).trans hM
    rw [memPairJet_preserved hpres4 (hslot_disj iPos' rk (Kmax - n) hne hrk (by omega)) hbd', hm3,
        memPairJet_preserved hpres2 (hslot_disj iPos' rk (Kmax + n) hne hrk (by omega)) hbd', hm1]
  · intro idx' hidx' hge
    have hle4 : (slotRow m idx pos (Kmax - n) + 2) * (K + 1) ≤ idx' :=
      (Nat.mul_le_mul_right (K + 1) (slotRow_add_two_le_offDP pos hidx_le (by omega))).trans hge
    have hle2 : (slotRow m idx pos (Kmax + n) + 2) * (K + 1) ≤ idx' :=
      (Nat.mul_le_mul_right (K + 1) (slotRow_add_two_le_offDP pos hidx_le (by omega))).trans hge
    rw [hnz4 idx' hidx' hle4, hm3, hnz2 idx' hidx' hle2, hm1]

lemma forRegCapStep_iterate_succ (r : ℕ) (body : MemState → MemState) (n : ℕ) (st0 : MemState) :
    (forRegCapStep r body)^[n + 1] st0 =
      (setIRegCap r (fun c => getIReg c r + 1) (body ((forRegCapStep r body)^[n] st0)).1,
       (body ((forRegCapStep r body)^[n] st0)).2.1,
       (body ((forRegCapStep r body)^[n] st0)).2.2) := by
  rw [Function.iterate_succ_apply']; rfl

/-- Single-row helper for `fillRowMem_jet`: fills row `iPos < 2 * (m + 1)`. -/
private lemma fillRowOuterStepFn_jet {ctx : RingCtx} {m K B Mlen iPos : ℕ} {si : MemState}
    {rd : RingData (Fin (m + 1)) (JetR ctx K)}
    (hiPos : iPos < 2 * (m + 1))
    (hv_i : ValidMemState ctx (K + 1) B Mlen si) (hdeg : 0 < ctx.2.length)
    (hm_i : getIReg si.1 5 = m) (h7_i : getIReg si.1 7 = iPos)
    (hM : seriesOffDP m * (K + 1) ≤ Mlen) (hC : seriesOffDP m * (K + 1) ≤ ctrlMemCap si.1)
    (hRD_i : MemHasRingData ctx m K si.2.2 rd)
    (hAx_i : ∀ k ≤ 2 * m + 7, memPairJet ctx K (slotAxis m k) si.2.2 = bpAxisNat rd k) :
    let so := fillRowOuterStepFn si
    ValidMemState ctx (K + 1) B Mlen so ∧
    getIReg so.1 5 = m ∧ getIReg so.1 7 = iPos ∧ getIReg so.1 9 = getIReg si.1 9 ∧
    ctrlMemCap so.1 = ctrlMemCap si.1 ∧
    MemHasRingData ctx m K so.2.2 rd ∧
    (∀ k ≤ 2 * m + 7, memPairJet ctx K (slotAxis m k) so.2.2 = bpAxisNat rd k) ∧
    (∀ k : ℤ, k.natAbs ≤ 2 * m + 7 →
      memPairJet ctx K (slotRow m (iPos / 2) (decide (iPos % 2 = 1)) (k + (2 * m + 7 : ℕ)).toNat) so.2.2 =
        bpRow rd ⟨iPos / 2, by omega⟩ (decide (iPos % 2 = 1)) k) ∧
    (∀ iPos' < 2 * (m + 1), iPos' ≠ iPos → ∀ rk < 4 * m + 15,
      memPairJet ctx K (slotRow m (iPos' / 2) (decide (iPos' % 2 = 1)) rk) so.2.2 =
        memPairJet ctx K (slotRow m (iPos' / 2) (decide (iPos' % 2 = 1)) rk) si.2.2) ∧
    (∀ idx < Mlen, seriesOffDP m * (K + 1) ≤ idx →
      so.2.2.getD idx (rZero ctx.2.length) = si.2.2.getD idx (rZero ctx.2.length)) := by
  set Kmax := 2 * m + 7
  have hlim2_le : 2 * m + 8 ≤ ctrlMemCap si.1 := by
    have h1 : 2 * m + 8 ≤ seriesOffDP m := by unfold seriesOffDP seriesOffRow seriesOffAxis; omega
    have h2 : seriesOffDP m ≤ seriesOffDP m * (K + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos K)
    omega
  set sr0 : MemState := (zeroIRegFn 8 si.1, si.2.1, si.2.2)
  have hv_r0 := memValidPres_zeroIReg (r := 8) (by decide) (by decide) (by decide) ctx (K + 1) B Mlen si hv_i
  have hlen_i := hv_i.1.1.2.2.2.1
  have hcap_r0 : ctrlMemCap sr0.1 = ctrlMemCap si.1 := by
    unfold ctrlMemCap sr0 zeroIRegFn
    rw [getIReg_set_ne hlen_i (by unfold numIRegs; omega) (by decide),
        getIReg_set_ne hlen_i (by unfold numIRegs; omega) (by decide),
        getIReg_set_ne hlen_i (by unfold numIRegs; omega) (by decide)]
  let istep := forRegCapStep 8 fillRowInnerStepFn
  have hinner : ∀ n ≤ 2 * m + 8,
      let sn := istep^[n] sr0
      ValidMemState ctx (K + 1) B Mlen sn ∧
      getIReg sn.1 5 = m ∧ getIReg sn.1 7 = iPos ∧ getIReg sn.1 8 = n ∧ getIReg sn.1 9 = getIReg si.1 9 ∧
      ctrlMemCap sn.1 = ctrlMemCap si.1 ∧
      MemHasRingData ctx m K sn.2.2 rd ∧
      (∀ k ≤ Kmax, memPairJet ctx K (slotAxis m k) sn.2.2 = bpAxisNat rd k) ∧
      (∀ k : ℤ, k.natAbs < n →
        memPairJet ctx K (slotRow m (iPos / 2) (decide (iPos % 2 = 1)) (k + Kmax).toNat) sn.2.2 =
          bpRow rd ⟨iPos / 2, by omega⟩ (decide (iPos % 2 = 1)) k) ∧
      (∀ iPos' < 2 * (m + 1), iPos' ≠ iPos → ∀ rk < 4 * m + 15,
        memPairJet ctx K (slotRow m (iPos' / 2) (decide (iPos' % 2 = 1)) rk) sn.2.2 =
          memPairJet ctx K (slotRow m (iPos' / 2) (decide (iPos' % 2 = 1)) rk) si.2.2) ∧
      (∀ idx' < Mlen, seriesOffDP m * (K + 1) ≤ idx' →
        sn.2.2.getD idx' (rZero ctx.2.length) = si.2.2.getD idx' (rZero ctx.2.length)) := by
    intro n hn
    induction n with
    | zero =>
      exact ⟨hv_r0, (getIReg_set_ne hlen_i (by unfold numIRegs; omega) (by decide)).trans hm_i,
        (getIReg_set_ne hlen_i (by unfold numIRegs; omega) (by decide)).trans h7_i,
        getIReg_set_eq hlen_i (by unfold numIRegs; omega),
        getIReg_set_ne hlen_i (by unfold numIRegs; omega) (by decide),
        hcap_r0, hRD_i, hAx_i, fun _ hk => by omega, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨hvn, hmn, h7n, h8n, h9n, hcapn, hRDn, hAxn, hrown, hothn, hnzn⟩ := ih (by omega)
      set sn := (forRegCapStep 8 fillRowInnerStepFn)^[n] sr0
      obtain ⟨s4, hs4⟩ := eq_step fillRowInnerStepFn sn
      have e4 := fillRowInnerStepFn_jet hiPos (by omega) hvn hdeg hmn h7n h8n hM (by rw [hcapn]; exact hC) hRDn hAxn hrown
      rw [hs4] at e4
      obtain ⟨hv4, hm4_5, h7_4, h8_4, h9_4, hcap4, hRD4, hAx4, hrow4, hoth4, hnz4⟩ := e4
      have hstep_eq : istep^[n + 1] sr0 = (setIRegCap 8 (fun c => getIReg c 8 + 1) s4.1, s4.2.1, s4.2.2) := by
        change (forRegCapStep 8 fillRowInnerStepFn)^[n + 1] sr0 = _
        rw [forRegCapStep_iterate_succ]; change (setIRegCap 8 _ (fillRowInnerStepFn sn).1, _, _) = _; rw [hs4]
      rw [hstep_eq]
      have hlen4 := hv4.1.1.2.2.2.1
      have hcap5 : ctrlMemCap (setIRegCap 8 (fun c => getIReg c 8 + 1) s4.1) = ctrlMemCap si.1 := by
        unfold ctrlMemCap setIRegCap
        rw [getIReg_set_ne hlen4 (by unfold numIRegs; omega) (by decide),
            getIReg_set_ne hlen4 (by unfold numIRegs; omega) (by decide),
            getIReg_set_ne hlen4 (by unfold numIRegs; omega) (by decide)]
        exact hcap4.trans hcapn
      refine ⟨memValidPres_setIRegCap (r := 8) (by decide) (by decide) (by decide) _ ctx (K + 1) B Mlen s4 hv4,
        (getIReg_set_ne hlen4 (by unfold numIRegs; omega) (by decide)).trans hm4_5,
        (getIReg_set_ne hlen4 (by unfold numIRegs; omega) (by decide)).trans h7_4, ?_,
        (getIReg_set_ne hlen4 (by unfold numIRegs; omega) (by decide)).trans (h9_4.trans h9n), hcap5,
        hRD4, hAx4, hrow4,
        fun iPos' hiPos' hne rk hrk => (hoth4 iPos' hiPos' hne rk hrk).trans (hothn iPos' hiPos' hne rk hrk),
        fun idx' hidx' hge => (hnz4 idx' hidx' hge).trans (hnzn idx' hidx' hge)⟩
      dsimp only [setIRegCap]
      rw [getIReg_set_eq hlen4 (by unfold numIRegs; omega), h8_4, hcap4, hcapn, Nat.min_eq_left (by omega)]
  obtain ⟨hvN, hmN, h7N, _, h9N, hcapN, hRDN, hAxN, hrowN, hothN, hnzN⟩ := hinner (2 * m + 8) le_rfl
  set sr1 := istep^[2 * m + 8] sr0
  have hres_eq : fillRowOuterStepFn si = (zeroIRegFn 8 sr1.1, sr1.2.1, sr1.2.2) := by
    unfold fillRowOuterStepFn forRegCapFn; dsimp only; rw [hm_i, Nat.min_eq_left hlim2_le]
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
    hcapF, hRDN, hAxN, fun k hk => hrowN k (by omega), hothN, hnzN⟩

/-- Phase B exactness: `fillRowMemFn` fills `slotRow m i.val pos (k + (2*m + 7)).toNat` with
`bpRow rd i pos k` for all `i : Fin (m + 1), pos : Bool, k : ℤ` with `k.natAbs ≤ 2*m + 7`,
preserving `MemHasRingData`, `axisTable`, all `nz` flags, and `ireg[5], ireg[9]`. -/
lemma fillRowMem_jet {ctx : RingCtx} {m K B Mlen : ℕ} {st : MemState}
    {rd : RingData (Fin (m + 1)) (JetR ctx K)}
    (hv : ValidMemState ctx (K + 1) B Mlen st) (hdeg : 0 < ctx.2.length)
    (hm : getIReg st.1 5 = m) (hM : seriesOffDP m * (K + 1) ≤ Mlen)
    (hC : seriesOffDP m * (K + 1) ≤ ctrlMemCap st.1)
    (hRD : MemHasRingData ctx m K st.2.2 rd)
    (hAx : ∀ k ≤ 2 * m + 7, memPairJet ctx K (slotAxis m k) st.2.2 = bpAxisNat rd k) :
    let res := fillRowMemFn st
    ValidMemState ctx (K + 1) B Mlen res ∧
    getIReg res.1 5 = m ∧ getIReg res.1 9 = getIReg st.1 9 ∧ ctrlMemCap res.1 = ctrlMemCap st.1 ∧
    MemHasRingData ctx m K res.2.2 rd ∧
    (∀ k ≤ 2 * m + 7, memPairJet ctx K (slotAxis m k) res.2.2 = bpAxisNat rd k) ∧
    (∀ (i : Fin (m + 1)) (pos : Bool) (k : ℤ), k.natAbs ≤ 2 * m + 7 →
      memPairJet ctx K (slotRow m i.val pos (k + (2 * m + 7 : ℕ)).toNat) res.2.2 = bpRow rd i pos k) ∧
    (∀ idx < Mlen, seriesOffDP m * (K + 1) ≤ idx →
      res.2.2.getD idx (rZero ctx.2.length) = st.2.2.getD idx (rZero ctx.2.length)) := by
  set Kmax := 2 * m + 7
  have hlim1_le : 2 * (m + 1) ≤ ctrlMemCap st.1 := by
    have h1 : 2 * (m + 1) ≤ seriesOffDP m := by unfold seriesOffDP seriesOffRow seriesOffAxis; nlinarith
    have h2 : seriesOffDP m ≤ seriesOffDP m * (K + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos K)
    omega
  set st0 : MemState := (zeroIRegFn 7 st.1, st.2.1, st.2.2)
  have hv0 := memValidPres_zeroIReg (r := 7) (by decide) (by decide) (by decide) ctx (K + 1) B Mlen st hv
  have hlen0 := hv.1.1.2.2.2.1
  have hcap0 : ctrlMemCap st0.1 = ctrlMemCap st.1 := by
    unfold ctrlMemCap st0 zeroIRegFn
    rw [getIReg_set_ne hlen0 (by unfold numIRegs; omega) (by decide),
        getIReg_set_ne hlen0 (by unfold numIRegs; omega) (by decide),
        getIReg_set_ne hlen0 (by unfold numIRegs; omega) (by decide)]
  let ostep := forRegCapStep 7 fillRowOuterStepFn
  have houter : ∀ n (hn : n ≤ 2 * (m + 1)),
      let sn := ostep^[n] st0
      ValidMemState ctx (K + 1) B Mlen sn ∧
      getIReg sn.1 5 = m ∧ getIReg sn.1 7 = n ∧ getIReg sn.1 9 = getIReg st.1 9 ∧
      ctrlMemCap sn.1 = ctrlMemCap st.1 ∧
      MemHasRingData ctx m K sn.2.2 rd ∧
      (∀ k ≤ Kmax, memPairJet ctx K (slotAxis m k) sn.2.2 = bpAxisNat rd k) ∧
      (∀ iPos (hiPos : iPos < n), ∀ k : ℤ, k.natAbs ≤ Kmax →
        memPairJet ctx K (slotRow m (iPos / 2) (decide (iPos % 2 = 1)) (k + Kmax).toNat) sn.2.2 =
          bpRow rd ⟨iPos / 2, by omega⟩ (decide (iPos % 2 = 1)) k) ∧
      (∀ idx < Mlen, seriesOffDP m * (K + 1) ≤ idx →
        sn.2.2.getD idx (rZero ctx.2.length) = st.2.2.getD idx (rZero ctx.2.length)) := by
    intro n hn
    induction n with
    | zero =>
      exact ⟨hv0, (getIReg_set_ne hlen0 (by unfold numIRegs; omega) (by decide)).trans hm,
        getIReg_set_eq hlen0 (by unfold numIRegs; omega),
        getIReg_set_ne hlen0 (by unfold numIRegs; omega) (by decide),
        hcap0, hRD, hAx, fun _ hlt => by omega, fun _ _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨hvn, hmn, h7n, h9n, hcapn, hRDn, hAxn, hrown, hnzn⟩ := ih (by omega)
      set sn := ostep^[n] st0
      obtain ⟨hvo, hmo, h7o, h9o, hcapo, hRDo, hAxo, hrow_cur, hoth, hnzo⟩ :=
        fillRowOuterStepFn_jet (by omega) hvn hdeg hmn h7n hM (by rw [hcapn]; exact hC) hRDn hAxn
      set so := fillRowOuterStepFn sn
      rw [show ostep^[n + 1] st0 = (setIRegCap 7 (fun c => getIReg c 7 + 1) so.1, so.2.1, so.2.2) from
        forRegCapStep_iterate_succ 7 fillRowOuterStepFn n st0]
      have hleno := hvo.1.1.2.2.2.1
      have hcapo' : ctrlMemCap (setIRegCap 7 (fun c => getIReg c 7 + 1) so.1) = ctrlMemCap st.1 := by
        unfold ctrlMemCap setIRegCap
        rw [getIReg_set_ne hleno (by unfold numIRegs; omega) (by decide),
            getIReg_set_ne hleno (by unfold numIRegs; omega) (by decide),
            getIReg_set_ne hleno (by unfold numIRegs; omega) (by decide)]
        exact hcapo.trans hcapn
      refine ⟨memValidPres_setIRegCap (r := 7) (by decide) (by decide) (by decide) _ ctx (K + 1) B Mlen so hvo,
        (getIReg_set_ne hleno (by unfold numIRegs; omega) (by decide)).trans hmo, ?_,
        (getIReg_set_ne hleno (by unfold numIRegs; omega) (by decide)).trans (h9o.trans h9n),
        hcapo', hRDo, hAxo, ?_, fun idx hidx hge => (hnzo idx hidx hge).trans (hnzn idx hidx hge)⟩
      · dsimp only [setIRegCap]
        rw [getIReg_set_eq hleno (by unfold numIRegs; omega), h7o, hcapo, hcapn, Nat.min_eq_left (by omega)]
      · intro iPos hiPos k hk
        by_cases heq : iPos = n
        · subst heq; exact hrow_cur k hk
        · rw [hoth iPos (by omega) heq _ (by omega)]; exact hrown iPos (by omega) k hk
  obtain ⟨hvN, hmN, _, h9N, hcapN, hRDN, hAxN, hrowN, hnzN⟩ := houter (2 * (m + 1)) le_rfl
  set st1 := ostep^[2 * (m + 1)] st0
  have hres_eq : fillRowMemFn st = (zeroIRegFn 7 st1.1, st1.2.1, st1.2.2) := by
    unfold fillRowMemFn forRegCapFn; dsimp only; rw [hm, Nat.min_eq_left hlim1_le]
  rw [hres_eq]
  have hlen1 := hvN.1.1.2.2.2.1
  have hcapF : ctrlMemCap (zeroIRegFn 7 st1.1) = ctrlMemCap st.1 := by
    unfold ctrlMemCap zeroIRegFn
    rw [getIReg_set_ne hlen1 (by unfold numIRegs; omega) (by decide),
        getIReg_set_ne hlen1 (by unfold numIRegs; omega) (by decide),
        getIReg_set_ne hlen1 (by unfold numIRegs; omega) (by decide)]
    exact hcapN
  refine ⟨memValidPres_zeroIReg (r := 7) (by decide) (by decide) (by decide) ctx (K + 1) B Mlen st1 hvN,
    (getIReg_set_ne hlen1 (by unfold numIRegs; omega) (by decide)).trans hmN,
    (getIReg_set_ne hlen1 (by unfold numIRegs; omega) (by decide)).trans h9N,
    hcapF, hRDN, hAxN, ?_, hnzN⟩
  intro i pos k hk
  set iPos := 2 * i.val + if pos then 1 else 0
  have hiPos : iPos < 2 * (m + 1) := by dsimp only [iPos]; split_ifs <;> omega
  have hdiv : iPos / 2 = i.val := by dsimp only [iPos]; split_ifs <;> omega
  have hmod : decide (iPos % 2 = 1) = pos := by dsimp only [iPos]; cases pos <;> simp [Nat.add_mod]
  have h := hrowN iPos hiPos k hk
  simp only [hdiv, hmod] at h
  exact h

/-! #### Phase C: Memoized DP Table Fill (`fillDPMemFn`) -/

/-- Exact agreement predicate for the `nz` flags stored in the tail of `mem` at indices
`idxNzT m (K+1) p3 code kIdx` and `idxNzP m (K+1) p3 code kIdx`. -/
def MemHasNzGrid (ctx : RingCtx) (m K p3 : ℕ) (mem : List RingElem)
    (nzGrid : List (List (Bool × Bool))) : Prop :=
  ∀ code < p3, ∀ kIdx < 2 * m + 13,
    decide ((mem.getD (idxNzT m (K + 1) p3 code kIdx) (rZero ctx.2.length)).getD 0 0 ≠ 0) =
      ((nzGrid.getD code []).getD kIdx (false, false)).1 ∧
    decide ((mem.getD (idxNzP m (K + 1) p3 code kIdx) (rZero ctx.2.length)).getD 0 0 ≠ 0) =
      ((nzGrid.getD code []).getD kIdx (false, false)).2

lemma idxNzT_bounds {m L p3 code kIdx : ℕ} (hc : code < p3) (hk : kIdx < 2 * m + 13) :
    seriesNzBase m L p3 ≤ idxNzT m L p3 code kIdx ∧
    idxNzT m L p3 code kIdx < seriesMemLen m L p3 := by
  unfold idxNzT seriesMemLen
  have h1 : code * (2 * m + 13) + kIdx + 1 ≤ (code + 1) * (2 * m + 13) := by nlinarith
  have h2 : (code + 1) * (2 * m + 13) ≤ p3 * (2 * m + 13) := Nat.mul_le_mul_right _ hc
  have h3 : 2 * (code * (2 * m + 13) + kIdx) + 2 ≤ 2 * p3 * (2 * m + 13) := by nlinarith
  omega

lemma idxNzP_bounds {m L p3 code kIdx : ℕ} (hc : code < p3) (hk : kIdx < 2 * m + 13) :
    seriesNzBase m L p3 ≤ idxNzP m L p3 code kIdx ∧
    idxNzP m L p3 code kIdx < seriesMemLen m L p3 := by
  unfold idxNzP seriesMemLen
  have h1 : code * (2 * m + 13) + kIdx + 1 ≤ (code + 1) * (2 * m + 13) := by nlinarith
  have h2 : (code + 1) * (2 * m + 13) ≤ p3 * (2 * m + 13) := Nat.mul_le_mul_right _ hc
  have h3 : 2 * (code * (2 * m + 13) + kIdx) + 2 ≤ 2 * p3 * (2 * m + 13) := by nlinarith
  omega

lemma memHasNzGrid_preserved {ctx : RingCtx} {m K p3 Mlen : ℕ} {mem mem' : List RingElem}
    {nzGrid : List (List (Bool × Bool))} (hNz : MemHasNzGrid ctx m K p3 mem nzGrid)
    (hM : seriesMemLen m (K + 1) p3 ≤ Mlen)
    (hpres : ∀ idx < Mlen, seriesNzBase m (K + 1) p3 ≤ idx →
      mem'.getD idx (rZero ctx.2.length) = mem.getD idx (rZero ctx.2.length)) :
    MemHasNzGrid ctx m K p3 mem' nzGrid := fun code hc kIdx hk => by
  have ht := idxNzT_bounds (L := K + 1) hc hk
  have hp := idxNzP_bounds (L := K + 1) hc hk
  rw [hpres _ (lt_of_lt_of_le ht.2 hM) ht.1, hpres _ (lt_of_lt_of_le hp.2 hM) hp.1]
  exact hNz code hc kIdx hk

lemma slotDP_disj {m c1 k1 c2 k2 : ℕ} (hk1 : k1 < 2 * m + 13) (hk2 : k2 < 2 * m + 13)
    (hne : c1 ≠ c2 ∨ k1 ≠ k2) :
    slotDP m c1 k1 + 2 ≤ slotDP m c2 k2 ∨ slotDP m c2 k2 + 2 ≤ slotDP m c1 k1 := by
  unfold slotDP
  by_cases hlt : c1 < c2
  · left; have : c1 * (2 * m + 13) + k1 + 1 ≤ c2 * (2 * m + 13) := by nlinarith
    omega
  · by_cases hgt : c2 < c1
    · right; have : c2 * (2 * m + 13) + k2 + 1 ≤ c1 * (2 * m + 13) := by nlinarith
      omega
    · have hceq : c1 = c2 := by omega
      subst hceq
      have hkne : k1 ≠ k2 := hne.resolve_left (fun h => h rfl)
      omega

end DenomMemoSeriesVM

end Sqrt12.DenomMemoVM
