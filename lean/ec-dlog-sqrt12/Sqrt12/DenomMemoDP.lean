import Sqrt12.DenomMemoDP1

namespace Sqrt12.DenomMemoVM

open scoped BigOperators Polynomial
open ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT ECSolve.TraceCRT.BinaryPT.StackVM
open ECSolve.TraceCRT.BinaryPT.SingleTape
open Sqrt12.TwoZoneTape Sqrt12.TwoZoneDSL Sqrt12.PTKit Sqrt12.PadicLift Sqrt12.SeriesOps
open Sqrt12.ArrayScanVM Sqrt12.OuterArrayVM
open Sqrt12.ExplicitDenom Sqrt12.CurveNetBridgePT

section DenomMemoSeriesVM
lemma bpPairStepCoreMemFn_jet {fP fP1 fP2 fQ fQ1 fQ2 : Ctrl → ℕ} {negQ : Bool}
    {pivotFn : MemState → MemState}
    {ctx : RingCtx} {K B Mlen : ℕ} {st : MemState}
    {hd : BddPair (JetR ctx K)}
    (hv : ValidMemState ctx (K + 1) B Mlen st)
    (hkeep : ∀ c, (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg c k = getIReg st.1 k) →
      fP c = fP st.1 ∧ fP1 c = fP1 st.1 ∧ fP2 c = fP2 st.1 ∧
      fQ c = fQ st.1 ∧ fQ1 c = fQ1 st.1 ∧ fQ2 c = fQ2 st.1)
    (hbd : (fP st.1 + 2) * (K + 1) ≤ Mlen ∧ (fP st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1 ∧
      (fP1 st.1 + 2) * (K + 1) ≤ Mlen ∧ (fP1 st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1 ∧
      (fP2 st.1 + 2) * (K + 1) ≤ Mlen ∧ (fP2 st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1 ∧
      (fQ st.1 + 2) * (K + 1) ≤ Mlen ∧ (fQ st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1 ∧
      (fQ1 st.1 + 2) * (K + 1) ≤ Mlen ∧ (fQ1 st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1 ∧
      (fQ2 st.1 + 2) * (K + 1) ≤ Mlen ∧ (fQ2 st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1)
    (hpiv : ∀ st' : MemState, ValidMemState ctx (K + 1) B Mlen st' →
      st'.2.2 = st.2.2 →
      (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg st'.1 k = getIReg st.1 k) →
      ValidMemState ctx (K + 1) B Mlen (pivotFn st') ∧
      (pivotFn st').2.2 = st'.2.2 ∧
      (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg (pivotFn st').1 k = getIReg st'.1 k) ∧
      pairJet ctx K pTmp1 (pivotFn st').2.1 = hd ∧
      pairJet ctx K pAcc1 (pivotFn st').2.1 = pairJet ctx K pAcc1 st'.2.1) :
    let res := bpPairStepCoreMemFn fP fP1 fP2 fQ fQ1 fQ2 negQ pivotFn st
    ValidMemState ctx (K + 1) B Mlen res ∧
    res.2.2 = st.2.2 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg res.1 k = getIReg st.1 k) ∧
    pairJet ctx K pAcc1 res.2.1 =
      bpPairStep hd
        (memPairJet ctx K (fP st.1) st.2.2)
        (memPairJet ctx K (fP1 st.1) st.2.2)
        (memPairJet ctx K (fP2 st.1) st.2.2)
        (if negQ then bpNeg (memPairJet ctx K (fQ st.1) st.2.2) else memPairJet ctx K (fQ st.1) st.2.2)
        (if negQ then bpNeg (memPairJet ctx K (fQ1 st.1) st.2.2) else memPairJet ctx K (fQ1 st.1) st.2.2)
        (if negQ then bpNeg (memPairJet ctx K (fQ2 st.1) st.2.2) else memPairJet ctx K (fQ2 st.1) st.2.2) := by
  have hcap_eq : ∀ st' : MemState, ValidMemState ctx (K + 1) B Mlen st' →
      (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg st'.1 k = getIReg st.1 k) →
      ctrlMemCap st'.1 = ctrlMemCap st.1 := fun st' hv' hir => by
    unfold ctrlMemCap
    rw [hir 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
        hir 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
        show getIReg st'.1 4 = K + 1 from hv'.1.1.2.2.2.2.2.1,
        show getIReg st.1 4 = K + 1 from hv.1.1.2.2.2.2.2.1]
  have hP_s : ∀ (p : ℕ × ℕ) (rs1 rs2 : List Row),
      colJet ctx K p.1 rs1 = colJet ctx K p.1 rs2 →
      colJet ctx K p.2 rs1 = colJet ctx K p.2 rs2 →
      pairJet ctx K p rs1 = pairJet ctx K p rs2 := fun p rs1 rs2 h1 h2 => Prod.ext h1 h2
  obtain ⟨s1, hs1⟩ := eq_step (loadPairOptNeg pAcc1 negQ fQ1) st
  have e1 := loadPairOptNeg_jet (p := pAcc1) (neg := negQ) (slotFn := fQ1)
    (by decide) (by decide) (by decide) hv hbd.2.2.2.2.2.2.2.2.1 hbd.2.2.2.2.2.2.2.2.2.1
  rw [hs1] at e1; obtain ⟨hv1, hm1, hir1, h1, _⟩ := e1
  have hk1 := hkeep s1.1 hir1; have hc1 := hcap_eq s1 hv1 hir1
  obtain ⟨s2, hs2⟩ := eq_step (loadPairOptNeg pTmp1 negQ fQ2) s1
  have e2 := loadPairOptNeg_jet (p := pTmp1) (neg := negQ) (slotFn := fQ2)
    (by decide) (by decide) (by decide) hv1 (by rw [hk1.2.2.2.2.2]; exact hbd.2.2.2.2.2.2.2.2.2.2.1)
    (by rw [hk1.2.2.2.2.2, hc1]; exact hbd.2.2.2.2.2.2.2.2.2.2.2)
  rw [hs2] at e2; obtain ⟨hv2, hm2, hir2, h2, hfr2⟩ := e2
  obtain ⟨s3, hs3⟩ := eq_step (bpMulAoSFn pAcc1 pTmp1) s2
  have e3 := bpMulAoSFn_jet (p := pAcc1) (q := pTmp1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hv2
  rw [hs3] at e3; obtain ⟨hv3, hm3, hir3, h3, _⟩ := e3
  obtain ⟨s4, hs4⟩ := eq_step (bpNegAoSFn pAcc1) s3
  have e4 := bpNegAoSFn_jet (p := pAcc1) (by decide) (by decide) (by decide) hv3
  rw [hs4] at e4; obtain ⟨hv4, hm4, hir4, h4, _⟩ := e4
  have hir14 : ∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg s4.1 k = getIReg st.1 k :=
    fun k hk a b c d e => (hir4 k hk a b).trans ((hir3 k hk a b).trans ((hir2 k hk a b c d e).trans (hir1 k hk a b c d e)))
  have hmem4 : s4.2.2 = st.2.2 := hm4.trans (hm3.trans (hm2.trans hm1))
  have hk4 := hkeep s4.1 hir14; have hc4 := hcap_eq s4 hv4 hir14
  obtain ⟨s5, hs5⟩ := eq_step (loadPairCtrl pTmp1 fP) s4
  have e5 := loadPairCtrl_jet (p := pTmp1) (slotFn := fP)
    (by unfold pTmp1 numSlots; omega) (by unfold pTmp1 numSlots; omega) (by decide)
    hv4 (by rw [hk4.1]; exact hbd.1) (by rw [hk4.1, hc4]; exact hbd.2.1)
  rw [hs5] at e5; obtain ⟨hv5, hm5, hir5, h5, hfr5⟩ := e5
  obtain ⟨s6, hs6⟩ := eq_step (bpPow2AoSFn pTmp1) s5
  have e6 := bpPow2AoSFn_jet (p := pTmp1) (by decide) (by decide) (by decide) hv5
  rw [hs6] at e6; obtain ⟨hv6, hm6, hir6, h6, hfr6⟩ := e6
  obtain ⟨s7, hs7⟩ := eq_step (bpMulAoSFn pAcc1 pTmp1) s6
  have e7 := bpMulAoSFn_jet (p := pAcc1) (q := pTmp1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hv6
  rw [hs7] at e7; obtain ⟨hv7, hm7, hir7, h7, _⟩ := e7
  have hir17 : ∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg s7.1 k = getIReg st.1 k :=
    fun k hk a b c d e => (hir7 k hk a b).trans ((hir6 k hk a b).trans ((hir5 k hk a b c d e).trans (hir14 k hk a b c d e)))
  have hmem7 : s7.2.2 = st.2.2 := hm7.trans (hm6.trans (hm5.trans hmem4))
  have hk7 := hkeep s7.1 hir17; have hc7 := hcap_eq s7 hv7 hir17
  obtain ⟨s8, hs8⟩ := eq_step (loadPairCtrl pAcc2 fP1) s7
  have e8 := loadPairCtrl_jet (p := pAcc2) (slotFn := fP1)
    (by unfold pAcc2 numSlots; omega) (by unfold pAcc2 numSlots; omega) (by decide)
    hv7 (by rw [hk7.2.1]; exact hbd.2.2.1) (by rw [hk7.2.1, hc7]; exact hbd.2.2.2.1)
  rw [hs8] at e8; obtain ⟨hv8, hm8, hir8, h8, hfr8⟩ := e8
  have hir18 : ∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg s8.1 k = getIReg st.1 k :=
    fun k hk a b c d e => (hir8 k hk a b c d e).trans (hir17 k hk a b c d e)
  have hmem8 : s8.2.2 = st.2.2 := hm8.trans hmem7
  have hk8 := hkeep s8.1 hir18; have hc8 := hcap_eq s8 hv8 hir18
  obtain ⟨s9, hs9⟩ := eq_step (loadPairCtrl pTmp1 fP2) s8
  have e9 := loadPairCtrl_jet (p := pTmp1) (slotFn := fP2)
    (by unfold pTmp1 numSlots; omega) (by unfold pTmp1 numSlots; omega) (by decide)
    hv8 (by rw [hk8.2.2.1]; exact hbd.2.2.2.2.1) (by rw [hk8.2.2.1, hc8]; exact hbd.2.2.2.2.2.1)
  rw [hs9] at e9; obtain ⟨hv9, hm9, hir9, h9, hfr9⟩ := e9
  obtain ⟨s10, hs10⟩ := eq_step (bpMulAoSFn pAcc2 pTmp1) s9
  have e10 := bpMulAoSFn_jet (p := pAcc2) (q := pTmp1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hv9
  rw [hs10] at e10; obtain ⟨hv10, hm10, hir10, h10, hfr10⟩ := e10
  obtain ⟨s11, hs11⟩ := eq_step (bpNegAoSFn pAcc2) s10
  have e11 := bpNegAoSFn_jet (p := pAcc2) (by decide) (by decide) (by decide) hv10
  rw [hs11] at e11; obtain ⟨hv11, hm11, hir11, h11, hfr11⟩ := e11
  have hir111 : ∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg s11.1 k = getIReg st.1 k :=
    fun k hk a b c d e => (hir11 k hk a b).trans ((hir10 k hk a b).trans ((hir9 k hk a b c d e).trans (hir18 k hk a b c d e)))
  have hmem11 : s11.2.2 = st.2.2 := hm11.trans (hm10.trans (hm9.trans hmem8))
  have hk11 := hkeep s11.1 hir111; have hc11 := hcap_eq s11 hv11 hir111
  obtain ⟨s12, hs12⟩ := eq_step (loadPairOptNeg pTmp1 negQ fQ) s11
  have e12 := loadPairOptNeg_jet (p := pTmp1) (neg := negQ) (slotFn := fQ)
    (by decide) (by decide) (by decide) hv11 (by rw [hk11.2.2.2.1]; exact hbd.2.2.2.2.2.2.1)
    (by rw [hk11.2.2.2.1, hc11]; exact hbd.2.2.2.2.2.2.2.1)
  rw [hs12] at e12; obtain ⟨hv12, hm12, hir12, h12, hfr12⟩ := e12
  obtain ⟨s13, hs13⟩ := eq_step (bpPow2AoSFn pTmp1) s12
  have e13 := bpPow2AoSFn_jet (p := pTmp1) (by decide) (by decide) (by decide) hv12
  rw [hs13] at e13; obtain ⟨hv13, hm13, hir13, h13, hfr13⟩ := e13
  obtain ⟨s14, hs14⟩ := eq_step (bpMulAoSFn pAcc2 pTmp1) s13
  have e14 := bpMulAoSFn_jet (p := pAcc2) (q := pTmp1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hv13
  rw [hs14] at e14; obtain ⟨hv14, hm14, hir14', h14, hfr14⟩ := e14
  obtain ⟨s15, hs15⟩ := eq_step (bpSubAoSFn pAcc1 pAcc2) s14
  have e15 := bpSubAoSFn_jet (p := pAcc1) (q := pAcc2)
    (by decide) (by decide) (by decide) (by decide) (by decide) hv14
  rw [hs15] at e15; obtain ⟨hv15, hm15, hir15, h15, _⟩ := e15
  have hir115 : ∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg s15.1 k = getIReg st.1 k :=
    fun k hk a b c d e => (hir15 k hk a b).trans ((hir14' k hk a b).trans ((hir13 k hk a b).trans
      ((hir12 k hk a b c d e).trans (hir111 k hk a b c d e))))
  have hmem15 : s15.2.2 = st.2.2 := hm15.trans (hm14.trans (hm13.trans (hm12.trans hmem11)))
  obtain ⟨s16, hs16⟩ := eq_step pivotFn s15
  have e16 := hpiv s15 hv15 hmem15 hir115
  rw [hs16] at e16; obtain ⟨hv16, hm16, hir16, hp16_tmp, hp16_acc⟩ := e16
  obtain ⟨s17, hs17⟩ := eq_step (bpByPivotAoSFn pTmp1 pAcc1) s16
  have e17 := bpByPivotAoSFn_jet (piv := pTmp1) (h := pAcc1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hv16
  rw [hs17] at e17; obtain ⟨hv17, hm17', hir17', h17, _⟩ := e17
  have hres_eq : bpPairStepCoreMemFn fP fP1 fP2 fQ fQ1 fQ2 negQ pivotFn st = s17 := by
    simp only [bpPairStepCoreMemFn, Function.comp_apply, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8,
      hs9, hs10, hs11, hs12, hs13, hs14, hs15, hs16, hs17]
  rw [hres_eq]
  refine ⟨hv17, hm17'.trans (hm16.trans hmem15),
    fun k hk a b c d e => (hir17' k hk a b).trans ((hir16 k hk a b c d e).trans (hir115 k hk a b c d e)), ?_⟩
  have hacc1_7 : pairJet ctx K pAcc1 s7.2.1 =
      bpMul (bpNeg (bpMul
        (if negQ then bpNeg (memPairJet ctx K (fQ1 st.1) st.2.2) else memPairJet ctx K (fQ1 st.1) st.2.2)
        (if negQ then bpNeg (memPairJet ctx K (fQ2 st.1) st.2.2) else memPairJet ctx K (fQ2 st.1) st.2.2)))
        (bpPow (memPairJet ctx K (fP st.1) st.2.2) 2) := by
    have hacc1_6 : pairJet ctx K pAcc1 s6.2.1 = pairJet ctx K pAcc1 s4.2.1 :=
      hP_s pAcc1 _ _
        ((hfr6 pAcc1.1 (by unfold pAcc1 numSlots; omega) (by decide) (by decide) (by decide) (by decide)).trans
          (hfr5 pAcc1.1 (by unfold pAcc1 numSlots; omega) (by decide) (by decide)))
        ((hfr6 pAcc1.2 (by unfold pAcc1 numSlots; omega) (by decide) (by decide) (by decide) (by decide)).trans
          (hfr5 pAcc1.2 (by unfold pAcc1 numSlots; omega) (by decide) (by decide)))
    have hacc1_2 : pairJet ctx K pAcc1 s2.2.1 = pairJet ctx K pAcc1 s1.2.1 :=
      hP_s pAcc1 _ _
        (hfr2 pAcc1.1 (by unfold pAcc1 numSlots; omega) (by decide) (by decide) (by decide))
        (hfr2 pAcc1.2 (by unfold pAcc1 numSlots; omega) (by decide) (by decide) (by decide))
    rw [h7, hacc1_6, h4, h3, hacc1_2, h1, h2, hk1.2.2.2.2.2, hm1, h6, h5, hk4.1, hmem4]
  have hacc1_14 : pairJet ctx K pAcc1 s14.2.1 = pairJet ctx K pAcc1 s7.2.1 :=
    hP_s pAcc1 _ _
      ((hfr14 pAcc1.1 (by unfold pAcc1 numSlots; omega) (by decide) (by decide) (by decide) (by decide)).trans
        ((hfr13 pAcc1.1 (by unfold pAcc1 numSlots; omega) (by decide) (by decide) (by decide) (by decide)).trans
          ((hfr12 pAcc1.1 (by unfold pAcc1 numSlots; omega) (by decide) (by decide) (by decide)).trans
            ((hfr11 pAcc1.1 (by unfold pAcc1 numSlots; omega) (by decide) (by decide)).trans
              ((hfr10 pAcc1.1 (by unfold pAcc1 numSlots; omega) (by decide) (by decide) (by decide) (by decide)).trans
                ((hfr9 pAcc1.1 (by unfold pAcc1 numSlots; omega) (by decide) (by decide)).trans
                  (hfr8 pAcc1.1 (by unfold pAcc1 numSlots; omega) (by decide) (by decide))))))))
      ((hfr14 pAcc1.2 (by unfold pAcc1 numSlots; omega) (by decide) (by decide) (by decide) (by decide)).trans
        ((hfr13 pAcc1.2 (by unfold pAcc1 numSlots; omega) (by decide) (by decide) (by decide) (by decide)).trans
          ((hfr12 pAcc1.2 (by unfold pAcc1 numSlots; omega) (by decide) (by decide) (by decide)).trans
            ((hfr11 pAcc1.2 (by unfold pAcc1 numSlots; omega) (by decide) (by decide)).trans
              ((hfr10 pAcc1.2 (by unfold pAcc1 numSlots; omega) (by decide) (by decide) (by decide) (by decide)).trans
                ((hfr9 pAcc1.2 (by unfold pAcc1 numSlots; omega) (by decide) (by decide)).trans
                  (hfr8 pAcc1.2 (by unfold pAcc1 numSlots; omega) (by decide) (by decide))))))))
  have hacc2_14 : pairJet ctx K pAcc2 s14.2.1 =
      bpMul (bpNeg (bpMul (memPairJet ctx K (fP1 st.1) st.2.2) (memPairJet ctx K (fP2 st.1) st.2.2)))
        (bpPow (if negQ then bpNeg (memPairJet ctx K (fQ st.1) st.2.2) else memPairJet ctx K (fQ st.1) st.2.2) 2) := by
    have hacc2_13 : pairJet ctx K pAcc2 s13.2.1 = pairJet ctx K pAcc2 s11.2.1 :=
      hP_s pAcc2 _ _
        ((hfr13 pAcc2.1 (by unfold pAcc2 numSlots; omega) (by decide) (by decide) (by decide) (by decide)).trans
          (hfr12 pAcc2.1 (by unfold pAcc2 numSlots; omega) (by decide) (by decide) (by decide)))
        ((hfr13 pAcc2.2 (by unfold pAcc2 numSlots; omega) (by decide) (by decide) (by decide) (by decide)).trans
          (hfr12 pAcc2.2 (by unfold pAcc2 numSlots; omega) (by decide) (by decide) (by decide)))
    have hacc2_9 : pairJet ctx K pAcc2 s9.2.1 = pairJet ctx K pAcc2 s8.2.1 :=
      hP_s pAcc2 _ _
        (hfr9 pAcc2.1 (by unfold pAcc2 numSlots; omega) (by decide) (by decide))
        (hfr9 pAcc2.2 (by unfold pAcc2 numSlots; omega) (by decide) (by decide))
    rw [h14, hacc2_13, h11, h10, hacc2_9, h8, hk7.2.1, hmem7, h9, hk8.2.2.1, hmem8, h13, h12, hk11.2.2.2.1, hmem11]
  unfold bpPairStep
  rw [h17, hp16_tmp, hp16_acc, h15, hacc1_14, hacc1_7, hacc2_14]

lemma bpWardLeftMemFn_jet {fA fB fC fD : Ctrl → ℕ}
    {ctx : RingCtx} {K B Mlen : ℕ} {st : MemState}
    (hv : ValidMemState ctx (K + 1) B Mlen st)
    (hkeep : ∀ c, (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg c k = getIReg st.1 k) →
      fB c = fB st.1 ∧ fC c = fC st.1 ∧ fD c = fD st.1)
    (hA : (fA st.1 + 2) * (K + 1) ≤ Mlen ∧ (fA st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1)
    (hB : (fB st.1 + 2) * (K + 1) ≤ Mlen ∧ (fB st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1)
    (hC : (fC st.1 + 2) * (K + 1) ≤ Mlen ∧ (fC st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1)
    (hD : (fD st.1 + 2) * (K + 1) ≤ Mlen ∧ (fD st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1) :
    let res := bpWardLeftMemFn fA fB fC fD st
    ValidMemState ctx (K + 1) B Mlen res ∧
    res.2.2 = st.2.2 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg res.1 k = getIReg st.1 k) ∧
    pairJet ctx K pAcc1 res.2.1 =
      bpMul (bpMul (bpMul (memPairJet ctx K (fA st.1) st.2.2) (memPairJet ctx K (fB st.1) st.2.2))
        (memPairJet ctx K (fC st.1) st.2.2)) (memPairJet ctx K (fD st.1) st.2.2) := by
  have hcap_eq : ∀ st' : MemState, ValidMemState ctx (K + 1) B Mlen st' →
      (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg st'.1 k = getIReg st.1 k) →
      ctrlMemCap st'.1 = ctrlMemCap st.1 := fun st' hv' hir => by
    unfold ctrlMemCap
    rw [hir 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
        hir 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
        show getIReg st'.1 4 = K + 1 from hv'.1.1.2.2.2.2.2.1,
        show getIReg st.1 4 = K + 1 from hv.1.1.2.2.2.2.2.1]
  have hP_s : ∀ (p : ℕ × ℕ) (rs1 rs2 : List Row),
      colJet ctx K p.1 rs1 = colJet ctx K p.1 rs2 → colJet ctx K p.2 rs1 = colJet ctx K p.2 rs2 →
      pairJet ctx K p rs1 = pairJet ctx K p rs2 := fun _ _ _ h1 h2 => Prod.ext h1 h2
  obtain ⟨s1, hs1⟩ := eq_step (loadPairCtrl pAcc1 fA) st
  have e1 := loadPairCtrl_jet (p := pAcc1) (slotFn := fA)
    (by unfold pAcc1 numSlots; omega) (by unfold pAcc1 numSlots; omega) (by decide) hv hA.1 hA.2
  rw [hs1] at e1; obtain ⟨hv1, hm1, hir1, h1, _⟩ := e1
  have hk1 := hkeep s1.1 hir1; have hc1 := hcap_eq s1 hv1 hir1
  obtain ⟨s2, hs2⟩ := eq_step (loadPairCtrl pTmp1 fB) s1
  have e2 := loadPairCtrl_jet (p := pTmp1) (slotFn := fB)
    (by unfold pTmp1 numSlots; omega) (by unfold pTmp1 numSlots; omega) (by decide)
    hv1 (by rw [hk1.1]; exact hB.1) (by rw [hk1.1, hc1]; exact hB.2)
  rw [hs2] at e2; obtain ⟨hv2, hm2, hir2, h2, hfr2⟩ := e2
  obtain ⟨s3, hs3⟩ := eq_step (bpMulAoSFn pAcc1 pTmp1) s2
  have e3 := bpMulAoSFn_jet (p := pAcc1) (q := pTmp1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hv2
  rw [hs3] at e3; obtain ⟨hv3, hm3, hir3, h3, _⟩ := e3
  have hir13 : ∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg s3.1 k = getIReg st.1 k :=
    fun k hk a b c d e => (hir3 k hk a b).trans ((hir2 k hk a b c d e).trans (hir1 k hk a b c d e))
  have hmem3 : s3.2.2 = st.2.2 := hm3.trans (hm2.trans hm1)
  have hk3 := hkeep s3.1 hir13; have hc3 := hcap_eq s3 hv3 hir13
  obtain ⟨s4, hs4⟩ := eq_step (loadPairCtrl pTmp1 fC) s3
  have e4 := loadPairCtrl_jet (p := pTmp1) (slotFn := fC)
    (by unfold pTmp1 numSlots; omega) (by unfold pTmp1 numSlots; omega) (by decide)
    hv3 (by rw [hk3.2.1]; exact hC.1) (by rw [hk3.2.1, hc3]; exact hC.2)
  rw [hs4] at e4; obtain ⟨hv4, hm4, hir4, h4, hfr4⟩ := e4
  obtain ⟨s5, hs5⟩ := eq_step (bpMulAoSFn pAcc1 pTmp1) s4
  have e5 := bpMulAoSFn_jet (p := pAcc1) (q := pTmp1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hv4
  rw [hs5] at e5; obtain ⟨hv5, hm5, hir5, h5, _⟩ := e5
  have hir15 : ∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg s5.1 k = getIReg st.1 k :=
    fun k hk a b c d e => (hir5 k hk a b).trans ((hir4 k hk a b c d e).trans (hir13 k hk a b c d e))
  have hmem5 : s5.2.2 = st.2.2 := hm5.trans (hm4.trans hmem3)
  have hk5 := hkeep s5.1 hir15; have hc5 := hcap_eq s5 hv5 hir15
  obtain ⟨s6, hs6⟩ := eq_step (loadPairCtrl pTmp1 fD) s5
  have e6 := loadPairCtrl_jet (p := pTmp1) (slotFn := fD)
    (by unfold pTmp1 numSlots; omega) (by unfold pTmp1 numSlots; omega) (by decide)
    hv5 (by rw [hk5.2.2]; exact hD.1) (by rw [hk5.2.2, hc5]; exact hD.2)
  rw [hs6] at e6; obtain ⟨hv6, hm6, hir6, h6, hfr6⟩ := e6
  obtain ⟨s7, hs7⟩ := eq_step (bpMulAoSFn pAcc1 pTmp1) s6
  have e7 := bpMulAoSFn_jet (p := pAcc1) (q := pTmp1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hv6
  rw [hs7] at e7; obtain ⟨hv7, hm7, hir7, h7, _⟩ := e7
  have hres : bpWardLeftMemFn fA fB fC fD st = s7 := by
    simp only [bpWardLeftMemFn, Function.comp_apply, hs1, hs2, hs3, hs4, hs5, hs6, hs7]
  rw [hres]
  refine ⟨hv7, hm7.trans (hm6.trans hmem5),
    fun k hk a b c d e => (hir7 k hk a b).trans ((hir6 k hk a b c d e).trans (hir15 k hk a b c d e)), ?_⟩
  have ha2 : pairJet ctx K pAcc1 s2.2.1 = pairJet ctx K pAcc1 s1.2.1 :=
    hP_s pAcc1 _ _ (hfr2 pAcc1.1 (by unfold pAcc1 numSlots; omega) (by decide) (by decide))
      (hfr2 pAcc1.2 (by unfold pAcc1 numSlots; omega) (by decide) (by decide))
  have ha4 : pairJet ctx K pAcc1 s4.2.1 = pairJet ctx K pAcc1 s3.2.1 :=
    hP_s pAcc1 _ _ (hfr4 pAcc1.1 (by unfold pAcc1 numSlots; omega) (by decide) (by decide))
      (hfr4 pAcc1.2 (by unfold pAcc1 numSlots; omega) (by decide) (by decide))
  have ha6 : pairJet ctx K pAcc1 s6.2.1 = pairJet ctx K pAcc1 s5.2.1 :=
    hP_s pAcc1 _ _ (hfr6 pAcc1.1 (by unfold pAcc1 numSlots; omega) (by decide) (by decide))
      (hfr6 pAcc1.2 (by unfold pAcc1 numSlots; omega) (by decide) (by decide))
  rw [h7, ha6, h5, ha4, h3, ha2, h1, h2, hk1.1, hm1, h4, hk3.2.1, hmem3, h6, hk5.2.2, hmem5]

lemma bpWardRightMul1MemFn_jet {fU fV : Ctrl → ℕ}
    {ctx : RingCtx} {K B Mlen : ℕ} {st : MemState}
    (hv : ValidMemState ctx (K + 1) B Mlen st)
    (hkeep : ∀ c, (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg c k = getIReg st.1 k) →
      fV c = fV st.1)
    (hU : (fU st.1 + 2) * (K + 1) ≤ Mlen ∧ (fU st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1)
    (hV : (fV st.1 + 2) * (K + 1) ≤ Mlen ∧ (fV st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1) :
    let res := bpWardRightMul1MemFn fU fV st
    ValidMemState ctx (K + 1) B Mlen res ∧
    res.2.2 = st.2.2 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg res.1 k = getIReg st.1 k) ∧
    pairJet ctx K pAcc1 res.2.1 = pairJet ctx K pAcc1 st.2.1 ∧
    pairJet ctx K pAcc2 res.2.1 =
      bpMul (memPairJet ctx K (fU st.1) st.2.2) (bpNeg (memPairJet ctx K (fV st.1) st.2.2)) := by
  obtain ⟨s1, hs1⟩ := eq_step (loadPairCtrl pAcc2 fU) st
  have e1 := loadPairCtrl_jet (p := pAcc2) (slotFn := fU)
    (by unfold pAcc2 numSlots; omega) (by unfold pAcc2 numSlots; omega) (by decide) hv hU.1 hU.2
  rw [hs1] at e1; obtain ⟨hv1, hm1, hir1, h1, hfr1⟩ := e1
  have hk1 := hkeep s1.1 hir1
  have hc1 : ctrlMemCap s1.1 = ctrlMemCap st.1 := by
    unfold ctrlMemCap
    rw [hir1 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
        hir1 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
        show getIReg s1.1 4 = K + 1 from hv1.1.1.2.2.2.2.2.1,
        show getIReg st.1 4 = K + 1 from hv.1.1.2.2.2.2.2.1]
  obtain ⟨s2, hs2⟩ := eq_step (loadPairCtrl pTmp1 fV) s1
  have e2 := loadPairCtrl_jet (p := pTmp1) (slotFn := fV)
    (by unfold pTmp1 numSlots; omega) (by unfold pTmp1 numSlots; omega) (by decide)
    hv1 (by rw [hk1]; exact hV.1) (by rw [hk1, hc1]; exact hV.2)
  rw [hs2] at e2; obtain ⟨hv2, hm2, hir2, h2, hfr2⟩ := e2
  obtain ⟨s3, hs3⟩ := eq_step (bpNegAoSFn pTmp1) s2
  have e3 := bpNegAoSFn_jet (p := pTmp1) (by decide) (by decide) (by decide) hv2
  rw [hs3] at e3; obtain ⟨hv3, hm3, hir3, h3, hfr3⟩ := e3
  obtain ⟨s4, hs4⟩ := eq_step (bpMulAoSFn pAcc2 pTmp1) s3
  have e4 := bpMulAoSFn_jet (p := pAcc2) (q := pTmp1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hv3
  rw [hs4] at e4; obtain ⟨hv4, hm4, hir4, h4, hfr4⟩ := e4
  have hres : bpWardRightMul1MemFn fU fV st = s4 := by
    simp only [bpWardRightMul1MemFn, Function.comp_apply, hs1, hs2, hs3, hs4]
  rw [hres]
  refine ⟨hv4, hm4.trans (hm3.trans (hm2.trans hm1)),
    fun k hk a b c d e => (hir4 k hk a b).trans ((hir3 k hk a b).trans ((hir2 k hk a b c d e).trans (hir1 k hk a b c d e))),
    Prod.ext
      ((hfr4 0 (by unfold numSlots; omega) (by decide) (by decide) (by decide) (by decide)).trans
        ((hfr3 0 (by unfold numSlots; omega) (by decide) (by decide)).trans
          ((hfr2 0 (by unfold numSlots; omega) (by decide) (by decide)).trans
            (hfr1 0 (by unfold numSlots; omega) (by decide) (by decide)))))
      ((hfr4 1 (by unfold numSlots; omega) (by decide) (by decide) (by decide) (by decide)).trans
        ((hfr3 1 (by unfold numSlots; omega) (by decide) (by decide)).trans
          ((hfr2 1 (by unfold numSlots; omega) (by decide) (by decide)).trans
            (hfr1 1 (by unfold numSlots; omega) (by decide) (by decide))))), ?_⟩
  have ha3 : pairJet ctx K pAcc2 s3.2.1 = pairJet ctx K pAcc2 s1.2.1 :=
    Prod.ext
      ((hfr3 2 (by unfold numSlots; omega) (by decide) (by decide)).trans
        (hfr2 2 (by unfold numSlots; omega) (by decide) (by decide)))
      ((hfr3 3 (by unfold numSlots; omega) (by decide) (by decide)).trans
        (hfr2 3 (by unfold numSlots; omega) (by decide) (by decide)))
  rw [h4, ha3, h1, h3, h2, hk1, hm1]

lemma bpWardRightMul2MemFn_jet {fW fX : Ctrl → ℕ}
    {ctx : RingCtx} {K B Mlen : ℕ} {st : MemState}
    (hv : ValidMemState ctx (K + 1) B Mlen st)
    (hkeep : ∀ c, (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg c k = getIReg st.1 k) →
      fX c = fX st.1)
    (hW : (fW st.1 + 2) * (K + 1) ≤ Mlen ∧ (fW st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1)
    (hX : (fX st.1 + 2) * (K + 1) ≤ Mlen ∧ (fX st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1) :
    let res := bpWardRightMul2MemFn fW fX st
    ValidMemState ctx (K + 1) B Mlen res ∧
    res.2.2 = st.2.2 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg res.1 k = getIReg st.1 k) ∧
    pairJet ctx K pAcc1 res.2.1 = pairJet ctx K pAcc1 st.2.1 ∧
    pairJet ctx K pAcc2 res.2.1 =
      bpMul (bpMul (pairJet ctx K pAcc2 st.2.1) (memPairJet ctx K (fW st.1) st.2.2))
        (memPairJet ctx K (fX st.1) st.2.2) := by
  obtain ⟨s1, hs1⟩ := eq_step (loadPairCtrl pTmp1 fW) st
  have e1 := loadPairCtrl_jet (p := pTmp1) (slotFn := fW)
    (by unfold pTmp1 numSlots; omega) (by unfold pTmp1 numSlots; omega) (by decide) hv hW.1 hW.2
  rw [hs1] at e1; obtain ⟨hv1, hm1, hir1, h1, hfr1⟩ := e1
  obtain ⟨s2, hs2⟩ := eq_step (bpMulAoSFn pAcc2 pTmp1) s1
  have e2 := bpMulAoSFn_jet (p := pAcc2) (q := pTmp1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hv1
  rw [hs2] at e2; obtain ⟨hv2, hm2, hir2, h2, hfr2⟩ := e2
  have hir12 : ∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg s2.1 k = getIReg st.1 k :=
    fun k hk a b c d e => (hir2 k hk a b).trans (hir1 k hk a b c d e)
  have hmem2 : s2.2.2 = st.2.2 := hm2.trans hm1
  have hk2 := hkeep s2.1 hir12
  have hc2 : ctrlMemCap s2.1 = ctrlMemCap st.1 := by
    unfold ctrlMemCap
    rw [hir12 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
        hir12 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
        show getIReg s2.1 4 = K + 1 from hv2.1.1.2.2.2.2.2.1,
        show getIReg st.1 4 = K + 1 from hv.1.1.2.2.2.2.2.1]
  obtain ⟨s3, hs3⟩ := eq_step (loadPairCtrl pTmp1 fX) s2
  have e3 := loadPairCtrl_jet (p := pTmp1) (slotFn := fX)
    (by unfold pTmp1 numSlots; omega) (by unfold pTmp1 numSlots; omega) (by decide)
    hv2 (by rw [hk2]; exact hX.1) (by rw [hk2, hc2]; exact hX.2)
  rw [hs3] at e3; obtain ⟨hv3, hm3, hir3, h3, hfr3⟩ := e3
  obtain ⟨s4, hs4⟩ := eq_step (bpMulAoSFn pAcc2 pTmp1) s3
  have e4 := bpMulAoSFn_jet (p := pAcc2) (q := pTmp1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hv3
  rw [hs4] at e4; obtain ⟨hv4, hm4, hir4, h4, hfr4⟩ := e4
  have hres : bpWardRightMul2MemFn fW fX st = s4 := by
    simp only [bpWardRightMul2MemFn, Function.comp_apply, hs1, hs2, hs3, hs4]
  rw [hres]
  refine ⟨hv4, hm4.trans (hm3.trans hmem2),
    fun k hk a b c d e => (hir4 k hk a b).trans ((hir3 k hk a b c d e).trans (hir12 k hk a b c d e)),
    Prod.ext
      ((hfr4 0 (by unfold numSlots; omega) (by decide) (by decide) (by decide) (by decide)).trans
        ((hfr3 0 (by unfold numSlots; omega) (by decide) (by decide)).trans
          ((hfr2 0 (by unfold numSlots; omega) (by decide) (by decide) (by decide) (by decide)).trans
            (hfr1 0 (by unfold numSlots; omega) (by decide) (by decide)))))
      ((hfr4 1 (by unfold numSlots; omega) (by decide) (by decide) (by decide) (by decide)).trans
        ((hfr3 1 (by unfold numSlots; omega) (by decide) (by decide)).trans
          ((hfr2 1 (by unfold numSlots; omega) (by decide) (by decide) (by decide) (by decide)).trans
            (hfr1 1 (by unfold numSlots; omega) (by decide) (by decide))))), ?_⟩
  have ha1 : pairJet ctx K pAcc2 s1.2.1 = pairJet ctx K pAcc2 st.2.1 :=
    Prod.ext (hfr1 2 (by unfold numSlots; omega) (by decide) (by decide))
      (hfr1 3 (by unfold numSlots; omega) (by decide) (by decide))
  have ha3 : pairJet ctx K pAcc2 s3.2.1 = pairJet ctx K pAcc2 s2.2.1 :=
    Prod.ext (hfr3 2 (by unfold numSlots; omega) (by decide) (by decide))
      (hfr3 3 (by unfold numSlots; omega) (by decide) (by decide))
  rw [h4, ha3, h2, ha1, h1, h3, hk2, hmem2]

lemma bpWardRightMulMemFn_jet {fU fV fW fX : Ctrl → ℕ}
    {ctx : RingCtx} {K B Mlen : ℕ} {st : MemState}
    (hv : ValidMemState ctx (K + 1) B Mlen st)
    (hkeep : ∀ c, (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg c k = getIReg st.1 k) →
      fV c = fV st.1 ∧ fW c = fW st.1 ∧ fX c = fX st.1)
    (hU : (fU st.1 + 2) * (K + 1) ≤ Mlen ∧ (fU st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1)
    (hV : (fV st.1 + 2) * (K + 1) ≤ Mlen ∧ (fV st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1)
    (hW : (fW st.1 + 2) * (K + 1) ≤ Mlen ∧ (fW st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1)
    (hX : (fX st.1 + 2) * (K + 1) ≤ Mlen ∧ (fX st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1) :
    let res := bpWardRightMulMemFn fU fV fW fX st
    ValidMemState ctx (K + 1) B Mlen res ∧
    res.2.2 = st.2.2 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg res.1 k = getIReg st.1 k) ∧
    pairJet ctx K pAcc1 res.2.1 = pairJet ctx K pAcc1 st.2.1 ∧
    pairJet ctx K pAcc2 res.2.1 =
      bpMul (bpMul (bpMul (memPairJet ctx K (fU st.1) st.2.2) (bpNeg (memPairJet ctx K (fV st.1) st.2.2)))
        (memPairJet ctx K (fW st.1) st.2.2)) (memPairJet ctx K (fX st.1) st.2.2) := by
  obtain ⟨s1, hs1⟩ := eq_step (bpWardRightMul1MemFn fU fV) st
  have e1 := bpWardRightMul1MemFn_jet (fU := fU) (fV := fV) hv (fun c hc => (hkeep c hc).1) hU hV
  rw [hs1] at e1; obtain ⟨hv1, hm1, hir1, h1_p1, h1_p2⟩ := e1
  have hk1 := hkeep s1.1 hir1
  have hc1 : ctrlMemCap s1.1 = ctrlMemCap st.1 := by
    unfold ctrlMemCap
    rw [hir1 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
        hir1 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
        show getIReg s1.1 4 = K + 1 from hv1.1.1.2.2.2.2.2.1,
        show getIReg st.1 4 = K + 1 from hv.1.1.2.2.2.2.2.1]
  obtain ⟨s2, hs2⟩ := eq_step (bpWardRightMul2MemFn fW fX) s1
  have e2 := bpWardRightMul2MemFn_jet (fW := fW) (fX := fX) hv1
    (fun c hc => (hkeep c (fun k hk a b d e f => (hc k hk a b d e f).trans (hir1 k hk a b d e f))).2.2.trans hk1.2.2.symm)
    ⟨by rw [hk1.2.1]; exact hW.1, by rw [hk1.2.1, hc1]; exact hW.2⟩
    ⟨by rw [hk1.2.2]; exact hX.1, by rw [hk1.2.2, hc1]; exact hX.2⟩
  rw [hs2] at e2; obtain ⟨hv2, hm2, hir2, h2_p1, h2_p2⟩ := e2
  have hres : bpWardRightMulMemFn fU fV fW fX st = s2 := by
    simp only [bpWardRightMulMemFn, Function.comp_apply, hs1, hs2]
  rw [hres]
  refine ⟨hv2, hm2.trans hm1,
    fun k hk a b c d e => (hir2 k hk a b c d e).trans (hir1 k hk a b c d e),
    h2_p1.trans h1_p1, ?_⟩
  rw [h2_p2, h1_p2, hk1.2.1, hk1.2.2, hm1]

lemma bpWardRightMemFn_jet {fU fV fW fX : Ctrl → ℕ}
    {ctx : RingCtx} {K B Mlen : ℕ} {st : MemState}
    (hv : ValidMemState ctx (K + 1) B Mlen st)
    (hkeep : ∀ c, (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg c k = getIReg st.1 k) →
      fV c = fV st.1 ∧ fW c = fW st.1 ∧ fX c = fX st.1)
    (hU : (fU st.1 + 2) * (K + 1) ≤ Mlen ∧ (fU st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1)
    (hV : (fV st.1 + 2) * (K + 1) ≤ Mlen ∧ (fV st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1)
    (hW : (fW st.1 + 2) * (K + 1) ≤ Mlen ∧ (fW st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1)
    (hX : (fX st.1 + 2) * (K + 1) ≤ Mlen ∧ (fX st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1) :
    let res := bpWardRightMemFn fU fV fW fX st
    ValidMemState ctx (K + 1) B Mlen res ∧
    res.2.2 = st.2.2 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg res.1 k = getIReg st.1 k) ∧
    pairJet ctx K pAcc1 res.2.1 =
      bpNeg (bpAdd (pairJet ctx K pAcc1 st.2.1)
        (bpMul (bpMul (bpMul (memPairJet ctx K (fU st.1) st.2.2) (bpNeg (memPairJet ctx K (fV st.1) st.2.2)))
          (memPairJet ctx K (fW st.1) st.2.2)) (memPairJet ctx K (fX st.1) st.2.2))) := by
  obtain ⟨s1, hs1⟩ := eq_step (bpWardRightMulMemFn fU fV fW fX) st
  have e1 := bpWardRightMulMemFn_jet (fU := fU) (fV := fV) (fW := fW) (fX := fX) hv hkeep hU hV hW hX
  rw [hs1] at e1; obtain ⟨hv1, hm1, hir1, h1_p1, h1_p2⟩ := e1
  obtain ⟨s2, hs2⟩ := eq_step (bpAddAoSFn pAcc1 pAcc2) s1
  have e2 := bpAddAoSFn_jet (p := pAcc1) (q := pAcc2)
    (by decide) (by decide) (by decide) (by decide) (by decide) hv1
  rw [hs2] at e2; obtain ⟨hv2, hm2, hir2, h2, _⟩ := e2
  obtain ⟨s3, hs3⟩ := eq_step (bpNegAoSFn pAcc1) s2
  have e3 := bpNegAoSFn_jet (p := pAcc1) (by decide) (by decide) (by decide) hv2
  rw [hs3] at e3; obtain ⟨hv3, hm3, hir3, h3, _⟩ := e3
  have hres : bpWardRightMemFn fU fV fW fX st = s3 := by
    simp only [bpWardRightMemFn, Function.comp_apply, hs1, hs2, hs3]
  rw [hres]
  refine ⟨hv3, hm3.trans (hm2.trans hm1),
    fun k hk a b c d e => (hir3 k hk a b).trans ((hir2 k hk a b).trans (hir1 k hk a b c d e)), ?_⟩
  rw [h3, h2, h1_p1, h1_p2]

lemma bpWardPivotMemFn_jet {fE : Ctrl → ℕ} {hfFn hdFn : MemState → MemState}
    {ctx : RingCtx} {K B Mlen : ℕ} {st : MemState}
    {hf hd : BddPair (JetR ctx K)}
    (hv : ValidMemState ctx (K + 1) B Mlen st)
    (hkeepE : ∀ c, (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg c k = getIReg st.1 k) →
      fE c = fE st.1)
    (hE : (fE st.1 + 2) * (K + 1) ≤ Mlen ∧ (fE st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1)
    (hhf : ∀ st' : MemState, ValidMemState ctx (K + 1) B Mlen st' → st'.2.2 = st.2.2 →
      (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg st'.1 k = getIReg st.1 k) →
      ValidMemState ctx (K + 1) B Mlen (hfFn st') ∧ (hfFn st').2.2 = st'.2.2 ∧
      (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg (hfFn st').1 k = getIReg st'.1 k) ∧
      pairJet ctx K pTmp1 (hfFn st').2.1 = hf ∧
      pairJet ctx K pAcc1 (hfFn st').2.1 = pairJet ctx K pAcc1 st'.2.1)
    (hhd : ∀ st' : MemState, ValidMemState ctx (K + 1) B Mlen st' → st'.2.2 = st.2.2 →
      (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg st'.1 k = getIReg st.1 k) →
      ValidMemState ctx (K + 1) B Mlen (hdFn st') ∧ (hdFn st').2.2 = st'.2.2 ∧
      (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg (hdFn st').1 k = getIReg st'.1 k) ∧
      pairJet ctx K pTmp1 (hdFn st').2.1 = hd ∧
      pairJet ctx K pAcc1 (hdFn st').2.1 = pairJet ctx K pAcc1 st'.2.1) :
    let res := bpWardPivotMemFn fE hfFn hdFn st
    ValidMemState ctx (K + 1) B Mlen res ∧
    res.2.2 = st.2.2 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg res.1 k = getIReg st.1 k) ∧
    pairJet ctx K pAcc1 res.2.1 =
      bpByPivot hd (bpByPivot (memPairJet ctx K (fE st.1) st.2.2) (bpByPivot hf (pairJet ctx K pAcc1 st.2.1))) := by
  have hcap_eq : ∀ st' : MemState, ValidMemState ctx (K + 1) B Mlen st' →
      (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg st'.1 k = getIReg st.1 k) →
      ctrlMemCap st'.1 = ctrlMemCap st.1 := fun st' hv' hir => by
    unfold ctrlMemCap
    rw [hir 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
        hir 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
        show getIReg st'.1 4 = K + 1 from hv'.1.1.2.2.2.2.2.1,
        show getIReg st.1 4 = K + 1 from hv.1.1.2.2.2.2.2.1]
  obtain ⟨s1, hs1⟩ := eq_step hfFn st
  have e1 := hhf st hv rfl (fun _ _ _ _ _ _ _ => rfl)
  rw [hs1] at e1; obtain ⟨hv1, hm1, hir1, h1_tmp, h1_acc⟩ := e1
  obtain ⟨s2, hs2⟩ := eq_step (bpByPivotAoSFn pTmp1 pAcc1) s1
  have e2 := bpByPivotAoSFn_jet (piv := pTmp1) (h := pAcc1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hv1
  rw [hs2] at e2; obtain ⟨hv2, hm2, hir2, h2, _⟩ := e2
  have hir12 : ∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg s2.1 k = getIReg st.1 k :=
    fun k hk a b c d e => (hir2 k hk a b).trans (hir1 k hk a b c d e)
  have hmem2 : s2.2.2 = st.2.2 := hm2.trans hm1
  have hk2 := hkeepE s2.1 hir12; have hc2 := hcap_eq s2 hv2 hir12
  obtain ⟨s3, hs3⟩ := eq_step (loadPairCtrl pTmp1 fE) s2
  have e3 := loadPairCtrl_jet (p := pTmp1) (slotFn := fE)
    (by unfold pTmp1 numSlots; omega) (by unfold pTmp1 numSlots; omega) (by decide)
    hv2 (by rw [hk2]; exact hE.1) (by rw [hk2, hc2]; exact hE.2)
  rw [hs3] at e3; obtain ⟨hv3, hm3, hir3, h3, hfr3⟩ := e3
  obtain ⟨s4, hs4⟩ := eq_step (bpByPivotAoSFn pTmp1 pAcc1) s3
  have e4 := bpByPivotAoSFn_jet (piv := pTmp1) (h := pAcc1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hv3
  rw [hs4] at e4; obtain ⟨hv4, hm4, hir4, h4, _⟩ := e4
  have hir14 : ∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg s4.1 k = getIReg st.1 k :=
    fun k hk a b c d e => (hir4 k hk a b).trans ((hir3 k hk a b c d e).trans (hir12 k hk a b c d e))
  have hmem4 : s4.2.2 = st.2.2 := hm4.trans (hm3.trans hmem2)
  obtain ⟨s5, hs5⟩ := eq_step hdFn s4
  have e5 := hhd s4 hv4 hmem4 hir14
  rw [hs5] at e5; obtain ⟨hv5, hm5, hir5, h5_tmp, h5_acc⟩ := e5
  obtain ⟨s6, hs6⟩ := eq_step (bpByPivotAoSFn pTmp1 pAcc1) s5
  have e6 := bpByPivotAoSFn_jet (piv := pTmp1) (h := pAcc1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hv5
  rw [hs6] at e6; obtain ⟨hv6, hm6, hir6, h6, _⟩ := e6
  have hres : bpWardPivotMemFn fE hfFn hdFn st = s6 := by
    simp only [bpWardPivotMemFn, Function.comp_apply, hs1, hs2, hs3, hs4, hs5, hs6]
  rw [hres]
  refine ⟨hv6, hm6.trans (hm5.trans hmem4),
    fun k hk a b c d e => (hir6 k hk a b).trans ((hir5 k hk a b c d e).trans (hir14 k hk a b c d e)), ?_⟩
  have ha3 : pairJet ctx K pAcc1 s3.2.1 = pairJet ctx K pAcc1 s2.2.1 :=
    Prod.ext (hfr3 pAcc1.1 (by unfold pAcc1 numSlots; omega) (by decide) (by decide))
      (hfr3 pAcc1.2 (by unfold pAcc1 numSlots; omega) (by decide) (by decide))
  rw [h6, h5_tmp, h5_acc, h4, h3, hk2, hmem2, ha3, h2, h1_tmp, h1_acc]

lemma bpWardStep_eq {R : Type*} [CommRing R]
    {hd he hf a b c d u v w x t1 t2 t3 : BddPair R}
    (h1 : t1 = bpMul (bpMul (bpMul a b) c) d)
    (h2 : t2 = bpNeg (bpAdd t1 (bpMul (bpMul (bpMul u v) w) x)))
    (h3 : t3 = bpByPivot hd (bpByPivot he (bpByPivot hf t2))) :
    t3 = bpWardStep hd he hf a b c d u v w x := by
  rw [h3, h2, h1]; rfl

/-- Helper: left+right combination `bpWardRightMemFn ∘ bpWardLeftMemFn`. -/
def bpWardLRMemFn (fA fB fC fD fU fV fW fX : Ctrl → ℕ) (st : MemState) : MemState :=
  bpWardRightMemFn fU fV fW fX (bpWardLeftMemFn fA fB fC fD st)

private lemma comp_apply_mem (g f : MemState → MemState) (x : MemState) : (g ∘ f) x = g (f x) := rfl

lemma bpLR_congr {α : Type*} (F : α → α → α → α → α → α)
    {l l' u u' v v' w w' x x' res : α}
    (hres : res = F l u v w x) (hl : l = l') (hu : u = u') (hv : v = v') (hw : w = w') (hx : x = x') :
    res = F l' u' v' w' x' := by
  subst hl hu hv hw hx; exact hres

set_option maxHeartbeats 800000 in
lemma bpWardLRMemFn_jet {fA fB fC fD fU fV fW fX : Ctrl → ℕ}
    {ctx : RingCtx} {K B Mlen : ℕ} {st : MemState}
    (hv : ValidMemState ctx (K + 1) B Mlen st)
    (hkeep : ∀ c, (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg c k = getIReg st.1 k) →
      fA c = fA st.1 ∧ fB c = fB st.1 ∧ fC c = fC st.1 ∧ fD c = fD st.1 ∧
      fU c = fU st.1 ∧ fV c = fV st.1 ∧ fW c = fW st.1 ∧ fX c = fX st.1)
    (hA : (fA st.1 + 2) * (K + 1) ≤ Mlen ∧ (fA st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1)
    (hB : (fB st.1 + 2) * (K + 1) ≤ Mlen ∧ (fB st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1)
    (hC : (fC st.1 + 2) * (K + 1) ≤ Mlen ∧ (fC st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1)
    (hD : (fD st.1 + 2) * (K + 1) ≤ Mlen ∧ (fD st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1)
    (hU : (fU st.1 + 2) * (K + 1) ≤ Mlen ∧ (fU st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1)
    (hV : (fV st.1 + 2) * (K + 1) ≤ Mlen ∧ (fV st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1)
    (hW : (fW st.1 + 2) * (K + 1) ≤ Mlen ∧ (fW st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1)
    (hX : (fX st.1 + 2) * (K + 1) ≤ Mlen ∧ (fX st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1) :
    let res := bpWardLRMemFn fA fB fC fD fU fV fW fX st
    ValidMemState ctx (K + 1) B Mlen res ∧
    res.2.2 = st.2.2 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg res.1 k = getIReg st.1 k) ∧
    pairJet ctx K pAcc1 res.2.1 =
      bpNeg (bpAdd
        (bpMul (bpMul (bpMul (memPairJet ctx K (fA st.1) st.2.2) (memPairJet ctx K (fB st.1) st.2.2))
          (memPairJet ctx K (fC st.1) st.2.2)) (memPairJet ctx K (fD st.1) st.2.2))
        (bpMul (bpMul (bpMul (memPairJet ctx K (fU st.1) st.2.2) (bpNeg (memPairJet ctx K (fV st.1) st.2.2)))
          (memPairJet ctx K (fW st.1) st.2.2)) (memPairJet ctx K (fX st.1) st.2.2))) := by
  have ⟨hv1, hm1, hir1, h1⟩ := bpWardLeftMemFn_jet hv
    (fun c hc => ⟨(hkeep c hc).2.1, (hkeep c hc).2.2.1, (hkeep c hc).2.2.2.1⟩) hA hB hC hD
  have hk1 := hkeep (bpWardLeftMemFn fA fB fC fD st).1 hir1
  have hc1 : ctrlMemCap (bpWardLeftMemFn fA fB fC fD st).1 = ctrlMemCap st.1 := by
    unfold ctrlMemCap
    rw [hir1 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
        hir1 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
        show getIReg (bpWardLeftMemFn fA fB fC fD st).1 4 = K + 1 from hv1.1.1.2.2.2.2.2.1,
        show getIReg st.1 4 = K + 1 from hv.1.1.2.2.2.2.2.1]
  have ⟨hv2, hm2, hir2, h2⟩ := bpWardRightMemFn_jet (fU := fU) (fV := fV) (fW := fW) (fX := fX) hv1
    (fun c hc => by
      have h' := hkeep c (fun k hk a b d e f => (hc k hk a b d e f).trans (hir1 k hk a b d e f))
      exact ⟨h'.2.2.2.2.2.1.trans hk1.2.2.2.2.2.1.symm, h'.2.2.2.2.2.2.1.trans hk1.2.2.2.2.2.2.1.symm,
        h'.2.2.2.2.2.2.2.trans hk1.2.2.2.2.2.2.2.symm⟩)
    ⟨by rw [hk1.2.2.2.2.1]; exact hU.1, by rw [hk1.2.2.2.2.1, hc1]; exact hU.2⟩
    ⟨by rw [hk1.2.2.2.2.2.1]; exact hV.1, by rw [hk1.2.2.2.2.2.1, hc1]; exact hV.2⟩
    ⟨by rw [hk1.2.2.2.2.2.2.1]; exact hW.1, by rw [hk1.2.2.2.2.2.2.1, hc1]; exact hW.2⟩
    ⟨by rw [hk1.2.2.2.2.2.2.2]; exact hX.1, by rw [hk1.2.2.2.2.2.2.2, hc1]; exact hX.2⟩
  refine ⟨hv2, hm2.trans hm1, fun k hk a b c d e => (hir2 k hk a b c d e).trans (hir1 k hk a b c d e), ?_⟩
  have hU_eq : memPairJet ctx K (fU (bpWardLeftMemFn fA fB fC fD st).1) (bpWardLeftMemFn fA fB fC fD st).2.2 =
      memPairJet ctx K (fU st.1) st.2.2 := by rw [hk1.2.2.2.2.1, hm1]
  have hV_eq : memPairJet ctx K (fV (bpWardLeftMemFn fA fB fC fD st).1) (bpWardLeftMemFn fA fB fC fD st).2.2 =
      memPairJet ctx K (fV st.1) st.2.2 := by rw [hk1.2.2.2.2.2.1, hm1]
  have hW_eq : memPairJet ctx K (fW (bpWardLeftMemFn fA fB fC fD st).1) (bpWardLeftMemFn fA fB fC fD st).2.2 =
      memPairJet ctx K (fW st.1) st.2.2 := by rw [hk1.2.2.2.2.2.2.1, hm1]
  have hX_eq : memPairJet ctx K (fX (bpWardLeftMemFn fA fB fC fD st).1) (bpWardLeftMemFn fA fB fC fD st).2.2 =
      memPairJet ctx K (fX st.1) st.2.2 := by rw [hk1.2.2.2.2.2.2.2, hm1]
  exact bpLR_congr (fun l u v w x => bpNeg (bpAdd l (bpMul (bpMul (bpMul u (bpNeg v)) w) x)))
    h2 h1 hU_eq hV_eq hW_eq hX_eq

/-- Jet-ring exactness of `bpWardStepCoreMemFn`. -/
lemma bpWardStepCoreMemFn_jet {fA fB fC fD fU fV fW fX fE : Ctrl → ℕ}
    {hfFn hdFn : MemState → MemState}
    {ctx : RingCtx} {K B Mlen : ℕ} {st : MemState}
    {hf hd : BddPair (JetR ctx K)}
    (hv : ValidMemState ctx (K + 1) B Mlen st)
    (hkeep : ∀ c, (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg c k = getIReg st.1 k) →
      fA c = fA st.1 ∧ fB c = fB st.1 ∧ fC c = fC st.1 ∧ fD c = fD st.1 ∧
      fU c = fU st.1 ∧ fV c = fV st.1 ∧ fW c = fW st.1 ∧ fX c = fX st.1 ∧ fE c = fE st.1)
    (hbd : (fA st.1 + 2) * (K + 1) ≤ Mlen ∧ (fA st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1 ∧
      (fB st.1 + 2) * (K + 1) ≤ Mlen ∧ (fB st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1 ∧
      (fC st.1 + 2) * (K + 1) ≤ Mlen ∧ (fC st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1 ∧
      (fD st.1 + 2) * (K + 1) ≤ Mlen ∧ (fD st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1 ∧
      (fU st.1 + 2) * (K + 1) ≤ Mlen ∧ (fU st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1 ∧
      (fV st.1 + 2) * (K + 1) ≤ Mlen ∧ (fV st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1 ∧
      (fW st.1 + 2) * (K + 1) ≤ Mlen ∧ (fW st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1 ∧
      (fX st.1 + 2) * (K + 1) ≤ Mlen ∧ (fX st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1 ∧
      (fE st.1 + 2) * (K + 1) ≤ Mlen ∧ (fE st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1)
    (hhf : ∀ st' : MemState, ValidMemState ctx (K + 1) B Mlen st' → st'.2.2 = st.2.2 →
      (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg st'.1 k = getIReg st.1 k) →
      ValidMemState ctx (K + 1) B Mlen (hfFn st') ∧ (hfFn st').2.2 = st'.2.2 ∧
      (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg (hfFn st').1 k = getIReg st'.1 k) ∧
      pairJet ctx K pTmp1 (hfFn st').2.1 = hf ∧
      pairJet ctx K pAcc1 (hfFn st').2.1 = pairJet ctx K pAcc1 st'.2.1)
    (hhd : ∀ st' : MemState, ValidMemState ctx (K + 1) B Mlen st' → st'.2.2 = st.2.2 →
      (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg st'.1 k = getIReg st.1 k) →
      ValidMemState ctx (K + 1) B Mlen (hdFn st') ∧ (hdFn st').2.2 = st'.2.2 ∧
      (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg (hdFn st').1 k = getIReg st'.1 k) ∧
      pairJet ctx K pTmp1 (hdFn st').2.1 = hd ∧
      pairJet ctx K pAcc1 (hdFn st').2.1 = pairJet ctx K pAcc1 st'.2.1) :
    let res := bpWardStepCoreMemFn fA fB fC fD fU fV fW fX fE hfFn hdFn st
    ValidMemState ctx (K + 1) B Mlen res ∧
    res.2.2 = st.2.2 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg res.1 k = getIReg st.1 k) ∧
    pairJet ctx K pAcc1 res.2.1 =
      bpWardStep hd (memPairJet ctx K (fE st.1) st.2.2) hf
        (memPairJet ctx K (fA st.1) st.2.2) (memPairJet ctx K (fB st.1) st.2.2)
        (memPairJet ctx K (fC st.1) st.2.2) (memPairJet ctx K (fD st.1) st.2.2)
        (memPairJet ctx K (fU st.1) st.2.2) (bpNeg (memPairJet ctx K (fV st.1) st.2.2))
        (memPairJet ctx K (fW st.1) st.2.2) (memPairJet ctx K (fX st.1) st.2.2) := by
  obtain ⟨s2, hs2⟩ := eq_step (bpWardLRMemFn fA fB fC fD fU fV fW fX) st
  have e2 := bpWardLRMemFn_jet hv
    (fun c hc => by
      have h' := hkeep c hc
      exact ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2.1, h'.2.2.2.2.2.1, h'.2.2.2.2.2.2.1, h'.2.2.2.2.2.2.2.1⟩)
    ⟨hbd.1, hbd.2.1⟩ ⟨hbd.2.2.1, hbd.2.2.2.1⟩ ⟨hbd.2.2.2.2.1, hbd.2.2.2.2.2.1⟩
    ⟨hbd.2.2.2.2.2.2.1, hbd.2.2.2.2.2.2.2.1⟩
    ⟨hbd.2.2.2.2.2.2.2.2.1, hbd.2.2.2.2.2.2.2.2.2.1⟩
    ⟨hbd.2.2.2.2.2.2.2.2.2.2.1, hbd.2.2.2.2.2.2.2.2.2.2.2.1⟩
    ⟨hbd.2.2.2.2.2.2.2.2.2.2.2.2.1, hbd.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    ⟨hbd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hbd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  rw [hs2] at e2; obtain ⟨hv2, hmem2, hir12, h2⟩ := e2
  have hk2 := hkeep s2.1 hir12
  have hc2 : ctrlMemCap s2.1 = ctrlMemCap st.1 := by
    unfold ctrlMemCap
    rw [hir12 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
        hir12 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
        show getIReg s2.1 4 = K + 1 from hv2.1.1.2.2.2.2.2.1,
        show getIReg st.1 4 = K + 1 from hv.1.1.2.2.2.2.2.1]
  obtain ⟨s3, hs3⟩ := eq_step (bpWardPivotMemFn fE hfFn hdFn) s2
  have e3 := bpWardPivotMemFn_jet (fE := fE) (hfFn := hfFn) (hdFn := hdFn) hv2
    (fun c hc => (hkeep c (fun k hk a b d e f => (hc k hk a b d e f).trans (hir12 k hk a b d e f))).2.2.2.2.2.2.2.2.trans
      hk2.2.2.2.2.2.2.2.2.symm)
    ⟨by rw [hk2.2.2.2.2.2.2.2.2]; exact hbd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     by rw [hk2.2.2.2.2.2.2.2.2, hc2]; exact hbd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    (fun st' hv' hm' hir' => hhf st' hv' (hm'.trans hmem2)
      (fun k hk a b c d e => (hir' k hk a b c d e).trans (hir12 k hk a b c d e)))
    (fun st' hv' hm' hir' => hhd st' hv' (hm'.trans hmem2)
      (fun k hk a b c d e => (hir' k hk a b c d e).trans (hir12 k hk a b c d e)))
  rw [hs3] at e3; obtain ⟨hv3, hm3, hir3, h3⟩ := e3
  have hres : bpWardStepCoreMemFn fA fB fC fD fU fV fW fX fE hfFn hdFn st = s3 := by
    have h1 : bpWardStepCoreMemFn fA fB fC fD fU fV fW fX fE hfFn hdFn st =
        bpWardPivotMemFn fE hfFn hdFn ((bpWardRightMemFn fU fV fW fX ∘ bpWardLeftMemFn fA fB fC fD) st) :=
      comp_apply_mem (bpWardPivotMemFn fE hfFn hdFn) (bpWardRightMemFn fU fV fW fX ∘ bpWardLeftMemFn fA fB fC fD) st
    have h2 : (bpWardRightMemFn fU fV fW fX ∘ bpWardLeftMemFn fA fB fC fD) st =
        bpWardLRMemFn fA fB fC fD fU fV fW fX st :=
      comp_apply_mem (bpWardRightMemFn fU fV fW fX) (bpWardLeftMemFn fA fB fC fD) st
    exact h1.trans ((congrArg (bpWardPivotMemFn fE hfFn hdFn) (h2.trans hs2)).trans hs3)
  refine ⟨hres.symm ▸ hv3, (congrArg (fun x : MemState => x.2.2) hres).trans (hm3.trans hmem2),
    fun k hk a b c d e => ((congrArg (fun x : MemState => getIReg x.1 k) hres).trans (hir3 k hk a b c d e)).trans (hir12 k hk a b c d e), ?_⟩
  rw [congrArg (fun x : MemState => pairJet ctx K pAcc1 x.2.1) hres]
  have h3' : pairJet ctx K pAcc1 s3.2.1 =
      bpByPivot hd (bpByPivot (memPairJet ctx K (fE st.1) st.2.2) (bpByPivot hf (pairJet ctx K pAcc1 s2.2.1))) := by
    rw [h3, hk2.2.2.2.2.2.2.2.2, hmem2]
  exact bpWardStep_eq rfl h2 h3'

/-! #### Unconditional `MemKeepIReg`, Double-Loop `forRegCap_spaceRuns_mult`, and DP Phases A–D -/

/-- Unconditional preservation of non-scratch integer registers (`k ∉ {0, 1, 2, 3, 6}`)
under ANY `ValidMemState ctx L B Mlen st`. -/
def MemKeepIReg (f : MemState → MemState) : Prop :=
  ∀ ctx L B Mlen st, ValidMemState ctx L B Mlen st →
    ∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 →
      getIReg (f st).1 k = getIReg st.1 k

lemma MemKeepIReg.rcomp {g f : MemState → MemState}
    (hg : MemKeepIReg g) (hp : MemValidPres f) (hf : MemKeepIReg f) : MemKeepIReg (g ∘ f) :=
  fun ctx L B Mlen st hv k hk a b c d e =>
    (hg ctx L B Mlen (f st) (hp ctx L B Mlen st hv) k hk a b c d e).trans
      (hf ctx L B Mlen st hv k hk a b c d e)

lemma MemKeepIReg.ctrlIf (cond : Ctrl → Bool) {f g : MemState → MemState}
    (hf : MemKeepIReg f) (hg : MemKeepIReg g) :
    MemKeepIReg (fun st => if cond st.1 then f st else g st) := by
  intro ctx L B Mlen st hv k hk a b c d e
  by_cases hc : cond st.1 = true
  · simp only [hc, ↓reduceIte]; exact hf ctx L B Mlen st hv k hk a b c d e
  · simp only [hc]; exact hg ctx L B Mlen st hv k hk a b c d e

lemma MemKeepIReg.ctrlMemCap_eq {f : MemState → MemState} (hf : MemKeepIReg f) (hp : MemValidPres f) :
    ∀ ctx L B Mlen st, ValidMemState ctx L B Mlen st → ctrlMemCap (f st).1 = ctrlMemCap st.1 := by
  intro ctx L B Mlen st hv
  have hv' := hp ctx L B Mlen st hv
  unfold ctrlMemCap
  rw [hf ctx L B Mlen st hv 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
      hf ctx L B Mlen st hv 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
      show getIReg (f st).1 4 = L from hv'.1.1.2.2.2.2.2.1,
      show getIReg st.1 4 = L from hv.1.1.2.2.2.2.2.1]

lemma memKeepIReg_runScan (op dst a b : ℕ) : MemKeepIReg (liftAoS (runScanFn op dst a b)) :=
  fun _ _ _ _ _ hv _ hk h0 _ _ _ _ => runScanFn_getIReg_ne op dst a b hv.1 hk h0

lemma memKeepIReg_seriesMul (dst a b scr : ℕ) : MemKeepIReg (liftAoS (seriesMulFn dst a b scr)) :=
  fun _ _ _ _ _ hv _ hk h0 h1 _ _ _ => seriesMulFn_getIReg_ne hv.1 hk h0 h1

lemma memKeepIReg_setIRegCap {r : ℕ} (hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 6) (f : Ctrl → ℕ) :
    MemKeepIReg (fun st : MemState => (setIRegCap r f st.1, st.2.1, st.2.2)) :=
  fun _ _ _ _ _ hv k hk a b c d e => getIReg_set_ne hv.1.1.2.2.2.1 hk (by omega)

lemma memKeepIReg_memReadToSReg : MemKeepIReg memReadToSRegFn := by
  intro ctx L B Mlen st hv k hk h0 h1 _ _ _
  have hscan : ∀ (ms : List RingElem) (c0 : Ctrl), c0.2.1.length = numIRegs →
      getIReg (scanList memReadStep c0 ms).1 k = getIReg c0 k := by
    intro ms; induction ms with
    | nil => intro c0 _; rfl
    | cons e es ih =>
      intro c0 hlen
      have hlen1 : (memReadStep (c0, e)).1.2.1.length = numIRegs := by
        unfold memReadStep; dsimp only; split_ifs <;> simp [setIReg, setSReg, hlen]
      exact (ih _ hlen1).trans (memReadStep_getIReg_ne hlen hk h0 h1)
  have hlen := hv.1.1.2.2.2.1
  have hv_res := memValidPres_memReadToSReg ctx L B Mlen st hv
  set c0 := zeroIReg01Fn st.1
  have hlen_c0 : c0.2.1.length = numIRegs := by simp [c0, zeroIReg01Fn, setIReg, hlen]
  have hlen_f : (scanList memReadStep c0 st.2.2).1.2.1.length = numIRegs := by
    have h2l := hv_res.1.1.2.2.2.1
    change (zeroIReg01Fn (scanList memReadStep c0 st.2.2).1).2.1.length = numIRegs at h2l
    simpa [zeroIReg01Fn, setIReg, listSet_length] using h2l
  change getIReg (zeroIReg01Fn (scanList memReadStep c0 st.2.2).1) k = getIReg st.1 k
  rw [show zeroIReg01Fn (scanList memReadStep c0 st.2.2).1 =
      setIReg (setIReg (scanList memReadStep c0 st.2.2).1 0 0) 1 0 from rfl,
      getIReg_set_ne (by simp [setIReg, hlen_f]) hk h1,
      getIReg_set_ne hlen_f hk h0, hscan _ _ hlen_c0]
  dsimp only [c0, zeroIReg01Fn]
  rw [getIReg_set_ne (by simp [setIReg, hlen]) hk h1, getIReg_set_ne hlen hk h0]

lemma memKeepIReg_memWriteFromSReg : MemKeepIReg memWriteFromSRegFn := by
  intro ctx L B Mlen st hv k hk h0 h1 _ _ _
  have hscan : ∀ (ms : List RingElem) (c0 : Ctrl), c0.2.1.length = numIRegs →
      getIReg (scanList memWriteStep c0 ms).1 k = getIReg c0 k := by
    intro ms; induction ms with
    | nil => intro c0 _; rfl
    | cons e es ih =>
      intro c0 hlen
      have hlen1 : (memWriteStep (c0, e)).1.2.1.length = numIRegs := by
        unfold memWriteStep; simp [setIReg, hlen]
      exact (ih _ hlen1).trans (memWriteStep_getIReg_ne hlen hk h0 h1)
  have hlen := hv.1.1.2.2.2.1
  have hv_res := memValidPres_memWriteFromSReg ctx L B Mlen st hv
  set c0 := zeroIReg01Fn st.1
  have hlen_c0 : c0.2.1.length = numIRegs := by simp [c0, zeroIReg01Fn, setIReg, hlen]
  have hlen_f : (scanList memWriteStep c0 st.2.2).1.2.1.length = numIRegs := by
    have h2l := hv_res.1.1.2.2.2.1
    change (zeroIReg01Fn (scanList memWriteStep c0 st.2.2).1).2.1.length = numIRegs at h2l
    simpa [zeroIReg01Fn, setIReg, listSet_length] using h2l
  change getIReg (zeroIReg01Fn (scanList memWriteStep c0 st.2.2).1) k = getIReg st.1 k
  rw [show zeroIReg01Fn (scanList memWriteStep c0 st.2.2).1 =
      setIReg (setIReg (scanList memWriteStep c0 st.2.2).1 0 0) 1 0 from rfl,
      getIReg_set_ne (by simp [setIReg, hlen_f]) hk h1,
      getIReg_set_ne hlen_f hk h0, hscan _ _ hlen_c0]
  dsimp only [c0, zeroIReg01Fn]
  rw [getIReg_set_ne (by simp [setIReg, hlen]) hk h1, getIReg_set_ne hlen hk h0]

lemma memKeepIReg_loadSeriesAt (col off : ℕ) : MemKeepIReg (loadSeriesAtFn col off) := by
  have hstep : MemKeepIReg (loadSeriesStepFn col off) := by
    have hinc : MemKeepIReg (fun st : MemState => (incIRegFn 2 st.1, st.2.1, st.2.2)) :=
      fun _ _ _ _ _ hv k hk _ _ h2 _ _ => getIReg_set_ne hv.1.1.2.2.2.1 hk h2
    have p1 := memValidPres_setIRegCap (r := 3) (by decide) (by decide) (by decide)
      (fun c => (getIReg c 6 + off) * getIReg c 4 + getIReg c 2)
    have p2 := memValidPres_memReadToSReg.rcomp p1
    have p3 := (memValidPres_runScan 11 col 2 0).rcomp p2
    exact hinc.rcomp p3 ((memKeepIReg_runScan 11 col 2 0).rcomp p2
      (memKeepIReg_memReadToSReg.rcomp p1 (memKeepIReg_setIRegCap (by omega) _)))
  intro ctx L B Mlen st hv k hk a b c d e
  have hv0 := memValidPres_zeroIReg (r := 2) (by decide) (by decide) (by decide) ctx L B Mlen st hv
  have h0 : getIReg (zeroIRegFn 2 st.1) k = getIReg st.1 k := getIReg_set_ne hv.1.1.2.2.2.1 hk c
  have hiter : ∀ n, ValidMemState ctx L B Mlen ((loadSeriesStepFn col off)^[n] (zeroIRegFn 2 st.1, st.2.1, st.2.2)) ∧
      getIReg ((loadSeriesStepFn col off)^[n] (zeroIRegFn 2 st.1, st.2.1, st.2.2)).1 k = getIReg st.1 k := by
    intro n; induction n with
    | zero => exact ⟨hv0, h0⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨memValidPres_loadSeriesStep col off ctx L B Mlen _ ih.1,
        (hstep ctx L B Mlen _ ih.1 k hk a b c d e).trans ih.2⟩
  obtain ⟨hv1, hk1⟩ := hiter L
  have h4 : getIReg st.1 4 = L := hv.1.1.2.2.2.2.2.1
  unfold loadSeriesAtFn; dsimp only; rw [h4]
  exact (getIReg_set_ne hv1.1.1.2.2.2.1 hk c).trans hk1

lemma memKeepIReg_storeSeriesAt (col off : ℕ) : MemKeepIReg (storeSeriesAtFn col off) := by
  have hstep : MemKeepIReg (storeSeriesStepFn col off) := by
    have hinc : MemKeepIReg (fun st : MemState => (incIRegFn 2 st.1, st.2.1, st.2.2)) :=
      fun _ _ _ _ _ hv k hk _ _ h2 _ _ => getIReg_set_ne hv.1.1.2.2.2.1 hk h2
    have p1 := memValidPres_setIRegCap (r := 3) (by decide) (by decide) (by decide)
      (fun c => (getIReg c 6 + off) * getIReg c 4 + getIReg c 2)
    have p2 := (memValidPres_runScan 10 col 2 0).rcomp p1
    have p3 := memValidPres_memWriteFromSReg.rcomp p2
    exact hinc.rcomp p3 (memKeepIReg_memWriteFromSReg.rcomp p2
      ((memKeepIReg_runScan 10 col 2 0).rcomp p1 (memKeepIReg_setIRegCap (by omega) _)))
  intro ctx L B Mlen st hv k hk a b c d e
  have hv0 := memValidPres_zeroIReg (r := 2) (by decide) (by decide) (by decide) ctx L B Mlen st hv
  have h0 : getIReg (zeroIRegFn 2 st.1) k = getIReg st.1 k := getIReg_set_ne hv.1.1.2.2.2.1 hk c
  have hiter : ∀ n, ValidMemState ctx L B Mlen ((storeSeriesStepFn col off)^[n] (zeroIRegFn 2 st.1, st.2.1, st.2.2)) ∧
      getIReg ((storeSeriesStepFn col off)^[n] (zeroIRegFn 2 st.1, st.2.1, st.2.2)).1 k = getIReg st.1 k := by
    intro n; induction n with
    | zero => exact ⟨hv0, h0⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨memValidPres_storeSeriesStep col off ctx L B Mlen _ ih.1,
        (hstep ctx L B Mlen _ ih.1 k hk a b c d e).trans ih.2⟩
  obtain ⟨hv1, hk1⟩ := hiter L
  have h4 : getIReg st.1 4 = L := hv.1.1.2.2.2.2.2.1
  unfold storeSeriesAtFn; dsimp only; rw [h4]
  exact (getIReg_set_ne hv1.1.1.2.2.2.1 hk c).trans hk1

lemma memKeepIReg_loadSeriesCtrl (col : ℕ) (slotFn : Ctrl → ℕ) : MemKeepIReg (loadSeriesCtrl col slotFn) :=
  (memKeepIReg_loadSeriesAt col 0).rcomp (memValidPres_setIRegCap (by decide) (by decide) (by decide) slotFn)
    (memKeepIReg_setIRegCap (by omega) slotFn)

lemma memKeepIReg_loadPairCtrl (p : ℕ × ℕ) (slotFn : Ctrl → ℕ) : MemKeepIReg (loadPairCtrl p slotFn) :=
  ((memKeepIReg_loadSeriesAt p.2 1).rcomp (memValidPres_loadSeriesAt p.1 0) (memKeepIReg_loadSeriesAt p.1 0)).rcomp
    (memValidPres_setIRegCap (by decide) (by decide) (by decide) slotFn) (memKeepIReg_setIRegCap (by omega) slotFn)

lemma memKeepIReg_storePairCtrl (p : ℕ × ℕ) (slotFn : Ctrl → ℕ) : MemKeepIReg (storePairCtrl p slotFn) :=
  ((memKeepIReg_storeSeriesAt p.2 1).rcomp (memValidPres_storeSeriesAt p.1 0) (memKeepIReg_storeSeriesAt p.1 0)).rcomp
    (memValidPres_setIRegCap (by decide) (by decide) (by decide) slotFn) (memKeepIReg_setIRegCap (by omega) slotFn)

lemma memKeepIReg_readNzCtrl (idxFn : Ctrl → ℕ) : MemKeepIReg (readNzCtrl idxFn) :=
  memKeepIReg_memReadToSReg.rcomp (memValidPres_setIRegCap (by decide) (by decide) (by decide) idxFn)
    (memKeepIReg_setIRegCap (by omega) idxFn)

lemma memKeepIReg_bpOneAoS (p : ℕ × ℕ) : MemKeepIReg (bpOneAoSFn p) :=
  (memKeepIReg_runScan 18 p.2 1 0).rcomp (memValidPres_runScan 18 p.1 1 0) (memKeepIReg_runScan 18 p.1 1 0)

lemma memKeepIReg_bpZeroAoS (p : ℕ × ℕ) : MemKeepIReg (bpZeroAoSFn p) :=
  (memKeepIReg_runScan 0 p.2 0 0).rcomp (memValidPres_runScan 18 p.1 1 0) (memKeepIReg_runScan 18 p.1 1 0)

lemma memKeepIReg_bpPolyAoS (p : ℕ × ℕ) (src : ℕ) : MemKeepIReg (bpPolyAoSFn p src) :=
  (memKeepIReg_runScan 1 p.2 src 0).rcomp (memValidPres_runScan 18 p.1 1 0) (memKeepIReg_runScan 18 p.1 1 0)

lemma memKeepIReg_bpCopyAoS (dst src : ℕ × ℕ) : MemKeepIReg (bpCopyAoSFn dst src) :=
  (memKeepIReg_runScan 1 dst.2 src.2 0).rcomp (memValidPres_runScan 1 dst.1 src.1 0) (memKeepIReg_runScan 1 dst.1 src.1 0)

lemma memKeepIReg_bpNegAoS (p : ℕ × ℕ) : MemKeepIReg (bpNegAoSFn p) :=
  (memKeepIReg_runScan 4 p.2 colS0 p.2).rcomp (memValidPres_runScan 0 colS0 0 0) (memKeepIReg_runScan 0 colS0 0 0)

lemma memKeepIReg_bpMulAoS (p q : ℕ × ℕ) : MemKeepIReg (bpMulAoSFn p q) :=
  (memKeepIReg_runScan 1 p.2 colS0 0).rcomp
    ((memValidPres_seriesMul colS0 p.2 q.2 colMul).rcomp
      ((memValidPres_runScan 1 p.1 colS0 0).rcomp (memValidPres_seriesMul colS0 p.1 q.1 colMul)))
    ((memKeepIReg_seriesMul colS0 p.2 q.2 colMul).rcomp
      ((memValidPres_runScan 1 p.1 colS0 0).rcomp (memValidPres_seriesMul colS0 p.1 q.1 colMul))
      ((memKeepIReg_runScan 1 p.1 colS0 0).rcomp (memValidPres_seriesMul colS0 p.1 q.1 colMul)
        (memKeepIReg_seriesMul colS0 p.1 q.1 colMul)))

lemma memKeepIReg_bpPow2AoS (p : ℕ × ℕ) : MemKeepIReg (bpPow2AoSFn p) :=
  memKeepIReg_bpMulAoS p p

lemma memKeepIReg_bpAddAoS (p q : ℕ × ℕ) : MemKeepIReg (bpAddAoSFn p q) := by
  have p1 := memValidPres_seriesMul colS0 p.1 q.1 colMul
  have p2 := (memValidPres_seriesMul colS1 p.2 q.1 colMul).rcomp p1
  have p3 := (memValidPres_seriesMul colS2 p.1 q.2 colMul).rcomp p2
  have p4 := (memValidPres_runScan 1 p.1 colS0 0).rcomp p3
  exact (memKeepIReg_runScan 3 p.2 colS1 colS2).rcomp p4
    ((memKeepIReg_runScan 1 p.1 colS0 0).rcomp p3
      ((memKeepIReg_seriesMul colS2 p.1 q.2 colMul).rcomp p2
        ((memKeepIReg_seriesMul colS1 p.2 q.1 colMul).rcomp p1 (memKeepIReg_seriesMul colS0 p.1 q.1 colMul))))

lemma memKeepIReg_bpSubAoS (p q : ℕ × ℕ) : MemKeepIReg (bpSubAoSFn p q) := by
  have p1 := memValidPres_seriesMul colS0 p.1 q.1 colMul
  have p2 := (memValidPres_seriesMul colS1 p.2 q.1 colMul).rcomp p1
  have p3 := (memValidPres_seriesMul colS2 p.1 q.2 colMul).rcomp p2
  have p4 := (memValidPres_runScan 1 p.1 colS0 0).rcomp p3
  exact (memKeepIReg_runScan 4 p.2 colS1 colS2).rcomp p4
    ((memKeepIReg_runScan 1 p.1 colS0 0).rcomp p3
      ((memKeepIReg_seriesMul colS2 p.1 q.2 colMul).rcomp p2
        ((memKeepIReg_seriesMul colS1 p.2 q.1 colMul).rcomp p1 (memKeepIReg_seriesMul colS0 p.1 q.1 colMul))))

lemma memKeepIReg_bpByPivotAoS (piv h : ℕ × ℕ) : MemKeepIReg (bpByPivotAoSFn piv h) := by
  have p1 := memValidPres_seriesMul colS0 h.1 piv.2 colMul
  have p2 := (memValidPres_runScan 1 h.1 colS0 0).rcomp p1
  have p3 := (memValidPres_seriesMul colS0 h.2 piv.1 colMul).rcomp p2
  exact (memKeepIReg_runScan 1 h.2 colS0 0).rcomp p3
    ((memKeepIReg_seriesMul colS0 h.2 piv.1 colMul).rcomp p2
      ((memKeepIReg_runScan 1 h.1 colS0 0).rcomp p1 (memKeepIReg_seriesMul colS0 h.1 piv.2 colMul)))

lemma memKeepIReg_loadPairOptNeg (p : ℕ × ℕ) (neg : Bool) (slotFn : Ctrl → ℕ) :
    MemKeepIReg (loadPairOptNeg p neg slotFn) := by
  unfold loadPairOptNeg; cases neg
  · exact memKeepIReg_loadPairCtrl p slotFn
  · exact (memKeepIReg_bpNegAoS p).rcomp (memValidPres_loadPairCtrl p slotFn) (memKeepIReg_loadPairCtrl p slotFn)

lemma memKeepIReg_bpAxisSmallMem : MemKeepIReg bpAxisSmallMemFn := by
  have k2 := (memKeepIReg_bpPolyAoS pAcc1 colS0).rcomp (memValidPres_loadSeriesCtrl colS0 (fun _ => slotA))
    (memKeepIReg_loadSeriesCtrl colS0 (fun _ => slotA))
  have k3 := by
    have p1 := memValidPres_loadSeriesCtrl colS0 (fun _ => slotA)
    have p2 := (memValidPres_loadSeriesCtrl colS1 (fun _ => slotS)).rcomp p1
    have p3 := (memValidPres_seriesMul colS2 colS0 colS0 colMul).rcomp p2
    have p4 := (memValidPres_seriesMul colS0 colS1 colS2 colMul).rcomp p3
    exact (memKeepIReg_bpPolyAoS pAcc1 colS0).rcomp p4
      ((memKeepIReg_seriesMul colS0 colS1 colS2 colMul).rcomp p3
        ((memKeepIReg_seriesMul colS2 colS0 colS0 colMul).rcomp p2
          ((memKeepIReg_loadSeriesCtrl colS1 (fun _ => slotS)).rcomp p1
            (memKeepIReg_loadSeriesCtrl colS0 (fun _ => slotA)))))
  have k4 := by
    have p1 := memValidPres_loadSeriesCtrl pTmp1.1 (fun _ => slotA)
    have p2 := (memValidPres_seriesMul colS0 pTmp1.1 pTmp1.1 colMul).rcomp p1
    have p3 := (memValidPres_seriesMul colS1 colS0 colS0 colMul).rcomp p2
    have p4 := (memValidPres_loadSeriesCtrl colS2 (fun _ => slotR)).rcomp p3
    have p5 := (memValidPres_loadSeriesCtrl pTmp1.2 (fun _ => slotS)).rcomp p4
    have p6 := (memValidPres_seriesMul colS0 colS2 pTmp1.2 colMul).rcomp p5
    have p7 := (memValidPres_runScan 4 colS2 colS0 pTmp1.1).rcomp p6
    have p8 := (memValidPres_seriesMul colS0 colS1 colS2 colMul).rcomp p7
    exact (memKeepIReg_bpPolyAoS pAcc1 colS0).rcomp p8
      ((memKeepIReg_seriesMul colS0 colS1 colS2 colMul).rcomp p7
        ((memKeepIReg_runScan 4 colS2 colS0 pTmp1.1).rcomp p6
          ((memKeepIReg_seriesMul colS0 colS2 pTmp1.2 colMul).rcomp p5
            ((memKeepIReg_loadSeriesCtrl pTmp1.2 (fun _ => slotS)).rcomp p4
              ((memKeepIReg_loadSeriesCtrl colS2 (fun _ => slotR)).rcomp p3
                ((memKeepIReg_seriesMul colS1 colS0 colS0 colMul).rcomp p2
                  ((memKeepIReg_seriesMul colS0 pTmp1.1 pTmp1.1 colMul).rcomp p1
                    (memKeepIReg_loadSeriesCtrl pTmp1.1 (fun _ => slotA)))))))))
  exact MemKeepIReg.ctrlIf (fun c => decide (getIReg c 7 = 0)) (memKeepIReg_bpZeroAoS pAcc1)
    (MemKeepIReg.ctrlIf (fun c => decide (getIReg c 7 = 1)) (memKeepIReg_bpOneAoS pAcc1)
      (MemKeepIReg.ctrlIf (fun c => decide (getIReg c 7 = 2)) k2
        (MemKeepIReg.ctrlIf (fun c => decide (getIReg c 7 = 3)) k3 k4)))

lemma memKeepIReg_bpAxisRowBaseMem (idxFn shiftFn : Ctrl → ℕ) :
    MemKeepIReg (bpAxisRowBaseMemFn idxFn shiftFn) := by
  have k0 := by
    have p1 := memValidPres_loadSeriesCtrl colS0 (fun _ => slotA)
    have p2 := (memValidPres_loadSeriesCtrl colS1 (fun _ => slotR)).rcomp p1
    have p3 := (memValidPres_loadSeriesCtrl colS2 (fun c => slotX (idxFn c))).rcomp p2
    have p4 := (memValidPres_seriesMul pTmp1.1 colS1 colS2 colMul).rcomp p3
    have p5 := (memValidPres_loadSeriesCtrl colS1 (fun c => slotY (getIReg c 5) (idxFn c))).rcomp p4
    have p6 := (memValidPres_runScan 0 colS2 0 0).rcomp p5
    have p7 := (memValidPres_runScan 4 colS2 colS2 colS1).rcomp p6
    have p8 := (memValidPres_runScan 4 colS1 colS2 pTmp1.1).rcomp p7
    have p9 := (memValidPres_runScan 4 colS2 colS1 colS0).rcomp p8
    have p10 := (memValidPres_seriesMul colS1 colS0 colS2 colMul).rcomp p9
    exact (memKeepIReg_bpPolyAoS pTmp1 colS1).rcomp p10
      ((memKeepIReg_seriesMul colS1 colS0 colS2 colMul).rcomp p9
        ((memKeepIReg_runScan 4 colS2 colS1 colS0).rcomp p8
          ((memKeepIReg_runScan 4 colS1 colS2 pTmp1.1).rcomp p7
            ((memKeepIReg_runScan 4 colS2 colS2 colS1).rcomp p6
              ((memKeepIReg_runScan 0 colS2 0 0).rcomp p5
                ((memKeepIReg_loadSeriesCtrl colS1 (fun c => slotY (getIReg c 5) (idxFn c))).rcomp p4
                  ((memKeepIReg_seriesMul pTmp1.1 colS1 colS2 colMul).rcomp p3
                    ((memKeepIReg_loadSeriesCtrl colS2 (fun c => slotX (idxFn c))).rcomp p2
                      ((memKeepIReg_loadSeriesCtrl colS1 (fun _ => slotR)).rcomp p1
                        (memKeepIReg_loadSeriesCtrl colS0 (fun _ => slotA)))))))))))
  have k1 := by
    have p1 := memValidPres_loadSeriesCtrl colS1 (fun c => slotX (idxFn c))
    have p2 := (memValidPres_runScan 0 colS0 0 0).rcomp p1
    have p3 := (memValidPres_runScan 4 colS0 colS0 colS1).rcomp p2
    exact (memKeepIReg_bpPolyAoS pTmp1 colS0).rcomp p3
      ((memKeepIReg_runScan 4 colS0 colS0 colS1).rcomp p2
        ((memKeepIReg_runScan 0 colS0 0 0).rcomp p1
          (memKeepIReg_loadSeriesCtrl colS1 (fun c => slotX (idxFn c)))))
  have k4 := by
    have p1 := memValidPres_loadSeriesCtrl colS0 (fun c => slotX (idxFn c))
    have p2 := (memValidPres_seriesMul pTmp1.1 colS0 colS0 colMul).rcomp p1
    have p3 := (memValidPres_loadSeriesCtrl colS0 (fun _ => slotA)).rcomp p2
    have p4 := (memValidPres_loadSeriesCtrl colS1 (fun c => slotY (getIReg c 5) (idxFn c))).rcomp p3
    exact (memKeepIReg_seriesMul pTmp1.2 colS0 colS1 colMul).rcomp p4
      ((memKeepIReg_loadSeriesCtrl colS1 (fun c => slotY (getIReg c 5) (idxFn c))).rcomp p3
        ((memKeepIReg_loadSeriesCtrl colS0 (fun _ => slotA)).rcomp p2
          ((memKeepIReg_seriesMul pTmp1.1 colS0 colS0 colMul).rcomp p1
            (memKeepIReg_loadSeriesCtrl colS0 (fun c => slotX (idxFn c))))))
  exact MemKeepIReg.ctrlIf (fun c => decide (shiftFn c = 0)) k0
    (MemKeepIReg.ctrlIf (fun c => decide (shiftFn c = 1)) k1
      (MemKeepIReg.ctrlIf (fun c => decide (shiftFn c = 2)) (memKeepIReg_bpOneAoS pTmp1)
        (MemKeepIReg.ctrlIf (fun c => decide (shiftFn c = 3)) (memKeepIReg_bpOneAoS pTmp1) k4)))

lemma memKeepIReg_bpSignedRowBaseMem (idxFn : Ctrl → ℕ) (posFn : Ctrl → Bool) (shiftFn : Ctrl → ℕ) :
    MemKeepIReg (bpSignedRowBaseMemFn idxFn posFn shiftFn) :=
  MemKeepIReg.ctrlIf posFn (memKeepIReg_bpAxisRowBaseMem idxFn shiftFn)
    ((memKeepIReg_bpNegAoS pTmp1).rcomp (memValidPres_bpAxisRowBaseMem idxFn (fun c => 4 - shiftFn c))
      (memKeepIReg_bpAxisRowBaseMem idxFn (fun c => 4 - shiftFn c)))

lemma memKeepIReg_bpCrossMem (idx1Fn idx2Fn : Ctrl → ℕ) (p1Fn p2Fn : Ctrl → Bool) :
    MemKeepIReg (bpCrossMemFn idx1Fn idx2Fn p1Fn p2Fn) := by
  have p1 := memValidPres_loadSeriesCtrl colS0 (fun c => slotX (idx1Fn c))
  have p2 := (memValidPres_loadSeriesCtrl colS1 (fun c => slotX (idx2Fn c))).rcomp p1
  have k12 := (memKeepIReg_loadSeriesCtrl colS1 (fun c => slotX (idx2Fn c))).rcomp p1
    (memKeepIReg_loadSeriesCtrl colS0 (fun c => slotX (idx1Fn c)))
  have kTT := (memKeepIReg_bpPolyAoS pTmp1 colS2).rcomp ((memValidPres_runScan 4 colS2 colS1 colS0).rcomp p2)
    ((memKeepIReg_runScan 4 colS2 colS1 colS0).rcomp p2 k12)
  have kFF := (memKeepIReg_bpPolyAoS pTmp1 colS2).rcomp ((memValidPres_runScan 4 colS2 colS0 colS1).rcomp p2)
    ((memKeepIReg_runScan 4 colS2 colS0 colS1).rcomp p2 k12)
  have kFT := (memKeepIReg_bpNegAoS pTmp1).rcomp (memValidPres_bpOneAoS pTmp1) (memKeepIReg_bpOneAoS pTmp1)
  exact MemKeepIReg.ctrlIf p1Fn (MemKeepIReg.ctrlIf p2Fn kTT (memKeepIReg_bpOneAoS pTmp1))
    (MemKeepIReg.ctrlIf p2Fn kFT kFF)

lemma memKeepIReg_bpPairStepCore (fP fP1 fP2 fQ fQ1 fQ2 : Ctrl → ℕ) (negQ : Bool)
    {pivotFn : MemState → MemState} (hpiv : MemValidPres pivotFn) (kpiv : MemKeepIReg pivotFn) :
    MemKeepIReg (bpPairStepCoreMemFn fP fP1 fP2 fQ fQ1 fQ2 negQ pivotFn) := by
  have p1 := memValidPres_loadPairOptNeg pAcc1 negQ fQ1
  have k1 := memKeepIReg_loadPairOptNeg pAcc1 negQ fQ1
  have p2 := (memValidPres_loadPairOptNeg pTmp1 negQ fQ2).rcomp p1
  have k2 := (memKeepIReg_loadPairOptNeg pTmp1 negQ fQ2).rcomp p1 k1
  have p3 := (memValidPres_bpMulAoS pAcc1 pTmp1).rcomp p2
  have k3 := (memKeepIReg_bpMulAoS pAcc1 pTmp1).rcomp p2 k2
  have p4 := (memValidPres_bpNegAoS pAcc1).rcomp p3
  have k4 := (memKeepIReg_bpNegAoS pAcc1).rcomp p3 k3
  have p5 := (memValidPres_loadPairCtrl pTmp1 fP).rcomp p4
  have k5 := (memKeepIReg_loadPairCtrl pTmp1 fP).rcomp p4 k4
  have p6 := (memValidPres_bpPow2AoS pTmp1).rcomp p5
  have k6 := (memKeepIReg_bpPow2AoS pTmp1).rcomp p5 k5
  have p7 := (memValidPres_bpMulAoS pAcc1 pTmp1).rcomp p6
  have k7 := (memKeepIReg_bpMulAoS pAcc1 pTmp1).rcomp p6 k6
  have p8 := (memValidPres_loadPairCtrl pAcc2 fP1).rcomp p7
  have k8 := (memKeepIReg_loadPairCtrl pAcc2 fP1).rcomp p7 k7
  have p9 := (memValidPres_loadPairCtrl pTmp1 fP2).rcomp p8
  have k9 := (memKeepIReg_loadPairCtrl pTmp1 fP2).rcomp p8 k8
  have p10 := (memValidPres_bpMulAoS pAcc2 pTmp1).rcomp p9
  have k10 := (memKeepIReg_bpMulAoS pAcc2 pTmp1).rcomp p9 k9
  have p11 := (memValidPres_bpNegAoS pAcc2).rcomp p10
  have k11 := (memKeepIReg_bpNegAoS pAcc2).rcomp p10 k10
  have p12 := (memValidPres_loadPairOptNeg pTmp1 negQ fQ).rcomp p11
  have k12 := (memKeepIReg_loadPairOptNeg pTmp1 negQ fQ).rcomp p11 k11
  have p13 := (memValidPres_bpPow2AoS pTmp1).rcomp p12
  have k13 := (memKeepIReg_bpPow2AoS pTmp1).rcomp p12 k12
  have p14 := (memValidPres_bpMulAoS pAcc2 pTmp1).rcomp p13
  have k14 := (memKeepIReg_bpMulAoS pAcc2 pTmp1).rcomp p13 k13
  have p15 := (memValidPres_bpSubAoS pAcc1 pAcc2).rcomp p14
  have k15 := (memKeepIReg_bpSubAoS pAcc1 pAcc2).rcomp p14 k14
  have p16 := hpiv.rcomp p15
  have k16 := kpiv.rcomp p15 k15
  exact (memKeepIReg_bpByPivotAoS pTmp1 pAcc1).rcomp p16 k16

lemma memKeepIReg_bpWardStepCore (fA fB fC fD fU fV fW fX fE : Ctrl → ℕ)
    {hfFn hdFn : MemState → MemState}
    (hpf : MemValidPres hfFn) (hkf : MemKeepIReg hfFn)
    (hpd : MemValidPres hdFn) (hkd : MemKeepIReg hdFn) :
    MemKeepIReg (bpWardStepCoreMemFn fA fB fC fD fU fV fW fX fE hfFn hdFn) := by
  have kL : MemKeepIReg (bpWardLeftMemFn fA fB fC fD) := by
    have p1 := memValidPres_loadPairCtrl pAcc1 fA; have k1 := memKeepIReg_loadPairCtrl pAcc1 fA
    have p2 := (memValidPres_loadPairCtrl pTmp1 fB).rcomp p1; have k2 := (memKeepIReg_loadPairCtrl pTmp1 fB).rcomp p1 k1
    have p3 := (memValidPres_bpMulAoS pAcc1 pTmp1).rcomp p2; have k3 := (memKeepIReg_bpMulAoS pAcc1 pTmp1).rcomp p2 k2
    have p4 := (memValidPres_loadPairCtrl pTmp1 fC).rcomp p3; have k4 := (memKeepIReg_loadPairCtrl pTmp1 fC).rcomp p3 k3
    have p5 := (memValidPres_bpMulAoS pAcc1 pTmp1).rcomp p4; have k5 := (memKeepIReg_bpMulAoS pAcc1 pTmp1).rcomp p4 k4
    have p6 := (memValidPres_loadPairCtrl pTmp1 fD).rcomp p5; have k6 := (memKeepIReg_loadPairCtrl pTmp1 fD).rcomp p5 k5
    exact (memKeepIReg_bpMulAoS pAcc1 pTmp1).rcomp p6 k6
  have kR : MemKeepIReg (bpWardRightMemFn fU fV fW fX) := by
    have kRM1 : MemKeepIReg (bpWardRightMul1MemFn fU fV) := by
      have p1 := memValidPres_loadPairCtrl pAcc2 fU; have k1 := memKeepIReg_loadPairCtrl pAcc2 fU
      have p2 := (memValidPres_loadPairCtrl pTmp1 fV).rcomp p1; have k2 := (memKeepIReg_loadPairCtrl pTmp1 fV).rcomp p1 k1
      have p3 := (memValidPres_bpNegAoS pTmp1).rcomp p2; have k3 := (memKeepIReg_bpNegAoS pTmp1).rcomp p2 k2
      exact (memKeepIReg_bpMulAoS pAcc2 pTmp1).rcomp p3 k3
    have kRM2 : MemKeepIReg (bpWardRightMul2MemFn fW fX) := by
      have p1 := memValidPres_loadPairCtrl pTmp1 fW; have k1 := memKeepIReg_loadPairCtrl pTmp1 fW
      have p2 := (memValidPres_bpMulAoS pAcc2 pTmp1).rcomp p1; have k2 := (memKeepIReg_bpMulAoS pAcc2 pTmp1).rcomp p1 k1
      have p3 := (memValidPres_loadPairCtrl pTmp1 fX).rcomp p2; have k3 := (memKeepIReg_loadPairCtrl pTmp1 fX).rcomp p2 k2
      exact (memKeepIReg_bpMulAoS pAcc2 pTmp1).rcomp p3 k3
    have kRM : MemKeepIReg (bpWardRightMulMemFn fU fV fW fX) :=
      kRM2.rcomp (memValidPres_bpWardRightMul1 fU fV) kRM1
    exact (memKeepIReg_bpNegAoS pAcc1).rcomp
      ((memValidPres_bpAddAoS pAcc1 pAcc2).rcomp (memValidPres_bpWardRightMul fU fV fW fX))
      ((memKeepIReg_bpAddAoS pAcc1 pAcc2).rcomp (memValidPres_bpWardRightMul fU fV fW fX) kRM)
  have kP : MemKeepIReg (bpWardPivotMemFn fE hfFn hdFn) := by
    have p2 := (memValidPres_bpByPivotAoS pTmp1 pAcc1).rcomp hpf
    have k2 := (memKeepIReg_bpByPivotAoS pTmp1 pAcc1).rcomp hpf hkf
    have p3 := (memValidPres_loadPairCtrl pTmp1 fE).rcomp p2
    have k3 := (memKeepIReg_loadPairCtrl pTmp1 fE).rcomp p2 k2
    have p4 := (memValidPres_bpByPivotAoS pTmp1 pAcc1).rcomp p3
    have k4 := (memKeepIReg_bpByPivotAoS pTmp1 pAcc1).rcomp p3 k3
    have p5 := hpd.rcomp p4; have k5 := hkd.rcomp p4 k4
    exact (memKeepIReg_bpByPivotAoS pTmp1 pAcc1).rcomp p5 k5
  exact kP.rcomp ((memValidPres_bpWardRight fU fV fW fX).rcomp (memValidPres_bpWardLeft fA fB fC fD))
    (kR.rcomp (memValidPres_bpWardLeft fA fB fC fD) kL)

lemma memPairJet_preserved {ctx : RingCtx} {K sl dst Mlen : ℕ} {mem mem' : List RingElem}
    (hpres : ∀ s, s ≠ dst → s ≠ dst + 1 → (s + 1) * (K + 1) ≤ Mlen →
      memSeriesJet ctx K s mem' = memSeriesJet ctx K s mem)
    (hdisj : sl + 2 ≤ dst ∨ dst + 2 ≤ sl) (hbd : (sl + 2) * (K + 1) ≤ Mlen) :
    memPairJet ctx K sl mem' = memPairJet ctx K sl mem :=
  Prod.ext
    (hpres sl (by omega) (by omega) (by nlinarith))
    (hpres (sl + 1) (by omega) (by omega) (by nlinarith))

/-- Double-loop `forRegCap_spaceRuns_mult`: generalizes `forRegCap_spaceRuns` to an inner body whose
time has a preserved multiplier `multFn st.1 ≥ 1` (e.g., an inner `forRegCapFn` loop), keeping
total time `O((effLim1 + 1) * multFn * (Mlen + L + 1)^dM * (L + 1)^dL * D_unit^k)` and space LINEAR! -/
theorem forRegCap_spaceRuns_mult {r : ℕ} (hr : r < numIRegs) (hr4 : r ≠ 4) (hr5 : r ≠ 5) (hr9 : r ≠ 9)
    {limFn multFn : Ctrl → ℕ} (hlimP : P (fun c : Ctrl => encode c) limFn)
    (hlim_zero : ∀ c, c.2.1.length = numIRegs → limFn (zeroIRegFn r c) = limFn c)
    (hmult_pos : ∀ c, 1 ≤ multFn c)
    (hmult_set : ∀ c v, c.2.1.length = numIRegs → multFn (setIReg c r v) = multFn c)
    {body : MemState → MemState} {dM dL : ℕ} (hp : MemValidPres body)
    (hbody_sr : ∃ M_b : StackVM.Machine, ∃ C_b k_b : ℕ,
      ∀ ctx L B Mlen st (s u : Word), ValidMemState ctx L B Mlen st →
        let stF := body st
        SpaceRuns M_b
          (io ((encode st.1).bits ++ (arrayBits (st.2.1.map encode) ++ (arrayBits (st.2.2.map encode) ++ s))) u)
          (io ((encode stF.1).bits ++ (arrayBits (stF.2.1.map encode) ++ (arrayBits (stF.2.2.map encode) ++ s))) u)
          (C_b * multFn st.1 * (Mlen + L + 1) ^ dM * (L + 1) ^ dL * D_unit ctx B ^ k_b)
          (arrayWidthBound ctx L + memWidthBound ctx Mlen + max s.length u.length + C_b * D_unit ctx B ^ k_b))
    (hkeep_r : ∀ ctx L B Mlen st, ValidMemState ctx L B Mlen st → getIReg (body st).1 r = getIReg st.1 r)
    (hkeep_cap : ∀ ctx L B Mlen st, ValidMemState ctx L B Mlen st → ctrlMemCap (body st).1 = ctrlMemCap st.1)
    (hkeep_lim : ∀ ctx L B Mlen st, ValidMemState ctx L B Mlen st → limFn (body st).1 = limFn st.1)
    (hkeep_mult : ∀ ctx L B Mlen st, ValidMemState ctx L B Mlen st → multFn (body st).1 = multFn st.1)
    (hkeep_lim_set : ∀ c v, c.2.1.length = numIRegs → limFn (setIReg c r v) = limFn c) :
    ∃ M : StackVM.Machine, ∃ C k : ℕ,
      ∀ ctx L B Mlen st (s u : Word), ValidMemState ctx L B Mlen st →
        let stF := forRegCapFn r limFn body st
        SpaceRuns M
          (io ((encode st.1).bits ++ (arrayBits (st.2.1.map encode) ++ (arrayBits (st.2.2.map encode) ++ s))) u)
          (io ((encode stF.1).bits ++ (arrayBits (stF.2.1.map encode) ++ (arrayBits (stF.2.2.map encode) ++ s))) u)
          (C * (min (limFn st.1) (ctrlMemCap st.1) + 1) * multFn st.1 * (Mlen + L + 1) ^ dM * (L + 1) ^ dL *
            D_unit ctx B ^ k)
          (arrayWidthBound ctx L + memWidthBound ctx Mlen + max s.length u.length + C * D_unit ctx B ^ k) := by
  let effLim (c : Ctrl) : ℕ := min (limFn c) (ctrlMemCap c)
  have heffP : P (fun c : Ctrl => encode c) effLim :=
    ((hlimP.nle (P_ctrlMemCap P_self)).ite hlimP (P_ctrlMemCap P_self)).congr fun c => by
      dsimp only [effLim]; by_cases h : limFn c ≤ ctrlMemCap c
      · simp [h]
      · simp [h, Nat.min_eq_right (le_of_not_ge h)]
  let cond (c : Ctrl) : Bool := decide (getIReg c r < effLim c)
  have hcondP : P (fun c : Ctrl => encode c) cond := (P_getIReg P_self r).nlt heffP
  let step := forRegCapStep r body
  have hstepP := memValidPres_forRegCapStep hr4 hr5 hr9 hp
  obtain ⟨M_b, C_b, k_b, hM_b⟩ := hbody_sr
  obtain ⟨M_inc, C_i, k_i, hM_inc⟩ := memRealizes_setIRegCap r ((P_getIReg P_self r).nadd (P.const _ 1))
  obtain ⟨M_c, k_c, hM_c⟩ := P_spaceRuns_tight (hcondP.pair P_self)
  obtain ⟨M_z, C_z, k_z, hM_z⟩ := memRealizes_zeroIReg r
  have hstep_eff : ∀ ctx L B Mlen st, ValidMemState ctx L B Mlen st →
      ctrlMemCap (step st).1 = ctrlMemCap st.1 ∧
      effLim (step st).1 = effLim st.1 ∧
      multFn (step st).1 = multFn st.1 ∧
      getIReg (step st).1 r = min (getIReg st.1 r + 1) (ctrlMemCap st.1) := by
    intro ctx L B Mlen st hv
    have hvb := hp ctx L B Mlen st hv
    have hlenb := hvb.1.1.2.2.2.1
    have hcapb := hkeep_cap ctx L B Mlen st hv
    have hcap_set : ctrlMemCap (setIRegCap r (fun c => getIReg c r + 1) (body st).1) = ctrlMemCap (body st).1 := by
      unfold ctrlMemCap setIRegCap
      rw [getIReg_set_ne hlenb (by unfold numIRegs; omega) hr5.symm,
          getIReg_set_ne hlenb (by unfold numIRegs; omega) hr4.symm,
          getIReg_set_ne hlenb (by unfold numIRegs; omega) hr9.symm]
    refine ⟨hcap_set.trans hcapb, ?_, ?_, ?_⟩
    · dsimp only [effLim, step, forRegCapStep, Function.comp_apply]
      rw [show limFn (setIRegCap r (fun c => getIReg c r + 1) (body st).1) = limFn (body st).1 from
            hkeep_lim_set (body st).1 _ hlenb, hkeep_lim ctx L B Mlen st hv, hcap_set, hcapb]
    · dsimp only [step, forRegCapStep, Function.comp_apply]
      exact (hmult_set (body st).1 _ hlenb).trans (hkeep_mult ctx L B Mlen st hv)
    · dsimp only [step, forRegCapStep, Function.comp_apply, setIRegCap]
      rw [getIReg_set_eq hlenb hr, hkeep_r ctx L B Mlen st hv, hcapb]
  have hiter : ∀ ctx L B Mlen st, ValidMemState ctx L B Mlen st →
      getIReg st.1 r ≤ effLim st.1 →
      ∀ j ≤ effLim st.1 - getIReg st.1 r,
        ValidMemState ctx L B Mlen (step^[j] st) ∧
        effLim (step^[j] st).1 = effLim st.1 ∧
        multFn (step^[j] st).1 = multFn st.1 ∧
        getIReg (step^[j] st).1 r = getIReg st.1 r + j := by
    intro ctx L B Mlen st hv hle j hj
    induction j with
    | zero => exact ⟨hv, rfl, rfl, by simp⟩
    | succ j ih =>
      obtain ⟨hvj, heffj, hmj, hrj⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      obtain ⟨_, heffj1, hmj1, hrj1⟩ := hstep_eff ctx L B Mlen _ hvj
      refine ⟨hstepP ctx L B Mlen _ hvj, heffj1.trans heffj, hmj1.trans hmj, ?_⟩
      have hcap_le : getIReg (step^[j] st).1 r + 1 ≤ ctrlMemCap (step^[j] st).1 := by
        have h1 : effLim (step^[j] st).1 ≤ ctrlMemCap (step^[j] st).1 := Nat.min_le_right _ _
        omega
      rw [hrj1, Nat.min_eq_left hcap_le, hrj]; omega
  let M_step := M_b.seq M_inc
  let M_w := ArrayScanVM.ctrlWhile M_c M_step
  let M_all := M_z.seq (M_w.seq M_z)
  let k_all := max (max (k_c + 1) (max k_b k_i)) k_z
  let C_s := C_b + C_i + 1
  let C_all := (C_s + 2 * C_z + 40)
  refine ⟨M_all, C_all, k_all, fun ctx L B Mlen st s u hv => ?_⟩
  have hD : 2 ≤ D_unit ctx B := D_unit_ge_two ctx B
  have hML : 1 ≤ (Mlen + L + 1) ^ dM * (L + 1) ^ dL :=
    Nat.mul_pos (Nat.one_le_pow _ _ (Nat.succ_pos _)) (Nat.one_le_pow _ _ (Nat.succ_pos _))
  have hkc : k_c ≤ k_all := (Nat.le_succ k_c).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hkb : k_b ≤ k_all := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hki : k_i ≤ k_all := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hkz : k_z ≤ k_all := le_max_right _ _
  have hDk_c : D_unit ctx B ^ k_c ≤ D_unit ctx B ^ k_all := Nat.pow_le_pow_right (by omega) hkc
  have hDk_b : D_unit ctx B ^ k_b ≤ D_unit ctx B ^ k_all := Nat.pow_le_pow_right (by omega) hkb
  have hDk_i : D_unit ctx B ^ k_i ≤ D_unit ctx B ^ k_all := Nat.pow_le_pow_right (by omega) hki
  have hDk_z : D_unit ctx B ^ k_z ≤ D_unit ctx B ^ k_all := Nat.pow_le_pow_right (by omega) hkz
  have hD_le : D_unit ctx B ≤ D_unit ctx B ^ k_all := Nat.le_self_pow (by dsimp only [k_all]; omega) _
  set st0 : MemState := (zeroIRegFn r st.1, st.2.1, st.2.2)
  have hv0 := memValidPres_zeroIReg hr4 hr5 hr9 ctx L B Mlen st hv
  have hr0 : getIReg st0.1 r = 0 := getIReg_set_eq hv.1.1.2.2.2.1 hr
  have hcap0 : ctrlMemCap st0.1 = ctrlMemCap st.1 := by
    unfold ctrlMemCap st0 zeroIRegFn
    rw [getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) hr5.symm,
        getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) hr4.symm,
        getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) hr9.symm]
  have heff0 : effLim st0.1 = effLim st.1 := by
    dsimp only [effLim, st0]; rw [hlim_zero st.1 hv.1.1.2.2.2.1, hcap0]
  have hmult0 : multFn st0.1 = multFn st.1 := hmult_set st.1 0 hv.1.1.2.2.2.1
  set N := effLim st.1
  set st1 := step^[N] st0
  have hv1 : ValidMemState ctx L B Mlen st1 := by
    have := (hiter ctx L B Mlen st0 hv0 (by omega) N (by rw [heff0, hr0]; omega)).1
    exact this
  let T_c := D_unit ctx B ^ k_all
  let T_b := C_s * multFn st.1 * (Mlen + L + 1) ^ dM * (L + 1) ^ dL * D_unit ctx B ^ k_all
  let W_w := arrayWidthBound ctx L + memWidthBound ctx Mlen + max s.length u.length + (C_s + 20) * D_unit ctx B ^ k_all
  have hrun_w : SpaceRuns M_w
      (io ((encode st0.1).bits ++ (arrayBits (st0.2.1.map encode) ++ (arrayBits (st0.2.2.map encode) ++ s))) u)
      (io ((encode st1.1).bits ++ (arrayBits (st1.2.1.map encode) ++ (arrayBits (st1.2.2.map encode) ++ s))) u)
      (N * (T_b + T_c + 6) + T_c + 4) (W_w + 4) := by
    refine ctrlWhile_space M_c M_step cond (fun j => (step^[j] st0).1)
      (fun j => arrayBits ((step^[j] st0).2.1.map encode) ++ (arrayBits ((step^[j] st0).2.2.map encode) ++ s))
      u N T_c T_b W_w ?_ ?_ ?_ ?_
    · intro j hj
      obtain ⟨_, heffj, _, hrj⟩ := hiter ctx L B Mlen st0 hv0 (by omega) j (by rw [heff0, hr0]; omega)
      dsimp only [cond]; rw [heffj, heff0, hrj, hr0]; exact decide_eq_true (by omega)
    · obtain ⟨_, heffN, _, hrN⟩ := hiter ctx L B Mlen st0 hv0 (by omega) N (by rw [heff0, hr0]; omega)
      dsimp only [cond]; rw [heffN, heff0, hrN, hr0]; exact decide_eq_false (by omega)
    · intro j hj
      obtain ⟨hvj, _, _, _⟩ := hiter ctx L B Mlen st0 hv0 (by omega) j (by rw [heff0, hr0]; omega)
      set sj := step^[j] st0
      have hw : (encode sj.1).width + 2 ≤ D_unit ctx B := by
        have := width_encode_ctrl_le hvj.1.1; unfold D_unit; omega
      have haos : (arrayBits (sj.2.1.map encode)).length ≤ arrayWidthBound ctx L :=
        arrayBits_rows_length_le hvj.1.2.1 hvj.1.2.2
      have hmem : (arrayBits (sj.2.2.map encode)).length ≤ memWidthBound ctx Mlen :=
        arrayBits_mem_length_le hvj.2.1 hvj.2.2.1
      refine (hM_c sj.1 (arrayBits (sj.2.1.map encode) ++ (arrayBits (sj.2.2.map encode) ++ s)) u).mono
        ((Nat.pow_le_pow_left hw k_c).trans hDk_c) ?_
      have hpow : ((encode sj.1).width + 2) ^ k_c ≤ D_unit ctx B ^ k_all := (Nat.pow_le_pow_left hw k_c).trans hDk_c
      have hlen : (arrayBits (sj.2.1.map encode) ++ (arrayBits (sj.2.2.map encode) ++ s)).length ≤
          arrayWidthBound ctx L + memWidthBound ctx Mlen + s.length := by
        simp only [List.length_append]; omega
      have h20 : 4 * D_unit ctx B ^ k_all ≤ (C_s + 20) * D_unit ctx B ^ k_all :=
        Nat.mul_le_mul_right _ (by omega)
      dsimp only [W_w]; omega
    · intro j hj
      obtain ⟨hvj, _, hmj, _⟩ := hiter ctx L B Mlen st0 hv0 (by omega) j (by rw [heff0, hr0]; omega)
      set sj := step^[j] st0
      have hnext : step sj = step^[j + 1] st0 := by dsimp only [sj]; rw [Function.iterate_succ_apply']
      rw [← hnext]
      have h1 := hM_b ctx L B Mlen sj s u hvj
      have hvb := hp ctx L B Mlen sj hvj
      have h2 := hM_inc ctx L B Mlen (body sj) s u hvb
      have hseq := seq_space h1 h2
      refine hseq.mono ?_ ?_
      · simp only [pow_zero, mul_one]
        have hm_eq : multFn sj.1 = multFn st.1 := hmj.trans hmult0
        have hm_pos : 1 ≤ multFn st.1 := hmult_pos st.1
        set P0 := multFn st.1 * ((Mlen + L + 1) ^ dM * (L + 1) ^ dL) * D_unit ctx B ^ k_all
        have h1' : C_b * multFn sj.1 * (Mlen + L + 1) ^ dM * (L + 1) ^ dL * D_unit ctx B ^ k_b ≤ C_b * P0 := by
          calc C_b * multFn sj.1 * (Mlen + L + 1) ^ dM * (L + 1) ^ dL * D_unit ctx B ^ k_b
              ≤ C_b * multFn st.1 * (Mlen + L + 1) ^ dM * (L + 1) ^ dL * D_unit ctx B ^ k_all := by
                rw [hm_eq]; exact Nat.mul_le_mul_left _ hDk_b
            _ = C_b * P0 := by dsimp only [P0]; ring
        have h2' : C_i * D_unit ctx B ^ k_i ≤ C_i * P0 :=
          Nat.mul_le_mul_left C_i (hDk_i.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hm_pos hML)))
        have hTb : T_b = C_b * P0 + C_i * P0 + P0 := by dsimp only [T_b, C_s, P0]; ring
        rw [hTb]; omega
      · have h1' : C_b * D_unit ctx B ^ k_b ≤ (C_s + 20) * D_unit ctx B ^ k_all :=
          (Nat.mul_le_mul_left _ hDk_b).trans (Nat.mul_le_mul_right _ (by dsimp only [C_s]; omega))
        have h2' : C_i * D_unit ctx B ^ k_i ≤ (C_s + 20) * D_unit ctx B ^ k_all :=
          (Nat.mul_le_mul_left _ hDk_i).trans (Nat.mul_le_mul_right _ (by dsimp only [C_s]; omega))
        dsimp only [W_w]; omega
  have h1 := hM_z ctx L B Mlen st s u hv
  have h3 := hM_z ctx L B Mlen st1 s u hv1
  have hseq := seq_space h1 (seq_space hrun_w h3)
  refine hseq.mono ?_ ?_
  · simp only [pow_zero, mul_one]
    have hm_pos : 1 ≤ multFn st.1 := hmult_pos st.1
    set P := multFn st.1 * ((Mlen + L + 1) ^ dM * (L + 1) ^ dL) * D_unit ctx B ^ k_all
    have hP_ge : D_unit ctx B ^ k_all ≤ P := Nat.le_mul_of_pos_left _ (Nat.mul_pos hm_pos hML)
    have hZ : C_z * D_unit ctx B ^ k_z ≤ C_z * ((N + 1) * P) :=
      Nat.mul_le_mul_left C_z (hDk_z.trans (hP_ge.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos N))))
    have hTc : T_c ≤ P := hP_ge
    have hTb : T_b = C_s * P := by dsimp only [T_b, P]; ring
    have hgoal : C_all * (min (limFn st.1) (ctrlMemCap st.1) + 1) * multFn st.1 *
        (Mlen + L + 1) ^ dM * (L + 1) ^ dL * D_unit ctx B ^ k_all = C_all * ((N + 1) * P) := by
      dsimp only [N, effLim, P]; ring
    have h1_le_P : 1 ≤ P := le_trans (Nat.one_le_pow _ _ (by omega)) hP_ge
    rw [hgoal, hTb]; dsimp only [C_all]; nlinarith
  · have hZ : C_z * D_unit ctx B ^ k_z ≤ C_all * D_unit ctx B ^ k_all :=
      (Nat.mul_le_mul_left _ hDk_z).trans (Nat.mul_le_mul_right _ (by dsimp only [C_all]; omega))
    have h4 : (C_s + 20) * D_unit ctx B ^ k_all + 4 ≤ C_all * D_unit ctx B ^ k_all := by
      have h1_le : 1 ≤ D_unit ctx B ^ k_all := Nat.one_le_pow k_all (D_unit ctx B) (by omega)
      have hmul : (C_s + 24) * D_unit ctx B ^ k_all ≤ C_all * D_unit ctx B ^ k_all :=
        Nat.mul_le_mul_right _ (by dsimp only [C_all]; omega)
      have hadd : (C_s + 20) * D_unit ctx B ^ k_all + 4 * D_unit ctx B ^ k_all = (C_s + 24) * D_unit ctx B ^ k_all := by ring
      omega
    dsimp only [W_w]; omega

/-! #### Phase A: Axis Table (`fillAxisMemFn`) -/

/-- Phase A loop body (without store) for `k = getIReg c 7`: computes `bpAxisStep` into `pAcc1`. -/
def fillAxisBodyFn : MemState → MemState :=
  fun st =>
    if decide (getIReg st.1 7 ≤ 4) then bpAxisSmallMemFn st
    else
      bpPairStepCoreMemFn
        (fun c => slotAxis (getIReg c 5) (getIReg c 7 / 2 + 1))
        (fun c => slotAxis (getIReg c 5) (getIReg c 7 / 2 + 2))
        (fun c => slotAxis (getIReg c 5) (getIReg c 7 / 2))
        (fun c => slotAxis (getIReg c 5) (getIReg c 7 - (getIReg c 7 / 2 + 1)))
        (fun c => slotAxis (getIReg c 5) (getIReg c 7 - (getIReg c 7 / 2 + 1) + 1))
        (fun c => slotAxis (getIReg c 5) (getIReg c 7 - (getIReg c 7 / 2 + 1) - 1))
        false
        (loadPairCtrl pTmp1 (fun c => slotAxis (getIReg c 5)
          ((getIReg c 7 / 2 + 1) - (getIReg c 7 - (getIReg c 7 / 2 + 1)))))
        st

/-- Phase A loop body for `k = getIReg c 7`: computes `bpAxisStep` into `pAcc1` and stores
it at `slotAxis m k`. -/
def fillAxisStepFn : MemState → MemState :=
  storePairCtrl pAcc1 (fun c => slotAxis (getIReg c 5) (getIReg c 7)) ∘ fillAxisBodyFn

/-- Phase A: fills `slotAxis m k` for `k = 0 .. 2 * m + 7` (`2 * m + 8` iterations). -/
def fillAxisMemFn : MemState → MemState :=
  forRegCapFn 7 (fun c => 2 * getIReg c 5 + 8) fillAxisStepFn

lemma memValidPres_fillAxisBody : MemValidPres fillAxisBodyFn :=
  MemValidPres.ctrlIf (fun c => decide (getIReg c 7 ≤ 4)) memValidPres_bpAxisSmallMem
    (memValidPres_bpPairStepCore _ _ _ _ _ _ false (memValidPres_loadPairCtrl pTmp1 _))

lemma memValidPres_fillAxisStep : MemValidPres fillAxisStepFn :=
  (memValidPres_storePairCtrl pAcc1 _).rcomp memValidPres_fillAxisBody

lemma memKeepIReg_fillAxisStep : MemKeepIReg fillAxisStepFn :=
  (memKeepIReg_storePairCtrl pAcc1 _).rcomp memValidPres_fillAxisBody
    (MemKeepIReg.ctrlIf (fun c => decide (getIReg c 7 ≤ 4)) memKeepIReg_bpAxisSmallMem
      (memKeepIReg_bpPairStepCore _ _ _ _ _ _ false
        (memValidPres_loadPairCtrl pTmp1 _) (memKeepIReg_loadPairCtrl pTmp1 _)))

lemma memRealizes_fillAxisStep : MemRealizes fillAxisStepFn 1 2 := by
  have h5 : P (fun c : Ctrl => encode c) (fun c => getIReg c 5) := P_getIReg P_self 5
  have h7 : P (fun c : Ctrl => encode c) (fun c => getIReg c 7) := P_getIReg P_self 7
  have hOff : P (fun c : Ctrl => encode c) (fun c => seriesOffAxis (getIReg c 5)) :=
    ((P.const _ 2).nmul h5).nadd (P.const _ 5)
  have mkAxis : ∀ {f : Ctrl → ℕ}, P (fun c : Ctrl => encode c) f →
      P (fun c : Ctrl => encode c) (fun c => slotAxis (getIReg c 5) (f c)) := fun {f} hf =>
    hOff.nadd ((P.const _ 2).nmul hf)
  have hI : P (fun c : Ctrl => encode c) (fun c => getIReg c 7 / 2 + 1) :=
    (h7.ndiv (P.const _ 2)).nadd (P.const _ 1)
  have hJ : P (fun c : Ctrl => encode c) (fun c => getIReg c 7 - (getIReg c 7 / 2 + 1)) :=
    h7.nsub hI
  have hRec : MemRealizes (bpPairStepCoreMemFn
      (fun c => slotAxis (getIReg c 5) (getIReg c 7 / 2 + 1))
      (fun c => slotAxis (getIReg c 5) (getIReg c 7 / 2 + 2))
      (fun c => slotAxis (getIReg c 5) (getIReg c 7 / 2))
      (fun c => slotAxis (getIReg c 5) (getIReg c 7 - (getIReg c 7 / 2 + 1)))
      (fun c => slotAxis (getIReg c 5) (getIReg c 7 - (getIReg c 7 / 2 + 1) + 1))
      (fun c => slotAxis (getIReg c 5) (getIReg c 7 - (getIReg c 7 / 2 + 1) - 1))
      false
      (loadPairCtrl pTmp1 (fun c => slotAxis (getIReg c 5)
        ((getIReg c 7 / 2 + 1) - (getIReg c 7 - (getIReg c 7 / 2 + 1)))))) 1 2 :=
    memRealizes_bpPairStepCore (mkAxis hI) (mkAxis ((h7.ndiv (P.const _ 2)).nadd (P.const _ 2)))
      (mkAxis (h7.ndiv (P.const _ 2))) (mkAxis hJ) (mkAxis (hJ.nadd (P.const _ 1)))
      (mkAxis (hJ.nsub (P.const _ 1))) false
      (memRealizes_loadPairCtrl pTmp1 (mkAxis (hI.nsub hJ)))
      (memValidPres_loadPairCtrl pTmp1 _)
  have hBody : MemRealizes fillAxisBodyFn 1 2 :=
    MemRealizes.ctrlIf (h7.nle (P.const _ 4)) memRealizes_bpAxisSmallMem hRec
  exact (memRealizes_storePairCtrl pAcc1 (mkAxis h7)).rcomp memValidPres_fillAxisBody hBody

lemma memValidPres_fillAxisMem : MemValidPres fillAxisMemFn :=
  memValidPres_forRegCap (by decide) (by decide) (by decide) _ memValidPres_fillAxisStep

lemma fillAxisMem_spaceRuns :
    ∃ M : StackVM.Machine, ∃ C k : ℕ,
      ∀ ctx L B Mlen st (s u : Word), ValidMemState ctx L B Mlen st →
        let stF := fillAxisMemFn st
        SpaceRuns M
          (io ((encode st.1).bits ++ (arrayBits (st.2.1.map encode) ++ (arrayBits (st.2.2.map encode) ++ s))) u)
          (io ((encode stF.1).bits ++ (arrayBits (stF.2.1.map encode) ++ (arrayBits (stF.2.2.map encode) ++ s))) u)
          (C * (min (2 * getIReg st.1 5 + 8) (ctrlMemCap st.1) + 1) * (Mlen + L + 1) ^ 1 * (L + 1) ^ 2 *
            D_unit ctx B ^ k)
          (arrayWidthBound ctx L + memWidthBound ctx Mlen + max s.length u.length + C * D_unit ctx B ^ k) :=
  forRegCap_spaceRuns (r := 7) (by unfold numIRegs; omega) (by decide) (by decide) (by decide)
    (((P.const _ 2).nmul (P_getIReg P_self 5)).nadd (P.const _ 8))
    (fun c hlen => by dsimp only [zeroIRegFn]; rw [getIReg_set_ne hlen (by unfold numIRegs; omega) (by decide)])
    memRealizes_fillAxisStep memValidPres_fillAxisStep
    (fun ctx L B Mlen st hv => memKeepIReg_fillAxisStep ctx L B Mlen st hv 7 (by unfold numIRegs; omega)
      (by decide) (by decide) (by decide) (by decide) (by decide))
    (memKeepIReg_fillAxisStep.ctrlMemCap_eq memValidPres_fillAxisStep)
    (fun ctx L B Mlen st hv => by
      rw [memKeepIReg_fillAxisStep ctx L B Mlen st hv 5 (by unfold numIRegs; omega)
        (by decide) (by decide) (by decide) (by decide) (by decide)])
    (fun c v hlen => by rw [getIReg_set_ne hlen (by unfold numIRegs; omega) (by decide)])

/-- Phase A exactness: `fillAxisMemFn` fills `slotAxis m k` with `(bpAxisTable rd (2*m + 7)).getD k bpOne`
for all `k ≤ 2 * m + 7`, preserving `MemHasRingData`, all `nz` flags, and `ireg[5], ireg[9]`. -/
lemma fillAxisMem_jet {ctx : RingCtx} {m K B Mlen : ℕ} {st : MemState}
    {rd : RingData (Fin (m + 1)) (JetR ctx K)}
    (hv : ValidMemState ctx (K + 1) B Mlen st) (hdeg : 0 < ctx.2.length)
    (hm : getIReg st.1 5 = m) (hM : seriesOffRow m * (K + 1) ≤ Mlen)
    (hC : seriesOffRow m * (K + 1) ≤ ctrlMemCap st.1)
    (hRD : MemHasRingData ctx m K st.2.2 rd) :
    let res := fillAxisMemFn st
    ValidMemState ctx (K + 1) B Mlen res ∧
    getIReg res.1 5 = m ∧ getIReg res.1 9 = getIReg st.1 9 ∧ ctrlMemCap res.1 = ctrlMemCap st.1 ∧
    MemHasRingData ctx m K res.2.2 rd ∧
    (∀ k ≤ 2 * m + 7, memPairJet ctx K (slotAxis m k) res.2.2 = (bpAxisTable rd (2 * m + 7)).getD k bpOne) ∧
    (∀ idx < Mlen, seriesOffRow m * (K + 1) ≤ idx →
      res.2.2.getD idx (rZero ctx.2.length) = st.2.2.getD idx (rZero ctx.2.length)) := by
  have hOff_le : seriesOffAxis m ≤ seriesOffRow m := by unfold seriesOffAxis seriesOffRow; omega
  have hOffM : seriesOffAxis m * (K + 1) ≤ Mlen := (Nat.mul_le_mul_right (K + 1) hOff_le).trans hM
  have hOffC : seriesOffAxis m * (K + 1) ≤ ctrlMemCap st.1 := (Nat.mul_le_mul_right (K + 1) hOff_le).trans hC
  have hlim_le : 2 * m + 8 ≤ ctrlMemCap st.1 := by
    have h1 : 2 * m + 8 ≤ seriesOffRow m := by unfold seriesOffRow seriesOffAxis; omega
    have h2 : seriesOffRow m ≤ seriesOffRow m * (K + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos K)
    omega
  set st0 : MemState := (zeroIRegFn 7 st.1, st.2.1, st.2.2)
  have hv0 := memValidPres_zeroIReg (r := 7) (by decide) (by decide) (by decide) ctx (K + 1) B Mlen st hv
  have hlen0 := hv.1.1.2.2.2.1
  have hm0 : getIReg st0.1 5 = m := (getIReg_set_ne hlen0 (by unfold numIRegs; omega) (by decide)).trans hm
  have h9_0 : getIReg st0.1 9 = getIReg st.1 9 := getIReg_set_ne hlen0 (by unfold numIRegs; omega) (by decide)
  have h7_0 : getIReg st0.1 7 = 0 := getIReg_set_eq hlen0 (by unfold numIRegs; omega)
  have hcap0 : ctrlMemCap st0.1 = ctrlMemCap st.1 := by
    unfold ctrlMemCap st0 zeroIRegFn
    rw [getIReg_set_ne hlen0 (by unfold numIRegs; omega) (by decide),
        getIReg_set_ne hlen0 (by unfold numIRegs; omega) (by decide),
        getIReg_set_ne hlen0 (by unfold numIRegs; omega) (by decide)]
  let step := forRegCapStep 7 fillAxisStepFn
  have hinv : ∀ n ≤ 2 * m + 8,
      let sn := step^[n] st0
      ValidMemState ctx (K + 1) B Mlen sn ∧
      getIReg sn.1 5 = m ∧ getIReg sn.1 9 = getIReg st.1 9 ∧ getIReg sn.1 7 = n ∧
      ctrlMemCap sn.1 = ctrlMemCap st.1 ∧
      MemHasRingData ctx m K sn.2.2 rd ∧
      (∀ k < n, memPairJet ctx K (slotAxis m k) sn.2.2 = bpAxisNat rd k) ∧
      (∀ idx < Mlen, seriesOffRow m * (K + 1) ≤ idx →
        sn.2.2.getD idx (rZero ctx.2.length) = st.2.2.getD idx (rZero ctx.2.length)) := by
    intro n hn
    induction n with
    | zero =>
      exact ⟨hv0, hm0, h9_0, h7_0, hcap0, hRD, fun k hk => by omega, fun _ _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨hvn, hmn, h9n, h7n, hcapn, hRDn, haxn, hnzn⟩ := ih (by omega)
      set sn := step^[n] st0
      have hbd_ax : ∀ k ≤ 2 * m + 7, (slotAxis m k + 2) * (K + 1) ≤ Mlen ∧
          (slotAxis m k + 2) * (K + 1) ≤ ctrlMemCap sn.1 := fun k hk =>
        ⟨(Nat.mul_le_mul_right (K + 1) (slotAxis_add_two_le_offRow (by omega))).trans hM,
         by rw [hcapn]; exact (Nat.mul_le_mul_right (K + 1) (slotAxis_add_two_le_offRow (by omega))).trans hC⟩
      have hbody : ∃ s1 : MemState, fillAxisBodyFn sn = s1 ∧
          ValidMemState ctx (K + 1) B Mlen s1 ∧ s1.2.2 = sn.2.2 ∧
          (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg s1.1 k = getIReg sn.1 k) ∧
          pairJet ctx K pAcc1 s1.2.1 = bpAxisNat rd n := by
        unfold fillAxisBodyFn
        by_cases h4 : n ≤ 4
        · simp only [h7n, h4, decide_true, ↓reduceIte]
          obtain ⟨s1, hs1⟩ := eq_step bpAxisSmallMemFn sn
          have e1 := bpAxisSmallMemFn_jet hvn hdeg hRDn hOffM (by rw [hcapn]; exact hOffC)
          rw [hs1] at e1; obtain ⟨hv1, hm1, hir1, hp1⟩ := e1
          refine ⟨s1, hs1, hv1, hm1, hir1, ?_⟩
          rw [hp1, h7n]; unfold bpAxisNat; rw [dif_pos h4]
        · simp only [h7n, h4, decide_false, Bool.false_eq_true, ↓reduceIte]
          set ii := n / 2 + 1; set jj := n - ii
          have hii_lt : ii < n := by omega
          have hii1_lt : ii + 1 < n := by omega
          have hii2_lt : ii - 1 < n := by omega
          have hjj_lt : jj < n := by omega
          have hjj1_lt : jj + 1 < n := by omega
          have hjj2_lt : jj - 1 < n := by omega
          have hd_lt : ii - jj < n := by omega
          have hI_eq : getIReg sn.1 7 / 2 + 1 = ii := by rw [h7n]
          have hJ_eq : getIReg sn.1 7 - (getIReg sn.1 7 / 2 + 1) = jj := by rw [h7n]
          have hbdP := hbd_ax ii (by omega)
          have hbdP1 := hbd_ax (ii + 1) (by omega)
          have hbdP2 := hbd_ax (ii - 1) (by omega)
          have hbdQ := hbd_ax jj (by omega)
          have hbdQ1 := hbd_ax (jj + 1) (by omega)
          have hbdQ2 := hbd_ax (jj - 1) (by omega)
          have hbdD := hbd_ax (ii - jj) (by omega)
          have hstep_core := bpPairStepCoreMemFn_jet
            (fP := fun c => slotAxis (getIReg c 5) (getIReg c 7 / 2 + 1))
            (fP1 := fun c => slotAxis (getIReg c 5) (getIReg c 7 / 2 + 2))
            (fP2 := fun c => slotAxis (getIReg c 5) (getIReg c 7 / 2))
            (fQ := fun c => slotAxis (getIReg c 5) (getIReg c 7 - (getIReg c 7 / 2 + 1)))
            (fQ1 := fun c => slotAxis (getIReg c 5) (getIReg c 7 - (getIReg c 7 / 2 + 1) + 1))
            (fQ2 := fun c => slotAxis (getIReg c 5) (getIReg c 7 - (getIReg c 7 / 2 + 1) - 1))
            (negQ := false)
            (pivotFn := loadPairCtrl pTmp1 (fun c => slotAxis (getIReg c 5)
              ((getIReg c 7 / 2 + 1) - (getIReg c 7 - (getIReg c 7 / 2 + 1)))))
            (hd := bpAxisNat rd (ii - jj)) hvn
            (fun c hc => by
              have h5' := hc 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)
              have h7' := hc 7 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)
              simp only [h5', h7', and_self])
            ⟨by rw [hmn, h7n]; exact hbdP.1, by rw [hmn, h7n]; exact hbdP.2,
             by rw [hmn, h7n]; exact hbdP1.1, by rw [hmn, h7n]; exact hbdP1.2,
             by rw [hmn, h7n, show n / 2 = ii - 1 by omega]; exact hbdP2.1,
             by rw [hmn, h7n, show n / 2 = ii - 1 by omega]; exact hbdP2.2,
             by rw [hmn, h7n]; exact hbdQ.1, by rw [hmn, h7n]; exact hbdQ.2,
             by rw [hmn, h7n]; exact hbdQ1.1, by rw [hmn, h7n]; exact hbdQ1.2,
             by rw [hmn, h7n]; exact hbdQ2.1, by rw [hmn, h7n]; exact hbdQ2.2⟩
            (fun st' hv' hm' hir' => by
              have h5' := (hir' 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hmn
              have h7' := (hir' 7 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h7n
              have hcap' : ctrlMemCap st'.1 = ctrlMemCap sn.1 := by
                unfold ctrlMemCap
                rw [hir' 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
                    hir' 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
                    show getIReg st'.1 4 = K + 1 from hv'.1.1.2.2.2.2.2.1,
                    show getIReg sn.1 4 = K + 1 from hvn.1.1.2.2.2.2.2.1]
              obtain ⟨hvP, hmP, hirP, hpP, hfrP⟩ := loadPairCtrl_jet (p := pTmp1)
                (slotFn := fun c => slotAxis (getIReg c 5) ((getIReg c 7 / 2 + 1) - (getIReg c 7 - (getIReg c 7 / 2 + 1))))
                (by unfold pTmp1 numSlots; omega) (by unfold pTmp1 numSlots; omega) (by decide) hv'
                (by rw [h5', h7']; exact hbdD.1) (by rw [h5', h7', hcap']; exact hbdD.2)
              refine ⟨hvP, hmP, hirP, ?_, Prod.ext
                (hfrP pAcc1.1 (by unfold pAcc1 numSlots; omega) (by decide) (by decide))
                (hfrP pAcc1.2 (by unfold pAcc1 numSlots; omega) (by decide) (by decide))⟩
              rw [hpP, h5', h7', hm', haxn (ii - jj) hd_lt])
          refine ⟨_, rfl, hstep_core.1, hstep_core.2.1, hstep_core.2.2.1, ?_⟩
          have hp := hstep_core.2.2.2
          rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true] at hp
          rw [hp, hmn, h7n]
          have h1e : n / 2 + 1 = ii := rfl
          have h2e : n / 2 + 2 = ii + 1 := by omega
          have h3e : n / 2 = ii - 1 := by omega
          have h4e : n - ii = jj := rfl
          rw [h1e, h2e, h3e, h4e,
              haxn ii hii_lt, haxn (ii + 1) hii1_lt, haxn (ii - 1) hii2_lt,
              haxn jj hjj_lt, haxn (jj + 1) hjj1_lt, haxn (jj - 1) hjj2_lt]
          conv_rhs => unfold bpAxisNat
          rw [dif_neg h4]
      obtain ⟨s1, hs1, hv1, hm1, hir1, hp1⟩ := hbody
      have hmn1 : getIReg s1.1 5 = m :=
        (hir1 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hmn
      have h7n1 : getIReg s1.1 7 = n :=
        (hir1 7 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h7n
      have hcap1 : ctrlMemCap s1.1 = ctrlMemCap sn.1 := by
        unfold ctrlMemCap
        rw [hir1 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
            hir1 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
            show getIReg s1.1 4 = K + 1 from hv1.1.1.2.2.2.2.2.1,
            show getIReg sn.1 4 = K + 1 from hvn.1.1.2.2.2.2.2.1]
      obtain ⟨s2, hs2⟩ := eq_step (storePairCtrl pAcc1 (fun c => slotAxis (getIReg c 5) (getIReg c 7))) s1
      have e2 := storePairCtrl_jet (p := pAcc1) (slotFn := fun c => slotAxis (getIReg c 5) (getIReg c 7))
        hv1 (by rw [hmn1, h7n1]; exact (hbd_ax n (by omega)).1)
        (by rw [hmn1, h7n1, hcap1]; exact (hbd_ax n (by omega)).2)
      rw [hs2] at e2; obtain ⟨hv2, _, hir2, hst2, hpres2, hnz2⟩ := e2
      have hfill_eq : fillAxisStepFn sn = s2 := by
        dsimp only [fillAxisStepFn, Function.comp_apply]
        rw [hs1, hs2]
      have hstep_eq : step^[n + 1] st0 = (setIRegCap 7 (fun c => getIReg c 7 + 1) s2.1, s2.2.1, s2.2.2) := by
        rw [Function.iterate_succ_apply']; change (setIRegCap 7 _ (fillAxisStepFn sn).1, _, _) = _; rw [hfill_eq]
      rw [hstep_eq]
      have hlen2 := hv2.1.1.2.2.2.1
      have hmn2 : getIReg s2.1 5 = m :=
        (hir2 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hmn1
      have h9n2 : getIReg s2.1 9 = getIReg st.1 9 :=
        (hir2 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          ((hir1 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h9n)
      have h7n2 : getIReg s2.1 7 = n :=
        (hir2 7 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h7n1
      have hcap2 : ctrlMemCap s2.1 = ctrlMemCap st.1 := by
        unfold ctrlMemCap
        rw [hmn2, h9n2, show getIReg s2.1 4 = K + 1 from hv2.1.1.2.2.2.2.2.1,
            ← hm, show getIReg st.1 4 = K + 1 from hv.1.1.2.2.2.2.2.1]
      have hcap3 : ctrlMemCap (setIRegCap 7 (fun c => getIReg c 7 + 1) s2.1) = ctrlMemCap st.1 := by
        unfold ctrlMemCap setIRegCap
        rw [getIReg_set_ne hlen2 (by unfold numIRegs; omega) (by decide),
            getIReg_set_ne hlen2 (by unfold numIRegs; omega) (by decide),
            getIReg_set_ne hlen2 (by unfold numIRegs; omega) (by decide)]
        exact hcap2
      refine ⟨memValidPres_setIRegCap (r := 7) (by decide) (by decide) (by decide) _ ctx (K + 1) B Mlen s2 hv2,
        (getIReg_set_ne hlen2 (by unfold numIRegs; omega) (by decide)).trans hmn2,
        (getIReg_set_ne hlen2 (by unfold numIRegs; omega) (by decide)).trans h9n2, ?_, hcap3, ?_, ?_, ?_⟩
      · dsimp only [setIRegCap]
        rw [getIReg_set_eq hlen2 (by unfold numIRegs; omega), h7n2, hcap2, Nat.min_eq_left (by omega)]
      · refine memHasRingData_preserved hRDn fun sl hsl => ?_
        have hne : sl ≠ slotAxis m n ∧ sl ≠ slotAxis m n + 1 := by unfold slotAxis; omega
        rw [← hm1]; rw [hmn1, h7n1] at hpres2
        exact hpres2 sl hne.1 hne.2 ((Nat.mul_le_mul_right (K + 1) hsl).trans hOffM)
      · intro k hk
        by_cases hkn : k = n
        · subst hkn; rw [hmn1, h7n1] at hst2; rw [hst2, hp1]
        · rw [hmn1, h7n1] at hpres2
          have hdisj : slotAxis m k + 2 ≤ slotAxis m n ∨ slotAxis m n + 2 ≤ slotAxis m k := by
            unfold slotAxis; omega
          rw [memPairJet_preserved hpres2 hdisj (hbd_ax k (by omega)).1, hm1]
          exact haxn k (by omega)
      · intro idx hidx hge
        rw [hmn1, h7n1] at hnz2
        have hle_ax : (slotAxis m n + 2) * (K + 1) ≤ idx :=
          (Nat.mul_le_mul_right (K + 1) (slotAxis_add_two_le_offRow (by omega))).trans hge
        rw [hnz2 idx hidx hle_ax, hm1]
        exact hnzn idx hidx hge
  obtain ⟨hvN, hmN, h9N, _, hcapN, hRDN, haxN, hnzN⟩ := hinv (2 * m + 8) le_rfl
  set st1 := step^[2 * m + 8] st0
  have hres_eq : fillAxisMemFn st = (zeroIRegFn 7 st1.1, st1.2.1, st1.2.2) := by
    unfold fillAxisMemFn forRegCapFn; dsimp only; rw [hm, Nat.min_eq_left hlim_le]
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
    hcapF, hRDN, fun k hk => ?_, hnzN⟩
  rw [haxN k (by omega), (bpAxisTable_spec rd (2 * m + 7)).2 k hk]


end DenomMemoSeriesVM

end Sqrt12.DenomMemoVM
