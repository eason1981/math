import Sqrt12.DenomMemoMem

namespace Sqrt12.DenomMemoVM

open scoped BigOperators Polynomial
open ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT ECSolve.TraceCRT.BinaryPT.StackVM
open ECSolve.TraceCRT.BinaryPT.SingleTape
open Sqrt12.TwoZoneTape Sqrt12.TwoZoneDSL Sqrt12.PTKit Sqrt12.PadicLift Sqrt12.SeriesOps
open Sqrt12.ArrayScanVM Sqrt12.OuterArrayVM
open Sqrt12.ExplicitDenom Sqrt12.CurveNetBridgePT

section DenomMemoSeriesVM

/-! ### 6C. Memory Layout, Counted Loop Combinator, and Base/Step DP Routines -/

/-- Memory series-slot addresses for input `RingData`, `axisTable`, `rowTable`, `dpTable`, and `nz` flags. -/
abbrev slotA : ℕ := 0
abbrev slotR : ℕ := 1
abbrev slotS : ℕ := 2
def slotX (idx : ℕ) : ℕ := 3 + idx
def slotY (m idx : ℕ) : ℕ := 3 + (m + 1) + idx
def slotAxis (m k : ℕ) : ℕ := seriesOffAxis m + 2 * k
def slotRow (m idx : ℕ) (pos : Bool) (rk : ℕ) : ℕ :=
  seriesOffRow m + 2 * ((2 * idx + if pos then 1 else 0) * (4 * m + 15) + rk)
def slotDP (m code kIdx : ℕ) : ℕ :=
  seriesOffDP m + 2 * (code * (2 * m + 13) + kIdx)
def idxNzT (m L p3 code kIdx : ℕ) : ℕ :=
  seriesNzBase m L p3 + 2 * (code * (2 * m + 13) + kIdx)
def idxNzP (m L p3 code kIdx : ℕ) : ℕ :=
  seriesNzBase m L p3 + 2 * (code * (2 * m + 13) + kIdx) + 1

/-! #### Slot-Bound & Memory-Size Arithmetic Lemmas -/

lemma slotX_lt_offAxis {m idx : ℕ} (h : idx ≤ m) : slotX idx < seriesOffAxis m := by
  unfold slotX seriesOffAxis; omega

lemma slotY_lt_offAxis {m idx : ℕ} (h : idx ≤ m) : slotY m idx < seriesOffAxis m := by
  unfold slotY seriesOffAxis; omega

lemma slotAxis_add_two_le_offRow {m k : ℕ} (h : k < 2 * m + 8) :
    slotAxis m k + 2 ≤ seriesOffRow m := by
  unfold slotAxis seriesOffRow; omega

lemma slotRow_add_two_le_offDP {m idx rk : ℕ} (pos : Bool) (hi : idx ≤ m) (hr : rk < 4 * m + 15) :
    slotRow m idx pos rk + 2 ≤ seriesOffDP m := by
  unfold slotRow seriesOffDP
  set p := 2 * idx + if pos then 1 else 0
  have h1 : p + 1 ≤ 2 * (m + 1) := by dsimp only [p]; cases pos <;> simp <;> omega
  have h2 : p * (4 * m + 15) + rk + 1 ≤ (p + 1) * (4 * m + 15) := by
    have : (p + 1) * (4 * m + 15) = p * (4 * m + 15) + (4 * m + 15) := by ring
    omega
  have h3 : (p + 1) * (4 * m + 15) ≤ 2 * (m + 1) * (4 * m + 15) :=
    Nat.mul_le_mul_right _ h1
  have h4 : 2 * (m + 1) * 2 * (4 * m + 15) = 2 * (2 * (m + 1) * (4 * m + 15)) := by ring
  have h5 : 2 * (p * (4 * m + 15) + rk) + 2 = 2 * (p * (4 * m + 15) + rk + 1) := by ring
  have h6 : 2 * (p * (4 * m + 15) + rk + 1) ≤ 2 * (2 * (m + 1) * (4 * m + 15)) :=
    Nat.mul_le_mul_left 2 (h2.trans h3)
  omega

lemma slotDP_add_two_le_numSlots {m p3 code kIdx : ℕ} (hc : code < p3) (hk : kIdx < 2 * m + 13) :
    slotDP m code kIdx + 2 ≤ seriesNumSlots m p3 := by
  unfold slotDP seriesNumSlots
  have h1 : code * (2 * m + 13) + kIdx + 1 ≤ (code + 1) * (2 * m + 13) := by
    have : (code + 1) * (2 * m + 13) = code * (2 * m + 13) + (2 * m + 13) := by ring
    omega
  have h2 : (code + 1) * (2 * m + 13) ≤ p3 * (2 * m + 13) := Nat.mul_le_mul_right _ hc
  have h3 : 2 * (code * (2 * m + 13) + kIdx) + 2 = 2 * (code * (2 * m + 13) + kIdx + 1) := by ring
  have h4 : 2 * p3 * (2 * m + 13) = 2 * (p3 * (2 * m + 13)) := by ring
  have h5 : 2 * (code * (2 * m + 13) + kIdx + 1) ≤ 2 * (p3 * (2 * m + 13)) :=
    Nat.mul_le_mul_left 2 (h1.trans h2)
  omega

lemma slot_le_memLen {m L p3 sl : ℕ} (hL : 1 ≤ L) (hsl : sl ≤ seriesNumSlots m p3) :
    sl * L ≤ seriesMemLen m L p3 ∧ sl ≤ seriesMemLen m L p3 := by
  unfold seriesMemLen seriesNzBase
  have h1 : sl * L ≤ seriesNumSlots m p3 * L := Nat.mul_le_mul_right L hsl
  have h2 : sl ≤ sl * L := Nat.le_mul_of_pos_right sl hL
  omega

lemma idxNzT_lt_memLen {m L p3 code kIdx : ℕ} (hc : code < p3) (hk : kIdx < 2 * m + 13) :
    idxNzT m L p3 code kIdx < seriesMemLen m L p3 := by
  unfold idxNzT seriesMemLen
  have h1 : code * (2 * m + 13) + kIdx + 1 ≤ (code + 1) * (2 * m + 13) := by
    have : (code + 1) * (2 * m + 13) = code * (2 * m + 13) + (2 * m + 13) := by ring
    omega
  have h2 : (code + 1) * (2 * m + 13) ≤ p3 * (2 * m + 13) := Nat.mul_le_mul_right _ hc
  have h3 : 2 * p3 * (2 * m + 13) = 2 * (p3 * (2 * m + 13)) := by ring
  have h4 : 2 * (code * (2 * m + 13) + kIdx + 1) ≤ 2 * (p3 * (2 * m + 13)) :=
    Nat.mul_le_mul_left 2 (h1.trans h2)
  omega

lemma idxNzP_lt_memLen {m L p3 code kIdx : ℕ} (hc : code < p3) (hk : kIdx < 2 * m + 13) :
    idxNzP m L p3 code kIdx < seriesMemLen m L p3 := by
  unfold idxNzP seriesMemLen
  have h1 : code * (2 * m + 13) + kIdx + 1 ≤ (code + 1) * (2 * m + 13) := by
    have : (code + 1) * (2 * m + 13) = code * (2 * m + 13) + (2 * m + 13) := by ring
    omega
  have h2 : (code + 1) * (2 * m + 13) ≤ p3 * (2 * m + 13) := Nat.mul_le_mul_right _ hc
  have h3 : 2 * p3 * (2 * m + 13) = 2 * (p3 * (2 * m + 13)) := by ring
  have h4 : 2 * (code * (2 * m + 13) + kIdx + 1) ≤ 2 * (p3 * (2 * m + 13)) :=
    Nat.mul_le_mul_left 2 (h1.trans h2)
  omega

lemma succ_le_three_pow (m : ℕ) : m + 1 ≤ 3 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    have h1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
    omega

/-- Linear upper bound on `seriesMemLen m L (3 ^ m)` in BOTH `3^m * (2*m + 13)` AND `L`! -/
lemma seriesMemLen_le_linear (m L : ℕ) (hL : 1 ≤ L) :
    seriesMemLen m L (3 ^ m) ≤ 15 * (3 ^ m * (2 * m + 13)) * L := by
  set N := 3 ^ m * (2 * m + 13)
  have hm3 : m + 1 ≤ 3 ^ m := succ_le_three_pow m
  have h1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
  have hrow : 2 * (m + 1) * 2 * (4 * m + 15) ≤ 8 * N := by
    have ha : 4 * m + 15 ≤ 2 * (2 * m + 13) := by omega
    have hb : 2 * (m + 1) * 2 * (4 * m + 15) ≤ 4 * 3 ^ m * (2 * (2 * m + 13)) := by
      have hmul : 4 * (m + 1) ≤ 4 * 3 ^ m := by omega
      have hmul2 : (4 * (m + 1)) * (4 * m + 15) ≤ (4 * 3 ^ m) * (2 * (2 * m + 13)) :=
        Nat.mul_le_mul hmul ha
      have heq : 2 * (m + 1) * 2 * (4 * m + 15) = 4 * (m + 1) * (4 * m + 15) := by ring
      rw [heq]; exact hmul2
    have heq2 : 4 * 3 ^ m * (2 * (2 * m + 13)) = 8 * N := by dsimp only [N]; ring
    omega
  have hax : seriesOffRow m ≤ 3 * N := by
    unfold seriesOffRow seriesOffAxis
    have h2 : 2 * m + 13 ≤ N := Nat.le_mul_of_pos_left _ h1
    omega
  have hns : seriesNumSlots m (3 ^ m) ≤ 13 * N := by
    unfold seriesNumSlots seriesOffDP
    have htail : 2 * 3 ^ m * (2 * m + 13) = 2 * N := by dsimp only [N]; ring
    omega
  unfold seriesMemLen seriesNzBase
  have hnsL : seriesNumSlots m (3 ^ m) * L ≤ 13 * N * L := Nat.mul_le_mul_right L hns
  have htail2 : 2 * 3 ^ m * (2 * m + 13) ≤ 2 * N * L := by
    have h2N : 2 * 3 ^ m * (2 * m + 13) = 2 * N := by dsimp only [N]; ring
    rw [h2N]
    exact Nat.le_mul_of_pos_right (2 * N) hL
  have h15 : 15 * N * L = 13 * N * L + 2 * N * L := by ring
  omega

/-! #### Control-Driven Load/Store/Read & Generic Counted Loop Combinators -/

/-- Set `ireg[6] := min (slotFn c) (ctrlMemCap c)` and load that series into AoS column `col`. -/
def loadSeriesCtrl (col : ℕ) (slotFn : Ctrl → ℕ) : MemState → MemState :=
  loadSeriesAtFn col 0 ∘ fun st => (setIRegCap 6 slotFn st.1, st.2.1, st.2.2)

/-- Set `ireg[6] := min (slotFn c) (ctrlMemCap c)` and load that `BddPair` into AoS pair `p`. -/
def loadPairCtrl (p : ℕ × ℕ) (slotFn : Ctrl → ℕ) : MemState → MemState :=
  loadPairFn p ∘ fun st => (setIRegCap 6 slotFn st.1, st.2.1, st.2.2)

/-- Set `ireg[6] := min (slotFn c) (ctrlMemCap c)` and store AoS pair `p` there. -/
def storePairCtrl (p : ℕ × ℕ) (slotFn : Ctrl → ℕ) : MemState → MemState :=
  storePairFn p ∘ fun st => (setIRegCap 6 slotFn st.1, st.2.1, st.2.2)

/-- Set `ireg[3] := min (idxFn c) (ctrlMemCap c)` and read `mem[ireg[3]]` into `sreg[0]`. -/
def readNzCtrl (idxFn : Ctrl → ℕ) : MemState → MemState :=
  memReadToSRegFn ∘ fun st => (setIRegCap 3 idxFn st.1, st.2.1, st.2.2)

lemma memValidPres_loadSeriesCtrl (col : ℕ) (slotFn : Ctrl → ℕ) :
    MemValidPres (loadSeriesCtrl col slotFn) :=
  (memValidPres_setIRegCap (r := 6) (by decide) (by decide) (by decide) slotFn).seq
    (memValidPres_loadSeriesAt col 0)

lemma memRealizes_loadSeriesCtrl (col : ℕ) {slotFn : Ctrl → ℕ}
    (hslot : P (fun c : Ctrl => encode c) slotFn) :
    MemRealizes (loadSeriesCtrl col slotFn) 1 2 :=
  ((memRealizes_setIRegCap 6 hslot).seq
    (memValidPres_setIRegCap (r := 6) (by decide) (by decide) (by decide) slotFn)
    (memRealizes_loadSeriesAt col 0)).mono (by decide) (by decide)

lemma memValidPres_loadPairCtrl (p : ℕ × ℕ) (slotFn : Ctrl → ℕ) :
    MemValidPres (loadPairCtrl p slotFn) :=
  (memValidPres_setIRegCap (r := 6) (by decide) (by decide) (by decide) slotFn).seq
    (memValidPres_loadPair p)

lemma memRealizes_loadPairCtrl (p : ℕ × ℕ) {slotFn : Ctrl → ℕ}
    (hslot : P (fun c : Ctrl => encode c) slotFn) :
    MemRealizes (loadPairCtrl p slotFn) 1 2 :=
  ((memRealizes_setIRegCap 6 hslot).seq
    (memValidPres_setIRegCap (r := 6) (by decide) (by decide) (by decide) slotFn)
    (memRealizes_loadPair p)).mono (by decide) (by decide)

lemma memValidPres_storePairCtrl (p : ℕ × ℕ) (slotFn : Ctrl → ℕ) :
    MemValidPres (storePairCtrl p slotFn) :=
  (memValidPres_setIRegCap (r := 6) (by decide) (by decide) (by decide) slotFn).seq
    (memValidPres_storePair p)

lemma memRealizes_storePairCtrl (p : ℕ × ℕ) {slotFn : Ctrl → ℕ}
    (hslot : P (fun c : Ctrl => encode c) slotFn) :
    MemRealizes (storePairCtrl p slotFn) 1 2 :=
  ((memRealizes_setIRegCap 6 hslot).seq
    (memValidPres_setIRegCap (r := 6) (by decide) (by decide) (by decide) slotFn)
    (memRealizes_storePair p)).mono (by decide) (by decide)

lemma memValidPres_readNzCtrl (idxFn : Ctrl → ℕ) :
    MemValidPres (readNzCtrl idxFn) :=
  (memValidPres_setIRegCap (r := 3) (by decide) (by decide) (by decide) idxFn).seq
    memValidPres_memReadToSReg

lemma memRealizes_readNzCtrl {idxFn : Ctrl → ℕ} (hidx : P (fun c : Ctrl => encode c) idxFn) :
    MemRealizes (readNzCtrl idxFn) 1 0 :=
  ((memRealizes_setIRegCap 3 hidx).seq
    (memValidPres_setIRegCap (r := 3) (by decide) (by decide) (by decide) idxFn)
    memRealizes_memReadToSReg).mono (by decide) (by decide)

lemma loadSeriesCtrl_jet {col : ℕ} {slotFn : Ctrl → ℕ} {ctx : RingCtx} {K B Mlen : ℕ} {st : MemState}
    (hv : ValidMemState ctx (K + 1) B Mlen st) (hcol : col < numSlots)
    (hbound : (slotFn st.1 + 1) * (K + 1) ≤ Mlen)
    (hcap : (slotFn st.1 + 1) * (K + 1) ≤ ctrlMemCap st.1) :
    let res := loadSeriesCtrl col slotFn st
    ValidMemState ctx (K + 1) B Mlen res ∧
    res.2.2 = st.2.2 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg res.1 k = getIReg st.1 k) ∧
    colJet ctx K col res.2.1 = memSeriesJet ctx K (slotFn st.1) st.2.2 ∧
    (∀ s < numSlots, s ≠ col → colJet ctx K s res.2.1 = colJet ctx K s st.2.1) := by
  set st0 : MemState := (setIRegCap 6 slotFn st.1, st.2.1, st.2.2)
  have hv0 := memValidPres_setIRegCap (r := 6) (by decide) (by decide) (by decide) slotFn ctx (K + 1) B Mlen st hv
  have hsl_le : slotFn st.1 ≤ ctrlMemCap st.1 := by
    have : slotFn st.1 ≤ (slotFn st.1 + 1) * (K + 1) := by nlinarith
    omega
  have h6 : getIReg st0.1 6 = slotFn st.1 := by
    dsimp only [st0, setIRegCap]
    rw [getIReg_set_eq hv.1.1.2.2.2.1 (by unfold numIRegs; omega), Nat.min_eq_left hsl_le]
  have hir0 : ∀ k < numIRegs, k ≠ 6 → getIReg st0.1 k = getIReg st.1 k := fun k hk h6' =>
    getIReg_set_ne hv.1.1.2.2.2.1 hk h6'
  have hcap0 : ctrlMemCap st0.1 = ctrlMemCap st.1 := by
    unfold ctrlMemCap
    rw [hir0 5 (by unfold numIRegs; omega) (by decide),
        hir0 4 (by unfold numIRegs; omega) (by decide),
        hir0 9 (by unfold numIRegs; omega) (by decide)]
  obtain ⟨hv1, hmem1, hir1, hcol1, hoth1⟩ := loadSeriesAtFn_jet (col := col) (off := 0) hv0 hcol
    (by rw [h6, Nat.add_zero]; exact hbound) (by rw [h6, Nat.add_zero, hcap0]; exact hcap)
  refine ⟨hv1, hmem1,
    fun k hk h0 h1 h2 h3 h6' => (hir1 k hk h0 h1 h2 h3).trans (hir0 k hk h6'),
    by simpa [loadSeriesCtrl, Function.comp_apply, st0, h6] using hcol1, hoth1⟩

lemma loadPairCtrl_jet {p : ℕ × ℕ} {slotFn : Ctrl → ℕ}
    (hp1 : p.1 < numSlots) (hp2 : p.2 < numSlots) (hne : p.1 ≠ p.2)
    {ctx : RingCtx} {K B Mlen : ℕ} {st : MemState}
    (hv : ValidMemState ctx (K + 1) B Mlen st)
    (hbound : (slotFn st.1 + 2) * (K + 1) ≤ Mlen)
    (hcap : (slotFn st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1) :
    let res := loadPairCtrl p slotFn st
    ValidMemState ctx (K + 1) B Mlen res ∧
    res.2.2 = st.2.2 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg res.1 k = getIReg st.1 k) ∧
    pairJet ctx K p res.2.1 = memPairJet ctx K (slotFn st.1) st.2.2 ∧
    (∀ s < numSlots, s ≠ p.1 → s ≠ p.2 → colJet ctx K s res.2.1 = colJet ctx K s st.2.1) := by
  set st0 : MemState := (setIRegCap 6 slotFn st.1, st.2.1, st.2.2)
  have hv0 := memValidPres_setIRegCap (r := 6) (by decide) (by decide) (by decide) slotFn ctx (K + 1) B Mlen st hv
  have hsl_le : slotFn st.1 ≤ ctrlMemCap st.1 := by
    have : slotFn st.1 ≤ (slotFn st.1 + 2) * (K + 1) := by nlinarith
    omega
  have h6 : getIReg st0.1 6 = slotFn st.1 := by
    dsimp only [st0, setIRegCap]
    rw [getIReg_set_eq hv.1.1.2.2.2.1 (by unfold numIRegs; omega), Nat.min_eq_left hsl_le]
  have hir0 : ∀ k < numIRegs, k ≠ 6 → getIReg st0.1 k = getIReg st.1 k := fun k hk h6' =>
    getIReg_set_ne hv.1.1.2.2.2.1 hk h6'
  have hcap0 : ctrlMemCap st0.1 = ctrlMemCap st.1 := by
    unfold ctrlMemCap
    rw [hir0 5 (by unfold numIRegs; omega) (by decide),
        hir0 4 (by unfold numIRegs; omega) (by decide),
        hir0 9 (by unfold numIRegs; omega) (by decide)]
  obtain ⟨hv1, hmem1, hir1, hpair1, hoth1⟩ := loadPairFn_jet hp1 hp2 hne hv0
    (by rw [h6]; exact hbound) (by rw [h6, hcap0]; exact hcap)
  refine ⟨hv1, hmem1,
    fun k hk h0 h1 h2 h3 h6' => (hir1 k hk h0 h1 h2 h3).trans (hir0 k hk h6'),
    by simpa [loadPairCtrl, Function.comp_apply, st0, h6] using hpair1, hoth1⟩

lemma storePairCtrl_jet {p : ℕ × ℕ} {slotFn : Ctrl → ℕ}
    {ctx : RingCtx} {K B Mlen : ℕ} {st : MemState}
    (hv : ValidMemState ctx (K + 1) B Mlen st)
    (hbound : (slotFn st.1 + 2) * (K + 1) ≤ Mlen)
    (hcap : (slotFn st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1) :
    let res := storePairCtrl p slotFn st
    ValidMemState ctx (K + 1) B Mlen res ∧
    res.2.1 = st.2.1 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg res.1 k = getIReg st.1 k) ∧
    memPairJet ctx K (slotFn st.1) res.2.2 = pairJet ctx K p st.2.1 ∧
    (∀ sl, sl ≠ slotFn st.1 → sl ≠ slotFn st.1 + 1 → (sl + 1) * (K + 1) ≤ Mlen →
      memSeriesJet ctx K sl res.2.2 = memSeriesJet ctx K sl st.2.2) ∧
    (∀ idx < Mlen, (slotFn st.1 + 2) * (K + 1) ≤ idx →
      res.2.2.getD idx (rZero ctx.2.length) = st.2.2.getD idx (rZero ctx.2.length)) := by
  set st0 : MemState := (setIRegCap 6 slotFn st.1, st.2.1, st.2.2)
  have hv0 := memValidPres_setIRegCap (r := 6) (by decide) (by decide) (by decide) slotFn ctx (K + 1) B Mlen st hv
  have hsl_le : slotFn st.1 ≤ ctrlMemCap st.1 := by
    have : slotFn st.1 ≤ (slotFn st.1 + 2) * (K + 1) := by nlinarith
    omega
  have h6 : getIReg st0.1 6 = slotFn st.1 := by
    dsimp only [st0, setIRegCap]
    rw [getIReg_set_eq hv.1.1.2.2.2.1 (by unfold numIRegs; omega), Nat.min_eq_left hsl_le]
  have hir0 : ∀ k < numIRegs, k ≠ 6 → getIReg st0.1 k = getIReg st.1 k := fun k hk h6' =>
    getIReg_set_ne hv.1.1.2.2.2.1 hk h6'
  have hcap0 : ctrlMemCap st0.1 = ctrlMemCap st.1 := by
    unfold ctrlMemCap
    rw [hir0 5 (by unfold numIRegs; omega) (by decide),
        hir0 4 (by unfold numIRegs; omega) (by decide),
        hir0 9 (by unfold numIRegs; omega) (by decide)]
  obtain ⟨hv1, hrs1, hir1, hpair1, hoth1, hnz1⟩ := storePairFn_jet (p := p) hv0
    (by rw [h6]; exact hbound) (by rw [h6, hcap0]; exact hcap)
  refine ⟨hv1, hrs1,
    fun k hk h0 h1 h2 h3 h6' => (hir1 k hk h0 h1 h2 h3).trans (hir0 k hk h6'),
    by simpa [storePairCtrl, Function.comp_apply, st0, h6] using hpair1,
    by simpa [storePairCtrl, Function.comp_apply, st0, h6] using hoth1,
    by simpa [storePairCtrl, Function.comp_apply, st0, h6] using hnz1⟩

lemma readNzCtrl_spec {idxFn : Ctrl → ℕ} {ctx : RingCtx} {K B Mlen : ℕ} {st : MemState}
    (hv : ValidMemState ctx (K + 1) B Mlen st)
    (hbound : idxFn st.1 < Mlen) (hcap : idxFn st.1 ≤ ctrlMemCap st.1) :
    let res := readNzCtrl idxFn st
    ValidMemState ctx (K + 1) B Mlen res ∧
    res.2.1 = st.2.1 ∧
    res.2.2 = st.2.2 ∧
    getSReg res.1 0 = st.2.2.getD (idxFn st.1) (rZero ctx.2.length) ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 3 → getIReg res.1 k = getIReg st.1 k) := by
  set st0 : MemState := (setIRegCap 3 idxFn st.1, st.2.1, st.2.2)
  have hv0 := memValidPres_setIRegCap (r := 3) (by decide) (by decide) (by decide) idxFn ctx (K + 1) B Mlen st hv
  have h3 : getIReg st0.1 3 = idxFn st.1 := by
    dsimp only [st0, setIRegCap]
    rw [getIReg_set_eq hv.1.1.2.2.2.1 (by unfold numIRegs; omega), Nat.min_eq_left hcap]
  have hir0 : ∀ k < numIRegs, k ≠ 3 → getIReg st0.1 k = getIReg st.1 k := fun k hk h3' =>
    getIReg_set_ne hv.1.1.2.2.2.1 hk h3'
  obtain ⟨hv1, hrs1, hmem1, hs0, hir1, _⟩ := memReadToSRegFn_spec hv0 (by rw [h3]; exact hbound)
  refine ⟨hv1, hrs1, hmem1, by simpa [readNzCtrl, Function.comp_apply, st0, h3] using hs0,
    fun k hk h0 h1 h3' => (hir1 k hk h0 h1).trans (hir0 k hk h3')⟩

/-- Generic counted loop over register `r` (`r ∉ {4, 5, 9}`) from `0` to `min (limFn c) (ctrlMemCap c)`. -/
def forRegCapStep (r : ℕ) (body : MemState → MemState) : MemState → MemState :=
  (fun st => (setIRegCap r (fun c => getIReg c r + 1) st.1, st.2.1, st.2.2)) ∘ body

def forRegCapFn (r : ℕ) (limFn : Ctrl → ℕ) (body : MemState → MemState) (st : MemState) : MemState :=
  let st0 : MemState := (zeroIRegFn r st.1, st.2.1, st.2.2)
  let st1 := (forRegCapStep r body)^[min (limFn st.1) (ctrlMemCap st.1)] st0
  (zeroIRegFn r st1.1, st1.2.1, st1.2.2)

lemma memValidPres_forRegCapStep {r : ℕ} (hr4 : r ≠ 4) (hr5 : r ≠ 5) (hr9 : r ≠ 9)
    {body : MemState → MemState} (hp : MemValidPres body) :
    MemValidPres (forRegCapStep r body) :=
  hp.seq (memValidPres_setIRegCap hr4 hr5 hr9 _)

lemma memRealizes_forRegCapStep (r : ℕ) {body : MemState → MemState} {dM dL : ℕ}
    (hb : MemRealizes body dM dL) (hp : MemValidPres body) :
    MemRealizes (forRegCapStep r body) dM dL :=
  (hb.seq hp (memRealizes_setIRegCap r ((P_getIReg P_self r).nadd (P.const _ 1)))).mono
    (by omega) (by omega)

lemma memValidPres_forRegCap {r : ℕ} (hr4 : r ≠ 4) (hr5 : r ≠ 5) (hr9 : r ≠ 9)
    (limFn : Ctrl → ℕ) {body : MemState → MemState} (hp : MemValidPres body) :
    MemValidPres (forRegCapFn r limFn body) := by
  intro ctx L B Mlen st hv
  have hv0 := memValidPres_zeroIReg hr4 hr5 hr9 ctx L B Mlen st hv
  have hv1 : ValidMemState ctx L B Mlen
      ((forRegCapStep r body)^[min (limFn st.1) (ctrlMemCap st.1)] (zeroIRegFn r st.1, st.2.1, st.2.2)) := by
    generalize min (limFn st.1) (ctrlMemCap st.1) = n
    induction n with
    | zero => exact hv0
    | succ n ih => rw [Function.iterate_succ_apply']; exact memValidPres_forRegCapStep hr4 hr5 hr9 hp ctx L B Mlen _ ih
  exact memValidPres_zeroIReg hr4 hr5 hr9 ctx L B Mlen _ hv1

/-- Space/time realization for `forRegCapFn r limFn body`: executes `min (limFn c) (ctrlMemCap c)`
iterations via `ctrlWhile_mem_bound`! -/
theorem forRegCap_spaceRuns {r : ℕ} (hr : r < numIRegs) (hr4 : r ≠ 4) (hr5 : r ≠ 5) (hr9 : r ≠ 9)
    {limFn : Ctrl → ℕ} (hlimP : P (fun c : Ctrl => encode c) limFn)
    (hlim_zero : ∀ c, c.2.1.length = numIRegs → limFn (zeroIRegFn r c) = limFn c)
    {body : MemState → MemState} {dM dL : ℕ}
    (hb : MemRealizes body dM dL) (hp : MemValidPres body)
    (hkeep_r : ∀ ctx L B Mlen st, ValidMemState ctx L B Mlen st →
      getIReg (body st).1 r = getIReg st.1 r)
    (hkeep_cap : ∀ ctx L B Mlen st, ValidMemState ctx L B Mlen st →
      ctrlMemCap (body st).1 = ctrlMemCap st.1)
    (hkeep_lim : ∀ ctx L B Mlen st, ValidMemState ctx L B Mlen st →
      limFn (body st).1 = limFn st.1)
    (hkeep_lim_set : ∀ c v, c.2.1.length = numIRegs → limFn (setIReg c r v) = limFn c) :
    ∃ M : StackVM.Machine, ∃ C k : ℕ,
      ∀ ctx L B Mlen st (s u : Word), ValidMemState ctx L B Mlen st →
        let stF := forRegCapFn r limFn body st
        SpaceRuns M
          (io ((encode st.1).bits ++ (arrayBits (st.2.1.map encode) ++
                (arrayBits (st.2.2.map encode) ++ s))) u)
          (io ((encode stF.1).bits ++ (arrayBits (stF.2.1.map encode) ++
                (arrayBits (stF.2.2.map encode) ++ s))) u)
          (C * (min (limFn st.1) (ctrlMemCap st.1) + 1) * (Mlen + L + 1) ^ dM * (L + 1) ^ dL *
            D_unit ctx B ^ k)
          (arrayWidthBound ctx L + memWidthBound ctx Mlen + max s.length u.length +
            C * D_unit ctx B ^ k) := by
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
  have hstepR := memRealizes_forRegCapStep r hb hp
  have hstep_eff : ∀ ctx L B Mlen st, ValidMemState ctx L B Mlen st →
      ctrlMemCap (step st).1 = ctrlMemCap st.1 ∧
      effLim (step st).1 = effLim st.1 ∧
      getIReg (step st).1 r = min (getIReg st.1 r + 1) (ctrlMemCap st.1) := by
    intro ctx L B Mlen st hv
    have hvb := hp ctx L B Mlen st hv
    have hlenb := hvb.1.1.2.2.2.1
    have hcapb := hkeep_cap ctx L B Mlen st hv
    have hcap_set : ctrlMemCap (setIRegCap r (fun c => getIReg c r + 1) (body st).1) =
        ctrlMemCap (body st).1 := by
      unfold ctrlMemCap setIRegCap
      rw [getIReg_set_ne hlenb (by unfold numIRegs; omega) hr5.symm,
          getIReg_set_ne hlenb (by unfold numIRegs; omega) hr4.symm,
          getIReg_set_ne hlenb (by unfold numIRegs; omega) hr9.symm]
    have hlim_set : limFn (setIRegCap r (fun c => getIReg c r + 1) (body st).1) =
        limFn (body st).1 := hkeep_lim_set (body st).1 _ hlenb
    refine ⟨hcap_set.trans hcapb, ?_, ?_⟩
    · dsimp only [effLim, step, forRegCapStep, Function.comp_apply]
      rw [hlim_set, hkeep_lim ctx L B Mlen st hv, hcap_set, hcapb]
    · dsimp only [step, forRegCapStep, Function.comp_apply, setIRegCap]
      rw [getIReg_set_eq hlenb hr, hkeep_r ctx L B Mlen st hv, hcapb]
  have hiter : ∀ ctx L B Mlen st, ValidMemState ctx L B Mlen st →
      getIReg st.1 r ≤ effLim st.1 →
      ∀ j ≤ effLim st.1 - getIReg st.1 r,
        ValidMemState ctx L B Mlen (step^[j] st) ∧
        effLim (step^[j] st).1 = effLim st.1 ∧
        getIReg (step^[j] st).1 r = getIReg st.1 r + j := by
    intro ctx L B Mlen st hv hle j hj
    induction j with
    | zero => exact ⟨hv, rfl, by simp⟩
    | succ j ih =>
      obtain ⟨hvj, heffj, hrj⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      obtain ⟨hcapj, heffj1, hrj1⟩ := hstep_eff ctx L B Mlen _ hvj
      refine ⟨hstepP ctx L B Mlen _ hvj, heffj1.trans heffj, ?_⟩
      have hcap_le : getIReg (step^[j] st).1 r + 1 ≤ ctrlMemCap (step^[j] st).1 := by
        have h1 : effLim (step^[j] st).1 ≤ ctrlMemCap (step^[j] st).1 := Nat.min_le_right _ _
        omega
      rw [hrj1, Nat.min_eq_left hcap_le, hrj]; omega
  obtain ⟨M_w, C_w, k_w, hM_w⟩ := ctrlWhile_mem_bound hcondP hstepR hstepP
    (fun st => effLim st.1 - getIReg st.1 r)
    (fun ctx L B Mlen st hv j hj => by
      have hle : getIReg st.1 r ≤ effLim st.1 := by omega
      obtain ⟨_, heffj, hrj⟩ := hiter ctx L B Mlen st hv hle j (by omega)
      dsimp only [cond]; rw [heffj, hrj]; exact decide_eq_true (by omega))
    (fun ctx L B Mlen st hv => by
      by_cases hle : getIReg st.1 r ≤ effLim st.1
      · obtain ⟨_, heffj, hrj⟩ := hiter ctx L B Mlen st hv hle (effLim st.1 - getIReg st.1 r) le_rfl
        dsimp only [cond]; rw [heffj, hrj]; exact decide_eq_false (by omega)
      · have hsub : effLim st.1 - getIReg st.1 r = 0 := by omega
        rw [hsub]; simp only [Function.iterate_zero, id_eq, cond]
        exact decide_eq_false (by omega))
  obtain ⟨M_z, C_z, k_z, hM_z⟩ := memRealizes_zeroIReg r
  have hpz := memValidPres_zeroIReg hr4 hr5 hr9
  let M_all := M_z.seq (M_w.seq M_z)
  let C_all := C_w + 2 * C_z + 1
  let k_all := max k_w k_z
  refine ⟨M_all, C_all, k_all, fun ctx L B Mlen st s u hv => ?_⟩
  have hD : 1 ≤ D_unit ctx B := by have := D_unit_ge_two ctx B; omega
  have hML : 1 ≤ (Mlen + L + 1) ^ dM * (L + 1) ^ dL :=
    Nat.mul_pos (Nat.one_le_pow _ _ (Nat.succ_pos _)) (Nat.one_le_pow _ _ (Nat.succ_pos _))
  set st0 : MemState := (zeroIRegFn r st.1, st.2.1, st.2.2)
  have hv0 : ValidMemState ctx L B Mlen st0 := hpz ctx L B Mlen st hv
  have hr0 : getIReg st0.1 r = 0 := getIReg_set_eq hv.1.1.2.2.2.1 hr
  have hcap0 : ctrlMemCap st0.1 = ctrlMemCap st.1 := by
    unfold ctrlMemCap st0 zeroIRegFn
    rw [getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) hr5.symm,
        getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) hr4.symm,
        getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) hr9.symm]
  have heff0 : effLim st0.1 = effLim st.1 := by
    dsimp only [effLim, st0]; rw [hlim_zero st.1 hv.1.1.2.2.2.1, hcap0]
  set st1 := step^[effLim st.1] st0
  have hst1_eq : step^[effLim st0.1 - getIReg st0.1 r] st0 = st1 := by
    rw [heff0, hr0, Nat.sub_zero]
  have hv1 : ValidMemState ctx L B Mlen st1 := by
    have := (hiter ctx L B Mlen st0 hv0 (by omega) (effLim st0.1) (by omega)).1
    rwa [heff0] at this
  have h1 := hM_z ctx L B Mlen st s u hv
  have h2 := hM_w ctx L B Mlen st0 s u hv0
  rw [hst1_eq, heff0, hr0, Nat.sub_zero] at h2
  have h3 := hM_z ctx L B Mlen st1 s u hv1
  have hseq := seq_space h1 (seq_space h2 h3)
  have hpow_w : D_unit ctx B ^ k_w ≤ D_unit ctx B ^ k_all := Nat.pow_le_pow_right hD (le_max_left _ _)
  have hpow_z : D_unit ctx B ^ k_z ≤ D_unit ctx B ^ k_all := Nat.pow_le_pow_right hD (le_max_right _ _)
  refine hseq.mono ?_ ?_
  · simp only [pow_zero, mul_one]
    set P := (Mlen + L + 1) ^ dM * (L + 1) ^ dL * D_unit ctx B ^ k_all
    have hZ : C_z * D_unit ctx B ^ k_z ≤ C_z * ((effLim st.1 + 1) * P) := by
      have h1' : D_unit ctx B ^ k_z ≤ D_unit ctx B ^ k_all := hpow_z
      have h2' : D_unit ctx B ^ k_all ≤ P := Nat.le_mul_of_pos_left _ hML
      have h3' : P ≤ (effLim st.1 + 1) * P := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      exact Nat.mul_le_mul_left C_z (h1'.trans (h2'.trans h3'))
    have hW : C_w * (effLim st.1 + 1) * (Mlen + L + 1) ^ dM * (L + 1) ^ dL * D_unit ctx B ^ k_w ≤
        C_w * ((effLim st.1 + 1) * P) := by
      have hr : C_w * (effLim st.1 + 1) * (Mlen + L + 1) ^ dM * (L + 1) ^ dL * D_unit ctx B ^ k_w ≤
          C_w * (effLim st.1 + 1) * (Mlen + L + 1) ^ dM * (L + 1) ^ dL * D_unit ctx B ^ k_all :=
        Nat.mul_le_mul_left _ hpow_w
      have heq : C_w * (effLim st.1 + 1) * (Mlen + L + 1) ^ dM * (L + 1) ^ dL * D_unit ctx B ^ k_all =
          C_w * ((effLim st.1 + 1) * P) := by dsimp only [P]; ring
      omega
    have hgoal : C_all * (min (limFn st.1) (ctrlMemCap st.1) + 1) * (Mlen + L + 1) ^ dM *
        (L + 1) ^ dL * D_unit ctx B ^ k_all = C_all * ((effLim st.1 + 1) * P) := by
      dsimp only [effLim, P]; ring
    rw [hgoal]; dsimp only [C_all]; nlinarith
  · have h1' : C_z * D_unit ctx B ^ k_z ≤ C_all * D_unit ctx B ^ k_all :=
      Nat.mul_le_mul (by dsimp only [C_all]; omega) hpow_z
    have h2' : C_w * D_unit ctx B ^ k_w ≤ C_all * D_unit ctx B ^ k_all :=
      Nat.mul_le_mul (by dsimp only [C_all]; omega) hpow_w
    omega

/-! #### Input `RingData` Invariant & Base/Step DP Routines in `JetR ctx K` -/

/-- `mem` holds the input `RingData` over `JetR ctx K` at slots `0, 1, 2, 3+i, 3+(m+1)+i`. -/
def MemHasRingData (ctx : RingCtx) (m K : ℕ) (mem : List RingElem)
    (rd : RingData (Fin (m + 1)) (JetR ctx K)) : Prop :=
  memSeriesJet ctx K slotA mem = rd.a ∧
  memSeriesJet ctx K slotR mem = rd.r ∧
  memSeriesJet ctx K slotS mem = rd.s ∧
  (∀ i : Fin (m + 1), memSeriesJet ctx K (slotX i.val) mem = rd.X i) ∧
  (∀ i : Fin (m + 1), memSeriesJet ctx K (slotY m i.val) mem = rd.y i)

lemma memHasRingData_preserved {ctx : RingCtx} {m K : ℕ} {mem mem' : List RingElem}
    {rd : RingData (Fin (m + 1)) (JetR ctx K)}
    (hRD : MemHasRingData ctx m K mem rd)
    (hpres : ∀ sl < seriesOffAxis m, memSeriesJet ctx K sl mem' = memSeriesJet ctx K sl mem) :
    MemHasRingData ctx m K mem' rd := by
  have h0 : slotA < seriesOffAxis m := by unfold slotA seriesOffAxis; omega
  have h1 : slotR < seriesOffAxis m := by unfold slotR seriesOffAxis; omega
  have h2 : slotS < seriesOffAxis m := by unfold slotS seriesOffAxis; omega
  refine ⟨(hpres _ h0).trans hRD.1, (hpres _ h1).trans hRD.2.1, (hpres _ h2).trans hRD.2.2.1,
    fun i => (hpres _ (slotX_lt_offAxis (Nat.lt_succ_iff.mp i.isLt))).trans (hRD.2.2.2.1 i),
    fun i => (hpres _ (slotY_lt_offAxis (Nat.lt_succ_iff.mp i.isLt))).trans (hRD.2.2.2.2 i)⟩

lemma eq_step {α β : Type*} (f : α → β) (x : α) : ∃ y, f x = y := ⟨f x, rfl⟩

/-- Right-associated validity preservation matching `g ∘ f` syntactically without `whnf`. -/
lemma MemValidPres.rcomp {g f : MemState → MemState}
    (hg : MemValidPres g) (hf : MemValidPres f) : MemValidPres (g ∘ f) :=
  hf.seq hg

/-- Right-associated realization with fixed `(dM, dL)` matching `g ∘ f` syntactically without `whnf`. -/
lemma MemRealizes.rcomp {g f : MemState → MemState} {dM dL : ℕ}
    (hg : MemRealizes g dM dL) (hp : MemValidPres f) (hf : MemRealizes f dM dL) :
    MemRealizes (g ∘ f) dM dL := by
  simpa [max_self] using hf.seq hp hg

/-- Compute `bpAxisSmall rd k` (for `k = getIReg c 7 ≤ 4`) into `pAcc1`. -/
def bpAxisSmallMemFn : MemState → MemState :=
  fun st =>
    if decide (getIReg st.1 7 = 0) then bpZeroAoSFn pAcc1 st
    else if decide (getIReg st.1 7 = 1) then bpOneAoSFn pAcc1 st
    else if decide (getIReg st.1 7 = 2) then
      (bpPolyAoSFn pAcc1 colS0 ∘ loadSeriesCtrl colS0 (fun _ => slotA)) st
    else if decide (getIReg st.1 7 = 3) then
      (bpPolyAoSFn pAcc1 colS0 ∘
        liftAoS (seriesMulFn colS0 colS1 colS2 colMul) ∘
        liftAoS (seriesMulFn colS2 colS0 colS0 colMul) ∘
        loadSeriesCtrl colS1 (fun _ => slotS) ∘
        loadSeriesCtrl colS0 (fun _ => slotA)) st
    else
      (bpPolyAoSFn pAcc1 colS0 ∘
        liftAoS (seriesMulFn colS0 colS1 colS2 colMul) ∘
        liftAoS (runScanFn 4 colS2 colS0 pTmp1.1) ∘
        liftAoS (seriesMulFn colS0 colS2 pTmp1.2 colMul) ∘
        loadSeriesCtrl pTmp1.2 (fun _ => slotS) ∘
        loadSeriesCtrl colS2 (fun _ => slotR) ∘
        liftAoS (seriesMulFn colS1 colS0 colS0 colMul) ∘
        liftAoS (seriesMulFn colS0 pTmp1.1 pTmp1.1 colMul) ∘
        loadSeriesCtrl pTmp1.1 (fun _ => slotA)) st

lemma memValidPres_bpAxisSmallMem : MemValidPres bpAxisSmallMemFn := by
  have hp0 := memValidPres_bpZeroAoS pAcc1
  have hp1 := memValidPres_bpOneAoS pAcc1
  have hp2 := (memValidPres_bpPolyAoS pAcc1 colS0).rcomp (memValidPres_loadSeriesCtrl colS0 (fun _ => slotA))
  have hp3 := (memValidPres_bpPolyAoS pAcc1 colS0).rcomp
    ((memValidPres_seriesMul colS0 colS1 colS2 colMul).rcomp
      ((memValidPres_seriesMul colS2 colS0 colS0 colMul).rcomp
        ((memValidPres_loadSeriesCtrl colS1 (fun _ => slotS)).rcomp
          (memValidPres_loadSeriesCtrl colS0 (fun _ => slotA)))))
  have hp4 := (memValidPres_bpPolyAoS pAcc1 colS0).rcomp
    ((memValidPres_seriesMul colS0 colS1 colS2 colMul).rcomp
      ((memValidPres_runScan 4 colS2 colS0 pTmp1.1).rcomp
        ((memValidPres_seriesMul colS0 colS2 pTmp1.2 colMul).rcomp
          ((memValidPres_loadSeriesCtrl pTmp1.2 (fun _ => slotS)).rcomp
            ((memValidPres_loadSeriesCtrl colS2 (fun _ => slotR)).rcomp
              ((memValidPres_seriesMul colS1 colS0 colS0 colMul).rcomp
                ((memValidPres_seriesMul colS0 pTmp1.1 pTmp1.1 colMul).rcomp
                  (memValidPres_loadSeriesCtrl pTmp1.1 (fun _ => slotA)))))))))
  exact MemValidPres.ctrlIf (fun c => decide (getIReg c 7 = 0)) hp0
    (MemValidPres.ctrlIf (fun c => decide (getIReg c 7 = 1)) hp1
      (MemValidPres.ctrlIf (fun c => decide (getIReg c 7 = 2)) hp2
        (MemValidPres.ctrlIf (fun c => decide (getIReg c 7 = 3)) hp3 hp4)))

lemma memRealizes_bpAxisSmallMem : MemRealizes bpAxisSmallMemFn 1 2 := by
  have h0 : MemRealizes (bpZeroAoSFn pAcc1) 1 2 :=
    (memRealizes_bpZeroAoS pAcc1).mono (by decide) (by decide)
  have h1 : MemRealizes (bpOneAoSFn pAcc1) 1 2 :=
    (memRealizes_bpOneAoS pAcc1).mono (by decide) (by decide)
  have rPoly : MemRealizes (bpPolyAoSFn pAcc1 colS0) 1 2 :=
    (memRealizes_bpPolyAoS pAcc1 colS0).mono (by decide) (by decide)
  have h2 : MemRealizes (bpPolyAoSFn pAcc1 colS0 ∘ loadSeriesCtrl colS0 (fun _ => slotA)) 1 2 :=
    rPoly.rcomp (memValidPres_loadSeriesCtrl colS0 (fun _ => slotA))
      ((memRealizes_loadSeriesCtrl colS0 (P.const _ slotA)).mono (by decide) (by decide))
  have h3 : MemRealizes (bpPolyAoSFn pAcc1 colS0 ∘
        liftAoS (seriesMulFn colS0 colS1 colS2 colMul) ∘
        liftAoS (seriesMulFn colS2 colS0 colS0 colMul) ∘
        loadSeriesCtrl colS1 (fun _ => slotS) ∘
        loadSeriesCtrl colS0 (fun _ => slotA)) 1 2 := by
    have a1 : MemRealizes (loadSeriesCtrl colS0 (fun _ => slotA)) 1 2 :=
      (memRealizes_loadSeriesCtrl colS0 (P.const _ slotA)).mono (by decide) (by decide)
    have p1 := memValidPres_loadSeriesCtrl colS0 (fun _ => slotA)
    have a2 : MemRealizes (loadSeriesCtrl colS1 (fun _ => slotS)) 1 2 :=
      (memRealizes_loadSeriesCtrl colS1 (P.const _ slotS)).mono (by decide) (by decide)
    have p2 := memValidPres_loadSeriesCtrl colS1 (fun _ => slotS)
    have a3 : MemRealizes (liftAoS (seriesMulFn colS2 colS0 colS0 colMul)) 1 2 :=
      (memRealizes_seriesMul colS2 colS0 colS0 colMul).mono (by decide) (by decide)
    have p3 := memValidPres_seriesMul colS2 colS0 colS0 colMul
    have a4 : MemRealizes (liftAoS (seriesMulFn colS0 colS1 colS2 colMul)) 1 2 :=
      (memRealizes_seriesMul colS0 colS1 colS2 colMul).mono (by decide) (by decide)
    have p4 := memValidPres_seriesMul colS0 colS1 colS2 colMul
    have q12 := p2.rcomp p1; have r12 := a2.rcomp p1 a1
    have q13 := p3.rcomp q12; have r13 := a3.rcomp q12 r12
    have q14 := p4.rcomp q13; have r14 := a4.rcomp q13 r13
    exact rPoly.rcomp q14 r14
  have h4 : MemRealizes (bpPolyAoSFn pAcc1 colS0 ∘
        liftAoS (seriesMulFn colS0 colS1 colS2 colMul) ∘
        liftAoS (runScanFn 4 colS2 colS0 pTmp1.1) ∘
        liftAoS (seriesMulFn colS0 colS2 pTmp1.2 colMul) ∘
        loadSeriesCtrl pTmp1.2 (fun _ => slotS) ∘
        loadSeriesCtrl colS2 (fun _ => slotR) ∘
        liftAoS (seriesMulFn colS1 colS0 colS0 colMul) ∘
        liftAoS (seriesMulFn colS0 pTmp1.1 pTmp1.1 colMul) ∘
        loadSeriesCtrl pTmp1.1 (fun _ => slotA)) 1 2 := by
    have a1 : MemRealizes (loadSeriesCtrl pTmp1.1 (fun _ => slotA)) 1 2 :=
      (memRealizes_loadSeriesCtrl pTmp1.1 (P.const _ slotA)).mono (by decide) (by decide)
    have p1 := memValidPres_loadSeriesCtrl pTmp1.1 (fun _ => slotA)
    have a2 : MemRealizes (liftAoS (seriesMulFn colS0 pTmp1.1 pTmp1.1 colMul)) 1 2 :=
      (memRealizes_seriesMul colS0 pTmp1.1 pTmp1.1 colMul).mono (by decide) (by decide)
    have p2 := memValidPres_seriesMul colS0 pTmp1.1 pTmp1.1 colMul
    have a3 : MemRealizes (liftAoS (seriesMulFn colS1 colS0 colS0 colMul)) 1 2 :=
      (memRealizes_seriesMul colS1 colS0 colS0 colMul).mono (by decide) (by decide)
    have p3 := memValidPres_seriesMul colS1 colS0 colS0 colMul
    have a4 : MemRealizes (loadSeriesCtrl colS2 (fun _ => slotR)) 1 2 :=
      (memRealizes_loadSeriesCtrl colS2 (P.const _ slotR)).mono (by decide) (by decide)
    have p4 := memValidPres_loadSeriesCtrl colS2 (fun _ => slotR)
    have a5 : MemRealizes (loadSeriesCtrl pTmp1.2 (fun _ => slotS)) 1 2 :=
      (memRealizes_loadSeriesCtrl pTmp1.2 (P.const _ slotS)).mono (by decide) (by decide)
    have p5 := memValidPres_loadSeriesCtrl pTmp1.2 (fun _ => slotS)
    have a6 : MemRealizes (liftAoS (seriesMulFn colS0 colS2 pTmp1.2 colMul)) 1 2 :=
      (memRealizes_seriesMul colS0 colS2 pTmp1.2 colMul).mono (by decide) (by decide)
    have p6 := memValidPres_seriesMul colS0 colS2 pTmp1.2 colMul
    have a7 : MemRealizes (liftAoS (runScanFn 4 colS2 colS0 pTmp1.1)) 1 2 :=
      (memRealizes_runScan 4 colS2 colS0 pTmp1.1).mono (by decide) (by decide)
    have p7 := memValidPres_runScan 4 colS2 colS0 pTmp1.1
    have a8 : MemRealizes (liftAoS (seriesMulFn colS0 colS1 colS2 colMul)) 1 2 :=
      (memRealizes_seriesMul colS0 colS1 colS2 colMul).mono (by decide) (by decide)
    have p8 := memValidPres_seriesMul colS0 colS1 colS2 colMul
    have q12 := p2.rcomp p1; have r12 := a2.rcomp p1 a1
    have q13 := p3.rcomp q12; have r13 := a3.rcomp q12 r12
    have q14 := p4.rcomp q13; have r14 := a4.rcomp q13 r13
    have q15 := p5.rcomp q14; have r15 := a5.rcomp q14 r14
    have q16 := p6.rcomp q15; have r16 := a6.rcomp q15 r15
    have q17 := p7.rcomp q16; have r17 := a7.rcomp q16 r16
    have q18 := p8.rcomp q17; have r18 := a8.rcomp q17 r17
    exact rPoly.rcomp q18 r18
  exact MemRealizes.ctrlIf ((P_getIReg P_self 7).eq (P.const _ 0)) h0
    (MemRealizes.ctrlIf ((P_getIReg P_self 7).eq (P.const _ 1)) h1
      (MemRealizes.ctrlIf ((P_getIReg P_self 7).eq (P.const _ 2)) h2
        (MemRealizes.ctrlIf ((P_getIReg P_self 7).eq (P.const _ 3)) h3 h4)))

/-- Helper: `colJet` after `seriesMulFn` on destination and untouched columns. -/
lemma colJet_seriesMul {dst a b scr K B Mlen : ℕ} {ctx : RingCtx} {st : MemState}
    (hv : ValidMemState ctx (K + 1) B Mlen st)
    (hdst : dst < numSlots) (ha : a < numSlots) (hb : b < numSlots) (hscr : scr < numSlots)
    (hda : dst ≠ a) (hdb : dst ≠ b) (hds : dst ≠ scr) (hsa : scr ≠ a) (hsb : scr ≠ b) :
    let res := liftAoS (seriesMulFn dst a b scr) st
    ValidMemState ctx (K + 1) B Mlen res ∧
    res.2.2 = st.2.2 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → getIReg res.1 k = getIReg st.1 k) ∧
    colJet ctx K dst res.2.1 = colJet ctx K a st.2.1 * colJet ctx K b st.2.1 ∧
    (∀ s < numSlots, s ≠ dst → s ≠ scr → colJet ctx K s res.2.1 = colJet ctx K s st.2.1) := by
  rcases heq : seriesMulFn dst a b scr (st.1, st.2.1) with ⟨c', rs'⟩
  obtain ⟨_, hir, _, hmul, hfr⟩ := step_seriesMul hv.1 heq hdst ha hb hscr hda hdb hds hsa hsb
  have hv' := memValidPres_seriesMul dst a b scr ctx (K + 1) B Mlen st hv
  have hres : liftAoS (seriesMulFn dst a b scr) st = (c', rs', st.2.2) := by simp [liftAoS, heq]
  rw [hres] at hv' ⊢
  refine ⟨hv', rfl, hir, ?_, fun s hs hsd hss => by unfold colJet; rw [hfr s hs hsd hss]⟩
  unfold colJet; rw [hmul, cut_toPowerSeries_seriesMul']

/-- Helper: `colJet` after `runScanFn 4 dst a b` (`dst := a - b`). -/
lemma colJet_sub {dst a b K B Mlen : ℕ} {ctx : RingCtx} {st : MemState}
    (hv : ValidMemState ctx (K + 1) B Mlen st) (hdst : dst < numSlots) :
    let res := liftAoS (runScanFn 4 dst a b) st
    ValidMemState ctx (K + 1) B Mlen res ∧
    res.2.2 = st.2.2 ∧
    (∀ k < numIRegs, k ≠ 0 → getIReg res.1 k = getIReg st.1 k) ∧
    colJet ctx K dst res.2.1 = colJet ctx K a st.2.1 - colJet ctx K b st.2.1 ∧
    (∀ s < numSlots, s ≠ dst → colJet ctx K s res.2.1 = colJet ctx K s st.2.1) := by
  have hv' := memValidPres_runScan 4 dst a b ctx (K + 1) B Mlen st hv
  refine ⟨hv', rfl, fun k hk h0 => runScanFn_getIReg_ne 4 dst a b hv.1 hk h0, ?_,
    fun s hs hne => colJet_runScan_ne (op := 4) hv.1 hs hne (by decide)⟩
  dsimp only [liftAoS, colJet]
  rw [evalColSeries_runScan_sub hv.1 hdst, cut_toPowerSeries_seriesSub]

/-- Helper: `colJet` after `runScanFn 0 dst 0 0` (`dst := 0`). -/
lemma colJet_zero {dst K B Mlen : ℕ} {ctx : RingCtx} {st : MemState}
    (hv : ValidMemState ctx (K + 1) B Mlen st) (hdst : dst < numSlots) :
    let res := liftAoS (runScanFn 0 dst 0 0) st
    ValidMemState ctx (K + 1) B Mlen res ∧
    res.2.2 = st.2.2 ∧
    (∀ k < numIRegs, k ≠ 0 → getIReg res.1 k = getIReg st.1 k) ∧
    colJet ctx K dst res.2.1 = 0 ∧
    (∀ s < numSlots, s ≠ dst → colJet ctx K s res.2.1 = colJet ctx K s st.2.1) := by
  have hv' := memValidPres_runScan 0 dst 0 0 ctx (K + 1) B Mlen st hv
  refine ⟨hv', rfl, fun k hk h0 => runScanFn_getIReg_ne 0 dst 0 0 hv.1 hk h0, ?_,
    fun s hs hne => colJet_runScan_ne (op := 0) hv.1 hs hne (by decide)⟩
  dsimp only [liftAoS, colJet]
  rw [evalColSeries_runScan_zero hv.1 hdst, cut_toPowerSeries_seriesZero]

lemma bpAxisSmallMemFn_jet {ctx : RingCtx} {m K B Mlen : ℕ} {st : MemState}
    {rd : RingData (Fin (m + 1)) (JetR ctx K)}
    (hv : ValidMemState ctx (K + 1) B Mlen st) (hdeg : 0 < ctx.2.length)
    (hRD : MemHasRingData ctx m K st.2.2 rd)
    (hM : seriesOffAxis m * (K + 1) ≤ Mlen) (hC : seriesOffAxis m * (K + 1) ≤ ctrlMemCap st.1) :
    let res := bpAxisSmallMemFn st
    ValidMemState ctx (K + 1) B Mlen res ∧
    res.2.2 = st.2.2 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg res.1 k = getIReg st.1 k) ∧
    pairJet ctx K pAcc1 res.2.1 = bpAxisSmall rd (getIReg st.1 7) := by
  have hslot_le : ∀ sl < seriesOffAxis m, (sl + 1) * (K + 1) ≤ Mlen ∧ (sl + 1) * (K + 1) ≤ ctrlMemCap st.1 :=
    fun sl hsl => ⟨(Nat.mul_le_mul_right (K + 1) hsl).trans hM, (Nat.mul_le_mul_right (K + 1) hsl).trans hC⟩
  have hcap_ir : ∀ st' : MemState,
      ValidMemState ctx (K + 1) B Mlen st' →
      (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg st'.1 k = getIReg st.1 k) →
      ctrlMemCap st'.1 = ctrlMemCap st.1 := fun st' hv' hir => by
    unfold ctrlMemCap
    rw [hir 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
        hir 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
        show getIReg st'.1 4 = K + 1 from hv'.1.1.2.2.2.2.2.1,
        show getIReg st.1 4 = K + 1 from hv.1.1.2.2.2.2.2.1]
  have hA_b := hslot_le slotA (by unfold slotA seriesOffAxis; omega)
  have hR_b := hslot_le slotR (by unfold slotR seriesOffAxis; omega)
  have hS_b := hslot_le slotS (by unfold slotS seriesOffAxis; omega)
  unfold bpAxisSmallMemFn bpAxisSmall
  by_cases h0 : getIReg st.1 7 = 0
  · simp only [h0, decide_true, ↓reduceIte]
    obtain ⟨hv', hm', hir', hp', _⟩ := bpZeroAoSFn_jet (p := pAcc1) (by decide) (by decide) (by decide) hv hdeg
    exact ⟨hv', hm', fun k hk a b _ _ _ => hir' k hk a b, hp'⟩
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : getIReg st.1 7 = 1
    · simp only [h1, decide_true, ↓reduceIte]
      obtain ⟨hv', hm', hir', hp', _⟩ := bpOneAoSFn_jet (p := pAcc1) (by decide) (by decide) (by decide) hv hdeg
      exact ⟨hv', hm', fun k hk a b _ _ _ => hir' k hk a b, hp'⟩
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : getIReg st.1 7 = 2
      · simp only [h2, decide_true, ↓reduceIte, Function.comp_apply]
        obtain ⟨s1, hs1⟩ := eq_step (loadSeriesCtrl colS0 (fun _ => slotA)) st
        have h1' := loadSeriesCtrl_jet (col := colS0) (slotFn := fun _ => slotA)
          hv (by unfold colS0 numSlots; omega) hA_b.1 hA_b.2
        rw [hs1] at h1'; obtain ⟨hv1, hm1, hir1, hc1, _⟩ := h1'
        obtain ⟨s2, hs2⟩ := eq_step (bpPolyAoSFn pAcc1 colS0) s1
        have h2' := bpPolyAoSFn_jet (p := pAcc1) (src := colS0)
          (by decide) (by decide) (by decide) (by unfold colS0 numSlots; omega) (by decide) hv1 hdeg
        rw [hs2] at h2'; obtain ⟨hv2, hm2, hir2, hp2, _⟩ := h2'
        rw [hs1, hs2]
        exact ⟨hv2, hm2.trans hm1,
          fun k hk a b c d e => (hir2 k hk a b).trans (hir1 k hk a b c d e),
          by rw [hp2, hc1, hRD.1]⟩
      · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : getIReg st.1 7 = 3
        · simp only [h3, decide_true, ↓reduceIte, Function.comp_apply]
          obtain ⟨s1, hs1⟩ := eq_step (loadSeriesCtrl colS0 (fun _ => slotA)) st
          have h1' := loadSeriesCtrl_jet (col := colS0) (slotFn := fun _ => slotA)
            hv (by unfold colS0 numSlots; omega) hA_b.1 hA_b.2
          rw [hs1] at h1'; obtain ⟨hv1, hm1, hir1, hc1, _⟩ := h1'
          have hcap1 := hcap_ir s1 hv1 hir1
          obtain ⟨s2, hs2⟩ := eq_step (loadSeriesCtrl colS1 (fun _ => slotS)) s1
          have h2' := loadSeriesCtrl_jet (col := colS1) (slotFn := fun _ => slotS)
            hv1 (by unfold colS1 numSlots; omega) hS_b.1 (by rw [hcap1]; exact hS_b.2)
          rw [hs2] at h2'; obtain ⟨hv2, hm2, hir2, hc2, hfr2⟩ := h2'
          obtain ⟨s3, hs3⟩ := eq_step (liftAoS (seriesMulFn colS2 colS0 colS0 colMul)) s2
          have h3' := colJet_seriesMul (dst := colS2) (a := colS0) (b := colS0) (scr := colMul)
            hv2 (by unfold colS2 numSlots; omega) (by unfold colS0 numSlots; omega)
            (by unfold colS0 numSlots; omega) (by unfold colMul numSlots; omega)
            (by decide) (by decide) (by decide) (by decide) (by decide)
          rw [hs3] at h3'; obtain ⟨hv3, hm3, hir3, hc3, hfr3⟩ := h3'
          obtain ⟨s4, hs4⟩ := eq_step (liftAoS (seriesMulFn colS0 colS1 colS2 colMul)) s3
          have h4' := colJet_seriesMul (dst := colS0) (a := colS1) (b := colS2) (scr := colMul)
            hv3 (by unfold colS0 numSlots; omega) (by unfold colS1 numSlots; omega)
            (by unfold colS2 numSlots; omega) (by unfold colMul numSlots; omega)
            (by decide) (by decide) (by decide) (by decide) (by decide)
          rw [hs4] at h4'; obtain ⟨hv4, hm4, hir4, hc4, _⟩ := h4'
          obtain ⟨s5, hs5⟩ := eq_step (bpPolyAoSFn pAcc1 colS0) s4
          have h5' := bpPolyAoSFn_jet (p := pAcc1) (src := colS0)
            (by decide) (by decide) (by decide) (by unfold colS0 numSlots; omega) (by decide) hv4 hdeg
          rw [hs5] at h5'; obtain ⟨hv5, hm5, hir5, hp5, _⟩ := h5'
          rw [hs1, hs2, hs3, hs4, hs5]
          refine ⟨hv5, hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))),
            fun k hk a b c d e => (hir5 k hk a b).trans ((hir4 k hk a b).trans ((hir3 k hk a b).trans
              ((hir2 k hk a b c d e).trans (hir1 k hk a b c d e)))), ?_⟩
          rw [hp5, hc4, hfr3 colS1 (by unfold colS1 numSlots; omega) (by decide) (by decide),
              hc2, hm1, hRD.2.2.1, hc3, hfr2 colS0 (by unfold colS0 numSlots; omega) (by decide),
              hc1, hRD.1, sq]
        · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte, Function.comp_apply]
          obtain ⟨s1, hs1⟩ := eq_step (loadSeriesCtrl pTmp1.1 (fun _ => slotA)) st
          have h1' := loadSeriesCtrl_jet (col := pTmp1.1) (slotFn := fun _ => slotA)
            hv (by unfold pTmp1 numSlots; omega) hA_b.1 hA_b.2
          rw [hs1] at h1'; obtain ⟨hv1, hm1, hir1, hc1, _⟩ := h1'
          obtain ⟨s2, hs2⟩ := eq_step (liftAoS (seriesMulFn colS0 pTmp1.1 pTmp1.1 colMul)) s1
          have h2' := colJet_seriesMul (dst := colS0) (a := pTmp1.1) (b := pTmp1.1) (scr := colMul)
            hv1 (by unfold colS0 numSlots; omega) (by unfold pTmp1 numSlots; omega)
            (by unfold pTmp1 numSlots; omega) (by unfold colMul numSlots; omega)
            (by decide) (by decide) (by decide) (by decide) (by decide)
          rw [hs2] at h2'; obtain ⟨hv2, hm2, hir2, hc2, hfr2⟩ := h2'
          obtain ⟨s3, hs3⟩ := eq_step (liftAoS (seriesMulFn colS1 colS0 colS0 colMul)) s2
          have h3' := colJet_seriesMul (dst := colS1) (a := colS0) (b := colS0) (scr := colMul)
            hv2 (by unfold colS1 numSlots; omega) (by unfold colS0 numSlots; omega)
            (by unfold colS0 numSlots; omega) (by unfold colMul numSlots; omega)
            (by decide) (by decide) (by decide) (by decide) (by decide)
          rw [hs3] at h3'; obtain ⟨hv3, hm3, hir3, hc3, hfr3⟩ := h3'
          have hir13 : ∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg s3.1 k = getIReg st.1 k :=
            fun k hk a b c d e => (hir3 k hk a b).trans ((hir2 k hk a b).trans (hir1 k hk a b c d e))
          have hcap3 := hcap_ir s3 hv3 hir13
          obtain ⟨s4, hs4⟩ := eq_step (loadSeriesCtrl colS2 (fun _ => slotR)) s3
          have h4' := loadSeriesCtrl_jet (col := colS2) (slotFn := fun _ => slotR)
            hv3 (by unfold colS2 numSlots; omega) hR_b.1 (by rw [hcap3]; exact hR_b.2)
          rw [hs4] at h4'; obtain ⟨hv4, hm4, hir4, hc4, hfr4⟩ := h4'
          have hir14 : ∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg s4.1 k = getIReg st.1 k :=
            fun k hk a b c d e => (hir4 k hk a b c d e).trans (hir13 k hk a b c d e)
          have hcap4 := hcap_ir s4 hv4 hir14
          obtain ⟨s5, hs5⟩ := eq_step (loadSeriesCtrl pTmp1.2 (fun _ => slotS)) s4
          have h5' := loadSeriesCtrl_jet (col := pTmp1.2) (slotFn := fun _ => slotS)
            hv4 (by unfold pTmp1 numSlots; omega) hS_b.1 (by rw [hcap4]; exact hS_b.2)
          rw [hs5] at h5'; obtain ⟨hv5, hm5, hir5, hc5, hfr5⟩ := h5'
          obtain ⟨s6, hs6⟩ := eq_step (liftAoS (seriesMulFn colS0 colS2 pTmp1.2 colMul)) s5
          have h6' := colJet_seriesMul (dst := colS0) (a := colS2) (b := pTmp1.2) (scr := colMul)
            hv5 (by unfold colS0 numSlots; omega) (by unfold colS2 numSlots; omega)
            (by unfold pTmp1 numSlots; omega) (by unfold colMul numSlots; omega)
            (by decide) (by decide) (by decide) (by decide) (by decide)
          rw [hs6] at h6'; obtain ⟨hv6, hm6, hir6, hc6, hfr6⟩ := h6'
          obtain ⟨s7, hs7⟩ := eq_step (liftAoS (runScanFn 4 colS2 colS0 pTmp1.1)) s6
          have h7' := colJet_sub (dst := colS2) (a := colS0) (b := pTmp1.1) hv6 (by unfold colS2 numSlots; omega)
          rw [hs7] at h7'; obtain ⟨hv7, hm7, hir7, hc7, hfr7⟩ := h7'
          obtain ⟨s8, hs8⟩ := eq_step (liftAoS (seriesMulFn colS0 colS1 colS2 colMul)) s7
          have h8' := colJet_seriesMul (dst := colS0) (a := colS1) (b := colS2) (scr := colMul)
            hv7 (by unfold colS0 numSlots; omega) (by unfold colS1 numSlots; omega)
            (by unfold colS2 numSlots; omega) (by unfold colMul numSlots; omega)
            (by decide) (by decide) (by decide) (by decide) (by decide)
          rw [hs8] at h8'; obtain ⟨hv8, hm8, hir8, hc8, _⟩ := h8'
          obtain ⟨s9, hs9⟩ := eq_step (bpPolyAoSFn pAcc1 colS0) s8
          have h9' := bpPolyAoSFn_jet (p := pAcc1) (src := colS0)
            (by decide) (by decide) (by decide) (by unfold colS0 numSlots; omega) (by decide) hv8 hdeg
          rw [hs9] at h9'; obtain ⟨hv9, hm9, hir9, hp9, _⟩ := h9'
          have hmem4 : s4.2.2 = st.2.2 := hm4.trans (hm3.trans (hm2.trans hm1))
          rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9]
          refine ⟨hv9, hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans hmem4)))),
            fun k hk a b c d e => (hir9 k hk a b).trans ((hir8 k hk a b).trans ((hir7 k hk a).trans
              ((hir6 k hk a b).trans ((hir5 k hk a b c d e).trans (hir14 k hk a b c d e))))), ?_⟩
          dsimp only at hc1 hc4 hc5
          have ha_p1 : colJet ctx K pTmp1.1 s6.2.1 = rd.a := by
            rw [hfr6 pTmp1.1 (by unfold pTmp1 numSlots; omega) (by decide) (by decide),
                hfr5 pTmp1.1 (by unfold pTmp1 numSlots; omega) (by decide),
                hfr4 pTmp1.1 (by unfold pTmp1 numSlots; omega) (by decide),
                hfr3 pTmp1.1 (by unfold pTmp1 numSlots; omega) (by decide) (by decide),
                hfr2 pTmp1.1 (by unfold pTmp1 numSlots; omega) (by decide) (by decide),
                hc1, hRD.1]
          have ha4_s1 : colJet ctx K colS1 s7.2.1 = rd.a ^ 4 := by
            rw [hfr7 colS1 (by unfold colS1 numSlots; omega) (by decide),
                hfr6 colS1 (by unfold colS1 numSlots; omega) (by decide) (by decide),
                hfr5 colS1 (by unfold colS1 numSlots; omega) (by decide),
                hfr4 colS1 (by unfold colS1 numSlots; omega) (by decide),
                hc3, hc2, hc1, hRD.1]
            ring
          have hrs_s0 : colJet ctx K colS0 s6.2.1 = rd.r * rd.s := by
            rw [hc6, hfr5 colS2 (by unfold colS2 numSlots; omega) (by decide),
                hc4, hm3, hm2, hm1, hRD.2.1, hc5, hmem4, hRD.2.2.1]
          rw [hp9, hc8, ha4_s1, hc7, hrs_s0, ha_p1]

/-- Compute `bpAxisRowBase rd idx (shift - 2)` into `pTmp1`, NEVER touching `pAcc1, pAcc2, colDen`! -/
def bpAxisRowBaseMemFn (idxFn shiftFn : Ctrl → ℕ) : MemState → MemState :=
  fun st =>
    if decide (shiftFn st.1 = 0) then
      (bpPolyAoSFn pTmp1 colS1 ∘
        liftAoS (seriesMulFn colS1 colS0 colS2 colMul) ∘
        liftAoS (runScanFn 4 colS2 colS1 colS0) ∘
        liftAoS (runScanFn 4 colS1 colS2 pTmp1.1) ∘
        liftAoS (runScanFn 4 colS2 colS2 colS1) ∘
        liftAoS (runScanFn 0 colS2 0 0) ∘
        loadSeriesCtrl colS1 (fun c => slotY (getIReg c 5) (idxFn c)) ∘
        liftAoS (seriesMulFn pTmp1.1 colS1 colS2 colMul) ∘
        loadSeriesCtrl colS2 (fun c => slotX (idxFn c)) ∘
        loadSeriesCtrl colS1 (fun _ => slotR) ∘
        loadSeriesCtrl colS0 (fun _ => slotA)) st
    else if decide (shiftFn st.1 = 1) then
      (bpPolyAoSFn pTmp1 colS0 ∘
        liftAoS (runScanFn 4 colS0 colS0 colS1) ∘
        liftAoS (runScanFn 0 colS0 0 0) ∘
        loadSeriesCtrl colS1 (fun c => slotX (idxFn c))) st
    else if decide (shiftFn st.1 = 2) then bpOneAoSFn pTmp1 st
    else if decide (shiftFn st.1 = 3) then bpOneAoSFn pTmp1 st
    else
      (liftAoS (seriesMulFn pTmp1.2 colS0 colS1 colMul) ∘
        loadSeriesCtrl colS1 (fun c => slotY (getIReg c 5) (idxFn c)) ∘
        loadSeriesCtrl colS0 (fun _ => slotA) ∘
        liftAoS (seriesMulFn pTmp1.1 colS0 colS0 colMul) ∘
        loadSeriesCtrl colS0 (fun c => slotX (idxFn c))) st

/-- Compute `bpSignedRowBase rd idx pos (shift - 2)` into `pTmp1`, NEVER touching `pAcc1, pAcc2, colDen`! -/
def bpSignedRowBaseMemFn (idxFn : Ctrl → ℕ) (posFn : Ctrl → Bool) (shiftFn : Ctrl → ℕ) :
    MemState → MemState :=
  fun st =>
    if posFn st.1 then bpAxisRowBaseMemFn idxFn shiftFn st
    else (bpNegAoSFn pTmp1 ∘ bpAxisRowBaseMemFn idxFn (fun c => 4 - shiftFn c)) st

/-- Compute `bpCross rd i j p₁ p₂` into `pTmp1`, NEVER touching `pAcc1, pAcc2, colDen`! -/
def bpCrossMemFn (idx1Fn idx2Fn : Ctrl → ℕ) (p1Fn p2Fn : Ctrl → Bool) : MemState → MemState :=
  fun st =>
    if p1Fn st.1 then
      if p2Fn st.1 then
        (bpPolyAoSFn pTmp1 colS2 ∘
          liftAoS (runScanFn 4 colS2 colS1 colS0) ∘
          loadSeriesCtrl colS1 (fun c => slotX (idx2Fn c)) ∘
          loadSeriesCtrl colS0 (fun c => slotX (idx1Fn c))) st
      else bpOneAoSFn pTmp1 st
    else
      if p2Fn st.1 then (bpNegAoSFn pTmp1 ∘ bpOneAoSFn pTmp1) st
      else
        (bpPolyAoSFn pTmp1 colS2 ∘
          liftAoS (runScanFn 4 colS2 colS0 colS1) ∘
          loadSeriesCtrl colS1 (fun c => slotX (idx2Fn c)) ∘
          loadSeriesCtrl colS0 (fun c => slotX (idx1Fn c))) st

lemma memValidPres_bpAxisRowBaseMem (idxFn shiftFn : Ctrl → ℕ) :
    MemValidPres (bpAxisRowBaseMemFn idxFn shiftFn) := by
  have hp0 := (memValidPres_bpPolyAoS pTmp1 colS1).rcomp
    ((memValidPres_seriesMul colS1 colS0 colS2 colMul).rcomp
      ((memValidPres_runScan 4 colS2 colS1 colS0).rcomp
        ((memValidPres_runScan 4 colS1 colS2 pTmp1.1).rcomp
          ((memValidPres_runScan 4 colS2 colS2 colS1).rcomp
            ((memValidPres_runScan 0 colS2 0 0).rcomp
              ((memValidPres_loadSeriesCtrl colS1 (fun c => slotY (getIReg c 5) (idxFn c))).rcomp
                ((memValidPres_seriesMul pTmp1.1 colS1 colS2 colMul).rcomp
                  ((memValidPres_loadSeriesCtrl colS2 (fun c => slotX (idxFn c))).rcomp
                    ((memValidPres_loadSeriesCtrl colS1 (fun _ => slotR)).rcomp
                      (memValidPres_loadSeriesCtrl colS0 (fun _ => slotA)))))))))))
  have hp1 := (memValidPres_bpPolyAoS pTmp1 colS0).rcomp
    ((memValidPres_runScan 4 colS0 colS0 colS1).rcomp
      ((memValidPres_runScan 0 colS0 0 0).rcomp
        (memValidPres_loadSeriesCtrl colS1 (fun c => slotX (idxFn c)))))
  have hp2 := memValidPres_bpOneAoS pTmp1
  have hp4 := (memValidPres_seriesMul pTmp1.2 colS0 colS1 colMul).rcomp
    ((memValidPres_loadSeriesCtrl colS1 (fun c => slotY (getIReg c 5) (idxFn c))).rcomp
      ((memValidPres_loadSeriesCtrl colS0 (fun _ => slotA)).rcomp
        ((memValidPres_seriesMul pTmp1.1 colS0 colS0 colMul).rcomp
          (memValidPres_loadSeriesCtrl colS0 (fun c => slotX (idxFn c))))))
  exact MemValidPres.ctrlIf (fun c => decide (shiftFn c = 0)) hp0
    (MemValidPres.ctrlIf (fun c => decide (shiftFn c = 1)) hp1
      (MemValidPres.ctrlIf (fun c => decide (shiftFn c = 2)) hp2
        (MemValidPres.ctrlIf (fun c => decide (shiftFn c = 3)) hp2 hp4)))

lemma memRealizes_bpAxisRowBaseMem {idxFn shiftFn : Ctrl → ℕ}
    (hidx : P (fun c : Ctrl => encode c) idxFn) (hsh : P (fun c : Ctrl => encode c) shiftFn) :
    MemRealizes (bpAxisRowBaseMemFn idxFn shiftFn) 1 2 := by
  have hslotX : P (fun c : Ctrl => encode c) (fun c => slotX (idxFn c)) :=
    (P.const _ 3).nadd hidx
  have hslotY : P (fun c : Ctrl => encode c) (fun c => slotY (getIReg c 5) (idxFn c)) :=
    ((P.const _ 3).nadd ((P_getIReg P_self 5).nadd (P.const _ 1))).nadd hidx
  have h0 : MemRealizes (bpPolyAoSFn pTmp1 colS1 ∘
      liftAoS (seriesMulFn colS1 colS0 colS2 colMul) ∘
      liftAoS (runScanFn 4 colS2 colS1 colS0) ∘
      liftAoS (runScanFn 4 colS1 colS2 pTmp1.1) ∘
      liftAoS (runScanFn 4 colS2 colS2 colS1) ∘
      liftAoS (runScanFn 0 colS2 0 0) ∘
      loadSeriesCtrl colS1 (fun c => slotY (getIReg c 5) (idxFn c)) ∘
      liftAoS (seriesMulFn pTmp1.1 colS1 colS2 colMul) ∘
      loadSeriesCtrl colS2 (fun c => slotX (idxFn c)) ∘
      loadSeriesCtrl colS1 (fun _ => slotR) ∘
      loadSeriesCtrl colS0 (fun _ => slotA)) 1 2 := by
    have a1 : MemRealizes (loadSeriesCtrl colS0 (fun _ => slotA)) 1 2 :=
      (memRealizes_loadSeriesCtrl colS0 (P.const _ slotA)).mono (by decide) (by decide)
    have p1 := memValidPres_loadSeriesCtrl colS0 (fun _ => slotA)
    have a2 : MemRealizes (loadSeriesCtrl colS1 (fun _ => slotR)) 1 2 :=
      (memRealizes_loadSeriesCtrl colS1 (P.const _ slotR)).mono (by decide) (by decide)
    have p2 := memValidPres_loadSeriesCtrl colS1 (fun _ => slotR)
    have a3 : MemRealizes (loadSeriesCtrl colS2 (fun c => slotX (idxFn c))) 1 2 :=
      (memRealizes_loadSeriesCtrl colS2 hslotX).mono (by decide) (by decide)
    have p3 := memValidPres_loadSeriesCtrl colS2 (fun c => slotX (idxFn c))
    have a4 : MemRealizes (liftAoS (seriesMulFn pTmp1.1 colS1 colS2 colMul)) 1 2 :=
      (memRealizes_seriesMul pTmp1.1 colS1 colS2 colMul).mono (by decide) (by decide)
    have p4 := memValidPres_seriesMul pTmp1.1 colS1 colS2 colMul
    have a5 : MemRealizes (loadSeriesCtrl colS1 (fun c => slotY (getIReg c 5) (idxFn c))) 1 2 :=
      (memRealizes_loadSeriesCtrl colS1 hslotY).mono (by decide) (by decide)
    have p5 := memValidPres_loadSeriesCtrl colS1 (fun c => slotY (getIReg c 5) (idxFn c))
    have a6 : MemRealizes (liftAoS (runScanFn 0 colS2 0 0)) 1 2 :=
      (memRealizes_runScan 0 colS2 0 0).mono (by decide) (by decide)
    have p6 := memValidPres_runScan 0 colS2 0 0
    have a7 : MemRealizes (liftAoS (runScanFn 4 colS2 colS2 colS1)) 1 2 :=
      (memRealizes_runScan 4 colS2 colS2 colS1).mono (by decide) (by decide)
    have p7 := memValidPres_runScan 4 colS2 colS2 colS1
    have a8 : MemRealizes (liftAoS (runScanFn 4 colS1 colS2 pTmp1.1)) 1 2 :=
      (memRealizes_runScan 4 colS1 colS2 pTmp1.1).mono (by decide) (by decide)
    have p8 := memValidPres_runScan 4 colS1 colS2 pTmp1.1
    have a9 : MemRealizes (liftAoS (runScanFn 4 colS2 colS1 colS0)) 1 2 :=
      (memRealizes_runScan 4 colS2 colS1 colS0).mono (by decide) (by decide)
    have p9 := memValidPres_runScan 4 colS2 colS1 colS0
    have a10 : MemRealizes (liftAoS (seriesMulFn colS1 colS0 colS2 colMul)) 1 2 :=
      (memRealizes_seriesMul colS1 colS0 colS2 colMul).mono (by decide) (by decide)
    have p10 := memValidPres_seriesMul colS1 colS0 colS2 colMul
    have a11 : MemRealizes (bpPolyAoSFn pTmp1 colS1) 1 2 :=
      (memRealizes_bpPolyAoS pTmp1 colS1).mono (by decide) (by decide)
    have q12 := p2.rcomp p1; have r12 := a2.rcomp p1 a1
    have q13 := p3.rcomp q12; have r13 := a3.rcomp q12 r12
    have q14 := p4.rcomp q13; have r14 := a4.rcomp q13 r13
    have q15 := p5.rcomp q14; have r15 := a5.rcomp q14 r14
    have q16 := p6.rcomp q15; have r16 := a6.rcomp q15 r15
    have q17 := p7.rcomp q16; have r17 := a7.rcomp q16 r16
    have q18 := p8.rcomp q17; have r18 := a8.rcomp q17 r17
    have q19 := p9.rcomp q18; have r19 := a9.rcomp q18 r18
    have q110 := p10.rcomp q19; have r110 := a10.rcomp q19 r19
    exact a11.rcomp q110 r110
  have h1 : MemRealizes (bpPolyAoSFn pTmp1 colS0 ∘
      liftAoS (runScanFn 4 colS0 colS0 colS1) ∘
      liftAoS (runScanFn 0 colS0 0 0) ∘
      loadSeriesCtrl colS1 (fun c => slotX (idxFn c))) 1 2 := by
    have a1 : MemRealizes (loadSeriesCtrl colS1 (fun c => slotX (idxFn c))) 1 2 :=
      (memRealizes_loadSeriesCtrl colS1 hslotX).mono (by decide) (by decide)
    have p1 := memValidPres_loadSeriesCtrl colS1 (fun c => slotX (idxFn c))
    have a2 : MemRealizes (liftAoS (runScanFn 0 colS0 0 0)) 1 2 :=
      (memRealizes_runScan 0 colS0 0 0).mono (by decide) (by decide)
    have p2 := memValidPres_runScan 0 colS0 0 0
    have a3 : MemRealizes (liftAoS (runScanFn 4 colS0 colS0 colS1)) 1 2 :=
      (memRealizes_runScan 4 colS0 colS0 colS1).mono (by decide) (by decide)
    have p3 := memValidPres_runScan 4 colS0 colS0 colS1
    have a4 : MemRealizes (bpPolyAoSFn pTmp1 colS0) 1 2 :=
      (memRealizes_bpPolyAoS pTmp1 colS0).mono (by decide) (by decide)
    have q12 := p2.rcomp p1; have r12 := a2.rcomp p1 a1
    have q13 := p3.rcomp q12; have r13 := a3.rcomp q12 r12
    exact a4.rcomp q13 r13
  have h2 : MemRealizes (bpOneAoSFn pTmp1) 1 2 :=
    (memRealizes_bpOneAoS pTmp1).mono (by decide) (by decide)
  have h4 : MemRealizes (liftAoS (seriesMulFn pTmp1.2 colS0 colS1 colMul) ∘
      loadSeriesCtrl colS1 (fun c => slotY (getIReg c 5) (idxFn c)) ∘
      loadSeriesCtrl colS0 (fun _ => slotA) ∘
      liftAoS (seriesMulFn pTmp1.1 colS0 colS0 colMul) ∘
      loadSeriesCtrl colS0 (fun c => slotX (idxFn c))) 1 2 := by
    have a1 : MemRealizes (loadSeriesCtrl colS0 (fun c => slotX (idxFn c))) 1 2 :=
      (memRealizes_loadSeriesCtrl colS0 hslotX).mono (by decide) (by decide)
    have p1 := memValidPres_loadSeriesCtrl colS0 (fun c => slotX (idxFn c))
    have a2 : MemRealizes (liftAoS (seriesMulFn pTmp1.1 colS0 colS0 colMul)) 1 2 :=
      (memRealizes_seriesMul pTmp1.1 colS0 colS0 colMul).mono (by decide) (by decide)
    have p2 := memValidPres_seriesMul pTmp1.1 colS0 colS0 colMul
    have a3 : MemRealizes (loadSeriesCtrl colS0 (fun _ => slotA)) 1 2 :=
      (memRealizes_loadSeriesCtrl colS0 (P.const _ slotA)).mono (by decide) (by decide)
    have p3 := memValidPres_loadSeriesCtrl colS0 (fun _ => slotA)
    have a4 : MemRealizes (loadSeriesCtrl colS1 (fun c => slotY (getIReg c 5) (idxFn c))) 1 2 :=
      (memRealizes_loadSeriesCtrl colS1 hslotY).mono (by decide) (by decide)
    have p4 := memValidPres_loadSeriesCtrl colS1 (fun c => slotY (getIReg c 5) (idxFn c))
    have a5 : MemRealizes (liftAoS (seriesMulFn pTmp1.2 colS0 colS1 colMul)) 1 2 :=
      (memRealizes_seriesMul pTmp1.2 colS0 colS1 colMul).mono (by decide) (by decide)
    have q12 := p2.rcomp p1; have r12 := a2.rcomp p1 a1
    have q13 := p3.rcomp q12; have r13 := a3.rcomp q12 r12
    have q14 := p4.rcomp q13; have r14 := a4.rcomp q13 r13
    exact a5.rcomp q14 r14
  exact MemRealizes.ctrlIf (hsh.eq (P.const _ 0)) h0
    (MemRealizes.ctrlIf (hsh.eq (P.const _ 1)) h1
      (MemRealizes.ctrlIf (hsh.eq (P.const _ 2)) h2
        (MemRealizes.ctrlIf (hsh.eq (P.const _ 3)) h2 h4)))

lemma memValidPres_bpSignedRowBaseMem (idxFn : Ctrl → ℕ) (posFn : Ctrl → Bool) (shiftFn : Ctrl → ℕ) :
    MemValidPres (bpSignedRowBaseMemFn idxFn posFn shiftFn) :=
  MemValidPres.ctrlIf posFn (memValidPres_bpAxisRowBaseMem idxFn shiftFn)
    ((memValidPres_bpNegAoS pTmp1).rcomp (memValidPres_bpAxisRowBaseMem idxFn (fun c => 4 - shiftFn c)))

lemma memRealizes_bpSignedRowBaseMem {idxFn : Ctrl → ℕ} {posFn : Ctrl → Bool} {shiftFn : Ctrl → ℕ}
    (hidx : P (fun c : Ctrl => encode c) idxFn)
    (hpos : P (fun c : Ctrl => encode c) posFn)
    (hsh : P (fun c : Ctrl => encode c) shiftFn) :
    MemRealizes (bpSignedRowBaseMemFn idxFn posFn shiftFn) 1 2 :=
  MemRealizes.ctrlIf hpos (memRealizes_bpAxisRowBaseMem hidx hsh)
    (((memRealizes_bpNegAoS pTmp1).mono (by decide) (by decide)).rcomp
      (memValidPres_bpAxisRowBaseMem idxFn (fun c => 4 - shiftFn c))
      (memRealizes_bpAxisRowBaseMem hidx ((P.const _ 4).nsub hsh)))

lemma memValidPres_bpCrossMem (idx1Fn idx2Fn : Ctrl → ℕ) (p1Fn p2Fn : Ctrl → Bool) :
    MemValidPres (bpCrossMemFn idx1Fn idx2Fn p1Fn p2Fn) := by
  have hpTT := (memValidPres_bpPolyAoS pTmp1 colS2).rcomp
    ((memValidPres_runScan 4 colS2 colS1 colS0).rcomp
      ((memValidPres_loadSeriesCtrl colS1 (fun c => slotX (idx2Fn c))).rcomp
        (memValidPres_loadSeriesCtrl colS0 (fun c => slotX (idx1Fn c)))))
  have hpTF := memValidPres_bpOneAoS pTmp1
  have hpFT := (memValidPres_bpNegAoS pTmp1).rcomp (memValidPres_bpOneAoS pTmp1)
  have hpFF := (memValidPres_bpPolyAoS pTmp1 colS2).rcomp
    ((memValidPres_runScan 4 colS2 colS0 colS1).rcomp
      ((memValidPres_loadSeriesCtrl colS1 (fun c => slotX (idx2Fn c))).rcomp
        (memValidPres_loadSeriesCtrl colS0 (fun c => slotX (idx1Fn c)))))
  exact MemValidPres.ctrlIf p1Fn (MemValidPres.ctrlIf p2Fn hpTT hpTF) (MemValidPres.ctrlIf p2Fn hpFT hpFF)

lemma memRealizes_bpCrossMem {idx1Fn idx2Fn : Ctrl → ℕ} {p1Fn p2Fn : Ctrl → Bool}
    (hi1 : P (fun c : Ctrl => encode c) idx1Fn) (hi2 : P (fun c : Ctrl => encode c) idx2Fn)
    (hp1 : P (fun c : Ctrl => encode c) p1Fn) (hp2 : P (fun c : Ctrl => encode c) p2Fn) :
    MemRealizes (bpCrossMemFn idx1Fn idx2Fn p1Fn p2Fn) 1 2 := by
  have hs1 : P (fun c : Ctrl => encode c) (fun c => slotX (idx1Fn c)) := (P.const _ 3).nadd hi1
  have hs2 : P (fun c : Ctrl => encode c) (fun c => slotX (idx2Fn c)) := (P.const _ 3).nadd hi2
  have aX1 : MemRealizes (loadSeriesCtrl colS0 (fun c => slotX (idx1Fn c))) 1 2 :=
    (memRealizes_loadSeriesCtrl colS0 hs1).mono (by decide) (by decide)
  have pX1 := memValidPres_loadSeriesCtrl colS0 (fun c => slotX (idx1Fn c))
  have aX2 : MemRealizes (loadSeriesCtrl colS1 (fun c => slotX (idx2Fn c))) 1 2 :=
    (memRealizes_loadSeriesCtrl colS1 hs2).mono (by decide) (by decide)
  have pX2 := memValidPres_loadSeriesCtrl colS1 (fun c => slotX (idx2Fn c))
  have rPoly : MemRealizes (bpPolyAoSFn pTmp1 colS2) 1 2 :=
    (memRealizes_bpPolyAoS pTmp1 colS2).mono (by decide) (by decide)
  have q12 := pX2.rcomp pX1; have r12 := aX2.rcomp pX1 aX1
  have hTT : MemRealizes (bpPolyAoSFn pTmp1 colS2 ∘ liftAoS (runScanFn 4 colS2 colS1 colS0) ∘
      loadSeriesCtrl colS1 (fun c => slotX (idx2Fn c)) ∘
      loadSeriesCtrl colS0 (fun c => slotX (idx1Fn c))) 1 2 :=
    rPoly.rcomp ((memValidPres_runScan 4 colS2 colS1 colS0).rcomp q12)
      (((memRealizes_runScan 4 colS2 colS1 colS0).mono (by decide) (by decide)).rcomp q12 r12)
  have hTF : MemRealizes (bpOneAoSFn pTmp1) 1 2 := (memRealizes_bpOneAoS pTmp1).mono (by decide) (by decide)
  have hFT : MemRealizes (bpNegAoSFn pTmp1 ∘ bpOneAoSFn pTmp1) 1 2 :=
    ((memRealizes_bpNegAoS pTmp1).mono (by decide) (by decide)).rcomp (memValidPres_bpOneAoS pTmp1) hTF
  have hFF : MemRealizes (bpPolyAoSFn pTmp1 colS2 ∘ liftAoS (runScanFn 4 colS2 colS0 colS1) ∘
      loadSeriesCtrl colS1 (fun c => slotX (idx2Fn c)) ∘
      loadSeriesCtrl colS0 (fun c => slotX (idx1Fn c))) 1 2 :=
    rPoly.rcomp ((memValidPres_runScan 4 colS2 colS0 colS1).rcomp q12)
      (((memRealizes_runScan 4 colS2 colS0 colS1).mono (by decide) (by decide)).rcomp q12 r12)
  exact MemRealizes.ctrlIf hp1 (MemRealizes.ctrlIf hp2 hTT hTF) (MemRealizes.ctrlIf hp2 hFT hFF)

/-- Jet-ring exactness of `bpAxisRowBaseMemFn` (preserves `pAcc1, pAcc2, colDen`!). -/
lemma bpAxisRowBaseMemFn_jet {idxFn shiftFn : Ctrl → ℕ}
    {ctx : RingCtx} {m K B Mlen : ℕ} {st : MemState}
    {rd : RingData (Fin (m + 1)) (JetR ctx K)}
    (hv : ValidMemState ctx (K + 1) B Mlen st) (hdeg : 0 < ctx.2.length)
    (hm : getIReg st.1 5 = m)
    (hRD : MemHasRingData ctx m K st.2.2 rd)
    (hidx_le : idxFn st.1 ≤ m) (hsh_le : shiftFn st.1 ≤ 4)
    (hidx_keep : ∀ c, (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg c k = getIReg st.1 k) →
      idxFn c = idxFn st.1)
    (hM : seriesOffAxis m * (K + 1) ≤ Mlen) (hC : seriesOffAxis m * (K + 1) ≤ ctrlMemCap st.1) :
    let res := bpAxisRowBaseMemFn idxFn shiftFn st
    ValidMemState ctx (K + 1) B Mlen res ∧
    res.2.2 = st.2.2 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg res.1 k = getIReg st.1 k) ∧
    pairJet ctx K pTmp1 res.2.1 =
      bpAxisRowBase rd ⟨idxFn st.1, Nat.lt_succ_of_le hidx_le⟩ ((shiftFn st.1 : ℤ) - 2) ∧
    (∀ s < numSlots, s ≠ pTmp1.1 → s ≠ pTmp1.2 → s ≠ colS0 → s ≠ colS1 → s ≠ colS2 → s ≠ colMul →
      colJet ctx K s res.2.1 = colJet ctx K s st.2.1) := by
  set iFin : Fin (m + 1) := ⟨idxFn st.1, Nat.lt_succ_of_le hidx_le⟩
  have hslot_le : ∀ sl < seriesOffAxis m, (sl + 1) * (K + 1) ≤ Mlen ∧ (sl + 1) * (K + 1) ≤ ctrlMemCap st.1 :=
    fun sl hsl => ⟨(Nat.mul_le_mul_right (K + 1) hsl).trans hM, (Nat.mul_le_mul_right (K + 1) hsl).trans hC⟩
  have hcap_ir : ∀ st' : MemState,
      ValidMemState ctx (K + 1) B Mlen st' →
      (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg st'.1 k = getIReg st.1 k) →
      ctrlMemCap st'.1 = ctrlMemCap st.1 := fun st' hv' hir => by
    unfold ctrlMemCap
    rw [hir 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
        hir 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
        show getIReg st'.1 4 = K + 1 from hv'.1.1.2.2.2.2.2.1,
        show getIReg st.1 4 = K + 1 from hv.1.1.2.2.2.2.2.1]
  have hA_b := hslot_le slotA (by unfold slotA seriesOffAxis; omega)
  have hR_b := hslot_le slotR (by unfold slotR seriesOffAxis; omega)
  have hX_b := hslot_le (slotX (idxFn st.1)) (slotX_lt_offAxis hidx_le)
  have hY_b := hslot_le (slotY m (idxFn st.1)) (slotY_lt_offAxis hidx_le)
  unfold bpAxisRowBaseMemFn bpAxisRowBase
  by_cases h0 : shiftFn st.1 = 0
  · simp only [h0, decide_true, ↓reduceIte, Nat.cast_zero, zero_sub, Function.comp_apply]
    obtain ⟨s1, hs1⟩ := eq_step (loadSeriesCtrl colS0 (fun _ => slotA)) st
    have e1 := loadSeriesCtrl_jet (col := colS0) (slotFn := fun _ => slotA)
      hv (by unfold colS0 numSlots; omega) hA_b.1 hA_b.2
    rw [hs1] at e1; obtain ⟨hv1, hm1, hir1, hc1, hfr1⟩ := e1
    have hcap1 := hcap_ir s1 hv1 hir1
    obtain ⟨s2, hs2⟩ := eq_step (loadSeriesCtrl colS1 (fun _ => slotR)) s1
    have e2 := loadSeriesCtrl_jet (col := colS1) (slotFn := fun _ => slotR)
      hv1 (by unfold colS1 numSlots; omega) hR_b.1 (by rw [hcap1]; exact hR_b.2)
    rw [hs2] at e2; obtain ⟨hv2, hm2, hir2, hc2, hfr2⟩ := e2
    have hir12 : ∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg s2.1 k = getIReg st.1 k :=
      fun k hk a b c d e => (hir2 k hk a b c d e).trans (hir1 k hk a b c d e)
    have hcap2 := hcap_ir s2 hv2 hir12
    have hidx2 := hidx_keep s2.1 hir12
    obtain ⟨s3, hs3⟩ := eq_step (loadSeriesCtrl colS2 (fun c => slotX (idxFn c))) s2
    have e3 := loadSeriesCtrl_jet (col := colS2) (slotFn := fun c => slotX (idxFn c))
      hv2 (by unfold colS2 numSlots; omega) (by rw [hidx2]; exact hX_b.1)
      (by rw [hidx2, hcap2]; exact hX_b.2)
    rw [hs3] at e3; obtain ⟨hv3, hm3, hir3, hc3, hfr3⟩ := e3
    obtain ⟨s4, hs4⟩ := eq_step (liftAoS (seriesMulFn pTmp1.1 colS1 colS2 colMul)) s3
    have e4 := colJet_seriesMul (dst := pTmp1.1) (a := colS1) (b := colS2) (scr := colMul)
      hv3 (by unfold pTmp1 numSlots; omega) (by unfold colS1 numSlots; omega)
      (by unfold colS2 numSlots; omega) (by unfold colMul numSlots; omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [hs4] at e4; obtain ⟨hv4, hm4, hir4, hc4, hfr4⟩ := e4
    have hir14 : ∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg s4.1 k = getIReg st.1 k :=
      fun k hk a b c d e => (hir4 k hk a b).trans ((hir3 k hk a b c d e).trans (hir12 k hk a b c d e))
    have hcap4 := hcap_ir s4 hv4 hir14
    have hidx4 := hidx_keep s4.1 hir14
    have hm4_5 : getIReg s4.1 5 = m :=
      (hir14 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hm
    obtain ⟨s5, hs5⟩ := eq_step (loadSeriesCtrl colS1 (fun c => slotY (getIReg c 5) (idxFn c))) s4
    have e5 := loadSeriesCtrl_jet (col := colS1)
      (slotFn := fun c => slotY (getIReg c 5) (idxFn c)) hv4 (by unfold colS1 numSlots; omega)
      (by rw [hm4_5, hidx4]; exact hY_b.1) (by rw [hm4_5, hidx4, hcap4]; exact hY_b.2)
    rw [hs5] at e5; obtain ⟨hv5, hm5, hir5, hc5, hfr5⟩ := e5
    obtain ⟨s6, hs6⟩ := eq_step (liftAoS (runScanFn 0 colS2 0 0)) s5
    have e6 := colJet_zero (dst := colS2) hv5 (by unfold colS2 numSlots; omega)
    rw [hs6] at e6; obtain ⟨hv6, hm6, hir6, hc6, hfr6⟩ := e6
    obtain ⟨s7, hs7⟩ := eq_step (liftAoS (runScanFn 4 colS2 colS2 colS1)) s6
    have e7 := colJet_sub (dst := colS2) (a := colS2) (b := colS1) hv6 (by unfold colS2 numSlots; omega)
    rw [hs7] at e7; obtain ⟨hv7, hm7, hir7, hc7, hfr7⟩ := e7
    obtain ⟨s8, hs8⟩ := eq_step (liftAoS (runScanFn 4 colS1 colS2 pTmp1.1)) s7
    have e8 := colJet_sub (dst := colS1) (a := colS2) (b := pTmp1.1) hv7 (by unfold colS1 numSlots; omega)
    rw [hs8] at e8; obtain ⟨hv8, hm8, hir8, hc8, hfr8⟩ := e8
    obtain ⟨s9, hs9⟩ := eq_step (liftAoS (runScanFn 4 colS2 colS1 colS0)) s8
    have e9 := colJet_sub (dst := colS2) (a := colS1) (b := colS0) hv8 (by unfold colS2 numSlots; omega)
    rw [hs9] at e9; obtain ⟨hv9, hm9, hir9, hc9, hfr9⟩ := e9
    obtain ⟨s10, hs10⟩ := eq_step (liftAoS (seriesMulFn colS1 colS0 colS2 colMul)) s9
    have e10 := colJet_seriesMul (dst := colS1) (a := colS0) (b := colS2) (scr := colMul)
      hv9 (by unfold colS1 numSlots; omega) (by unfold colS0 numSlots; omega)
      (by unfold colS2 numSlots; omega) (by unfold colMul numSlots; omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [hs10] at e10; obtain ⟨hv10, hm10, hir10, hc10, hfr10⟩ := e10
    obtain ⟨s11, hs11⟩ := eq_step (bpPolyAoSFn pTmp1 colS1) s10
    have e11 := bpPolyAoSFn_jet (p := pTmp1) (src := colS1)
      (by decide) (by decide) (by decide) (by unfold colS1 numSlots; omega) (by decide) hv10 hdeg
    rw [hs11] at e11; obtain ⟨hv11, hm11, hir11, hp11, hfr11⟩ := e11
    have hmem4 : s4.2.2 = st.2.2 := hm4.trans (hm3.trans (hm2.trans hm1))
    rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11]
    refine ⟨hv11, hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans hmem4)))))),
      fun k hk a b c d e => (hir11 k hk a b).trans ((hir10 k hk a b).trans ((hir9 k hk a).trans
        ((hir8 k hk a).trans ((hir7 k hk a).trans ((hir6 k hk a).trans
          ((hir5 k hk a b c d e).trans (hir14 k hk a b c d e))))))),
      ?_, fun s hs hs1' hs2' hsS0 hsS1 hsS2 hsM => ?_⟩
    · have ha_8 : colJet ctx K colS0 s8.2.1 = rd.a := by
        rw [hfr8 colS0 (by unfold colS0 numSlots; omega) (by decide),
            hfr7 colS0 (by unfold colS0 numSlots; omega) (by decide),
            hfr6 colS0 (by unfold colS0 numSlots; omega) (by decide),
            hfr5 colS0 (by unfold colS0 numSlots; omega) (by decide),
            hfr4 colS0 (by unfold colS0 numSlots; omega) (by decide) (by decide),
            hfr3 colS0 (by unfold colS0 numSlots; omega) (by decide),
            hfr2 colS0 (by unfold colS0 numSlots; omega) (by decide),
            hc1, hRD.1]
      have ha_9 : colJet ctx K colS0 s9.2.1 = rd.a := by
        rw [hfr9 colS0 (by unfold colS0 numSlots; omega) (by decide), ha_8]
      have hrx_7 : colJet ctx K pTmp1.1 s7.2.1 = rd.r * rd.X iFin := by
        rw [hfr7 pTmp1.1 (by unfold pTmp1 numSlots; omega) (by decide),
            hfr6 pTmp1.1 (by unfold pTmp1 numSlots; omega) (by decide),
            hfr5 pTmp1.1 (by unfold pTmp1 numSlots; omega) (by decide),
            hc4, hfr3 colS1 (by unfold colS1 numSlots; omega) (by decide),
            hc2, hm1, hRD.2.1, hc3, hidx2, hm2, hm1, hRD.2.2.2.1 iFin]
      have hny_7 : colJet ctx K colS2 s7.2.1 = -rd.y iFin := by
        rw [hc7, hc6, zero_sub, hfr6 colS1 (by unfold colS1 numSlots; omega) (by decide),
            hc5, hm4_5, hidx4, hmem4, hRD.2.2.2.2 iFin]
      rw [hp11, hc10, ha_9, hc9, ha_8, hc8, hny_7, hrx_7]
    · rw [hfr11 s hs hs1' hs2', hfr10 s hs hsS1 hsM, hfr9 s hs hsS2, hfr8 s hs hsS1, hfr7 s hs hsS2,
          hfr6 s hs hsS2, hfr5 s hs hsS1, hfr4 s hs hs1' hsM, hfr3 s hs hsS2, hfr2 s hs hsS1, hfr1 s hs hsS0]
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : shiftFn st.1 = 1
    · simp only [h1, decide_true, ↓reduceIte, Nat.cast_one, show (1 : ℤ) - 2 = -1 by omega, Function.comp_apply]
      obtain ⟨s1, hs1⟩ := eq_step (loadSeriesCtrl colS1 (fun c => slotX (idxFn c))) st
      have e1 := loadSeriesCtrl_jet (col := colS1) (slotFn := fun c => slotX (idxFn c))
        hv (by unfold colS1 numSlots; omega) hX_b.1 hX_b.2
      rw [hs1] at e1; obtain ⟨hv1, hm1, hir1, hc1, hfr1⟩ := e1
      obtain ⟨s2, hs2⟩ := eq_step (liftAoS (runScanFn 0 colS0 0 0)) s1
      have e2 := colJet_zero (dst := colS0) hv1 (by unfold colS0 numSlots; omega)
      rw [hs2] at e2; obtain ⟨hv2, hm2, hir2, hc2, hfr2⟩ := e2
      obtain ⟨s3, hs3⟩ := eq_step (liftAoS (runScanFn 4 colS0 colS0 colS1)) s2
      have e3 := colJet_sub (dst := colS0) (a := colS0) (b := colS1) hv2 (by unfold colS0 numSlots; omega)
      rw [hs3] at e3; obtain ⟨hv3, hm3, hir3, hc3, hfr3⟩ := e3
      obtain ⟨s4, hs4⟩ := eq_step (bpPolyAoSFn pTmp1 colS0) s3
      have e4 := bpPolyAoSFn_jet (p := pTmp1) (src := colS0)
        (by decide) (by decide) (by decide) (by unfold colS0 numSlots; omega) (by decide) hv3 hdeg
      rw [hs4] at e4; obtain ⟨hv4, hm4, hir4, hp4, hfr4⟩ := e4
      rw [hs1, hs2, hs3, hs4]
      refine ⟨hv4, hm4.trans (hm3.trans (hm2.trans hm1)),
        fun k hk a b c d e => (hir4 k hk a b).trans ((hir3 k hk a).trans ((hir2 k hk a).trans (hir1 k hk a b c d e))),
        ?_, fun s hs hs1' hs2' hsS0 hsS1 _ _ => ?_⟩
      · rw [if_neg (by decide), hp4, hc3, hc2, zero_sub, hfr2 colS1 (by unfold colS1 numSlots; omega) (by decide), hc1, hRD.2.2.2.1 iFin]
      · rw [hfr4 s hs hs1' hs2', hfr3 s hs hsS0, hfr2 s hs hsS0, hfr1 s hs hsS1]
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : shiftFn st.1 = 2
      · simp only [h2, decide_true, ↓reduceIte, show ((2 : ℕ) : ℤ) - 2 = 0 by omega]
        obtain ⟨hv1, hm1, hir1, hp1, hfr1⟩ := bpOneAoSFn_jet (p := pTmp1) (by decide) (by decide) (by decide) hv hdeg
        exact ⟨hv1, hm1, fun k hk a b _ _ _ => hir1 k hk a b, hp1,
          fun s hs hs1 hs2 _ _ _ _ => hfr1 s hs hs1 hs2⟩
      · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : shiftFn st.1 = 3
        · simp only [h3, decide_true, ↓reduceIte, show ((3 : ℕ) : ℤ) - 2 = 1 by omega]
          obtain ⟨hv1, hm1, hir1, hp1, hfr1⟩ := bpOneAoSFn_jet (p := pTmp1) (by decide) (by decide) (by decide) hv hdeg
          exact ⟨hv1, hm1, fun k hk a b _ _ _ => hir1 k hk a b, hp1,
            fun s hs hs1 hs2 _ _ _ _ => hfr1 s hs hs1 hs2⟩
        · have h4eq : shiftFn st.1 = 4 := by omega
          have h4z : (shiftFn st.1 : ℤ) - 2 = 2 := by omega
          simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte, h4z, Function.comp_apply]
          obtain ⟨s1, hs1⟩ := eq_step (loadSeriesCtrl colS0 (fun c => slotX (idxFn c))) st
          have e1 := loadSeriesCtrl_jet (col := colS0) (slotFn := fun c => slotX (idxFn c))
            hv (by unfold colS0 numSlots; omega) hX_b.1 hX_b.2
          rw [hs1] at e1; obtain ⟨hv1, hm1, hir1, hc1, hfr1⟩ := e1
          obtain ⟨s2, hs2⟩ := eq_step (liftAoS (seriesMulFn pTmp1.1 colS0 colS0 colMul)) s1
          have e2 := colJet_seriesMul (dst := pTmp1.1) (a := colS0) (b := colS0) (scr := colMul)
            hv1 (by unfold pTmp1 numSlots; omega) (by unfold colS0 numSlots; omega)
            (by unfold colS0 numSlots; omega) (by unfold colMul numSlots; omega)
            (by decide) (by decide) (by decide) (by decide) (by decide)
          rw [hs2] at e2; obtain ⟨hv2, hm2, hir2, hc2, hfr2⟩ := e2
          have hir12 : ∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg s2.1 k = getIReg st.1 k :=
            fun k hk a b c d e => (hir2 k hk a b).trans (hir1 k hk a b c d e)
          have hcap2 := hcap_ir s2 hv2 hir12
          obtain ⟨s3, hs3⟩ := eq_step (loadSeriesCtrl colS0 (fun _ => slotA)) s2
          have e3 := loadSeriesCtrl_jet (col := colS0) (slotFn := fun _ => slotA)
            hv2 (by unfold colS0 numSlots; omega) hA_b.1 (by rw [hcap2]; exact hA_b.2)
          rw [hs3] at e3; obtain ⟨hv3, hm3, hir3, hc3, hfr3⟩ := e3
          have hir13 : ∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg s3.1 k = getIReg st.1 k :=
            fun k hk a b c d e => (hir3 k hk a b c d e).trans (hir12 k hk a b c d e)
          have hcap3 := hcap_ir s3 hv3 hir13
          have hidx3 := hidx_keep s3.1 hir13
          have hm3_5 : getIReg s3.1 5 = m :=
            (hir13 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hm
          obtain ⟨s4, hs4⟩ := eq_step (loadSeriesCtrl colS1 (fun c => slotY (getIReg c 5) (idxFn c))) s3
          have e4 := loadSeriesCtrl_jet (col := colS1)
            (slotFn := fun c => slotY (getIReg c 5) (idxFn c)) hv3 (by unfold colS1 numSlots; omega)
            (by rw [hm3_5, hidx3]; exact hY_b.1) (by rw [hm3_5, hidx3, hcap3]; exact hY_b.2)
          rw [hs4] at e4; obtain ⟨hv4, hm4, hir4, hc4, hfr4⟩ := e4
          obtain ⟨s5, hs5⟩ := eq_step (liftAoS (seriesMulFn pTmp1.2 colS0 colS1 colMul)) s4
          have e5 := colJet_seriesMul (dst := pTmp1.2) (a := colS0) (b := colS1) (scr := colMul)
            hv4 (by unfold pTmp1 numSlots; omega) (by unfold colS0 numSlots; omega)
            (by unfold colS1 numSlots; omega) (by unfold colMul numSlots; omega)
            (by decide) (by decide) (by decide) (by decide) (by decide)
          rw [hs5] at e5; obtain ⟨hv5, hm5, hir5, hc5, hfr5⟩ := e5
          have hmem3 : s3.2.2 = st.2.2 := hm3.trans (hm2.trans hm1)
          rw [hs1, hs2, hs3, hs4, hs5]
          refine ⟨hv5, hm5.trans (hm4.trans hmem3),
            fun k hk a b c d e => (hir5 k hk a b).trans ((hir4 k hk a b c d e).trans (hir13 k hk a b c d e)),
            ?_, fun s hs hs1' hs2' hsS0 hsS1 _ hsM => ?_⟩
          · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
            unfold pairJet
            refine Prod.ext ?_ ?_
            · rw [hfr5 pTmp1.1 (by unfold pTmp1 numSlots; omega) (by decide) (by decide),
                  hfr4 pTmp1.1 (by unfold pTmp1 numSlots; omega) (by decide),
                  hfr3 pTmp1.1 (by unfold pTmp1 numSlots; omega) (by decide),
                  hc2, hc1, hRD.2.2.2.1 iFin, sq]
            · rw [hc5, hfr4 colS0 (by unfold colS0 numSlots; omega) (by decide),
                  hc3, hm2, hm1, hRD.1, hc4, hm3_5, hidx3, hmem3, hRD.2.2.2.2 iFin]
          · rw [hfr5 s hs hs2' hsM, hfr4 s hs hsS1, hfr3 s hs hsS0, hfr2 s hs hs1' hsM, hfr1 s hs hsS0]

/-- Jet-ring exactness of `bpSignedRowBaseMemFn` (preserves `pAcc1, pAcc2, colDen`!). -/
lemma bpSignedRowBaseMemFn_jet {idxFn : Ctrl → ℕ} {posFn : Ctrl → Bool} {shiftFn : Ctrl → ℕ}
    {ctx : RingCtx} {m K B Mlen : ℕ} {st : MemState}
    {rd : RingData (Fin (m + 1)) (JetR ctx K)}
    (hv : ValidMemState ctx (K + 1) B Mlen st) (hdeg : 0 < ctx.2.length)
    (hm : getIReg st.1 5 = m)
    (hRD : MemHasRingData ctx m K st.2.2 rd)
    (hidx_le : idxFn st.1 ≤ m) (hsh_le : shiftFn st.1 ≤ 4)
    (hidx_keep : ∀ c, (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg c k = getIReg st.1 k) →
      idxFn c = idxFn st.1)
    (hM : seriesOffAxis m * (K + 1) ≤ Mlen) (hC : seriesOffAxis m * (K + 1) ≤ ctrlMemCap st.1) :
    let res := bpSignedRowBaseMemFn idxFn posFn shiftFn st
    ValidMemState ctx (K + 1) B Mlen res ∧
    res.2.2 = st.2.2 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg res.1 k = getIReg st.1 k) ∧
    pairJet ctx K pTmp1 res.2.1 =
      bpSignedRowBase rd ⟨idxFn st.1, Nat.lt_succ_of_le hidx_le⟩ (posFn st.1) ((shiftFn st.1 : ℤ) - 2) ∧
    (∀ s < numSlots, s ≠ pTmp1.1 → s ≠ pTmp1.2 → s ≠ colS0 → s ≠ colS1 → s ≠ colS2 → s ≠ colMul →
      colJet ctx K s res.2.1 = colJet ctx K s st.2.1) := by
  unfold bpSignedRowBaseMemFn bpSignedRowBase
  by_cases hp : posFn st.1 = true
  · simp only [hp, ↓reduceIte]
    exact bpAxisRowBaseMemFn_jet hv hdeg hm hRD hidx_le hsh_le hidx_keep hM hC
  · have hpf : posFn st.1 = false := by cases h : posFn st.1 <;> simp_all
    simp only [hpf, Bool.false_eq_true, ↓reduceIte, Function.comp_apply]
    obtain ⟨s1, hs1⟩ := eq_step (bpAxisRowBaseMemFn idxFn (fun c => 4 - shiftFn c)) st
    have e1 := bpAxisRowBaseMemFn_jet (idxFn := idxFn)
      (shiftFn := fun c => 4 - shiftFn c) hv hdeg hm hRD hidx_le (by omega) hidx_keep hM hC
    rw [hs1] at e1; obtain ⟨hv1, hm1, hir1, hp1, hfr1⟩ := e1
    obtain ⟨s2, hs2⟩ := eq_step (bpNegAoSFn pTmp1) s1
    have e2 := bpNegAoSFn_jet (p := pTmp1) (by decide) (by decide) (by decide) hv1
    rw [hs2] at e2; obtain ⟨hv2, hm2, hir2, hp2, hfr2⟩ := e2
    rw [hs1, hs2]
    refine ⟨hv2, hm2.trans hm1,
      fun k hk a b c d e => (hir2 k hk a b).trans (hir1 k hk a b c d e),
      ?_, fun s hs hs1' hs2' hsS0 hsS1 hsS2 hsM =>
        (hfr2 s hs hs2' hsS0).trans (hfr1 s hs hs1' hs2' hsS0 hsS1 hsS2 hsM)⟩
    rw [hp2, hp1]
    have hneg : (((4 - shiftFn st.1 : ℕ) : ℤ) - 2) = -((shiftFn st.1 : ℤ) - 2) := by
      have : (4 - shiftFn st.1 : ℕ) + shiftFn st.1 = 4 := by omega
      omega
    rw [hneg]

/-- Jet-ring exactness of `bpCrossMemFn` (preserves `pAcc1, pAcc2, colDen`!). -/
lemma bpCrossMemFn_jet {idx1Fn idx2Fn : Ctrl → ℕ} {p1Fn p2Fn : Ctrl → Bool}
    {ctx : RingCtx} {m K B Mlen : ℕ} {st : MemState}
    {rd : RingData (Fin (m + 1)) (JetR ctx K)}
    (hv : ValidMemState ctx (K + 1) B Mlen st) (hdeg : 0 < ctx.2.length)
    (hRD : MemHasRingData ctx m K st.2.2 rd)
    (hi1 : idx1Fn st.1 ≤ m) (hi2 : idx2Fn st.1 ≤ m)
    (hi2_keep : ∀ c, (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg c k = getIReg st.1 k) →
      idx2Fn c = idx2Fn st.1)
    (hM : seriesOffAxis m * (K + 1) ≤ Mlen) (hC : seriesOffAxis m * (K + 1) ≤ ctrlMemCap st.1) :
    let res := bpCrossMemFn idx1Fn idx2Fn p1Fn p2Fn st
    ValidMemState ctx (K + 1) B Mlen res ∧
    res.2.2 = st.2.2 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg res.1 k = getIReg st.1 k) ∧
    pairJet ctx K pTmp1 res.2.1 =
      bpCross rd ⟨idx1Fn st.1, Nat.lt_succ_of_le hi1⟩ ⟨idx2Fn st.1, Nat.lt_succ_of_le hi2⟩
        (p1Fn st.1) (p2Fn st.1) ∧
    (∀ s < numSlots, s ≠ pTmp1.1 → s ≠ pTmp1.2 → s ≠ colS0 → s ≠ colS1 → s ≠ colS2 → s ≠ colMul →
      colJet ctx K s res.2.1 = colJet ctx K s st.2.1) := by
  set f1 : Fin (m + 1) := ⟨idx1Fn st.1, Nat.lt_succ_of_le hi1⟩
  set f2 : Fin (m + 1) := ⟨idx2Fn st.1, Nat.lt_succ_of_le hi2⟩
  have hX1 := slotX_lt_offAxis hi1
  have hX2 := slotX_lt_offAxis hi2
  have hX1_M : (slotX (idx1Fn st.1) + 1) * (K + 1) ≤ Mlen := (Nat.mul_le_mul_right (K + 1) hX1).trans hM
  have hX1_C : (slotX (idx1Fn st.1) + 1) * (K + 1) ≤ ctrlMemCap st.1 := (Nat.mul_le_mul_right (K + 1) hX1).trans hC
  have hX2_M : (slotX (idx2Fn st.1) + 1) * (K + 1) ≤ Mlen := (Nat.mul_le_mul_right (K + 1) hX2).trans hM
  have hX2_C : (slotX (idx2Fn st.1) + 1) * (K + 1) ≤ ctrlMemCap st.1 := (Nat.mul_le_mul_right (K + 1) hX2).trans hC
  unfold bpCrossMemFn bpCross
  cases hp1 : p1Fn st.1 <;> cases hp2 : p2Fn st.1 <;> simp only [↓reduceIte, Bool.false_eq_true, Function.comp_apply]
  · obtain ⟨s1, hs1⟩ := eq_step (loadSeriesCtrl colS0 (fun c => slotX (idx1Fn c))) st
    have e1 := loadSeriesCtrl_jet (col := colS0) (slotFn := fun c => slotX (idx1Fn c))
      hv (by unfold colS0 numSlots; omega) hX1_M hX1_C
    rw [hs1] at e1; obtain ⟨hv1, hm1, hir1, hc1, hfr1⟩ := e1
    have hcap1 : ctrlMemCap s1.1 = ctrlMemCap st.1 := by
      unfold ctrlMemCap
      rw [hir1 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
          hir1 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
          show getIReg s1.1 4 = K + 1 from hv1.1.1.2.2.2.2.2.1,
          show getIReg st.1 4 = K + 1 from hv.1.1.2.2.2.2.2.1]
    have hi2_1 := hi2_keep s1.1 hir1
    obtain ⟨s2, hs2⟩ := eq_step (loadSeriesCtrl colS1 (fun c => slotX (idx2Fn c))) s1
    have e2 := loadSeriesCtrl_jet (col := colS1) (slotFn := fun c => slotX (idx2Fn c))
      hv1 (by unfold colS1 numSlots; omega) (by rw [hi2_1]; exact hX2_M)
      (by rw [hi2_1, hcap1]; exact hX2_C)
    rw [hs2] at e2; obtain ⟨hv2, hm2, hir2, hc2, hfr2⟩ := e2
    obtain ⟨s3, hs3⟩ := eq_step (liftAoS (runScanFn 4 colS2 colS0 colS1)) s2
    have e3 := colJet_sub (dst := colS2) (a := colS0) (b := colS1) hv2 (by unfold colS2 numSlots; omega)
    rw [hs3] at e3; obtain ⟨hv3, hm3, hir3, hc3, hfr3⟩ := e3
    obtain ⟨s4, hs4⟩ := eq_step (bpPolyAoSFn pTmp1 colS2) s3
    have e4 := bpPolyAoSFn_jet (p := pTmp1) (src := colS2)
      (by decide) (by decide) (by decide) (by unfold colS2 numSlots; omega) (by decide) hv3 hdeg
    rw [hs4] at e4; obtain ⟨hv4, hm4, hir4, hp4, hfr4⟩ := e4
    rw [hs1, hs2, hs3, hs4]
    refine ⟨hv4, hm4.trans (hm3.trans (hm2.trans hm1)),
      fun k hk a b c d e => (hir4 k hk a b).trans ((hir3 k hk a).trans ((hir2 k hk a b c d e).trans (hir1 k hk a b c d e))),
      ?_, fun s hs hs1' hs2' hsS0 hsS1 hsS2 _ =>
        (hfr4 s hs hs1' hs2').trans ((hfr3 s hs hsS2).trans ((hfr2 s hs hsS1).trans (hfr1 s hs hsS0)))⟩
    rw [hp4, hc3, hfr2 colS0 (by unfold colS0 numSlots; omega) (by decide),
        hc1, hRD.2.2.2.1 f1, hc2, hi2_1, hm1, hRD.2.2.2.1 f2]
  · obtain ⟨s1, hs1⟩ := eq_step (bpOneAoSFn pTmp1) st
    have e1 := bpOneAoSFn_jet (p := pTmp1) (by decide) (by decide) (by decide) hv hdeg
    rw [hs1] at e1; obtain ⟨hv1, hm1, hir1, hp1', hfr1⟩ := e1
    obtain ⟨s2, hs2⟩ := eq_step (bpNegAoSFn pTmp1) s1
    have e2 := bpNegAoSFn_jet (p := pTmp1) (by decide) (by decide) (by decide) hv1
    rw [hs2] at e2; obtain ⟨hv2, hm2, hir2, hp2', hfr2⟩ := e2
    rw [hs1, hs2]
    exact ⟨hv2, hm2.trans hm1,
      fun k hk a b _ _ _ => (hir2 k hk a b).trans (hir1 k hk a b),
      by rw [hp2', hp1'],
      fun s hs hs1' hs2' hsS0 _ _ _ => (hfr2 s hs hs2' hsS0).trans (hfr1 s hs hs1' hs2')⟩
  · obtain ⟨hv1, hm1, hir1, hp1', hfr1⟩ := bpOneAoSFn_jet (p := pTmp1) (by decide) (by decide) (by decide) hv hdeg
    exact ⟨hv1, hm1, fun k hk a b _ _ _ => hir1 k hk a b, hp1',
      fun s hs hs1 hs2 _ _ _ _ => hfr1 s hs hs1 hs2⟩
  · obtain ⟨s1, hs1⟩ := eq_step (loadSeriesCtrl colS0 (fun c => slotX (idx1Fn c))) st
    have e1 := loadSeriesCtrl_jet (col := colS0) (slotFn := fun c => slotX (idx1Fn c))
      hv (by unfold colS0 numSlots; omega) hX1_M hX1_C
    rw [hs1] at e1; obtain ⟨hv1, hm1, hir1, hc1, hfr1⟩ := e1
    have hcap1 : ctrlMemCap s1.1 = ctrlMemCap st.1 := by
      unfold ctrlMemCap
      rw [hir1 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
          hir1 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
          show getIReg s1.1 4 = K + 1 from hv1.1.1.2.2.2.2.2.1,
          show getIReg st.1 4 = K + 1 from hv.1.1.2.2.2.2.2.1]
    have hi2_1 := hi2_keep s1.1 hir1
    obtain ⟨s2, hs2⟩ := eq_step (loadSeriesCtrl colS1 (fun c => slotX (idx2Fn c))) s1
    have e2 := loadSeriesCtrl_jet (col := colS1) (slotFn := fun c => slotX (idx2Fn c))
      hv1 (by unfold colS1 numSlots; omega) (by rw [hi2_1]; exact hX2_M)
      (by rw [hi2_1, hcap1]; exact hX2_C)
    rw [hs2] at e2; obtain ⟨hv2, hm2, hir2, hc2, hfr2⟩ := e2
    obtain ⟨s3, hs3⟩ := eq_step (liftAoS (runScanFn 4 colS2 colS1 colS0)) s2
    have e3 := colJet_sub (dst := colS2) (a := colS1) (b := colS0) hv2 (by unfold colS2 numSlots; omega)
    rw [hs3] at e3; obtain ⟨hv3, hm3, hir3, hc3, hfr3⟩ := e3
    obtain ⟨s4, hs4⟩ := eq_step (bpPolyAoSFn pTmp1 colS2) s3
    have e4 := bpPolyAoSFn_jet (p := pTmp1) (src := colS2)
      (by decide) (by decide) (by decide) (by unfold colS2 numSlots; omega) (by decide) hv3 hdeg
    rw [hs4] at e4; obtain ⟨hv4, hm4, hir4, hp4, hfr4⟩ := e4
    rw [hs1, hs2, hs3, hs4]
    refine ⟨hv4, hm4.trans (hm3.trans (hm2.trans hm1)),
      fun k hk a b c d e => (hir4 k hk a b).trans ((hir3 k hk a).trans ((hir2 k hk a b c d e).trans (hir1 k hk a b c d e))),
      ?_, fun s hs hs1' hs2' hsS0 hsS1 hsS2 _ =>
        (hfr4 s hs hs1' hs2').trans ((hfr3 s hs hsS2).trans ((hfr2 s hs hsS1).trans (hfr1 s hs hsS0)))⟩
    rw [hp4, hc3, hc2, hi2_1, hm1, hRD.2.2.2.1 f2,
        hfr2 colS0 (by unfold colS0 numSlots; omega) (by decide), hc1, hRD.2.2.2.1 f1]

/-- Generic `bpPairStep` over `(ctrl, aosRows, mem)`: computes `bpPairStep hd hp hp₁ hp₂ hq hq₁ hq₂`
into `pAcc1` using `seriesMulFn` (`negQ = true` negates `hq, hq₁, hq₂`, used for Phase B's `vNeg`). -/
def loadPairOptNeg (p : ℕ × ℕ) (neg : Bool) (slotFn : Ctrl → ℕ) : MemState → MemState :=
  if neg then bpNegAoSFn p ∘ loadPairCtrl p slotFn else loadPairCtrl p slotFn

lemma memValidPres_loadPairOptNeg (p : ℕ × ℕ) (neg : Bool) (slotFn : Ctrl → ℕ) :
    MemValidPres (loadPairOptNeg p neg slotFn) := by
  unfold loadPairOptNeg; cases neg
  · exact memValidPres_loadPairCtrl p slotFn
  · exact (memValidPres_loadPairCtrl p slotFn).seq (memValidPres_bpNegAoS p)

lemma memRealizes_loadPairOptNeg (p : ℕ × ℕ) (neg : Bool) {slotFn : Ctrl → ℕ}
    (hs : P (fun c : Ctrl => encode c) slotFn) :
    MemRealizes (loadPairOptNeg p neg slotFn) 1 2 := by
  unfold loadPairOptNeg; cases neg
  · exact memRealizes_loadPairCtrl p hs
  · exact ((memRealizes_loadPairCtrl p hs).seq (memValidPres_loadPairCtrl p slotFn)
      (memRealizes_bpNegAoS p)).mono (by decide) (by decide)

lemma loadPairOptNeg_jet {p : ℕ × ℕ} {neg : Bool} {slotFn : Ctrl → ℕ}
    (hp1 : p.1 < 6) (hp2 : p.2 < 6) (hne : p.1 ≠ p.2)
    {ctx : RingCtx} {K B Mlen : ℕ} {st : MemState}
    (hv : ValidMemState ctx (K + 1) B Mlen st)
    (hbound : (slotFn st.1 + 2) * (K + 1) ≤ Mlen)
    (hcap : (slotFn st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1) :
    let res := loadPairOptNeg p neg slotFn st
    ValidMemState ctx (K + 1) B Mlen res ∧
    res.2.2 = st.2.2 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg res.1 k = getIReg st.1 k) ∧
    pairJet ctx K p res.2.1 =
      (if neg then bpNeg (memPairJet ctx K (slotFn st.1) st.2.2) else memPairJet ctx K (slotFn st.1) st.2.2) ∧
    (∀ s < numSlots, s ≠ p.1 → s ≠ p.2 → s ≠ colS0 → colJet ctx K s res.2.1 = colJet ctx K s st.2.1) := by
  have hp1s : p.1 < numSlots := by unfold numSlots; omega
  have hp2s : p.2 < numSlots := by unfold numSlots; omega
  unfold loadPairOptNeg; cases neg
  · obtain ⟨hv1, hm1, hir1, hp1', hfr1⟩ := loadPairCtrl_jet hp1s hp2s hne hv hbound hcap
    exact ⟨hv1, hm1, hir1, by simpa using hp1', fun s hs h1 h2 _ => hfr1 s hs h1 h2⟩
  · obtain ⟨hv1, hm1, hir1, hp1', hfr1⟩ := loadPairCtrl_jet hp1s hp2s hne hv hbound hcap
    obtain ⟨hv2, hm2, hir2, hp2', hfr2⟩ := bpNegAoSFn_jet hp1 hp2 hne hv1
    exact ⟨hv2, hm2.trans hm1,
      fun k hk a b c d e => (hir2 k hk a b).trans (hir1 k hk a b c d e),
      by simp [hp2', hp1'],
      fun s hs h1 h2 hS0 => (hfr2 s hs h2 hS0).trans (hfr1 s hs h1 h2)⟩

lemma loadPairNeg_jet {p : ℕ × ℕ} {slotFn : Ctrl → ℕ}
    (hp1 : p.1 < 6) (hp2 : p.2 < 6) (hne : p.1 ≠ p.2)
    {ctx : RingCtx} {K B Mlen : ℕ} {st : MemState}
    (hv : ValidMemState ctx (K + 1) B Mlen st)
    (hbound : (slotFn st.1 + 2) * (K + 1) ≤ Mlen)
    (hcap : (slotFn st.1 + 2) * (K + 1) ≤ ctrlMemCap st.1) :
    let res := loadPairOptNeg p true slotFn st
    ValidMemState ctx (K + 1) B Mlen res ∧
    res.2.2 = st.2.2 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 6 → getIReg res.1 k = getIReg st.1 k) ∧
    pairJet ctx K p res.2.1 = bpNeg (memPairJet ctx K (slotFn st.1) st.2.2) ∧
    (∀ s < numSlots, s ≠ p.1 → s ≠ p.2 → s ≠ colS0 → colJet ctx K s res.2.1 = colJet ctx K s st.2.1) := by
  have hp1s : p.1 < numSlots := by unfold numSlots; omega
  have hp2s : p.2 < numSlots := by unfold numSlots; omega
  obtain ⟨hv1, hm1, hir1, hp1', hfr1⟩ := loadPairCtrl_jet hp1s hp2s hne hv hbound hcap
  obtain ⟨hv2, hm2, hir2, hp2', hfr2⟩ := bpNegAoSFn_jet hp1 hp2 hne hv1
  exact ⟨hv2, hm2.trans hm1,
    fun k hk a b c d e => (hir2 k hk a b).trans (hir1 k hk a b c d e),
    by change pairJet ctx K p (bpNegAoSFn p (loadPairCtrl p slotFn st)).2.1 = _; rw [hp2', hp1'],
    fun s hs h1 h2 hS0 => (hfr2 s hs h2 hS0).trans (hfr1 s hs h1 h2)⟩

/-- Generic `bpPairStep` into `pAcc1`: computes `bpPairStep hd hp hp₁ hp₂ hq hq₁ hq₂` via `seriesMulFn`. -/
def bpPairStepCoreMemFn (fP fP1 fP2 fQ fQ1 fQ2 : Ctrl → ℕ) (negQ : Bool)
    (pivotFn : MemState → MemState) : MemState → MemState :=
  bpByPivotAoSFn pTmp1 pAcc1 ∘
  pivotFn ∘
  bpSubAoSFn pAcc1 pAcc2 ∘
  bpMulAoSFn pAcc2 pTmp1 ∘
  bpPow2AoSFn pTmp1 ∘
  loadPairOptNeg pTmp1 negQ fQ ∘
  bpNegAoSFn pAcc2 ∘
  bpMulAoSFn pAcc2 pTmp1 ∘
  loadPairCtrl pTmp1 fP2 ∘
  loadPairCtrl pAcc2 fP1 ∘
  bpMulAoSFn pAcc1 pTmp1 ∘
  bpPow2AoSFn pTmp1 ∘
  loadPairCtrl pTmp1 fP ∘
  bpNegAoSFn pAcc1 ∘
  bpMulAoSFn pAcc1 pTmp1 ∘
  loadPairOptNeg pTmp1 negQ fQ2 ∘
  loadPairOptNeg pAcc1 negQ fQ1

lemma memValidPres_bpPairStepCore (fP fP1 fP2 fQ fQ1 fQ2 : Ctrl → ℕ) (negQ : Bool)
    {pivotFn : MemState → MemState} (hpiv : MemValidPres pivotFn) :
    MemValidPres (bpPairStepCoreMemFn fP fP1 fP2 fQ fQ1 fQ2 negQ pivotFn) :=
  (memValidPres_bpByPivotAoS pTmp1 pAcc1).rcomp
    (hpiv.rcomp
      ((memValidPres_bpSubAoS pAcc1 pAcc2).rcomp
        ((memValidPres_bpMulAoS pAcc2 pTmp1).rcomp
          ((memValidPres_bpPow2AoS pTmp1).rcomp
            ((memValidPres_loadPairOptNeg pTmp1 negQ fQ).rcomp
              ((memValidPres_bpNegAoS pAcc2).rcomp
                ((memValidPres_bpMulAoS pAcc2 pTmp1).rcomp
                  ((memValidPres_loadPairCtrl pTmp1 fP2).rcomp
                    ((memValidPres_loadPairCtrl pAcc2 fP1).rcomp
                      ((memValidPres_bpMulAoS pAcc1 pTmp1).rcomp
                        ((memValidPres_bpPow2AoS pTmp1).rcomp
                          ((memValidPres_loadPairCtrl pTmp1 fP).rcomp
                            ((memValidPres_bpNegAoS pAcc1).rcomp
                              ((memValidPres_bpMulAoS pAcc1 pTmp1).rcomp
                                ((memValidPres_loadPairOptNeg pTmp1 negQ fQ2).rcomp
                                  (memValidPres_loadPairOptNeg pAcc1 negQ fQ1))))))))))))))))

lemma memRealizes_bpPairStepCore {fP fP1 fP2 fQ fQ1 fQ2 : Ctrl → ℕ}
    (hP : P (fun c : Ctrl => encode c) fP) (hP1 : P (fun c : Ctrl => encode c) fP1)
    (hP2 : P (fun c : Ctrl => encode c) fP2) (hQ : P (fun c : Ctrl => encode c) fQ)
    (hQ1 : P (fun c : Ctrl => encode c) fQ1) (hQ2 : P (fun c : Ctrl => encode c) fQ2)
    (negQ : Bool) {pivotFn : MemState → MemState}
    (hrpiv : MemRealizes pivotFn 1 2) (hppiv : MemValidPres pivotFn) :
    MemRealizes (bpPairStepCoreMemFn fP fP1 fP2 fQ fQ1 fQ2 negQ pivotFn) 1 2 := by
  have r1 : MemRealizes (loadPairOptNeg pAcc1 negQ fQ1) 1 2 := memRealizes_loadPairOptNeg pAcc1 negQ hQ1
  have p1 := memValidPres_loadPairOptNeg pAcc1 negQ fQ1
  have r2 : MemRealizes (loadPairOptNeg pTmp1 negQ fQ2) 1 2 := memRealizes_loadPairOptNeg pTmp1 negQ hQ2
  have p2 := memValidPres_loadPairOptNeg pTmp1 negQ fQ2
  have r3 : MemRealizes (bpMulAoSFn pAcc1 pTmp1) 1 2 := (memRealizes_bpMulAoS pAcc1 pTmp1).mono (by decide) (by decide)
  have p3 := memValidPres_bpMulAoS pAcc1 pTmp1
  have r4 : MemRealizes (bpNegAoSFn pAcc1) 1 2 := (memRealizes_bpNegAoS pAcc1).mono (by decide) (by decide)
  have p4 := memValidPres_bpNegAoS pAcc1
  have r5 : MemRealizes (loadPairCtrl pTmp1 fP) 1 2 := memRealizes_loadPairCtrl pTmp1 hP
  have p5 := memValidPres_loadPairCtrl pTmp1 fP
  have r6 : MemRealizes (bpPow2AoSFn pTmp1) 1 2 := (memRealizes_bpPow2AoS pTmp1).mono (by decide) (by decide)
  have p6 := memValidPres_bpPow2AoS pTmp1
  have r7 : MemRealizes (bpMulAoSFn pAcc1 pTmp1) 1 2 := r3
  have p7 := p3
  have r8 : MemRealizes (loadPairCtrl pAcc2 fP1) 1 2 := memRealizes_loadPairCtrl pAcc2 hP1
  have p8 := memValidPres_loadPairCtrl pAcc2 fP1
  have r9 : MemRealizes (loadPairCtrl pTmp1 fP2) 1 2 := memRealizes_loadPairCtrl pTmp1 hP2
  have p9 := memValidPres_loadPairCtrl pTmp1 fP2
  have r10 : MemRealizes (bpMulAoSFn pAcc2 pTmp1) 1 2 := (memRealizes_bpMulAoS pAcc2 pTmp1).mono (by decide) (by decide)
  have p10 := memValidPres_bpMulAoS pAcc2 pTmp1
  have r11 : MemRealizes (bpNegAoSFn pAcc2) 1 2 := (memRealizes_bpNegAoS pAcc2).mono (by decide) (by decide)
  have p11 := memValidPres_bpNegAoS pAcc2
  have r12 : MemRealizes (loadPairOptNeg pTmp1 negQ fQ) 1 2 := memRealizes_loadPairOptNeg pTmp1 negQ hQ
  have p12 := memValidPres_loadPairOptNeg pTmp1 negQ fQ
  have r13 := r6; have p13 := p6
  have r14 := r10; have p14 := p10
  have r15 : MemRealizes (bpSubAoSFn pAcc1 pAcc2) 1 2 := (memRealizes_bpSubAoS pAcc1 pAcc2).mono (by decide) (by decide)
  have p15 := memValidPres_bpSubAoS pAcc1 pAcc2
  have r17 : MemRealizes (bpByPivotAoSFn pTmp1 pAcc1) 1 2 :=
    (memRealizes_bpByPivotAoS pTmp1 pAcc1).mono (by decide) (by decide)
  have q2 := p2.rcomp p1; have t2 := r2.rcomp p1 r1
  have q3 := p3.rcomp q2; have t3 := r3.rcomp q2 t2
  have q4 := p4.rcomp q3; have t4 := r4.rcomp q3 t3
  have q5 := p5.rcomp q4; have t5 := r5.rcomp q4 t4
  have q6 := p6.rcomp q5; have t6 := r6.rcomp q5 t5
  have q7 := p7.rcomp q6; have t7 := r7.rcomp q6 t6
  have q8 := p8.rcomp q7; have t8 := r8.rcomp q7 t7
  have q9 := p9.rcomp q8; have t9 := r9.rcomp q8 t8
  have q10 := p10.rcomp q9; have t10 := r10.rcomp q9 t9
  have q11 := p11.rcomp q10; have t11 := r11.rcomp q10 t10
  have q12 := p12.rcomp q11; have t12 := r12.rcomp q11 t11
  have q13 := p13.rcomp q12; have t13 := r13.rcomp q12 t12
  have q14 := p14.rcomp q13; have t14 := r14.rcomp q13 t13
  have q15 := p15.rcomp q14; have t15 := r15.rcomp q14 t14
  have q16 := hppiv.rcomp q15; have t16 := hrpiv.rcomp q15 t15
  exact r17.rcomp q16 t16

/-- Left product `a * b * c * d` into `pAcc1` for `bpWardStepCoreMemFn`. -/
def bpWardLeftMemFn (fA fB fC fD : Ctrl → ℕ) : MemState → MemState :=
  bpMulAoSFn pAcc1 pTmp1 ∘
  loadPairCtrl pTmp1 fD ∘
  bpMulAoSFn pAcc1 pTmp1 ∘
  loadPairCtrl pTmp1 fC ∘
  bpMulAoSFn pAcc1 pTmp1 ∘
  loadPairCtrl pTmp1 fB ∘
  loadPairCtrl pAcc1 fA

/-- First half of right product `pAcc2 := u * (-v)` (preserves `pAcc1`). -/
def bpWardRightMul1MemFn (fU fV : Ctrl → ℕ) : MemState → MemState :=
  bpMulAoSFn pAcc2 pTmp1 ∘
  bpNegAoSFn pTmp1 ∘
  loadPairCtrl pTmp1 fV ∘
  loadPairCtrl pAcc2 fU

/-- Second half of right product `pAcc2 := pAcc2 * w * x` (preserves `pAcc1`). -/
def bpWardRightMul2MemFn (fW fX : Ctrl → ℕ) : MemState → MemState :=
  bpMulAoSFn pAcc2 pTmp1 ∘
  loadPairCtrl pTmp1 fX ∘
  bpMulAoSFn pAcc2 pTmp1 ∘
  loadPairCtrl pTmp1 fW

/-- Right product `pAcc2 := u * (-v) * w * x` (preserves `pAcc1`) for `bpWardStepCoreMemFn`. -/
def bpWardRightMulMemFn (fU fV fW fX : Ctrl → ℕ) : MemState → MemState :=
  bpWardRightMul2MemFn fW fX ∘ bpWardRightMul1MemFn fU fV

/-- Right product + combine `-(pAcc1 + u * (-v) * w * x)` into `pAcc1` for `bpWardStepCoreMemFn`. -/
def bpWardRightMemFn (fU fV fW fX : Ctrl → ℕ) : MemState → MemState :=
  bpNegAoSFn pAcc1 ∘
  bpAddAoSFn pAcc1 pAcc2 ∘
  bpWardRightMulMemFn fU fV fW fX

/-- Triple pivot division `bpByPivot hd (bpByPivot e (bpByPivot hf pAcc1))` into `pAcc1`. -/
def bpWardPivotMemFn (fE : Ctrl → ℕ) (hfFn hdFn : MemState → MemState) : MemState → MemState :=
  bpByPivotAoSFn pTmp1 pAcc1 ∘
  hdFn ∘
  bpByPivotAoSFn pTmp1 pAcc1 ∘
  loadPairCtrl pTmp1 fE ∘
  bpByPivotAoSFn pTmp1 pAcc1 ∘
  hfFn

/-- Generic `bpWardStep` into `pAcc1`: computes `bpWardStep hd he hf a b c d u v w x` via `seriesMulFn`
(with `v` negated by `bpNegAoSFn`, matching BOTH `bpPairFromTables` and `bpBlockListRow`!). -/
def bpWardStepCoreMemFn (fA fB fC fD fU fV fW fX fE : Ctrl → ℕ)
    (hfFn hdFn : MemState → MemState) : MemState → MemState :=
  bpWardPivotMemFn fE hfFn hdFn ∘ bpWardRightMemFn fU fV fW fX ∘ bpWardLeftMemFn fA fB fC fD

lemma memValidPres_bpWardLeft (fA fB fC fD : Ctrl → ℕ) :
    MemValidPres (bpWardLeftMemFn fA fB fC fD) :=
  (memValidPres_bpMulAoS pAcc1 pTmp1).rcomp
    ((memValidPres_loadPairCtrl pTmp1 fD).rcomp
      ((memValidPres_bpMulAoS pAcc1 pTmp1).rcomp
        ((memValidPres_loadPairCtrl pTmp1 fC).rcomp
          ((memValidPres_bpMulAoS pAcc1 pTmp1).rcomp
            ((memValidPres_loadPairCtrl pTmp1 fB).rcomp
              (memValidPres_loadPairCtrl pAcc1 fA))))))

lemma memValidPres_bpWardRightMul1 (fU fV : Ctrl → ℕ) :
    MemValidPres (bpWardRightMul1MemFn fU fV) :=
  (memValidPres_bpMulAoS pAcc2 pTmp1).rcomp
    ((memValidPres_bpNegAoS pTmp1).rcomp
      ((memValidPres_loadPairCtrl pTmp1 fV).rcomp (memValidPres_loadPairCtrl pAcc2 fU)))

lemma memValidPres_bpWardRightMul2 (fW fX : Ctrl → ℕ) :
    MemValidPres (bpWardRightMul2MemFn fW fX) :=
  (memValidPres_bpMulAoS pAcc2 pTmp1).rcomp
    ((memValidPres_loadPairCtrl pTmp1 fX).rcomp
      ((memValidPres_bpMulAoS pAcc2 pTmp1).rcomp (memValidPres_loadPairCtrl pTmp1 fW)))

lemma memValidPres_bpWardRightMul (fU fV fW fX : Ctrl → ℕ) :
    MemValidPres (bpWardRightMulMemFn fU fV fW fX) :=
  (memValidPres_bpWardRightMul2 fW fX).rcomp (memValidPres_bpWardRightMul1 fU fV)

lemma memValidPres_bpWardRight (fU fV fW fX : Ctrl → ℕ) :
    MemValidPres (bpWardRightMemFn fU fV fW fX) :=
  (memValidPres_bpNegAoS pAcc1).rcomp
    ((memValidPres_bpAddAoS pAcc1 pAcc2).rcomp (memValidPres_bpWardRightMul fU fV fW fX))

lemma memValidPres_bpWardPivot (fE : Ctrl → ℕ)
    {hfFn hdFn : MemState → MemState} (hpf : MemValidPres hfFn) (hpd : MemValidPres hdFn) :
    MemValidPres (bpWardPivotMemFn fE hfFn hdFn) :=
  (memValidPres_bpByPivotAoS pTmp1 pAcc1).rcomp
    (hpd.rcomp
      ((memValidPres_bpByPivotAoS pTmp1 pAcc1).rcomp
        ((memValidPres_loadPairCtrl pTmp1 fE).rcomp
          ((memValidPres_bpByPivotAoS pTmp1 pAcc1).rcomp hpf))))

lemma memValidPres_bpWardStepCore (fA fB fC fD fU fV fW fX fE : Ctrl → ℕ)
    {hfFn hdFn : MemState → MemState} (hpf : MemValidPres hfFn) (hpd : MemValidPres hdFn) :
    MemValidPres (bpWardStepCoreMemFn fA fB fC fD fU fV fW fX fE hfFn hdFn) :=
  (memValidPres_bpWardPivot fE hpf hpd).rcomp
    ((memValidPres_bpWardRight fU fV fW fX).rcomp (memValidPres_bpWardLeft fA fB fC fD))

lemma memRealizes_bpWardLeft {fA fB fC fD : Ctrl → ℕ}
    (hA : P (fun c : Ctrl => encode c) fA) (hB : P (fun c : Ctrl => encode c) fB)
    (hC : P (fun c : Ctrl => encode c) fC) (hD : P (fun c : Ctrl => encode c) fD) :
    MemRealizes (bpWardLeftMemFn fA fB fC fD) 1 2 := by
  have r1 := memRealizes_loadPairCtrl pAcc1 hA
  have p1 := memValidPres_loadPairCtrl pAcc1 fA
  have r2 := memRealizes_loadPairCtrl pTmp1 hB
  have p2 := memValidPres_loadPairCtrl pTmp1 fB
  have rM : MemRealizes (bpMulAoSFn pAcc1 pTmp1) 1 2 := (memRealizes_bpMulAoS pAcc1 pTmp1).mono (by decide) (by decide)
  have pM := memValidPres_bpMulAoS pAcc1 pTmp1
  have r3 := memRealizes_loadPairCtrl pTmp1 hC
  have p3 := memValidPres_loadPairCtrl pTmp1 fC
  have r4 := memRealizes_loadPairCtrl pTmp1 hD
  have p4 := memValidPres_loadPairCtrl pTmp1 fD
  have q2 := p2.rcomp p1; have t2 := r2.rcomp p1 r1
  have q3 := pM.rcomp q2; have t3 := rM.rcomp q2 t2
  have q4 := p3.rcomp q3; have t4 := r3.rcomp q3 t3
  have q5 := pM.rcomp q4; have t5 := rM.rcomp q4 t4
  have q6 := p4.rcomp q5; have t6 := r4.rcomp q5 t5
  exact rM.rcomp q6 t6

lemma memRealizes_bpWardRightMul1 {fU fV : Ctrl → ℕ}
    (hU : P (fun c : Ctrl => encode c) fU) (hV : P (fun c : Ctrl => encode c) fV) :
    MemRealizes (bpWardRightMul1MemFn fU fV) 1 2 := by
  have r1 := memRealizes_loadPairCtrl pAcc2 hU
  have p1 := memValidPres_loadPairCtrl pAcc2 fU
  have r2 := memRealizes_loadPairCtrl pTmp1 hV
  have p2 := memValidPres_loadPairCtrl pTmp1 fV
  have rN : MemRealizes (bpNegAoSFn pTmp1) 1 2 := (memRealizes_bpNegAoS pTmp1).mono (by decide) (by decide)
  have pN := memValidPres_bpNegAoS pTmp1
  have rM : MemRealizes (bpMulAoSFn pAcc2 pTmp1) 1 2 := (memRealizes_bpMulAoS pAcc2 pTmp1).mono (by decide) (by decide)
  exact rM.rcomp (pN.rcomp (p2.rcomp p1)) (rN.rcomp (p2.rcomp p1) (r2.rcomp p1 r1))

lemma memRealizes_bpWardRightMul2 {fW fX : Ctrl → ℕ}
    (hW : P (fun c : Ctrl => encode c) fW) (hX : P (fun c : Ctrl => encode c) fX) :
    MemRealizes (bpWardRightMul2MemFn fW fX) 1 2 := by
  have r7 := memRealizes_loadPairCtrl pTmp1 hW
  have p7 := memValidPres_loadPairCtrl pTmp1 fW
  have r8 := memRealizes_loadPairCtrl pTmp1 hX
  have p8 := memValidPres_loadPairCtrl pTmp1 fX
  have rM : MemRealizes (bpMulAoSFn pAcc2 pTmp1) 1 2 := (memRealizes_bpMulAoS pAcc2 pTmp1).mono (by decide) (by decide)
  have pM := memValidPres_bpMulAoS pAcc2 pTmp1
  have q2 := pM.rcomp p7; have t2 := rM.rcomp p7 r7
  have q3 := p8.rcomp q2; have t3 := r8.rcomp q2 t2
  exact rM.rcomp q3 t3

lemma memRealizes_bpWardRightMul {fU fV fW fX : Ctrl → ℕ}
    (hU : P (fun c : Ctrl => encode c) fU) (hV : P (fun c : Ctrl => encode c) fV)
    (hW : P (fun c : Ctrl => encode c) fW) (hX : P (fun c : Ctrl => encode c) fX) :
    MemRealizes (bpWardRightMulMemFn fU fV fW fX) 1 2 :=
  (memRealizes_bpWardRightMul2 hW hX).rcomp (memValidPres_bpWardRightMul1 fU fV)
    (memRealizes_bpWardRightMul1 hU hV)

lemma memRealizes_bpWardRight {fU fV fW fX : Ctrl → ℕ}
    (hU : P (fun c : Ctrl => encode c) fU) (hV : P (fun c : Ctrl => encode c) fV)
    (hW : P (fun c : Ctrl => encode c) fW) (hX : P (fun c : Ctrl => encode c) fX) :
    MemRealizes (bpWardRightMemFn fU fV fW fX) 1 2 :=
  ((memRealizes_bpNegAoS pAcc1).mono (by decide) (by decide)).rcomp
    ((memValidPres_bpAddAoS pAcc1 pAcc2).rcomp (memValidPres_bpWardRightMul fU fV fW fX))
    (((memRealizes_bpAddAoS pAcc1 pAcc2).mono (by decide) (by decide)).rcomp
      (memValidPres_bpWardRightMul fU fV fW fX) (memRealizes_bpWardRightMul hU hV hW hX))

lemma memRealizes_bpWardPivot {fE : Ctrl → ℕ}
    (hE : P (fun c : Ctrl => encode c) fE)
    {hfFn hdFn : MemState → MemState}
    (hrf : MemRealizes hfFn 1 2) (hpf : MemValidPres hfFn)
    (hrd : MemRealizes hdFn 1 2) (hpd : MemValidPres hdFn) :
    MemRealizes (bpWardPivotMemFn fE hfFn hdFn) 1 2 := by
  have rPiv : MemRealizes (bpByPivotAoSFn pTmp1 pAcc1) 1 2 :=
    (memRealizes_bpByPivotAoS pTmp1 pAcc1).mono (by decide) (by decide)
  have pPiv := memValidPres_bpByPivotAoS pTmp1 pAcc1
  have rE := memRealizes_loadPairCtrl pTmp1 hE
  have pE := memValidPres_loadPairCtrl pTmp1 fE
  have q2 := pPiv.rcomp hpf; have t2 := rPiv.rcomp hpf hrf
  have q3 := pE.rcomp q2; have t3 := rE.rcomp q2 t2
  have q4 := pPiv.rcomp q3; have t4 := rPiv.rcomp q3 t3
  have q5 := hpd.rcomp q4; have t5 := hrd.rcomp q4 t4
  exact rPiv.rcomp q5 t5

lemma memRealizes_bpWardStepCore {fA fB fC fD fU fV fW fX fE : Ctrl → ℕ}
    (hA : P (fun c : Ctrl => encode c) fA) (hB : P (fun c : Ctrl => encode c) fB)
    (hC : P (fun c : Ctrl => encode c) fC) (hD : P (fun c : Ctrl => encode c) fD)
    (hU : P (fun c : Ctrl => encode c) fU) (hV : P (fun c : Ctrl => encode c) fV)
    (hW : P (fun c : Ctrl => encode c) fW) (hX : P (fun c : Ctrl => encode c) fX)
    (hE : P (fun c : Ctrl => encode c) fE)
    {hfFn hdFn : MemState → MemState}
    (hrf : MemRealizes hfFn 1 2) (hpf : MemValidPres hfFn)
    (hrd : MemRealizes hdFn 1 2) (hpd : MemValidPres hdFn) :
    MemRealizes (bpWardStepCoreMemFn fA fB fC fD fU fV fW fX fE hfFn hdFn) 1 2 :=
  (memRealizes_bpWardPivot hE hrf hpf hrd hpd).rcomp
    ((memValidPres_bpWardRight fU fV fW fX).rcomp (memValidPres_bpWardLeft fA fB fC fD))
    ((memRealizes_bpWardRight hU hV hW hX).rcomp
      (memValidPres_bpWardLeft fA fB fC fD) (memRealizes_bpWardLeft hA hB hC hD))

end DenomMemoSeriesVM

end Sqrt12.DenomMemoVM
