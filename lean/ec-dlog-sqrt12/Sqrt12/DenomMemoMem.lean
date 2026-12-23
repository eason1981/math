import Sqrt12.DenomMemoK

namespace Sqrt12.DenomMemoVM

open scoped BigOperators Polynomial
open ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT ECSolve.TraceCRT.BinaryPT.StackVM
open ECSolve.TraceCRT.BinaryPT.SingleTape
open Sqrt12.TwoZoneTape Sqrt12.TwoZoneDSL Sqrt12.PTKit Sqrt12.PadicLift Sqrt12.SeriesOps
open Sqrt12.ArrayScanVM Sqrt12.OuterArrayVM
open Sqrt12.ExplicitDenom Sqrt12.CurveNetBridgePT

/-! ## Section 6: Part 5 — `denomCommonMemoSeries_VM` (Two-Array `(ctrl, aosRows, mem)` Power-Series DP VM) -/

section DenomMemoSeriesVM

/-! ### 6A. Memory Layout Capacity, Two-Array `(ctrl, aosRows, mem)` State, `MemRealizes`, and `memScan` -/

/-- Starting series-slot offset of `axisTable` (`0..2*m+4` hold `a, r, s, x_0..x_m, y_0..y_m`). -/
def seriesOffAxis (m : ℕ) : ℕ := 2 * m + 5

/-- Starting series-slot offset of `rowTable` (`2*(m+1)` rows of `4*m+15` pairs). -/
def seriesOffRow (m : ℕ) : ℕ := seriesOffAxis m + 2 * (2 * m + 8)

/-- Starting series-slot offset of `dpTable` (`p3` rows of `2*m+13` pairs). -/
def seriesOffDP (m : ℕ) : ℕ := seriesOffRow m + 2 * (m + 1) * 2 * (4 * m + 15)

/-- Total number of series slots stored in `mem` for parameters `(m, p3)`. -/
def seriesNumSlots (m p3 : ℕ) : ℕ := seriesOffDP m + 2 * p3 * (2 * m + 13)

/-- Starting flat `RingElem` index of the `nz` flag block inside `mem`. -/
def seriesNzBase (m L p3 : ℕ) : ℕ := seriesNumSlots m p3 * L

/-- Total number of `RingElem` entries in `mem` for parameters `(m, L, p3)`. -/
def seriesMemLen (m L p3 : ℕ) : ℕ := seriesNzBase m L p3 + 2 * p3 * (2 * m + 13)

/-- Capacity value computed from control registers `ireg[5] = m`, `ireg[4] = L`, `ireg[9] = 3^m`. -/
def ctrlMemCap (c : Ctrl) : ℕ :=
  seriesMemLen (getIReg c 5) (getIReg c 4) (getIReg c 9)

lemma P_ctrlMemCap {I : Type} {X : I → Tree} {c : I → Ctrl} (hc : P X c) :
    P X (fun i => ctrlMemCap (c i)) := by
  have hm := P_getIReg hc 5
  have hL := P_getIReg hc 4
  have hp3 := P_getIReg hc 9
  have hAx := ((P.const X 2).nmul hm).nadd (P.const X 5)
  have hRow := hAx.nadd ((P.const X 2).nmul (((P.const X 2).nmul hm).nadd (P.const X 8)))
  have hDP := hRow.nadd ((((P.const X 2).nmul (hm.nadd (P.const X 1))).nmul (P.const X 2)).nmul
    (((P.const X 4).nmul hm).nadd (P.const X 15)))
  have hTail := ((P.const X 2).nmul hp3).nmul (((P.const X 2).nmul hm).nadd (P.const X 13))
  have hNS := hDP.nadd hTail
  exact ((hNS.nmul hL).nadd hTail).congr fun i => by
    unfold ctrlMemCap seriesMemLen seriesNzBase seriesNumSlots seriesOffDP seriesOffRow seriesOffAxis
    rfl

/-- Clamped integer-register assignment `ireg[r] := min (val c) (ctrlMemCap c)`. -/
def setIRegCap (r : ℕ) (val : Ctrl → ℕ) (c : Ctrl) : Ctrl :=
  setIReg c r (min (val c) (ctrlMemCap c))

/-- Two-array `StackVM` state: `(ctrl, aosRows, mem)` where `aosRows` has `L = K + 1` rows of
`numSlots = 24` `RingElem`s and `mem` is a flat array of `Mlen` `RingElem`s (width `≤ D_R` each). -/
abbrev MemState := Ctrl × List Row × List RingElem

/-- Canonical validity invariant for a two-array `(ctrl, aosRows, mem)` state. -/
def ValidMemState (ctx : RingCtx) (L B Mlen : ℕ) (st : MemState) : Prop :=
  ValidState ctx L B st.1 st.2.1 ∧ st.2.2.length = Mlen ∧ (∀ e ∈ st.2.2, ValidElem ctx e) ∧
  seriesMemLen (getIReg st.1 5) L (getIReg st.1 9) ≤ B

/-- Bit-width upper bound on `arrayBits (mem.map encode)` for `mem.length = Mlen`. -/
def memWidthBound (ctx : RingCtx) (Mlen : ℕ) : ℕ :=
  Mlen * (2 * elemWidthBound ctx + 1) + 1

lemma arrayBits_mem_length_le {ctx : RingCtx} {Mlen : ℕ} {mem : List RingElem}
    (hlen : mem.length = Mlen) (hval : ∀ e ∈ mem, ValidElem ctx e) :
    (arrayBits (mem.map encode)).length ≤ memWidthBound ctx Mlen := by
  have h := arrayBits_length_le (ts := mem.map encode) (D := elemWidthBound ctx) fun t ht => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    exact width_encode_ringElem_le (hval e he)
  rw [List.length_map, hlen] at h
  exact h

/-- `ValidMemState`-preservation predicate for a two-array state transformer. -/
def MemValidPres (F : MemState → MemState) : Prop :=
  ∀ ctx L B Mlen st, ValidMemState ctx L B Mlen st → ValidMemState ctx L B Mlen (F st)

/-- Compositional space-bounded `StackVM.Machine` realization over `(ctrl, aosRows, mem)` with
time `≤ C * (Mlen + L + 1)^dM * (L + 1)^dL * D_unit^k` and space
`≤ arrayWidthBound ctx L + memWidthBound ctx Mlen + max s.length u.length + C * D_unit^k`
(STRICTLY LINEAR in BOTH `Mlen` and `L = K + 1`!). -/
def MemRealizes (F : MemState → MemState) (dM dL : ℕ) : Prop :=
  ∃ M : StackVM.Machine, ∃ C k : ℕ,
    ∀ (ctx : RingCtx) (L B Mlen : ℕ) (st : MemState) (s u : Word),
      ValidMemState ctx L B Mlen st →
      SpaceRuns M
        (io ((encode st.1).bits ++ (arrayBits (st.2.1.map encode) ++
              (arrayBits (st.2.2.map encode) ++ s))) u)
        (io ((encode (F st).1).bits ++ (arrayBits ((F st).2.1.map encode) ++
              (arrayBits ((F st).2.2.map encode) ++ s))) u)
        (C * (Mlen + L + 1) ^ dM * (L + 1) ^ dL * D_unit ctx B ^ k)
        (arrayWidthBound ctx L + memWidthBound ctx Mlen + max s.length u.length +
          C * D_unit ctx B ^ k)

/-- Lift an AoS operation `F : Ctrl × List Row → Ctrl × List Row` to `(ctrl, aosRows, mem)`. -/
def liftAoS (F : Ctrl × List Row → Ctrl × List Row) (st : MemState) : MemState :=
  let res := F (st.1, st.2.1)
  (res.1, res.2, st.2.2)

lemma MemValidPres.ofAoS {F : Ctrl × List Row → Ctrl × List Row} (hp : ValidPres F)
    (h59 : ∀ ctx L B c rs, ValidState ctx L B c rs →
      getIReg (F (c, rs)).1 5 = getIReg c 5 ∧ getIReg (F (c, rs)).1 9 = getIReg c 9) :
    MemValidPres (liftAoS F) := fun ctx L B _Mlen st hv => by
  obtain ⟨h5, h9⟩ := h59 ctx L B st.1 st.2.1 hv.1
  exact ⟨hp ctx L B st.1 st.2.1 hv.1, hv.2.1, hv.2.2.1, by simp [liftAoS, h5, h9, hv.2.2.2]⟩

lemma MemRealizes.ofAoS {F : Ctrl × List Row → Ctrl × List Row} {d : ℕ} (hF : Realizes F d) :
    MemRealizes (liftAoS F) 0 d := by
  obtain ⟨M, C, k, hM⟩ := hF
  refine ⟨M, C, k, fun ctx L B Mlen st s u hv => ?_⟩
  have hrun := hM ctx L B st.1 st.2.1 (arrayBits (st.2.2.map encode) ++ s) u hv.1
  have hmem := arrayBits_mem_length_le hv.2.1 hv.2.2.1
  refine hrun.mono (by simp) ?_
  dsimp only
  rw [List.length_append]
  omega

lemma MemRealizes.mono {F : MemState → MemState} {dM dL dM' dL' : ℕ}
    (hF : MemRealizes F dM dL) (hM : dM ≤ dM') (hL : dL ≤ dL') :
    MemRealizes F dM' dL' := by
  obtain ⟨M, C, k, hrun⟩ := hF
  refine ⟨M, C, k, fun ctx L B Mlen st s u hv => (hrun ctx L B Mlen st s u hv).mono ?_ le_rfl⟩
  have h1 := Nat.pow_le_pow_right (Nat.succ_pos (Mlen + L)) hM
  have h2 := Nat.pow_le_pow_right (Nat.succ_pos L) hL
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left C h1) h2)

lemma MemValidPres.seq {F₁ F₂ : MemState → MemState}
    (h₁ : MemValidPres F₁) (h₂ : MemValidPres F₂) : MemValidPres (F₂ ∘ F₁) :=
  fun ctx L B Mlen st hv => h₂ ctx L B Mlen (F₁ st) (h₁ ctx L B Mlen st hv)

lemma MemValidPres.id : MemValidPres (fun st : MemState => st) :=
  fun _ _ _ _ _ hv => hv

lemma MemRealizes.ofCtrl {f : Ctrl → Ctrl} (hf : P (fun c : Ctrl => encode c) f) :
    MemRealizes (fun st => (f st.1, st.2.1, st.2.2)) 0 0 := by
  obtain ⟨M, C, k, hM⟩ := Realizes.of_ctrl hf
  refine ⟨M, C, k, fun ctx L B Mlen st s u hv => ?_⟩
  have hrun := hM ctx L B st.1 st.2.1 (arrayBits (st.2.2.map encode) ++ s) u hv.1
  have hmem := arrayBits_mem_length_le hv.2.1 hv.2.2.1
  refine hrun.mono (by simp) ?_
  dsimp only
  rw [List.length_append]
  omega

lemma MemRealizes.id : MemRealizes (fun st : MemState => st) 0 0 :=
  MemRealizes.ofCtrl (f := fun c : Ctrl => c) P_self

lemma MemRealizes.seq {F₁ F₂ : MemState → MemState} {dM₁ dL₁ dM₂ dL₂ : ℕ}
    (h₁ : MemRealizes F₁ dM₁ dL₁) (hp₁ : MemValidPres F₁) (h₂ : MemRealizes F₂ dM₂ dL₂) :
    MemRealizes (F₂ ∘ F₁) (max dM₁ dM₂) (max dL₁ dL₂) := by
  obtain ⟨M₁, C₁, k₁, hM₁⟩ := h₁.mono (le_max_left dM₁ dM₂) (le_max_left dL₁ dL₂)
  obtain ⟨M₂, C₂, k₂, hM₂⟩ := h₂.mono (le_max_right dM₁ dM₂) (le_max_right dL₁ dL₂)
  refine ⟨M₁.seq M₂, C₁ + C₂, max k₁ k₂, fun ctx L B Mlen st s u hv => ?_⟩
  have hD : 1 ≤ D_unit ctx B := by have := D_unit_ge_two ctx B; omega
  have hk₁ : D_unit ctx B ^ k₁ ≤ D_unit ctx B ^ max k₁ k₂ :=
    Nat.pow_le_pow_right hD (le_max_left k₁ k₂)
  have hk₂ : D_unit ctx B ^ k₂ ≤ D_unit ctx B ^ max k₁ k₂ :=
    Nat.pow_le_pow_right hD (le_max_right k₁ k₂)
  have hr1 := hM₁ ctx L B Mlen st s u hv
  have hr2 := hM₂ ctx L B Mlen (F₁ st) s u (hp₁ ctx L B Mlen st hv)
  refine (seq_space hr1 hr2).mono ?_ ?_
  · have h1 : C₁ * (Mlen + L + 1) ^ max dM₁ dM₂ * (L + 1) ^ max dL₁ dL₂ * D_unit ctx B ^ k₁ ≤
        C₁ * (Mlen + L + 1) ^ max dM₁ dM₂ * (L + 1) ^ max dL₁ dL₂ * D_unit ctx B ^ max k₁ k₂ :=
      Nat.mul_le_mul_left _ hk₁
    have h2 : C₂ * (Mlen + L + 1) ^ max dM₁ dM₂ * (L + 1) ^ max dL₁ dL₂ * D_unit ctx B ^ k₂ ≤
        C₂ * (Mlen + L + 1) ^ max dM₁ dM₂ * (L + 1) ^ max dL₁ dL₂ * D_unit ctx B ^ max k₁ k₂ :=
      Nat.mul_le_mul_left _ hk₂
    have hadd : (C₁ + C₂) * (Mlen + L + 1) ^ max dM₁ dM₂ * (L + 1) ^ max dL₁ dL₂ *
          D_unit ctx B ^ max k₁ k₂ =
        C₁ * (Mlen + L + 1) ^ max dM₁ dM₂ * (L + 1) ^ max dL₁ dL₂ * D_unit ctx B ^ max k₁ k₂ +
        C₂ * (Mlen + L + 1) ^ max dM₁ dM₂ * (L + 1) ^ max dL₁ dL₂ * D_unit ctx B ^ max k₁ k₂ := by ring
    omega
  · have h1 : C₁ * D_unit ctx B ^ k₁ ≤ (C₁ + C₂) * D_unit ctx B ^ max k₁ k₂ :=
      Nat.mul_le_mul (Nat.le_add_right _ _) hk₁
    have h2 : C₂ * D_unit ctx B ^ k₂ ≤ (C₁ + C₂) * D_unit ctx B ^ max k₁ k₂ :=
      Nat.mul_le_mul (Nat.le_add_left _ _) hk₂
    omega

lemma MemRealizes.compR {F₁ F₂ : MemState → MemState} {dM₁ dL₁ dM₂ dL₂ dM dL : ℕ}
    (h₂ : MemRealizes F₂ dM₂ dL₂) (h₁ : MemRealizes F₁ dM₁ dL₁) (hp₁ : MemValidPres F₁)
    (hM₁ : dM₁ ≤ dM) (hM₂ : dM₂ ≤ dM) (hL₁ : dL₁ ≤ dL) (hL₂ : dL₂ ≤ dL) :
    MemRealizes (F₂ ∘ F₁) dM dL :=
  (h₁.seq hp₁ h₂).mono (max_le hM₁ hM₂) (max_le hL₁ hL₂)

lemma memValidPres_setIRegCap {r : ℕ} (hr4 : r ≠ 4) (hr5 : r ≠ 5) (hr9 : r ≠ 9)
    (val : Ctrl → ℕ) :
    MemValidPres (fun st => (setIRegCap r val st.1, st.2.1, st.2.2)) := by
  intro ctx L B Mlen st hv
  have h4 : getIReg st.1 4 = L := hv.1.1.2.2.2.2.2.1
  have hcap : ctrlMemCap st.1 ≤ B := by
    unfold ctrlMemCap; rw [h4]; exact hv.2.2.2
  have hvc : ValidCtrl ctx L B (setIRegCap r val st.1) :=
    validCtrl_setIReg hv.1.1 hr4 ((Nat.min_le_right _ _).trans hcap)
  have h5 : getIReg (setIRegCap r val st.1) 5 = getIReg st.1 5 :=
    getIReg_setIReg_ne (by rw [hv.1.1.2.2.2.1]; unfold numIRegs; omega) hr5.symm
  have h9 : getIReg (setIRegCap r val st.1) 9 = getIReg st.1 9 :=
    getIReg_setIReg_ne (by rw [hv.1.1.2.2.2.1]; unfold numIRegs; omega) hr9.symm
  exact ⟨⟨hvc, hv.1.2⟩, hv.2.1, hv.2.2.1, by simp [h5, h9, hv.2.2.2]⟩

lemma memRealizes_setIRegCap (r : ℕ) {val : Ctrl → ℕ} (hval : P (fun c : Ctrl => encode c) val) :
    MemRealizes (fun st => (setIRegCap r val st.1, st.2.1, st.2.2)) 0 0 :=
  MemRealizes.ofCtrl (P_setIReg P_self r
    ((hval.nle (P_ctrlMemCap P_self)).ite hval (P_ctrlMemCap P_self)) |>.congr fun c => by
      simp only [setIRegCap]
      by_cases h : val c ≤ ctrlMemCap c
      · simp [h]
      · simp [h, Nat.min_eq_right (le_of_not_ge h)])

lemma MemValidPres.ctrlIf (cond : Ctrl → Bool) {F_T F_F : MemState → MemState}
    (hT : MemValidPres F_T) (hF : MemValidPres F_F) :
    MemValidPres (fun st => if cond st.1 then F_T st else F_F st) := by
  intro ctx L B Mlen st hv
  by_cases hc : cond st.1 = true
  · simpa [hc] using hT ctx L B Mlen st hv
  · simpa [hc] using hF ctx L B Mlen st hv

lemma MemRealizes.ctrlIf {cond : Ctrl → Bool} (hcond : P (fun c : Ctrl => encode c) cond)
    {F_T F_F : MemState → MemState} {dM dL : ℕ}
    (hT : MemRealizes F_T dM dL) (hF : MemRealizes F_F dM dL) :
    MemRealizes (fun st => if cond st.1 then F_T st else F_F st) dM dL := by
  have hpair : P (fun c : Ctrl => encode c) (fun c => (cond c, c)) := hcond.pair P_self
  obtain ⟨M_c, k_c, hM_c⟩ := P_spaceRuns_tight hpair
  obtain ⟨M_T, C_T, k_T, hM_T⟩ := hT
  obtain ⟨M_F, C_F, k_F, hM_F⟩ := hF
  let k := max (k_c + 1) (max k_T k_F)
  let C := C_T + C_F + 20
  refine ⟨ArrayScanVM.ctrlIf M_c M_T M_F, C, k, fun ctx L B Mlen st s u hv => ?_⟩
  have hD : 2 ≤ D_unit ctx B := D_unit_ge_two ctx B
  have hML : 1 ≤ (Mlen + L + 1) ^ dM * (L + 1) ^ dL :=
    Nat.mul_pos (Nat.one_le_pow _ _ (Nat.succ_pos _)) (Nat.one_le_pow _ _ (Nat.succ_pos _))
  have hcw : (encode st.1).width + 2 ≤ D_unit ctx B := by
    have := width_encode_ctrl_le hv.1.1; unfold D_unit; omega
  have hrs := arrayBits_rows_length_le hv.1.2.1 hv.1.2.2
  have hmem := arrayBits_mem_length_le hv.2.1 hv.2.2.1
  have hkc : k_c ≤ k := (Nat.le_succ k_c).trans (le_max_left _ _)
  have hkT : k_T ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have hkF : k_F ≤ k := (le_max_right _ _).trans (le_max_right _ _)
  have hD_k : D_unit ctx B ≤ D_unit ctx B ^ k := Nat.le_self_pow (by omega) (D_unit ctx B)
  have hpow_c : ((encode st.1).width + 2) ^ k_c ≤ D_unit ctx B ^ k :=
    (Nat.pow_le_pow_left hcw k_c).trans (Nat.pow_le_pow_right (by omega) hkc)
  let rest := arrayBits (st.2.1.map encode) ++ (arrayBits (st.2.2.map encode) ++ s)
  let W_base := arrayWidthBound ctx L + memWidthBound ctx Mlen + max s.length u.length +
    (C_T + C_F + 10) * D_unit ctx B ^ k
  have hrun_c : SpaceRuns M_c (io ((encode st.1).bits ++ rest) u)
      (io ((encode (cond st.1, st.1)).bits ++ rest) u) (D_unit ctx B ^ k) W_base := by
    refine (hM_c st.1 rest u).mono hpow_c ?_
    dsimp only [rest, W_base]
    rw [List.length_append, List.length_append]
    have h10 : 4 * D_unit ctx B ^ k ≤ (C_T + C_F + 10) * D_unit ctx B ^ k :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  by_cases hct : cond st.1 = true
  · simp only [hct, ↓reduceIte]
    have hrun_T : SpaceRuns M_T (io ((encode st.1).bits ++ rest) u)
        (io ((encode (F_T st).1).bits ++ (arrayBits ((F_T st).2.1.map encode) ++
          (arrayBits ((F_T st).2.2.map encode) ++ s))) u)
        (C_T * (Mlen + L + 1) ^ dM * (L + 1) ^ dL * D_unit ctx B ^ k) W_base := by
      refine (hM_T ctx L B Mlen st s u hv).mono
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hkT)) ?_
      have := Nat.mul_le_mul (show C_T ≤ C_T + C_F + 10 by omega)
        (Nat.pow_le_pow_right (by omega : 1 ≤ D_unit ctx B) hkT)
      dsimp only [W_base]; omega
    have h := ctrlIf_true_space M_c M_T M_F cond st.1 rest u _
      (D_unit ctx B ^ k) (C_T * (Mlen + L + 1) ^ dM * (L + 1) ^ dL * D_unit ctx B ^ k) W_base
      hct hrun_c hrun_T
    refine h.mono ?_ ?_
    · dsimp only [C]
      have h1 : 1 ≤ (Mlen + L + 1) ^ dM * (L + 1) ^ dL * D_unit ctx B ^ k :=
        Nat.mul_pos hML (by nlinarith)
      have h2 : D_unit ctx B ^ k ≤ (Mlen + L + 1) ^ dM * (L + 1) ^ dL * D_unit ctx B ^ k :=
        Nat.le_mul_of_pos_left _ hML
      have hr : (C_T + C_F + 20) * (Mlen + L + 1) ^ dM * (L + 1) ^ dL * D_unit ctx B ^ k =
          (C_T + C_F + 20) * ((Mlen + L + 1) ^ dM * (L + 1) ^ dL * D_unit ctx B ^ k) := by ring
      have hr2 : C_T * (Mlen + L + 1) ^ dM * (L + 1) ^ dL * D_unit ctx B ^ k =
          C_T * ((Mlen + L + 1) ^ dM * (L + 1) ^ dL * D_unit ctx B ^ k) := by ring
      rw [hr, hr2]; nlinarith
    · dsimp only [W_base, C]; nlinarith
  · have hcf : cond st.1 = false := by cases h : cond st.1 <;> simp_all
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    have hrun_F : SpaceRuns M_F (io ((encode st.1).bits ++ rest) u)
        (io ((encode (F_F st).1).bits ++ (arrayBits ((F_F st).2.1.map encode) ++
          (arrayBits ((F_F st).2.2.map encode) ++ s))) u)
        (C_F * (Mlen + L + 1) ^ dM * (L + 1) ^ dL * D_unit ctx B ^ k) W_base := by
      refine (hM_F ctx L B Mlen st s u hv).mono
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hkF)) ?_
      have := Nat.mul_le_mul (show C_F ≤ C_T + C_F + 10 by omega)
        (Nat.pow_le_pow_right (by omega : 1 ≤ D_unit ctx B) hkF)
      dsimp only [W_base]; omega
    have h := ctrlIf_false_space M_c M_T M_F cond st.1 rest u _
      (D_unit ctx B ^ k) (C_F * (Mlen + L + 1) ^ dM * (L + 1) ^ dL * D_unit ctx B ^ k) W_base
      hcf hrun_c hrun_F
    refine h.mono ?_ ?_
    · dsimp only [C]
      have h1 : 1 ≤ (Mlen + L + 1) ^ dM * (L + 1) ^ dL * D_unit ctx B ^ k :=
        Nat.mul_pos hML (by nlinarith)
      have h2 : D_unit ctx B ^ k ≤ (Mlen + L + 1) ^ dM * (L + 1) ^ dL * D_unit ctx B ^ k :=
        Nat.le_mul_of_pos_left _ hML
      have hr : (C_T + C_F + 20) * (Mlen + L + 1) ^ dM * (L + 1) ^ dL * D_unit ctx B ^ k =
          (C_T + C_F + 20) * ((Mlen + L + 1) ^ dM * (L + 1) ^ dL * D_unit ctx B ^ k) := by ring
      have hr2 : C_F * (Mlen + L + 1) ^ dM * (L + 1) ^ dL * D_unit ctx B ^ k =
          C_F * ((Mlen + L + 1) ^ dM * (L + 1) ^ dL * D_unit ctx B ^ k) := by ring
      rw [hr, hr2]; nlinarith
    · dsimp only [W_base, C]; nlinarith

/-- Generic `ctrlWhile` loop over `(ctrl, aosRows, mem)` with arbitrary iteration count `steps st`. -/
theorem ctrlWhile_mem_bound {cond : Ctrl → Bool}
    (hcond : P (fun c : Ctrl => encode c) cond)
    {body : MemState → MemState} {dM dL : ℕ}
    (hbody : MemRealizes body dM dL) (hp : MemValidPres body)
    (steps : MemState → ℕ)
    (hgo : ∀ ctx L B Mlen st, ValidMemState ctx L B Mlen st →
      ∀ j < steps st, cond (body^[j] st).1 = true)
    (hend : ∀ ctx L B Mlen st, ValidMemState ctx L B Mlen st →
      cond (body^[steps st] st).1 = false) :
    ∃ M : StackVM.Machine, ∃ C k : ℕ,
      ∀ ctx L B Mlen st (s u : Word), ValidMemState ctx L B Mlen st →
        let stF := body^[steps st] st
        SpaceRuns M
          (io ((encode st.1).bits ++ (arrayBits (st.2.1.map encode) ++
                (arrayBits (st.2.2.map encode) ++ s))) u)
          (io ((encode stF.1).bits ++ (arrayBits (stF.2.1.map encode) ++
                (arrayBits (stF.2.2.map encode) ++ s))) u)
          (C * (steps st + 1) * (Mlen + L + 1) ^ dM * (L + 1) ^ dL * D_unit ctx B ^ k)
          (arrayWidthBound ctx L + memWidthBound ctx Mlen + max s.length u.length +
            C * D_unit ctx B ^ k) := by
  have hpair : P (fun c : Ctrl => encode c) (fun c => (cond c, c)) := hcond.pair P_self
  obtain ⟨M_c, k_c, hM_c⟩ := P_spaceRuns_tight hpair
  obtain ⟨M_b, C_b, k_b, hM_b⟩ := hbody
  let k := max (k_c + 1) k_b
  let C := C_b + 30
  refine ⟨ArrayScanVM.ctrlWhile M_c M_b, C, k, fun ctx L B Mlen st s u hv => ?_⟩
  have hD : 2 ≤ D_unit ctx B := D_unit_ge_two ctx B
  have hML : 1 ≤ (Mlen + L + 1) ^ dM * (L + 1) ^ dL :=
    Nat.mul_pos (Nat.one_le_pow _ _ (Nat.succ_pos _)) (Nat.one_le_pow _ _ (Nat.succ_pos _))
  have hkc : k_c ≤ k := (Nat.le_succ k_c).trans (le_max_left _ _)
  have hkb : k_b ≤ k := le_max_right _ _
  have hD_k : D_unit ctx B ≤ D_unit ctx B ^ k := Nat.le_self_pow (by omega) (D_unit ctx B)
  have hv_iter : ∀ j, ValidMemState ctx L B Mlen (body^[j] st) := fun j => by
    induction j with
    | zero => exact hv
    | succ j ih => rw [Function.iterate_succ_apply']; exact hp ctx L B Mlen _ ih
  let cs : ℕ → Ctrl := fun j => (body^[j] st).1
  let rests : ℕ → Word := fun j =>
    arrayBits ((body^[j] st).2.1.map encode) ++ (arrayBits ((body^[j] st).2.2.map encode) ++ s)
  let T_c := D_unit ctx B ^ k
  let T_b := C_b * (Mlen + L + 1) ^ dM * (L + 1) ^ dL * D_unit ctx B ^ k
  let W_base := arrayWidthBound ctx L + memWidthBound ctx Mlen + max s.length u.length +
    (C_b + 20) * D_unit ctx B ^ k
  have hrun := ctrlWhile_space M_c M_b cond cs rests u (steps st) T_c T_b W_base
    (hgo ctx L B Mlen st hv) (hend ctx L B Mlen st hv)
    (fun j _ => by
      have hvj := hv_iter j
      have hcw : (encode (cs j)).width + 2 ≤ D_unit ctx B := by
        dsimp only [cs]; have := width_encode_ctrl_le hvj.1.1; unfold D_unit; omega
      have hpow_c : ((encode (cs j)).width + 2) ^ k_c ≤ D_unit ctx B ^ k :=
        (Nat.pow_le_pow_left hcw k_c).trans (Nat.pow_le_pow_right (by omega) hkc)
      have hrs := arrayBits_rows_length_le hvj.1.2.1 hvj.1.2.2
      have hmem := arrayBits_mem_length_le hvj.2.1 hvj.2.2.1
      refine (hM_c (cs j) (rests j) u).mono hpow_c ?_
      dsimp only [rests, W_base]
      rw [List.length_append, List.length_append]
      have h20 : 4 * D_unit ctx B ^ k ≤ (C_b + 20) * D_unit ctx B ^ k :=
        Nat.mul_le_mul_right _ (by omega)
      omega)
    (fun j _ => by
      have hvj := hv_iter j
      have hnext : body (body^[j] st) = body^[j + 1] st := (Function.iterate_succ_apply' body j st).symm
      have hb := hM_b ctx L B Mlen (body^[j] st) s u hvj
      rw [hnext] at hb
      refine hb.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hkb)) ?_
      have hCb := Nat.mul_le_mul (show C_b ≤ C_b + 20 by omega)
        (Nat.pow_le_pow_right (by omega : 1 ≤ D_unit ctx B) hkb)
      dsimp only [W_base]; omega)
  refine hrun.mono ?_ ?_
  · dsimp only [T_c, T_b, C]
    set P := (Mlen + L + 1) ^ dM * (L + 1) ^ dL * D_unit ctx B ^ k
    have hP_pos : 1 ≤ P := Nat.mul_pos hML (by nlinarith)
    have hDk_le : D_unit ctx B ^ k ≤ P := Nat.le_mul_of_pos_left _ hML
    have hr1 : C_b * (Mlen + L + 1) ^ dM * (L + 1) ^ dL * D_unit ctx B ^ k = C_b * P := by
      dsimp only [P]; ring
    have hr2 : (C_b + 30) * (steps st + 1) * (Mlen + L + 1) ^ dM * (L + 1) ^ dL * D_unit ctx B ^ k =
        (C_b + 30) * (steps st + 1) * P := by dsimp only [P]; ring
    rw [hr1, hr2]
    have hstep_le : C_b * P + D_unit ctx B ^ k + 6 ≤ (C_b + 10) * P := by nlinarith
    have hmul : steps st * (C_b * P + D_unit ctx B ^ k + 6) ≤ steps st * ((C_b + 10) * P) :=
      Nat.mul_le_mul_left _ hstep_le
    nlinarith
  · dsimp only [W_base, C]; nlinarith

/-! ### `parkAoS`, `unparkAoS`, and `memScan` over `mem : List RingElem` -/

/-- Move `aosRows` onto `aux` while keeping `ctrl` on top of `main` (using `work[0]` temporarily). -/
def parkAoSMachine : StackVM.Machine :=
  (swapAuxWorkMachine 0 stash).seq (arrayRevToAux.seq (swapAuxWorkMachine 0 restore))

/-- Move `aosRows` back from `aux` onto `main` under `ctrl` (using `work[0]` temporarily). -/
def unparkAoSMachine : StackVM.Machine :=
  (swapAuxWorkMachine 0 stash).seq (arrayRevFromAux.seq (swapAuxWorkMachine 0 restore))

/-- Single linear scan of `mem : List RingElem` with accumulator `ctrl`, parking `aosRows` on `aux`. -/
def memScanMachine (stepOp : StackVM.Machine) : StackVM.Machine :=
  parkAoSMachine.seq ((arrayScan stepOp).seq unparkAoSMachine)

lemma parkAoSMachine_space (c : Ctrl) (rs : List Row) (ms u : Word)
    (ctx : RingCtx) (L B : ℕ)
    (hc : ValidCtrl ctx L B c) (hrlen : rs.length = L) (hrv : ∀ r ∈ rs, ValidRow ctx r) :
    SpaceRuns parkAoSMachine
      (io ((encode c).bits ++ (arrayBits (rs.map encode) ++ ms)) u)
      (io ((encode c).bits ++ ms) (arrayBits (rs.map encode).reverse ++ u))
      (L * (6 * rowWidthBound ctx + 6) + 12 * ctrlWidthBound ctx B + 9)
      (max (arrayWidthBound ctx L + ms.length) (arrayWidthBound ctx L + u.length) +
        20 * D_unit ctx B + 20) := by
  have hcw : (encode c).width ≤ ctrlWidthBound ctx B := width_encode_ctrl_le hc
  have hcwD : ctrlWidthBound ctx B ≤ D_unit ctx B := by unfold D_unit; omega
  have hrwD : rowWidthBound ctx ≤ D_unit ctx B := by unfold D_unit; omega
  have hrs_len : (arrayBits (rs.map encode)).length ≤ arrayWidthBound ctx L :=
    arrayBits_rows_length_le hrlen hrv
  have hr_w : ∀ t ∈ rs.map encode, t.width ≤ rowWidthBound ctx := fun t ht => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht; exact width_encode_row_le (hrv r hr)
  let wC : Fin 64 → Word := Function.update (fun _ => []) 0 (encode c).bits
  have hwwC : workWidth wC ≤ 2 * ctrlWidthBound ctx B := by
    rw [workWidth_le_iff]; intro i
    by_cases hi : i = 0
    · subst hi; simp [wC, Tree.bits_length]; omega
    · simp [wC, hi]
  let W := max (arrayWidthBound ctx L + ms.length) (arrayWidthBound ctx L + u.length) +
    20 * D_unit ctx B + 20
  have h1 : SpaceRuns (swapAuxWorkMachine 0 stash)
      (io ((encode c).bits ++ (arrayBits (rs.map encode) ++ ms)) u)
      (ioWork (arrayBits (rs.map encode) ++ ms) u wC) (6 * ctrlWidthBound ctx B + 3) W := by
    have hst := stash_space (encode c) (arrayBits (rs.map encode) ++ ms) []
    rw [List.append_nil] at hst
    have hs := workFree_stash.swapAuxWork_spaceRuns 0 hst u (fun _ => []) rfl
    refine hs.mono (by omega) ?_
    simp only [List.length_nil, List.length_append, workWidth_empty, W]
    omega
  have h2 : SpaceRuns arrayRevToAux
      (ioWork (arrayBits (rs.map encode) ++ ms) u wC)
      (ioWork ms (arrayBits (rs.map encode).reverse ++ u) wC)
      (L * (6 * rowWidthBound ctx + 6) + 3) W := by
    have hr := workFree_arrayRevToAux.spaceRuns
      (arrayRevToAux_space (rs.map encode) ms u (rowWidthBound ctx) hr_w) wC
    rw [List.length_map, hrlen] at hr
    refine hr.mono le_rfl ?_
    dsimp only [W]; omega
  have h3 : SpaceRuns (swapAuxWorkMachine 0 restore)
      (ioWork ms (arrayBits (rs.map encode).reverse ++ u) wC)
      (io ((encode c).bits ++ ms) (arrayBits (rs.map encode).reverse ++ u))
      (6 * ctrlWidthBound ctx B + 3) W := by
    have hre := restore_space (encode c) ms []
    rw [List.append_nil] at hre
    have hs := workFree_restore.swapAuxWork_spaceRuns 0 hre (arrayBits (rs.map encode).reverse ++ u) wC
      (by simp [wC])
    have hw_emp : Function.update wC 0 [] = fun _ => [] := by
      funext i; by_cases hi : i = 0 <;> simp [wC, hi]
    rw [hw_emp, ioWork_empty] at hs
    refine hs.mono (by omega) ?_
    simp only [List.length_nil, List.length_append, arrayBits_reverse_length, W]
    omega
  exact (seq_space h1 (seq_space h2 h3)).mono (by omega) (by dsimp only [W]; omega)

lemma unparkAoSMachine_space (c : Ctrl) (rs : List Row) (ms u : Word)
    (ctx : RingCtx) (L B : ℕ)
    (hc : ValidCtrl ctx L B c) (hrlen : rs.length = L) (hrv : ∀ r ∈ rs, ValidRow ctx r) :
    SpaceRuns unparkAoSMachine
      (io ((encode c).bits ++ ms) (arrayBits (rs.map encode).reverse ++ u))
      (io ((encode c).bits ++ (arrayBits (rs.map encode) ++ ms)) u)
      (L * (6 * rowWidthBound ctx + 6) + 12 * ctrlWidthBound ctx B + 9)
      (max (arrayWidthBound ctx L + ms.length) (arrayWidthBound ctx L + u.length) +
        20 * D_unit ctx B + 20) := by
  have hcw : (encode c).width ≤ ctrlWidthBound ctx B := width_encode_ctrl_le hc
  have hcwD : ctrlWidthBound ctx B ≤ D_unit ctx B := by unfold D_unit; omega
  have hrwD : rowWidthBound ctx ≤ D_unit ctx B := by unfold D_unit; omega
  have hrs_len : (arrayBits (rs.map encode)).length ≤ arrayWidthBound ctx L :=
    arrayBits_rows_length_le hrlen hrv
  have hr_w : ∀ t ∈ (rs.map encode).reverse, t.width ≤ rowWidthBound ctx := fun t ht => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ht)
    exact width_encode_row_le (hrv r hr)
  let wC : Fin 64 → Word := Function.update (fun _ => []) 0 (encode c).bits
  have hwwC : workWidth wC ≤ 2 * ctrlWidthBound ctx B := by
    rw [workWidth_le_iff]; intro i
    by_cases hi : i = 0
    · subst hi; simp [wC, Tree.bits_length]; omega
    · simp [wC, hi]
  let W := max (arrayWidthBound ctx L + ms.length) (arrayWidthBound ctx L + u.length) +
    20 * D_unit ctx B + 20
  have h1 : SpaceRuns (swapAuxWorkMachine 0 stash)
      (io ((encode c).bits ++ ms) (arrayBits (rs.map encode).reverse ++ u))
      (ioWork ms (arrayBits (rs.map encode).reverse ++ u) wC) (6 * ctrlWidthBound ctx B + 3) W := by
    have hst := stash_space (encode c) ms []
    rw [List.append_nil] at hst
    have hs := workFree_stash.swapAuxWork_spaceRuns 0 hst (arrayBits (rs.map encode).reverse ++ u)
      (fun _ => []) rfl
    refine hs.mono (by omega) ?_
    simp only [List.length_nil, List.length_append, workWidth_empty,
      arrayBits_reverse_length, W]
    omega
  have h2 : SpaceRuns arrayRevFromAux
      (ioWork ms (arrayBits (rs.map encode).reverse ++ u) wC)
      (ioWork (arrayBits (rs.map encode) ++ ms) u wC)
      (L * (6 * rowWidthBound ctx + 6) + 3) W := by
    have hr := workFree_arrayRevFromAux.spaceRuns
      (arrayRevFromAux_space (rs.map encode).reverse ms u (rowWidthBound ctx) hr_w) wC
    simp only [List.reverse_reverse, List.length_reverse, List.length_map, hrlen,
      arrayBits_reverse_length] at hr
    refine hr.mono le_rfl ?_
    dsimp only [W]; omega
  have h3 : SpaceRuns (swapAuxWorkMachine 0 restore)
      (ioWork (arrayBits (rs.map encode) ++ ms) u wC)
      (io ((encode c).bits ++ (arrayBits (rs.map encode) ++ ms)) u)
      (6 * ctrlWidthBound ctx B + 3) W := by
    have hre := restore_space (encode c) (arrayBits (rs.map encode) ++ ms) []
    rw [List.append_nil] at hre
    have hs := workFree_restore.swapAuxWork_spaceRuns 0 hre u wC (by simp [wC])
    have hw_emp : Function.update wC 0 [] = fun _ => [] := by
      funext i; by_cases hi : i = 0 <;> simp [wC, hi]
    rw [hw_emp, ioWork_empty] at hs
    refine hs.mono (by omega) ?_
    simp only [List.length_nil, List.length_append, W]
    omega
  exact (seq_space h1 (seq_space h2 h3)).mono (by omega) (by dsimp only [W]; omega)

lemma scanList_map_encode_mem (step : Ctrl × RingElem → Ctrl × RingElem)
    (c : Ctrl) (mem : List RingElem) :
    ∃ stepT : Tree × Tree → Tree × Tree,
      (∀ c' e', stepT (encode c', encode e') = (encode (step (c', e')).1, encode (step (c', e')).2)) ∧
      ∀ j ≤ mem.length,
        scanList stepT (encode c) ((mem.map encode).take j) =
          (encode (scanList step c (mem.take j)).1, (scanList step c (mem.take j)).2.map encode) := by
  classical
  let decC : Tree → Ctrl := fun t => if h : ∃ x : Ctrl, encode x = t then Classical.choose h else c
  let decE : Tree → RingElem := fun t => if h : ∃ y : RingElem, encode y = t then Classical.choose h else []
  have hdecC : ∀ x : Ctrl, decC (encode x) = x := fun x => by
    have hex : ∃ x' : Ctrl, encode x' = encode x := ⟨x, rfl⟩
    simp only [decC, dif_pos hex]
    exact FaithfulPack.inj (Classical.choose_spec hex)
  have hdecE : ∀ y : RingElem, decE (encode y) = y := fun y => by
    have hex : ∃ y' : RingElem, encode y' = encode y := ⟨y, rfl⟩
    simp only [decE, dif_pos hex]
    exact FaithfulPack.inj (Classical.choose_spec hex)
  let stepT : Tree × Tree → Tree × Tree := fun p =>
    let res := step (decC p.1, decE p.2)
    (encode res.1, encode res.2)
  have hstepT : ∀ c' e', stepT (encode c', encode e') =
      (encode (step (c', e')).1, encode (step (c', e')).2) := fun c' e' => by
    simp [stepT, hdecC, hdecE]
  refine ⟨stepT, hstepT, fun j _ => ?_⟩
  have haux : ∀ (c0 : Ctrl) (xs : List RingElem),
      scanList stepT (encode c0) (xs.map encode) =
        (encode (scanList step c0 xs).1, (scanList step c0 xs).2.map encode) := by
    intro c0 xs
    induction xs generalizing c0 with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, scanList_cons, hstepT, ih]
  rw [← List.map_take]
  exact haux c (mem.take j)

/-- Single-pass `memScan` combinator in `MemRealizes ... 1 0` (time `O((Mlen + L + 1) * D_unit^k)`,
space `arrayWidthBound ctx L + memWidthBound ctx Mlen + max s.length u.length + C * D_unit^k`). -/
theorem MemRealizes.memScan {step : Ctrl × RingElem → Ctrl × RingElem}
    (hstepP : P (fun p : Ctrl × RingElem => encode p) step)
    (hinv : ∀ ctx L B c e, ValidCtrl ctx L B c → ValidElem ctx e →
      ValidCtrl ctx L B (step (c, e)).1 ∧ ValidElem ctx (step (c, e)).2) :
    MemRealizes (fun st =>
      let res := scanList step st.1 st.2.2
      (res.1, st.2.1, res.2)) 1 0 := by
  obtain ⟨M_s, k, hM_s⟩ := P_spaceRuns_tight hstepP
  refine ⟨memScanMachine M_s, 100, k + 1, fun ctx L B Mlen st s u hv => ?_⟩
  rcases st with ⟨c, rs, mem⟩
  dsimp only [ValidMemState] at hv
  have hD : 2 ≤ D_unit ctx B := D_unit_ge_two ctx B
  have hcwD : ctrlWidthBound ctx B ≤ D_unit ctx B := by unfold D_unit; omega
  have hrwD : rowWidthBound ctx ≤ D_unit ctx B := by unfold D_unit; omega
  have hewD : elemWidthBound ctx ≤ D_unit ctx B := by
    have : elemWidthBound ctx ≤ rowWidthBound ctx := by unfold rowWidthBound numSlots; omega
    omega
  have hD_pow1 : D_unit ctx B ≤ D_unit ctx B ^ (k + 1) :=
    Nat.le_self_pow (Nat.succ_ne_zero k) (D_unit ctx B)
  have hD_powk : D_unit ctx B ^ k ≤ D_unit ctx B ^ (k + 1) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
  have hscan_val : ∀ (ms : List RingElem) (c0 : Ctrl),
      ValidCtrl ctx L B c0 → (∀ e ∈ ms, ValidElem ctx e) →
      ValidCtrl ctx L B (scanList step c0 ms).1 ∧
      ∀ e ∈ (scanList step c0 ms).2, ValidElem ctx e := by
    intro ms; induction ms with
    | nil => intro c0 hc _; exact ⟨hc, fun _ h => by simp [scanList] at h⟩
    | cons e es ih =>
      intro c0 hc hms
      obtain ⟨hc1, he1⟩ := hinv ctx L B c0 e hc (hms e List.mem_cons_self)
      obtain ⟨hcf, hmf⟩ := ih _ hc1 (fun x hx => hms x (List.mem_cons_of_mem e hx))
      refine ⟨hcf, fun x hx => ?_⟩
      simp only [scanList, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact he1
      · exact hmf x hx
  obtain ⟨stepT, hstepT, hscanT⟩ := scanList_map_encode_mem step c mem
  have hscan_full := hscanT mem.length le_rfl
  rw [← List.map_take, List.take_length] at hscan_full
  have hscan_len : (scanList step c mem).2.length = Mlen := by
    rw [scanList_length, hv.2.1]
  obtain ⟨hc_fin, hmem_fin⟩ := hscan_val mem c hv.1.1 hv.2.2.1
  have hrs_len : (arrayBits (rs.map encode)).length ≤ arrayWidthBound ctx L :=
    arrayBits_rows_length_le hv.1.2.1 hv.1.2.2
  have hmem_in : (arrayBits (mem.map encode)).length ≤ memWidthBound ctx Mlen :=
    arrayBits_mem_length_le hv.2.1 hv.2.2.1
  have hmem_out : (arrayBits ((scanList step c mem).2.map encode)).length ≤ memWidthBound ctx Mlen :=
    arrayBits_mem_length_le hscan_len hmem_fin
  let u_park := arrayBits (rs.map encode).reverse ++ u
  have hu_park_len : u_park.length ≤ arrayWidthBound ctx L + u.length := by
    dsimp only [u_park]; rw [List.length_append, arrayBits_reverse_length]; omega
  let W_all := arrayWidthBound ctx L + memWidthBound ctx Mlen + max s.length u.length +
    100 * D_unit ctx B ^ (k + 1)
  have hp1 : SpaceRuns parkAoSMachine
      (io ((encode c).bits ++ (arrayBits (rs.map encode) ++ (arrayBits (mem.map encode) ++ s))) u)
      (io ((encode c).bits ++ (arrayBits (mem.map encode) ++ s)) u_park)
      (L * (6 * rowWidthBound ctx + 6) + 12 * ctrlWidthBound ctx B + 9) W_all := by
    refine (parkAoSMachine_space c rs (arrayBits (mem.map encode) ++ s) u ctx L B
      hv.1.1 hv.1.2.1 hv.1.2.2).mono le_rfl ?_
    rw [List.length_append]; dsimp only [W_all]; omega
  have hD_acc : ∀ j ≤ (mem.map encode).length,
      (scanList stepT (encode c) ((mem.map encode).take j)).1.width ≤ ctrlWidthBound ctx B := by
    intro j hj
    rw [List.length_map] at hj
    rw [hscanT j hj]
    exact width_encode_ctrl_le (hscan_val (mem.take j) c hv.1.1
      (fun e he => hv.2.2.1 e (List.mem_of_mem_take he))).1
  have hD_out : ∀ t ∈ (scanList stepT (encode c) (mem.map encode)).2,
      t.width ≤ elemWidthBound ctx := by
    intro t ht
    rw [hscan_full] at ht
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    exact width_encode_ringElem_le (hmem_fin e he)
  let T_op := D_unit ctx B ^ k
  let W_op := arrayWidthBound ctx L + memWidthBound ctx Mlen + max s.length u.length +
    20 * D_unit ctx B ^ (k + 1)
  have hp2_raw := arrayScan_space M_s stepT (encode c) (mem.map encode) s u_park
    (ctrlWidthBound ctx B) (elemWidthBound ctx) T_op W_op hD_acc hD_out (fun j hj => by
      have hjm : j < mem.length := by simpa using hj
      have hprev_eq := hscanT j (Nat.le_of_lt hjm)
      set c_j := (scanList step c (mem.take j)).1
      set e_j := mem[j]'hjm
      have hc_j : ValidCtrl ctx L B c_j :=
        (hscan_val (mem.take j) c hv.1.1 (fun e he => hv.2.2.1 e (List.mem_of_mem_take he))).1
      have he_j : ValidElem ctx e_j := hv.2.2.1 e_j (List.getElem_mem hjm)
      have hget : (mem.map encode)[j]'hj = encode e_j := by simp [e_j]
      have hw_pair : (encode (c_j, e_j)).width + 2 ≤ D_unit ctx B := by
        change (encode c_j).width + (encode e_j).width + 1 + 2 ≤ D_unit ctx B
        have h1 := width_encode_ctrl_le hc_j
        have h2 := width_encode_ringElem_le he_j
        have h3 : elemWidthBound ctx ≤ rowWidthBound ctx := by unfold rowWidthBound numSlots; omega
        unfold D_unit; omega
      have hrun := hM_s (c_j, e_j)
        (arrayBits ((mem.map encode).drop (j + 1)) ++ s)
        (arrayBits ((scanList step c (mem.take j)).2.map encode).reverse ++ u_park)
      dsimp only
      rw [hprev_eq, hget, hstepT]
      refine hrun.mono (Nat.pow_le_pow_left hw_pair k) ?_
      have hdrop_len : (arrayBits ((mem.map encode).drop (j + 1))).length ≤ memWidthBound ctx Mlen := by
        have hlen := congrArg List.length
          (arrayPrefix_append_arrayBits ((mem.map encode).take (j + 1)) ((mem.map encode).drop (j + 1)))
        rw [List.take_append_drop, List.length_append] at hlen
        omega
      have hout_len : (arrayBits ((scanList step c (mem.take j)).2.map encode).reverse).length ≤
          memWidthBound ctx Mlen := by
        have h1 := scanList_prefix_length_le stepT (encode c) (mem.map encode) j
        rw [hprev_eq, hscan_full] at h1
        exact h1.trans hmem_out
      have hpow_le : ((encode (c_j, e_j)).width + 2) ^ k ≤ D_unit ctx B ^ (k + 1) :=
        (Nat.pow_le_pow_left hw_pair k).trans hD_powk
      rw [List.length_append, List.length_append]
      dsimp only [W_op]; omega)
  rw [hscan_full, List.length_map, hv.2.1] at hp2_raw
  have hp2 : SpaceRuns (arrayScan M_s)
      (io ((encode c).bits ++ (arrayBits (mem.map encode) ++ s)) u_park)
      (io ((encode (scanList step c mem).1).bits ++
            (arrayBits ((scanList step c mem).2.map encode) ++ s)) u_park)
      (Mlen * (T_op + 24 * ctrlWidthBound ctx B + 12 * elemWidthBound ctx + 26) +
        36 * ctrlWidthBound ctx B + 24) W_all := by
    refine hp2_raw.mono le_rfl ?_
    dsimp only [W_op, W_all]; omega
  have hp3 : SpaceRuns unparkAoSMachine
      (io ((encode (scanList step c mem).1).bits ++
            (arrayBits ((scanList step c mem).2.map encode) ++ s)) u_park)
      (io ((encode (scanList step c mem).1).bits ++
            (arrayBits (rs.map encode) ++ (arrayBits ((scanList step c mem).2.map encode) ++ s))) u)
      (L * (6 * rowWidthBound ctx + 6) + 12 * ctrlWidthBound ctx B + 9) W_all := by
    refine (unparkAoSMachine_space (scanList step c mem).1 rs
      (arrayBits ((scanList step c mem).2.map encode) ++ s) u ctx L B
      hc_fin hv.1.2.1 hv.1.2.2).mono le_rfl ?_
    rw [List.length_append]; dsimp only [W_all]; omega
  have hseq := seq_space hp1 (seq_space hp2 hp3)
  refine hseq.mono ?_ (by simp [W_all])
  simp only [pow_one, pow_zero, mul_one]
  have h1 : T_op + 24 * ctrlWidthBound ctx B + 12 * elemWidthBound ctx + 26 ≤
      60 * D_unit ctx B ^ (k + 1) := by dsimp only [T_op]; nlinarith
  have h2 : 6 * rowWidthBound ctx + 6 ≤ 10 * D_unit ctx B ^ (k + 1) := by nlinarith
  have h3 : 60 * ctrlWidthBound ctx B + 42 ≤ 90 * D_unit ctx B ^ (k + 1) := by nlinarith
  have hM1 : Mlen * (T_op + 24 * ctrlWidthBound ctx B + 12 * elemWidthBound ctx + 26) ≤
      Mlen * (60 * D_unit ctx B ^ (k + 1)) := Nat.mul_le_mul_left Mlen h1
  have hL1 : L * (6 * rowWidthBound ctx + 6) ≤ L * (10 * D_unit ctx B ^ (k + 1)) :=
    Nat.mul_le_mul_left L h2
  nlinarith

/-! ### 6B. `memReadToSReg`, `memWriteFromSReg`, `loadSeries`, `storeSeries`, `loadPair`, `storePair`, and AoS `BddPair` Ops -/

/-- Step function for reading `mem[ireg[3]]` into `sreg[0]` using `ireg[0]` (index) and
`ireg[1]` (`done` flag ∈ `{0, 1}`). Unconditionally preserves `ValidCtrl ctx L B` for all `L, B`. -/
def memReadStep (p : Ctrl × RingElem) : Ctrl × RingElem :=
  let (c, e) := p
  let idx := getIReg c 0
  let dn := getIReg c 1
  let tgt := getIReg c 3
  let hit := decide (idx = tgt) && decide (dn = 0)
  let c1 := if hit then setSReg c 0 e else c
  let idxNext := if idx < tgt then idx + 1 else idx
  let oneL := if 0 < getIReg c 4 then 1 else 0
  let dnNext := if hit then oneL else dn
  (setIReg (setIReg c1 0 idxNext) 1 dnNext, e)

/-- Step function for writing `sreg[0]` into `mem[ireg[3]]` using `ireg[0]` (index) and
`ireg[1]` (`done` flag ∈ `{0, 1}`). Unconditionally preserves `ValidCtrl ctx L B` for all `L, B`. -/
def memWriteStep (p : Ctrl × RingElem) : Ctrl × RingElem :=
  let (c, e) := p
  let idx := getIReg c 0
  let dn := getIReg c 1
  let tgt := getIReg c 3
  let hit := decide (idx = tgt) && decide (dn = 0)
  let e' := if hit then getSReg c 0 else e
  let idxNext := if idx < tgt then idx + 1 else idx
  let oneL := if 0 < getIReg c 4 then 1 else 0
  let dnNext := if hit then oneL else dn
  (setIReg (setIReg c 0 idxNext) 1 dnNext, e')

lemma P_memReadStep : P (fun p : Ctrl × RingElem => encode p) memReadStep := by
  have hc : P (fun p : Ctrl × RingElem => encode p) (fun p => p.1) := P_self.fst
  have he : P (fun p : Ctrl × RingElem => encode p) (fun p => p.2) := P_self.snd
  have hidx := P_getIReg hc 0
  have hdn := P_getIReg hc 1
  have htgt := P_getIReg hc 3
  have hL := P_getIReg hc 4
  have hhit := (hidx.eq htgt).band (hdn.eq (P.const _ 0))
  have hc1 := (hhit.eq (P.const _ true)).ite (P_setSReg hc 0 he) hc
  have hidxN := (hidx.nlt htgt).ite (hidx.nadd (P.const _ 1)) hidx
  have honeL := ((P.const _ 0).nlt hL).ite (P.const _ 1) (P.const _ 0)
  have hdnN := (hhit.eq (P.const _ true)).ite honeL hdn
  exact ((P_setIReg (P_setIReg hc1 0 hidxN) 1 hdnN).pair he).congr fun ⟨c, e⟩ => by
    unfold memReadStep; simp

lemma P_memWriteStep : P (fun p : Ctrl × RingElem => encode p) memWriteStep := by
  have hc : P (fun p : Ctrl × RingElem => encode p) (fun p => p.1) := P_self.fst
  have he : P (fun p : Ctrl × RingElem => encode p) (fun p => p.2) := P_self.snd
  have hidx := P_getIReg hc 0
  have hdn := P_getIReg hc 1
  have htgt := P_getIReg hc 3
  have hL := P_getIReg hc 4
  have hhit := (hidx.eq htgt).band (hdn.eq (P.const _ 0))
  have he' := (hhit.eq (P.const _ true)).ite (P_getSReg hc 0) he
  have hidxN := (hidx.nlt htgt).ite (hidx.nadd (P.const _ 1)) hidx
  have honeL := ((P.const _ 0).nlt hL).ite (P.const _ 1) (P.const _ 0)
  have hdnN := (hhit.eq (P.const _ true)).ite honeL hdn
  exact ((P_setIReg (P_setIReg hc 0 hidxN) 1 hdnN).pair he').congr fun ⟨c, e⟩ => by
    unfold memWriteStep; simp

lemma getIReg_le_ctrl {ctx : RingCtx} {L B : ℕ} {c : Ctrl} (hc : ValidCtrl ctx L B c) (k : ℕ) :
    getIReg c k ≤ B := by
  unfold getIReg
  by_cases hk : k < c.2.1.length
  · rw [List.getD_eq_getElem _ _ hk]; exact hc.2.2.2.2.1 _ (List.getElem_mem hk)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]; exact Nat.zero_le B

lemma getIReg_set_eq {c : Ctrl} {k v : ℕ} (hlen : c.2.1.length = numIRegs) (hk : k < numIRegs) :
    getIReg (setIReg c k v) k = v := getIReg_setIReg_same (by rw [hlen]; exact hk)

lemma getIReg_set_ne {c : Ctrl} {k k' v : ℕ} (hlen : c.2.1.length = numIRegs)
    (hk' : k' < numIRegs) (hne : k' ≠ k) :
    getIReg (setIReg c k v) k' = getIReg c k' := getIReg_setIReg_ne (by rw [hlen]; exact hk') hne

lemma getSReg_set_eq {c : Ctrl} {k : ℕ} {v : RingElem} (hlen : c.2.2.length = numSRegs)
    (hk : k < numSRegs) :
    getSReg (setSReg c k v) k = v := getSReg_setSReg_same (by rw [hlen]; exact hk)

lemma getSReg_set_ne {c : Ctrl} {k k' : ℕ} {v : RingElem} (hlen : c.2.2.length = numSRegs)
    (hk' : k' < numSRegs) (hne : k' ≠ k) :
    getSReg (setSReg c k v) k' = getSReg c k' := getSReg_setSReg_ne (by rw [hlen]; exact hk') hne

lemma memReadStep_valid (ctx : RingCtx) (L B : ℕ) (c : Ctrl) (e : RingElem)
    (hc : ValidCtrl ctx L B c) (he : ValidElem ctx e) :
    ValidCtrl ctx L B (memReadStep (c, e)).1 ∧ ValidElem ctx (memReadStep (c, e)).2 := by
  unfold memReadStep; dsimp only
  have hidx_le : getIReg c 0 ≤ B := getIReg_le_ctrl hc 0
  have hdn_le : getIReg c 1 ≤ B := getIReg_le_ctrl hc 1
  have htgt_le : getIReg c 3 ≤ B := getIReg_le_ctrl hc 3
  have hL_eq : getIReg c 4 = L := hc.2.2.2.2.2.1
  have hc1 : ValidCtrl ctx L B (if (decide (getIReg c 0 = getIReg c 3) && decide (getIReg c 1 = 0)) = true
      then setSReg c 0 e else c) := by
    split_ifs
    · exact validCtrl_setSReg hc he
    · exact hc
  have hidxN : (if getIReg c 0 < getIReg c 3 then getIReg c 0 + 1 else getIReg c 0) ≤ B := by
    split_ifs <;> omega
  have hdnN : (if (decide (getIReg c 0 = getIReg c 3) && decide (getIReg c 1 = 0)) = true
      then (if 0 < getIReg c 4 then 1 else 0) else getIReg c 1) ≤ B := by
    have hLB : L ≤ B := hc.2.2.1
    split_ifs <;> omega
  exact ⟨validCtrl_setIReg (validCtrl_setIReg hc1 (by decide) hidxN) (by decide) hdnN, he⟩

lemma memWriteStep_valid (ctx : RingCtx) (L B : ℕ) (c : Ctrl) (e : RingElem)
    (hc : ValidCtrl ctx L B c) (he : ValidElem ctx e) :
    ValidCtrl ctx L B (memWriteStep (c, e)).1 ∧ ValidElem ctx (memWriteStep (c, e)).2 := by
  unfold memWriteStep; dsimp only
  have hidx_le : getIReg c 0 ≤ B := getIReg_le_ctrl hc 0
  have hdn_le : getIReg c 1 ≤ B := getIReg_le_ctrl hc 1
  have htgt_le : getIReg c 3 ≤ B := getIReg_le_ctrl hc 3
  have hL_eq : getIReg c 4 = L := hc.2.2.2.2.2.1
  have hidxN : (if getIReg c 0 < getIReg c 3 then getIReg c 0 + 1 else getIReg c 0) ≤ B := by
    split_ifs <;> omega
  have hdnN : (if (decide (getIReg c 0 = getIReg c 3) && decide (getIReg c 1 = 0)) = true
      then (if 0 < getIReg c 4 then 1 else 0) else getIReg c 1) ≤ B := by
    have hLB : L ≤ B := hc.2.2.1
    split_ifs <;> omega
  have he' : ValidElem ctx (if (decide (getIReg c 0 = getIReg c 3) && decide (getIReg c 1 = 0)) = true
      then getSReg c 0 else e) := by
    split_ifs
    · exact getSReg_valid hc 0
    · exact he
  exact ⟨validCtrl_setIReg (validCtrl_setIReg hc (by decide) hidxN) (by decide) hdnN, he'⟩

lemma memReadStep_getIReg_ne {c : Ctrl} {e : RingElem} (hlen : c.2.1.length = numIRegs)
    {k : ℕ} (hk : k < numIRegs) (h0 : k ≠ 0) (h1 : k ≠ 1) :
    getIReg (memReadStep (c, e)).1 k = getIReg c k := by
  unfold memReadStep; dsimp only
  have hlen1 : (if (decide (getIReg c 0 = getIReg c 3) && decide (getIReg c 1 = 0)) = true
      then setSReg c 0 e else c).2.1.length = numIRegs := by
    split_ifs <;> simp [setSReg, hlen]
  have hlen2 : (setIReg (if (decide (getIReg c 0 = getIReg c 3) && decide (getIReg c 1 = 0)) = true
      then setSReg c 0 e else c) 0
      (if getIReg c 0 < getIReg c 3 then getIReg c 0 + 1 else getIReg c 0)).2.1.length = numIRegs := by
    rw [show (setIReg (if (decide (getIReg c 0 = getIReg c 3) && decide (getIReg c 1 = 0)) = true
      then setSReg c 0 e else c) 0
      (if getIReg c 0 < getIReg c 3 then getIReg c 0 + 1 else getIReg c 0)).2.1.length =
      (if (decide (getIReg c 0 = getIReg c 3) && decide (getIReg c 1 = 0)) = true
        then setSReg c 0 e else c).2.1.length by simp [setIReg]]
    exact hlen1
  rw [getIReg_set_ne hlen2 hk h1, getIReg_set_ne hlen1 hk h0]
  split_ifs <;> rfl

lemma memWriteStep_getIReg_ne {c : Ctrl} {e : RingElem} (hlen : c.2.1.length = numIRegs)
    {k : ℕ} (hk : k < numIRegs) (h0 : k ≠ 0) (h1 : k ≠ 1) :
    getIReg (memWriteStep (c, e)).1 k = getIReg c k := by
  unfold memWriteStep; dsimp only
  have hlen1 : (setIReg c 0
      (if getIReg c 0 < getIReg c 3 then getIReg c 0 + 1 else getIReg c 0)).2.1.length = numIRegs := by
    simp [setIReg, hlen]
  rw [getIReg_set_ne hlen1 hk h1, getIReg_set_ne hlen hk h0]

/-- Zero both scratch registers `ireg[0]` and `ireg[1]`. -/
def zeroIReg01Fn (c : Ctrl) : Ctrl :=
  setIReg (setIReg c 0 0) 1 0

lemma memValidPres_zeroIReg01 :
    MemValidPres (fun st => (zeroIReg01Fn st.1, st.2.1, st.2.2)) := by
  intro ctx L B Mlen st hv
  have hvc : ValidCtrl ctx L B (zeroIReg01Fn st.1) :=
    validCtrl_setIReg (validCtrl_setIReg hv.1.1 (by decide) (Nat.zero_le _)) (by decide) (Nat.zero_le _)
  have hlen := hv.1.1.2.2.2.1
  have h5 : getIReg (zeroIReg01Fn st.1) 5 = getIReg st.1 5 := by
    unfold zeroIReg01Fn
    rw [getIReg_set_ne (by simp [setIReg, hlen]) (by unfold numIRegs; omega) (by decide),
        getIReg_set_ne hlen (by unfold numIRegs; omega) (by decide)]
  have h9 : getIReg (zeroIReg01Fn st.1) 9 = getIReg st.1 9 := by
    unfold zeroIReg01Fn
    rw [getIReg_set_ne (by simp [setIReg, hlen]) (by unfold numIRegs; omega) (by decide),
        getIReg_set_ne hlen (by unfold numIRegs; omega) (by decide)]
  exact ⟨⟨hvc, hv.1.2⟩, hv.2.1, hv.2.2.1, by simp [h5, h9, hv.2.2.2]⟩

lemma memRealizes_zeroIReg01 :
    MemRealizes (fun st => (zeroIReg01Fn st.1, st.2.1, st.2.2)) 0 0 :=
  MemRealizes.ofCtrl (P_setIReg (P_setIReg P_self 0 (P.const _ 0)) 1 (P.const _ 0))

/-- Read `mem[ireg[3]]` into `sreg[0]`, preserving `aosRows`, `mem`, and all `ireg[k]` (`k ∉ {0, 1}`). -/
def memReadToSRegFn (st : MemState) : MemState :=
  let c0 := zeroIReg01Fn st.1
  let res := scanList memReadStep c0 st.2.2
  (zeroIReg01Fn res.1, st.2.1, res.2)

/-- Write `sreg[0]` into `mem[ireg[3]]`, preserving `aosRows` and all `ireg[k]` (`k ∉ {0, 1}`). -/
def memWriteFromSRegFn (st : MemState) : MemState :=
  let c0 := zeroIReg01Fn st.1
  let res := scanList memWriteStep c0 st.2.2
  (zeroIReg01Fn res.1, st.2.1, res.2)

lemma memValidPres_scanMem {step : Ctrl × RingElem → Ctrl × RingElem}
    (hinv : ∀ ctx L B c e, ValidCtrl ctx L B c → ValidElem ctx e →
      ValidCtrl ctx L B (step (c, e)).1 ∧ ValidElem ctx (step (c, e)).2)
    (h59 : ∀ c e, c.2.1.length = numIRegs →
      getIReg (step (c, e)).1 5 = getIReg c 5 ∧ getIReg (step (c, e)).1 9 = getIReg c 9) :
    MemValidPres (fun st => let res := scanList step st.1 st.2.2; (res.1, st.2.1, res.2)) := by
  intro ctx L B Mlen st hv
  rcases st with ⟨c, rs, mem⟩
  dsimp only [ValidMemState] at hv ⊢
  have haux : ∀ (ms : List RingElem) (c0 : Ctrl),
      ValidCtrl ctx L B c0 → (∀ e ∈ ms, ValidElem ctx e) →
      ValidCtrl ctx L B (scanList step c0 ms).1 ∧
      (∀ e ∈ (scanList step c0 ms).2, ValidElem ctx e) ∧
      getIReg (scanList step c0 ms).1 5 = getIReg c0 5 ∧
      getIReg (scanList step c0 ms).1 9 = getIReg c0 9 := by
    intro ms; induction ms with
    | nil => intro c0 hc _; exact ⟨hc, fun _ h => by simp [scanList] at h, rfl, rfl⟩
    | cons e es ih =>
      intro c0 hc hms
      obtain ⟨hc1, he1⟩ := hinv ctx L B c0 e hc (hms e List.mem_cons_self)
      obtain ⟨h5, h9⟩ := h59 c0 e hc.2.2.2.1
      obtain ⟨hcf, hmf, h5f, h9f⟩ := ih _ hc1 (fun x hx => hms x (List.mem_cons_of_mem e hx))
      refine ⟨hcf, fun x hx => ?_, h5f.trans h5, h9f.trans h9⟩
      simp only [scanList, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact he1
      · exact hmf x hx
  obtain ⟨hcf, hmf, h5f, h9f⟩ := haux mem c hv.1.1 hv.2.2.1
  exact ⟨⟨hcf, hv.1.2⟩, by rw [scanList_length, hv.2.1], hmf, by rw [h5f, h9f]; exact hv.2.2.2⟩

lemma memValidPres_memReadToSReg : MemValidPres memReadToSRegFn := by
  have h1 := memValidPres_zeroIReg01
  have h2 := memValidPres_scanMem memReadStep_valid (fun c e hlen =>
    ⟨memReadStep_getIReg_ne hlen (by unfold numIRegs; omega) (by decide) (by decide),
     memReadStep_getIReg_ne hlen (by unfold numIRegs; omega) (by decide) (by decide)⟩)
  exact h1.seq (h2.seq h1)

lemma memValidPres_memWriteFromSReg : MemValidPres memWriteFromSRegFn := by
  have h1 := memValidPres_zeroIReg01
  have h2 := memValidPres_scanMem memWriteStep_valid (fun c e hlen =>
    ⟨memWriteStep_getIReg_ne hlen (by unfold numIRegs; omega) (by decide) (by decide),
     memWriteStep_getIReg_ne hlen (by unfold numIRegs; omega) (by decide) (by decide)⟩)
  exact h1.seq (h2.seq h1)

lemma memRealizes_memReadToSReg : MemRealizes memReadToSRegFn 1 0 := by
  have h1 := memRealizes_zeroIReg01
  have hp1 := memValidPres_zeroIReg01
  have h2 := MemRealizes.memScan P_memReadStep memReadStep_valid
  have hp2 := memValidPres_scanMem memReadStep_valid (fun c e hlen =>
    ⟨memReadStep_getIReg_ne hlen (by unfold numIRegs; omega) (by decide) (by decide),
     memReadStep_getIReg_ne hlen (by unfold numIRegs; omega) (by decide) (by decide)⟩)
  exact (h1.seq hp1 (h2.seq hp2 h1)).mono (by decide) (by decide)

lemma memRealizes_memWriteFromSReg : MemRealizes memWriteFromSRegFn 1 0 := by
  have h1 := memRealizes_zeroIReg01
  have hp1 := memValidPres_zeroIReg01
  have h2 := MemRealizes.memScan P_memWriteStep memWriteStep_valid
  have hp2 := memValidPres_scanMem memWriteStep_valid (fun c e hlen =>
    ⟨memWriteStep_getIReg_ne hlen (by unfold numIRegs; omega) (by decide) (by decide),
     memWriteStep_getIReg_ne hlen (by unfold numIRegs; omega) (by decide) (by decide)⟩)
  exact (h1.seq hp1 (h2.seq hp2 h1)).mono (by decide) (by decide)

/-- Exact semantics of `memReadToSRegFn` when `L = K + 1` and `getIReg st.1 3 < Mlen`. -/
theorem memReadToSRegFn_spec {ctx : RingCtx} {K B Mlen : ℕ} {st : MemState}
    (hv : ValidMemState ctx (K + 1) B Mlen st) (htgt : getIReg st.1 3 < Mlen) :
    let res := memReadToSRegFn st
    ValidMemState ctx (K + 1) B Mlen res ∧
    res.2.1 = st.2.1 ∧
    res.2.2 = st.2.2 ∧
    getSReg res.1 0 = st.2.2.getD (getIReg st.1 3) (rZero ctx.2.length) ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → getIReg res.1 k = getIReg st.1 k) ∧
    (∀ sr < numSRegs, sr ≠ 0 → getSReg res.1 sr = getSReg st.1 sr) := by
  have haux : ∀ (ms : List RingElem) (c : Ctrl) (d : RingElem),
      c.2.1.length = numIRegs → c.2.2.length = numSRegs → getIReg c 4 = K + 1 →
      (scanList memReadStep c ms).2 = ms ∧
      (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → getIReg (scanList memReadStep c ms).1 k = getIReg c k) ∧
      (∀ sr < numSRegs, sr ≠ 0 → getSReg (scanList memReadStep c ms).1 sr = getSReg c sr) ∧
      (getIReg c 1 = 1 → getSReg (scanList memReadStep c ms).1 0 = getSReg c 0) ∧
      (getIReg c 1 = 0 → getIReg c 0 ≤ getIReg c 3 → getIReg c 3 - getIReg c 0 < ms.length →
        getSReg (scanList memReadStep c ms).1 0 = ms.getD (getIReg c 3 - getIReg c 0) d) := by
    intro ms
    induction ms with
    | nil =>
      intro c d _ _ _
      exact ⟨rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ _ hlt => by simp at hlt⟩
    | cons e es ih =>
      intro c d hilen hslen h4
      set c1 := (memReadStep (c, e)).1
      have hilen1 : c1.2.1.length = numIRegs := by
        dsimp only [c1, memReadStep]; split_ifs <;> simp [setIReg, setSReg, hilen]
      have hslen1 : c1.2.2.length = numSRegs := by
        dsimp only [c1, memReadStep]; split_ifs <;> simp [setIReg, setSReg, hslen]
      have h4_1 : getIReg c1 4 = K + 1 := by
        rw [memReadStep_getIReg_ne hilen (by unfold numIRegs; omega) (by decide) (by decide), h4]
      have htgt1 : getIReg c1 3 = getIReg c 3 :=
        memReadStep_getIReg_ne hilen (by unfold numIRegs; omega) (by decide) (by decide)
      obtain ⟨h2, hir, hsr, hdn1, hdn0⟩ := ih c1 d hilen1 hslen1 h4_1
      have hsr_step : ∀ sr < numSRegs, sr ≠ 0 → getSReg c1 sr = getSReg c sr := by
        intro sr hsr_lt hsr0
        change getSReg (if (decide (getIReg c 0 = getIReg c 3) && decide (getIReg c 1 = 0)) = true
          then setSReg c 0 e else c) sr = getSReg c sr
        split_ifs
        · exact getSReg_set_ne hslen hsr_lt hsr0
        · rfl
      refine ⟨by rw [scanList_cons]; exact congrArg (e :: ·) h2,
        fun k hk h0 h1 => (hir k hk h0 h1).trans (memReadStep_getIReg_ne hilen hk h0 h1),
        fun sr hsr_lt hsr0 => (hsr sr hsr_lt hsr0).trans (hsr_step sr hsr_lt hsr0),
        fun h1 => ?_, fun h0 hle hlt => ?_⟩
      · have hc1_dn : getIReg c1 1 = 1 := by
          dsimp only [c1, memReadStep]
          rw [getIReg_set_eq (by split_ifs <;> simp [setIReg, setSReg, hilen]) (by unfold numIRegs; omega)]
          simp [h1]
        have hc1_s0 : getSReg c1 0 = getSReg c 0 := by
          change getSReg (if (decide (getIReg c 0 = getIReg c 3) && decide (getIReg c 1 = 0)) = true
            then setSReg c 0 e else c) 0 = getSReg c 0
          simp [h1]
        exact (hdn1 hc1_dn).trans hc1_s0
      · by_cases heq : getIReg c 0 = getIReg c 3
        · have hc1_dn : getIReg c1 1 = 1 := by
            dsimp only [c1, memReadStep]
            rw [getIReg_set_eq (by split_ifs <;> simp [setIReg, setSReg, hilen]) (by unfold numIRegs; omega)]
            simp [heq, h0, h4]
          have hc1_s0 : getSReg c1 0 = e := by
            change getSReg (if (decide (getIReg c 0 = getIReg c 3) && decide (getIReg c 1 = 0)) = true
              then setSReg c 0 e else c) 0 = e
            simp only [heq, h0, decide_true, Bool.and_self, ↓reduceIte]
            exact getSReg_set_eq hslen (by unfold numSRegs; omega)
          rw [scanList_cons]
          have hsub : getIReg c 3 - getIReg c 0 = 0 := by omega
          rw [hsub, List.getD_cons_zero]
          exact (hdn1 hc1_dn).trans hc1_s0
        · have hlt_i : getIReg c 0 < getIReg c 3 := by omega
          have hc1_dn : getIReg c1 1 = 0 := by
            dsimp only [c1, memReadStep]
            rw [getIReg_set_eq (by split_ifs <;> simp [setIReg, setSReg, hilen]) (by unfold numIRegs; omega)]
            simp [heq, h0]
          have hc1_idx : getIReg c1 0 = getIReg c 0 + 1 := by
            dsimp only [c1, memReadStep]
            have hlen_a : (if (decide (getIReg c 0 = getIReg c 3) && decide (getIReg c 1 = 0)) = true
                then setSReg c 0 e else c).2.1.length = numIRegs := by
              split_ifs <;> simp [setSReg, hilen]
            have hlen_b : (setIReg (if (decide (getIReg c 0 = getIReg c 3) && decide (getIReg c 1 = 0)) = true
                then setSReg c 0 e else c) 0
                (if getIReg c 0 < getIReg c 3 then getIReg c 0 + 1 else getIReg c 0)).2.1.length = numIRegs := by
              change (listSet _ _ _).length = numIRegs; rw [listSet_length]; exact hlen_a
            rw [getIReg_set_ne hlen_b (by unfold numIRegs; omega) (by decide),
                getIReg_set_eq hlen_a (by unfold numIRegs; omega)]
            simp [hlt_i]
          rw [scanList_cons]
          have hres := hdn0 hc1_dn (by omega) (by simp only [List.length_cons] at hlt; omega)
          rw [htgt1, hc1_idx] at hres
          have hsub : getIReg c 3 - getIReg c 0 = (getIReg c 3 - (getIReg c 0 + 1)) + 1 := by omega
          rw [hsub, List.getD_cons_succ]
          exact hres
  have hv_res := memValidPres_memReadToSReg ctx (K + 1) B Mlen st hv
  have hilen := hv.1.1.2.2.2.1
  have hslen := hv.1.1.2.2.2.2.2.2.1
  have h4 := hv.1.1.2.2.2.2.2.1
  set c0 := zeroIReg01Fn st.1
  have hc0_ilen : c0.2.1.length = numIRegs := by simp [c0, zeroIReg01Fn, setIReg, hilen]
  have hc0_slen : c0.2.2.length = numSRegs := by simp [c0, zeroIReg01Fn, setIReg, hslen]
  have hc0_ir : ∀ k < numIRegs, k ≠ 0 → k ≠ 1 → getIReg c0 k = getIReg st.1 k := fun k hk h0 h1 => by
    dsimp only [c0, zeroIReg01Fn]
    rw [getIReg_set_ne (by simp [setIReg, hilen]) hk h1, getIReg_set_ne hilen hk h0]
  have hc0_0 : getIReg c0 0 = 0 := by
    dsimp only [c0, zeroIReg01Fn]
    rw [getIReg_set_ne (by simp [setIReg, hilen]) (by unfold numIRegs; omega) (by decide),
        getIReg_set_eq hilen (by unfold numIRegs; omega)]
  have hc0_1 : getIReg c0 1 = 0 := by
    dsimp only [c0, zeroIReg01Fn]
    rw [getIReg_set_eq (by simp [setIReg, hilen]) (by unfold numIRegs; omega)]
  have hc0_3 : getIReg c0 3 = getIReg st.1 3 := hc0_ir 3 (by unfold numIRegs; omega) (by decide) (by decide)
  have hc0_4 : getIReg c0 4 = K + 1 :=
    (hc0_ir 4 (by unfold numIRegs; omega) (by decide) (by decide)).trans h4
  obtain ⟨hmem, hir, hsr, _, hread⟩ := haux st.2.2 c0 (rZero ctx.2.length) hc0_ilen hc0_slen hc0_4
  refine ⟨hv_res, rfl, hmem, ?_, ?_, ?_⟩
  · change getSReg (zeroIReg01Fn (scanList memReadStep c0 st.2.2).1) 0 = _
    have hs0 : getSReg (zeroIReg01Fn (scanList memReadStep c0 st.2.2).1) 0 =
        getSReg (scanList memReadStep c0 st.2.2).1 0 := rfl
    rw [hs0, hread hc0_1 (by omega) (by rw [hc0_3, hc0_0, hv.2.1]; omega), hc0_3, hc0_0, Nat.sub_zero]
  · intro k hk h0 h1
    change getIReg (zeroIReg01Fn (scanList memReadStep c0 st.2.2).1) k = getIReg st.1 k
    have hlen_f : (scanList memReadStep c0 st.2.2).1.2.1.length = numIRegs := by
      have := hv_res.1.1.2.2.2.1
      simpa [memReadToSRegFn, zeroIReg01Fn, setIReg, c0] using this
    unfold zeroIReg01Fn
    rw [getIReg_set_ne (by simp [setIReg, hlen_f]) hk h1, getIReg_set_ne hlen_f hk h0]
    exact (hir k hk h0 h1).trans (hc0_ir k hk h0 h1)
  · intro sr hsr_lt hsr0
    change getSReg (zeroIReg01Fn (scanList memReadStep c0 st.2.2).1) sr = getSReg st.1 sr
    exact (hsr sr hsr_lt hsr0)

/-- Exact semantics of `memWriteFromSRegFn` when `L = K + 1` and `getIReg st.1 3 < Mlen`. -/
theorem memWriteFromSRegFn_spec {ctx : RingCtx} {K B Mlen : ℕ} {st : MemState}
    (hv : ValidMemState ctx (K + 1) B Mlen st) (htgt : getIReg st.1 3 < Mlen) :
    let res := memWriteFromSRegFn st
    ValidMemState ctx (K + 1) B Mlen res ∧
    res.2.1 = st.2.1 ∧
    res.2.2 = listSet st.2.2 (getIReg st.1 3) (getSReg st.1 0) ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → getIReg res.1 k = getIReg st.1 k) ∧
    (∀ sr, getSReg res.1 sr = getSReg st.1 sr) := by
  have haux : ∀ (ms : List RingElem) (c : Ctrl),
      c.2.1.length = numIRegs → getIReg c 4 = K + 1 →
      (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → getIReg (scanList memWriteStep c ms).1 k = getIReg c k) ∧
      (∀ sr, getSReg (scanList memWriteStep c ms).1 sr = getSReg c sr) ∧
      (getIReg c 1 = 1 → (scanList memWriteStep c ms).2 = ms) ∧
      (getIReg c 1 = 0 → getIReg c 0 ≤ getIReg c 3 → getIReg c 3 - getIReg c 0 < ms.length →
        (scanList memWriteStep c ms).2 = listSet ms (getIReg c 3 - getIReg c 0) (getSReg c 0)) := by
    intro ms
    induction ms with
    | nil =>
      intro c _ _
      exact ⟨fun _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ hlt => by simp at hlt⟩
    | cons e es ih =>
      intro c hilen h4
      set c1 := (memWriteStep (c, e)).1
      have hilen1 : c1.2.1.length = numIRegs := by
        dsimp only [c1, memWriteStep]; simp [setIReg, hilen]
      have h4_1 : getIReg c1 4 = K + 1 := by
        rw [memWriteStep_getIReg_ne hilen (by unfold numIRegs; omega) (by decide) (by decide), h4]
      have htgt1 : getIReg c1 3 = getIReg c 3 :=
        memWriteStep_getIReg_ne hilen (by unfold numIRegs; omega) (by decide) (by decide)
      have hs0_1 : ∀ sr, getSReg c1 sr = getSReg c sr := fun _ => rfl
      obtain ⟨hir, hsr, hdn1, hdn0⟩ := ih c1 hilen1 h4_1
      refine ⟨fun k hk h0 h1 => (hir k hk h0 h1).trans (memWriteStep_getIReg_ne hilen hk h0 h1),
        fun sr => (hsr sr).trans (hs0_1 sr),
        fun h1 => ?_, fun h0 hle hlt => ?_⟩
      · have hc1_dn : getIReg c1 1 = 1 := by
          dsimp only [c1, memWriteStep]
          rw [getIReg_set_eq (by simp [setIReg, hilen]) (by unfold numIRegs; omega)]
          simp [h1]
        have he1 : (memWriteStep (c, e)).2 = e := by unfold memWriteStep; simp [h1]
        change (memWriteStep (c, e)).2 :: (scanList memWriteStep c1 es).2 = e :: es
        rw [he1, hdn1 hc1_dn]
      · by_cases heq : getIReg c 0 = getIReg c 3
        · have hc1_dn : getIReg c1 1 = 1 := by
            dsimp only [c1, memWriteStep]
            rw [getIReg_set_eq (by simp [setIReg, hilen]) (by unfold numIRegs; omega)]
            simp [heq, h0, h4]
          have he1 : (memWriteStep (c, e)).2 = getSReg c 0 := by
            unfold memWriteStep; simp [heq, h0]
          have hsub : getIReg c 3 - getIReg c 0 = 0 := by omega
          change (memWriteStep (c, e)).2 :: (scanList memWriteStep c1 es).2 = _
          rw [he1, hdn1 hc1_dn, hsub]
          apply List.ext_getElem
          · simp [listSet_length]
          · intro i hi1 hi2
            rw [← List.getD_eq_getElem _ (rZero ctx.2.length) hi1,
                ← List.getD_eq_getElem _ (rZero ctx.2.length) hi2,
                listSet_getD (e :: es) 0 i (getSReg c 0) (rZero ctx.2.length) (by simpa [listSet_length] using hi2)]
            cases i <;> simp
        · have hlt_i : getIReg c 0 < getIReg c 3 := by omega
          have hc1_dn : getIReg c1 1 = 0 := by
            dsimp only [c1, memWriteStep]
            rw [getIReg_set_eq (by simp [setIReg, hilen]) (by unfold numIRegs; omega)]
            simp [heq, h0]
          have hc1_idx : getIReg c1 0 = getIReg c 0 + 1 := by
            dsimp only [c1, memWriteStep]
            rw [getIReg_set_ne (by simp [setIReg, hilen]) (by unfold numIRegs; omega) (by decide),
                getIReg_set_eq hilen (by unfold numIRegs; omega)]
            simp [hlt_i]
          have he1 : (memWriteStep (c, e)).2 = e := by unfold memWriteStep; simp [heq]
          change (memWriteStep (c, e)).2 :: (scanList memWriteStep c1 es).2 = _
          rw [he1]
          have hres := hdn0 hc1_dn (by omega) (by simp only [List.length_cons] at hlt; omega)
          rw [htgt1, hc1_idx, hs0_1 0] at hres
          have hsub : getIReg c 3 - getIReg c 0 = (getIReg c 3 - (getIReg c 0 + 1)) + 1 := by omega
          rw [hsub, hres]
          apply List.ext_getElem
          · simp [listSet_length]
          · intro i hi1 hi2
            rw [← List.getD_eq_getElem _ (rZero ctx.2.length) hi1,
                ← List.getD_eq_getElem _ (rZero ctx.2.length) hi2,
                listSet_getD (e :: es) _ i (getSReg c 0) (rZero ctx.2.length) (by simpa [listSet_length] using hi2)]
            cases i with
            | zero => simp
            | succ j =>
              simp only [List.getD_cons_succ, Nat.succ.injEq]
              rw [listSet_getD es _ j (getSReg c 0) (rZero ctx.2.length) (by simp [listSet_length] at hi2; omega)]
  have hv_res := memValidPres_memWriteFromSReg ctx (K + 1) B Mlen st hv
  have hilen := hv.1.1.2.2.2.1
  have h4 := hv.1.1.2.2.2.2.2.1
  set c0 := zeroIReg01Fn st.1
  have hc0_ilen : c0.2.1.length = numIRegs := by simp [c0, zeroIReg01Fn, setIReg, hilen]
  have hc0_ir : ∀ k < numIRegs, k ≠ 0 → k ≠ 1 → getIReg c0 k = getIReg st.1 k := fun k hk h0 h1 => by
    dsimp only [c0, zeroIReg01Fn]
    rw [getIReg_set_ne (by simp [setIReg, hilen]) hk h1, getIReg_set_ne hilen hk h0]
  have hc0_0 : getIReg c0 0 = 0 := by
    dsimp only [c0, zeroIReg01Fn]
    rw [getIReg_set_ne (by simp [setIReg, hilen]) (by unfold numIRegs; omega) (by decide),
        getIReg_set_eq hilen (by unfold numIRegs; omega)]
  have hc0_1 : getIReg c0 1 = 0 := by
    dsimp only [c0, zeroIReg01Fn]
    rw [getIReg_set_eq (by simp [setIReg, hilen]) (by unfold numIRegs; omega)]
  have hc0_3 : getIReg c0 3 = getIReg st.1 3 := hc0_ir 3 (by unfold numIRegs; omega) (by decide) (by decide)
  have hc0_4 : getIReg c0 4 = K + 1 :=
    (hc0_ir 4 (by unfold numIRegs; omega) (by decide) (by decide)).trans h4
  obtain ⟨hir, hsr, _, hwr⟩ := haux st.2.2 c0 hc0_ilen hc0_4
  refine ⟨hv_res, rfl, ?_, ?_, fun sr => hsr sr⟩
  · change (scanList memWriteStep c0 st.2.2).2 = _
    rw [hwr hc0_1 (by omega) (by rw [hc0_3, hc0_0, hv.2.1]; omega), hc0_3, hc0_0, Nat.sub_zero]
    rfl
  · intro k hk h0 h1
    change getIReg (zeroIReg01Fn (scanList memWriteStep c0 st.2.2).1) k = getIReg st.1 k
    have hlen_f : (scanList memWriteStep c0 st.2.2).1.2.1.length = numIRegs := by
      have := hv_res.1.1.2.2.2.1
      simpa [memWriteFromSRegFn, zeroIReg01Fn, setIReg, c0] using this
    unfold zeroIReg01Fn
    rw [getIReg_set_ne (by simp [setIReg, hlen_f]) hk h1, getIReg_set_ne hlen_f hk h0]
    exact (hir k hk h0 h1).trans (hc0_ir k hk h0 h1)

/-! ### `loadSeriesAtFn`, `storeSeriesAtFn`, `loadPairFn`, `storePairFn` -/

/-- Lift `runScanFn` into `MemValidPres` and `MemRealizes ... 0 1`. -/
lemma memValidPres_runScan (op a b c : ℕ) :
    MemValidPres (liftAoS (runScanFn op a b c)) :=
  MemValidPres.ofAoS (ValidPres.runScan op a b c) fun _ _ _ ctrl rs hv =>
    ⟨runScanFn_getIReg_ne op a b c hv (by unfold numIRegs; omega) (by decide),
     runScanFn_getIReg_ne op a b c hv (by unfold numIRegs; omega) (by decide)⟩

lemma memRealizes_runScan (op a b c : ℕ) :
    MemRealizes (liftAoS (runScanFn op a b c)) 0 1 :=
  MemRealizes.ofAoS (Realizes.runScan op a b c)

/-- Lift `seriesMulFn` into `MemValidPres` and `MemRealizes ... 0 2`. -/
lemma memValidPres_seriesMul (dst a b scr : ℕ) :
    MemValidPres (liftAoS (seriesMulFn dst a b scr)) :=
  MemValidPres.ofAoS (validPres_seriesMul dst a b scr) fun _ _ _ ctrl rs hv =>
    ⟨seriesMulFn_getIReg_ne (dst := dst) (a := a) (b := b) (scratch := scr)
        hv (by unfold numIRegs; omega) (by decide) (by decide),
     seriesMulFn_getIReg_ne (dst := dst) (a := a) (b := b) (scratch := scr)
        hv (by unfold numIRegs; omega) (by decide) (by decide)⟩

lemma memRealizes_seriesMul (dst a b scr : ℕ) :
    MemRealizes (liftAoS (seriesMulFn dst a b scr)) 0 2 :=
  MemRealizes.ofAoS (realizes_seriesMul dst a b scr)

/-- Body of `loadSeriesAtFn col off`: copies `mem[(ireg[6] + off) * L + ireg[2]]` to `aosRows[ireg[2]][col]`,
then increments `ireg[2]`. -/
def loadSeriesStepFn (col off : ℕ) : MemState → MemState :=
  (fun st => (incIRegFn 2 st.1, st.2.1, st.2.2)) ∘
  liftAoS (runScanFn 11 col 2 0) ∘
  memReadToSRegFn ∘
  (fun st => (setIRegCap 3 (fun c => (getIReg c 6 + off) * getIReg c 4 + getIReg c 2) st.1,
    st.2.1, st.2.2))

/-- Load series at memory slot `ireg[6] + off` into AoS column `col`. -/
def loadSeriesAtFn (col off : ℕ) (st : MemState) : MemState :=
  let st0 : MemState := (zeroIRegFn 2 st.1, st.2.1, st.2.2)
  let st1 := (loadSeriesStepFn col off)^[getIReg st.1 4] st0
  (zeroIRegFn 2 st1.1, st1.2.1, st1.2.2)

/-- Body of `storeSeriesAtFn col off`: copies `aosRows[ireg[2]][col]` to `mem[(ireg[6] + off) * L + ireg[2]]`,
then increments `ireg[2]`. -/
def storeSeriesStepFn (col off : ℕ) : MemState → MemState :=
  (fun st => (incIRegFn 2 st.1, st.2.1, st.2.2)) ∘
  memWriteFromSRegFn ∘
  liftAoS (runScanFn 10 col 2 0) ∘
  (fun st => (setIRegCap 3 (fun c => (getIReg c 6 + off) * getIReg c 4 + getIReg c 2) st.1,
    st.2.1, st.2.2))

/-- Store AoS column `col` into memory slot `ireg[6] + off`. -/
def storeSeriesAtFn (col off : ℕ) (st : MemState) : MemState :=
  let st0 : MemState := (zeroIRegFn 2 st.1, st.2.1, st.2.2)
  let st1 := (storeSeriesStepFn col off)^[getIReg st.1 4] st0
  (zeroIRegFn 2 st1.1, st1.2.1, st1.2.2)

lemma memValidPres_zeroIReg {r : ℕ} (hr4 : r ≠ 4) (hr5 : r ≠ 5) (hr9 : r ≠ 9) :
    MemValidPres (fun st => (zeroIRegFn r st.1, st.2.1, st.2.2)) := by
  intro ctx L B Mlen st hv
  have h5 : getIReg (zeroIRegFn r st.1) 5 = getIReg st.1 5 :=
    getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) hr5.symm
  have h9 : getIReg (zeroIRegFn r st.1) 9 = getIReg st.1 9 :=
    getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) hr9.symm
  exact ⟨⟨validCtrl_zeroIRegFn hv.1.1 hr4, hv.1.2⟩, hv.2.1, hv.2.2.1, by simp [h5, h9, hv.2.2.2]⟩

lemma memRealizes_zeroIReg (r : ℕ) :
    MemRealizes (fun st => (zeroIRegFn r st.1, st.2.1, st.2.2)) 0 0 :=
  MemRealizes.ofCtrl (P_setIReg P_self r (P.const _ 0))

lemma memValidPres_incIReg {r : ℕ} (hr4 : r ≠ 4) (hr5 : r ≠ 5) (hr9 : r ≠ 9) :
    MemValidPres (fun st => (incIRegFn r st.1, st.2.1, st.2.2)) := by
  intro ctx L B Mlen st hv
  have h5 : getIReg (incIRegFn r st.1) 5 = getIReg st.1 5 :=
    getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) hr5.symm
  have h9 : getIReg (incIRegFn r st.1) 9 = getIReg st.1 9 :=
    getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) hr9.symm
  exact ⟨⟨validCtrl_incIRegFn hv.1.1 hr4, hv.1.2⟩, hv.2.1, hv.2.2.1, by simp [h5, h9, hv.2.2.2]⟩

lemma memRealizes_incIReg (r : ℕ) :
    MemRealizes (fun st => (incIRegFn r st.1, st.2.1, st.2.2)) 0 0 :=
  MemRealizes.ofCtrl (P_setIReg P_self r
    (((P_getIReg P_self r).nlt (P_getIReg P_self 4)).ite
      ((P_getIReg P_self r).nadd (P.const _ 1)) (P_getIReg P_self r)))

lemma memValidPres_loadSeriesStep (col off : ℕ) : MemValidPres (loadSeriesStepFn col off) :=
  ((memValidPres_setIRegCap (r := 3) (by decide) (by decide) (by decide) _).seq
    memValidPres_memReadToSReg).seq
    ((memValidPres_runScan 11 col 2 0).seq
      (memValidPres_incIReg (r := 2) (by decide) (by decide) (by decide)))

lemma memRealizes_loadSeriesStep (col off : ℕ) : MemRealizes (loadSeriesStepFn col off) 1 1 := by
  have h1 := memRealizes_setIRegCap 3 (val := fun c => (getIReg c 6 + off) * getIReg c 4 + getIReg c 2)
    ((((P_getIReg P_self 6).nadd (P.const _ off)).nmul (P_getIReg P_self 4)).nadd (P_getIReg P_self 2))
  have hp1 := memValidPres_setIRegCap (r := 3) (by decide) (by decide) (by decide)
    (fun c => (getIReg c 6 + off) * getIReg c 4 + getIReg c 2)
  have h2 := memRealizes_memReadToSReg
  have hp2 := memValidPres_memReadToSReg
  have h3 := memRealizes_runScan 11 col 2 0
  have hp3 := memValidPres_runScan 11 col 2 0
  have h4 := memRealizes_incIReg 2
  exact ((h1.seq hp1 h2).seq (hp1.seq hp2) (h3.seq hp3 h4)).mono (by decide) (by decide)

lemma memValidPres_storeSeriesStep (col off : ℕ) : MemValidPres (storeSeriesStepFn col off) :=
  ((memValidPres_setIRegCap (r := 3) (by decide) (by decide) (by decide) _).seq
    (memValidPres_runScan 10 col 2 0)).seq
    (memValidPres_memWriteFromSReg.seq
      (memValidPres_incIReg (r := 2) (by decide) (by decide) (by decide)))

lemma memRealizes_storeSeriesStep (col off : ℕ) : MemRealizes (storeSeriesStepFn col off) 1 1 := by
  have h1 := memRealizes_setIRegCap 3 (val := fun c => (getIReg c 6 + off) * getIReg c 4 + getIReg c 2)
    ((((P_getIReg P_self 6).nadd (P.const _ off)).nmul (P_getIReg P_self 4)).nadd (P_getIReg P_self 2))
  have hp1 := memValidPres_setIRegCap (r := 3) (by decide) (by decide) (by decide)
    (fun c => (getIReg c 6 + off) * getIReg c 4 + getIReg c 2)
  have h2 := memRealizes_runScan 10 col 2 0
  have hp2 := memValidPres_runScan 10 col 2 0
  have h3 := memRealizes_memWriteFromSReg
  have hp3 := memValidPres_memWriteFromSReg
  have h4 := memRealizes_incIReg 2
  exact ((h1.seq hp1 h2).seq (hp1.seq hp2) (h3.seq hp3 h4)).mono (by decide) (by decide)

lemma loadSeriesStep_getIReg2 {col off : ℕ} {ctx : RingCtx} {L B Mlen : ℕ} {st : MemState}
    (hv : ValidMemState ctx L B Mlen st) :
    getIReg (loadSeriesStepFn col off st).1 2 =
      if getIReg st.1 2 < L then getIReg st.1 2 + 1 else getIReg st.1 2 := by
  set st1 : MemState := (setIRegCap 3 (fun c => (getIReg c 6 + off) * getIReg c 4 + getIReg c 2) st.1,
    st.2.1, st.2.2)
  set st2 := memReadToSRegFn st1
  set st3 := liftAoS (runScanFn 11 col 2 0) st2
  have hv1 := memValidPres_setIRegCap (r := 3) (by decide) (by decide) (by decide)
    (fun c => (getIReg c 6 + off) * getIReg c 4 + getIReg c 2) ctx L B Mlen st hv
  have hv2 := memValidPres_memReadToSReg ctx L B Mlen st1 hv1
  have hv3 := memValidPres_runScan 11 col 2 0 ctx L B Mlen st2 hv2
  have h2_1 : getIReg st1.1 2 = getIReg st.1 2 :=
    getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide)
  have h2_2 : getIReg st2.1 2 = getIReg st1.1 2 := by
    have hscan_ne : ∀ (ms : List RingElem) (c0 : Ctrl), c0.2.1.length = numIRegs →
        getIReg (scanList memReadStep c0 ms).1 2 = getIReg c0 2 := by
      intro ms; induction ms with
      | nil => intro c0 _; rfl
      | cons e es ih =>
        intro c0 hlen
        have hlen1 : (memReadStep (c0, e)).1.2.1.length = numIRegs := by
          unfold memReadStep; dsimp only; split_ifs <;> simp [setIReg, setSReg, hlen]
        exact (ih _ hlen1).trans (memReadStep_getIReg_ne hlen (by unfold numIRegs; omega) (by decide) (by decide))
    have hlen1 : st1.1.2.1.length = numIRegs := hv1.1.1.2.2.2.1
    set c0 := zeroIReg01Fn st1.1
    have hlen_c0 : c0.2.1.length = numIRegs := by simp [c0, zeroIReg01Fn, setIReg, hlen1]
    have hlen_f : (scanList memReadStep c0 st1.2.2).1.2.1.length = numIRegs := by
      have h2l := hv2.1.1.2.2.2.1
      change (zeroIReg01Fn (scanList memReadStep c0 st1.2.2).1).2.1.length = numIRegs at h2l
      simpa [zeroIReg01Fn, setIReg, listSet_length] using h2l
    change getIReg (zeroIReg01Fn (scanList memReadStep c0 st1.2.2).1) 2 = _
    rw [show zeroIReg01Fn (scanList memReadStep c0 st1.2.2).1 =
        setIReg (setIReg (scanList memReadStep c0 st1.2.2).1 0 0) 1 0 from rfl,
        getIReg_set_ne (by simp [setIReg, hlen_f]) (by unfold numIRegs; omega) (by decide),
        getIReg_set_ne hlen_f (by unfold numIRegs; omega) (by decide),
        hscan_ne _ _ hlen_c0]
    dsimp only [c0, zeroIReg01Fn]
    rw [getIReg_set_ne (by simp [setIReg, hlen1]) (by unfold numIRegs; omega) (by decide),
        getIReg_set_ne hlen1 (by unfold numIRegs; omega) (by decide)]
  have h2_3 : getIReg st3.1 2 = getIReg st2.1 2 :=
    runScanFn_getIReg_ne 11 col 2 0 hv2.1 (by unfold numIRegs; omega) (by decide)
  have h4_3 : getIReg st3.1 4 = L := hv3.1.1.2.2.2.2.2.1
  change getIReg (incIRegFn 2 st3.1) 2 = _
  unfold incIRegFn
  rw [getIReg_set_eq hv3.1.1.2.2.2.1 (by unfold numIRegs; omega),
      h4_3, h2_3, h2_2, h2_1]

lemma storeSeriesStep_getIReg2 {col off : ℕ} {ctx : RingCtx} {L B Mlen : ℕ} {st : MemState}
    (hv : ValidMemState ctx L B Mlen st) :
    getIReg (storeSeriesStepFn col off st).1 2 =
      if getIReg st.1 2 < L then getIReg st.1 2 + 1 else getIReg st.1 2 := by
  set st1 : MemState := (setIRegCap 3 (fun c => (getIReg c 6 + off) * getIReg c 4 + getIReg c 2) st.1,
    st.2.1, st.2.2)
  set st2 := liftAoS (runScanFn 10 col 2 0) st1
  set st3 := memWriteFromSRegFn st2
  have hv1 := memValidPres_setIRegCap (r := 3) (by decide) (by decide) (by decide)
    (fun c => (getIReg c 6 + off) * getIReg c 4 + getIReg c 2) ctx L B Mlen st hv
  have hv2 := memValidPres_runScan 10 col 2 0 ctx L B Mlen st1 hv1
  have hv3 := memValidPres_memWriteFromSReg ctx L B Mlen st2 hv2
  have h2_1 : getIReg st1.1 2 = getIReg st.1 2 :=
    getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide)
  have h2_2 : getIReg st2.1 2 = getIReg st1.1 2 :=
    runScanFn_getIReg_ne 10 col 2 0 hv1.1 (by unfold numIRegs; omega) (by decide)
  have h2_3 : getIReg st3.1 2 = getIReg st2.1 2 := by
    have hscan_ne : ∀ (ms : List RingElem) (c0 : Ctrl), c0.2.1.length = numIRegs →
        getIReg (scanList memWriteStep c0 ms).1 2 = getIReg c0 2 := by
      intro ms; induction ms with
      | nil => intro c0 _; rfl
      | cons e es ih =>
        intro c0 hlen
        have hlen1 : (memWriteStep (c0, e)).1.2.1.length = numIRegs := by
          unfold memWriteStep; simp [setIReg, hlen]
        exact (ih _ hlen1).trans (memWriteStep_getIReg_ne hlen (by unfold numIRegs; omega) (by decide) (by decide))
    have hlen2 : st2.1.2.1.length = numIRegs := hv2.1.1.2.2.2.1
    set c0 := zeroIReg01Fn st2.1
    have hlen_c0 : c0.2.1.length = numIRegs := by simp [c0, zeroIReg01Fn, setIReg, hlen2]
    have hlen_f : (scanList memWriteStep c0 st2.2.2).1.2.1.length = numIRegs := by
      have h3l := hv3.1.1.2.2.2.1
      change (zeroIReg01Fn (scanList memWriteStep c0 st2.2.2).1).2.1.length = numIRegs at h3l
      simpa [zeroIReg01Fn, setIReg, listSet_length] using h3l
    change getIReg (zeroIReg01Fn (scanList memWriteStep c0 st2.2.2).1) 2 = _
    rw [show zeroIReg01Fn (scanList memWriteStep c0 st2.2.2).1 =
        setIReg (setIReg (scanList memWriteStep c0 st2.2.2).1 0 0) 1 0 from rfl,
        getIReg_set_ne (by simp [setIReg, hlen_f]) (by unfold numIRegs; omega) (by decide),
        getIReg_set_ne hlen_f (by unfold numIRegs; omega) (by decide),
        hscan_ne _ _ hlen_c0]
    dsimp only [c0, zeroIReg01Fn]
    rw [getIReg_set_ne (by simp [setIReg, hlen2]) (by unfold numIRegs; omega) (by decide),
        getIReg_set_ne hlen2 (by unfold numIRegs; omega) (by decide)]
  have h4_3 : getIReg st3.1 4 = L := hv3.1.1.2.2.2.2.2.1
  change getIReg (incIRegFn 2 st3.1) 2 = _
  unfold incIRegFn
  rw [getIReg_set_eq hv3.1.1.2.2.2.1 (by unfold numIRegs; omega),
      h4_3, h2_3, h2_2, h2_1]

lemma memValidPres_loadSeriesAt (col off : ℕ) : MemValidPres (loadSeriesAtFn col off) := by
  intro ctx L B Mlen st hv
  have hv0 := memValidPres_zeroIReg (r := 2) (by decide) (by decide) (by decide) ctx L B Mlen st hv
  have hv1 : ValidMemState ctx L B Mlen ((loadSeriesStepFn col off)^[getIReg st.1 4] (zeroIRegFn 2 st.1, st.2.1, st.2.2)) := by
    generalize getIReg st.1 4 = n
    induction n with
    | zero => exact hv0
    | succ n ih => rw [Function.iterate_succ_apply']; exact memValidPres_loadSeriesStep col off ctx L B Mlen _ ih
  exact memValidPres_zeroIReg (r := 2) (by decide) (by decide) (by decide) ctx L B Mlen _ hv1

lemma memValidPres_storeSeriesAt (col off : ℕ) : MemValidPres (storeSeriesAtFn col off) := by
  intro ctx L B Mlen st hv
  have hv0 := memValidPres_zeroIReg (r := 2) (by decide) (by decide) (by decide) ctx L B Mlen st hv
  have hv1 : ValidMemState ctx L B Mlen ((storeSeriesStepFn col off)^[getIReg st.1 4] (zeroIRegFn 2 st.1, st.2.1, st.2.2)) := by
    generalize getIReg st.1 4 = n
    induction n with
    | zero => exact hv0
    | succ n ih => rw [Function.iterate_succ_apply']; exact memValidPres_storeSeriesStep col off ctx L B Mlen _ ih
  exact memValidPres_zeroIReg (r := 2) (by decide) (by decide) (by decide) ctx L B Mlen _ hv1

lemma memRealizes_loadSeriesAt (col off : ℕ) : MemRealizes (loadSeriesAtFn col off) 1 2 := by
  let cond : Ctrl → Bool := fun c => decide (getIReg c 2 < getIReg c 4)
  have hcond : P (fun c : Ctrl => encode c) cond := (P_getIReg P_self 2).nlt (P_getIReg P_self 4)
  let loopFn : MemState → MemState := fun st => (loadSeriesStepFn col off)^[getIReg st.1 4 - getIReg st.1 2] st
  have hiter_reg2 : ∀ ctx L B Mlen st, ValidMemState ctx L B Mlen st → getIReg st.1 2 ≤ L →
      ∀ j ≤ L - getIReg st.1 2,
        ValidMemState ctx L B Mlen ((loadSeriesStepFn col off)^[j] st) ∧
        getIReg ((loadSeriesStepFn col off)^[j] st).1 2 = getIReg st.1 2 + j := by
    intro ctx L B Mlen st hv hle j hj
    induction j with
    | zero => exact ⟨hv, by simp⟩
    | succ j ih =>
      obtain ⟨hvj, hrj⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      refine ⟨memValidPres_loadSeriesStep col off ctx L B Mlen _ hvj, ?_⟩
      rw [loadSeriesStep_getIReg2 hvj, hrj, if_pos (by omega)]
      omega
  obtain ⟨M_w, C_w, k_w, hM_w⟩ := ctrlWhile_mem_bound hcond (memRealizes_loadSeriesStep col off)
    (memValidPres_loadSeriesStep col off) (fun st => getIReg st.1 4 - getIReg st.1 2)
    (fun ctx L B Mlen st hv j hj => by
      have h4 : getIReg st.1 4 = L := hv.1.1.2.2.2.2.2.1
      have hle : getIReg st.1 2 ≤ L := by omega
      obtain ⟨hvj, hrj⟩ := hiter_reg2 ctx L B Mlen st hv hle j (by omega)
      have h4j : getIReg ((loadSeriesStepFn col off)^[j] st).1 4 = L := hvj.1.1.2.2.2.2.2.1
      dsimp only [cond]; rw [h4j, hrj]; exact decide_eq_true (by omega))
    (fun ctx L B Mlen st hv => by
      have h4 : getIReg st.1 4 = L := hv.1.1.2.2.2.2.2.1
      by_cases hle : getIReg st.1 2 ≤ L
      · obtain ⟨hvj, hrj⟩ := hiter_reg2 ctx L B Mlen st hv hle (L - getIReg st.1 2) le_rfl
        have hsub : getIReg st.1 4 - getIReg st.1 2 = L - getIReg st.1 2 := by rw [h4]
        have h4j : getIReg ((loadSeriesStepFn col off)^[L - getIReg st.1 2] st).1 4 = L := hvj.1.1.2.2.2.2.2.1
        rw [hsub]; dsimp only [cond]; rw [h4j, hrj]
        exact decide_eq_false (by omega)
      · have hsub : getIReg st.1 4 - getIReg st.1 2 = 0 := by omega
        rw [hsub]; simp only [Function.iterate_zero, id_eq, cond, h4]
        exact decide_eq_false (by omega))
  have hloop_real : MemRealizes loopFn 1 2 := by
    refine ⟨M_w, C_w, k_w, fun ctx L B Mlen st s u hv => ?_⟩
    have hrun := hM_w ctx L B Mlen st s u hv
    have h4 : getIReg st.1 4 = L := hv.1.1.2.2.2.2.2.1
    refine hrun.mono ?_ le_rfl
    have hle1 : getIReg st.1 4 - getIReg st.1 2 + 1 ≤ L + 1 := by omega
    have hr : C_w * (Mlen + L + 1) ^ 1 * (L + 1) ^ 2 * D_unit ctx B ^ k_w =
        C_w * (L + 1) * (Mlen + L + 1) ^ 1 * (L + 1) ^ 1 * D_unit ctx B ^ k_w := by ring
    rw [hr]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left C_w hle1)))
  have hzero := memRealizes_zeroIReg 2
  have hpzero := memValidPres_zeroIReg (r := 2) (by decide) (by decide) (by decide)
  have hploop : MemValidPres loopFn := fun ctx L B Mlen st hv => by
    dsimp only [loopFn]
    generalize getIReg st.1 4 - getIReg st.1 2 = n
    induction n with
    | zero => exact hv
    | succ n ih => rw [Function.iterate_succ_apply']; exact memValidPres_loadSeriesStep col off ctx L B Mlen _ ih
  have hcomp : MemRealizes ((fun st : MemState => (zeroIRegFn 2 st.1, st.2.1, st.2.2)) ∘
      (loopFn ∘ fun st : MemState => (zeroIRegFn 2 st.1, st.2.1, st.2.2))) 1 2 :=
    ((hzero.seq hpzero hloop_real).seq (hpzero.seq hploop) hzero).mono (by decide) (by decide)
  obtain ⟨M, C, k, hM⟩ := hcomp
  refine ⟨M, C, k, fun ctx L B Mlen st s u hv => ?_⟩
  have hrun := hM ctx L B Mlen st s u hv
  have hzero2 : getIReg (zeroIRegFn 2 st.1) 2 = 0 :=
    getIReg_set_eq hv.1.1.2.2.2.1 (by unfold numIRegs; omega)
  have hzero4 : getIReg (zeroIRegFn 2 st.1) 4 = getIReg st.1 4 :=
    getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide)
  have heq : (fun st : MemState => (zeroIRegFn 2 st.1, st.2.1, st.2.2))
      (loopFn (zeroIRegFn 2 st.1, st.2.1, st.2.2)) = loadSeriesAtFn col off st := by
    dsimp only [loopFn, loadSeriesAtFn]
    rw [hzero4, hzero2, Nat.sub_zero]
  simpa [Function.comp_apply, heq] using hrun

lemma memRealizes_storeSeriesAt (col off : ℕ) : MemRealizes (storeSeriesAtFn col off) 1 2 := by
  let cond : Ctrl → Bool := fun c => decide (getIReg c 2 < getIReg c 4)
  have hcond : P (fun c : Ctrl => encode c) cond := (P_getIReg P_self 2).nlt (P_getIReg P_self 4)
  let loopFn : MemState → MemState := fun st => (storeSeriesStepFn col off)^[getIReg st.1 4 - getIReg st.1 2] st
  have hiter_reg2 : ∀ ctx L B Mlen st, ValidMemState ctx L B Mlen st → getIReg st.1 2 ≤ L →
      ∀ j ≤ L - getIReg st.1 2,
        ValidMemState ctx L B Mlen ((storeSeriesStepFn col off)^[j] st) ∧
        getIReg ((storeSeriesStepFn col off)^[j] st).1 2 = getIReg st.1 2 + j := by
    intro ctx L B Mlen st hv hle j hj
    induction j with
    | zero => exact ⟨hv, by simp⟩
    | succ j ih =>
      obtain ⟨hvj, hrj⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      refine ⟨memValidPres_storeSeriesStep col off ctx L B Mlen _ hvj, ?_⟩
      rw [storeSeriesStep_getIReg2 hvj, hrj, if_pos (by omega)]
      omega
  obtain ⟨M_w, C_w, k_w, hM_w⟩ := ctrlWhile_mem_bound hcond (memRealizes_storeSeriesStep col off)
    (memValidPres_storeSeriesStep col off) (fun st => getIReg st.1 4 - getIReg st.1 2)
    (fun ctx L B Mlen st hv j hj => by
      have h4 : getIReg st.1 4 = L := hv.1.1.2.2.2.2.2.1
      have hle : getIReg st.1 2 ≤ L := by omega
      obtain ⟨hvj, hrj⟩ := hiter_reg2 ctx L B Mlen st hv hle j (by omega)
      have h4j : getIReg ((storeSeriesStepFn col off)^[j] st).1 4 = L := hvj.1.1.2.2.2.2.2.1
      dsimp only [cond]; rw [h4j, hrj]; exact decide_eq_true (by omega))
    (fun ctx L B Mlen st hv => by
      have h4 : getIReg st.1 4 = L := hv.1.1.2.2.2.2.2.1
      by_cases hle : getIReg st.1 2 ≤ L
      · obtain ⟨hvj, hrj⟩ := hiter_reg2 ctx L B Mlen st hv hle (L - getIReg st.1 2) le_rfl
        have hsub : getIReg st.1 4 - getIReg st.1 2 = L - getIReg st.1 2 := by rw [h4]
        have h4j : getIReg ((storeSeriesStepFn col off)^[L - getIReg st.1 2] st).1 4 = L := hvj.1.1.2.2.2.2.2.1
        rw [hsub]; dsimp only [cond]; rw [h4j, hrj]
        exact decide_eq_false (by omega)
      · have hsub : getIReg st.1 4 - getIReg st.1 2 = 0 := by omega
        rw [hsub]; simp only [Function.iterate_zero, id_eq, cond, h4]
        exact decide_eq_false (by omega))
  have hloop_real : MemRealizes loopFn 1 2 := by
    refine ⟨M_w, C_w, k_w, fun ctx L B Mlen st s u hv => ?_⟩
    have hrun := hM_w ctx L B Mlen st s u hv
    have h4 : getIReg st.1 4 = L := hv.1.1.2.2.2.2.2.1
    refine hrun.mono ?_ le_rfl
    have hle1 : getIReg st.1 4 - getIReg st.1 2 + 1 ≤ L + 1 := by omega
    have hr : C_w * (Mlen + L + 1) ^ 1 * (L + 1) ^ 2 * D_unit ctx B ^ k_w =
        C_w * (L + 1) * (Mlen + L + 1) ^ 1 * (L + 1) ^ 1 * D_unit ctx B ^ k_w := by ring
    rw [hr]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left C_w hle1)))
  have hzero := memRealizes_zeroIReg 2
  have hpzero := memValidPres_zeroIReg (r := 2) (by decide) (by decide) (by decide)
  have hploop : MemValidPres loopFn := fun ctx L B Mlen st hv => by
    dsimp only [loopFn]
    generalize getIReg st.1 4 - getIReg st.1 2 = n
    induction n with
    | zero => exact hv
    | succ n ih => rw [Function.iterate_succ_apply']; exact memValidPres_storeSeriesStep col off ctx L B Mlen _ ih
  have hcomp : MemRealizes ((fun st : MemState => (zeroIRegFn 2 st.1, st.2.1, st.2.2)) ∘
      (loopFn ∘ fun st : MemState => (zeroIRegFn 2 st.1, st.2.1, st.2.2))) 1 2 :=
    ((hzero.seq hpzero hloop_real).seq (hpzero.seq hploop) hzero).mono (by decide) (by decide)
  obtain ⟨M, C, k, hM⟩ := hcomp
  refine ⟨M, C, k, fun ctx L B Mlen st s u hv => ?_⟩
  have hrun := hM ctx L B Mlen st s u hv
  have hzero2 : getIReg (zeroIRegFn 2 st.1) 2 = 0 :=
    getIReg_set_eq hv.1.1.2.2.2.1 (by unfold numIRegs; omega)
  have hzero4 : getIReg (zeroIRegFn 2 st.1) 4 = getIReg st.1 4 :=
    getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide)
  have heq : (fun st : MemState => (zeroIRegFn 2 st.1, st.2.1, st.2.2))
      (loopFn (zeroIRegFn 2 st.1, st.2.1, st.2.2)) = storeSeriesAtFn col off st := by
    dsimp only [loopFn, storeSeriesAtFn]
    rw [hzero4, hzero2, Nat.sub_zero]
  simpa [Function.comp_apply, heq] using hrun

/-- Exact semantics of `loadSeriesAtFn col off` when `(getIReg st.1 6 + off + 1) * (K + 1) ≤ Mlen`
and `≤ ctrlMemCap st.1`. -/
theorem loadSeriesAtFn_spec {col off : ℕ} {ctx : RingCtx} {K B Mlen : ℕ} {st : MemState}
    (hv : ValidMemState ctx (K + 1) B Mlen st) (hcol : col < numSlots)
    (hbound : (getIReg st.1 6 + off + 1) * (K + 1) ≤ Mlen)
    (hcap : (getIReg st.1 6 + off + 1) * (K + 1) ≤ ctrlMemCap st.1) :
    let res := loadSeriesAtFn col off st
    ValidMemState ctx (K + 1) B Mlen res ∧
    res.2.2 = st.2.2 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → getIReg res.1 k = getIReg st.1 k) ∧
    (∀ j < K + 1, readEntry ctx res.2.1 j col =
      st.2.2.getD ((getIReg st.1 6 + off) * (K + 1) + j) (rZero ctx.2.length)) ∧
    (∀ s < numSlots, s ≠ col → ∀ j < K + 1, readEntry ctx res.2.1 j s = readEntry ctx st.2.1 j s) := by
  set slot := getIReg st.1 6 + off
  have h4 : getIReg st.1 4 = K + 1 := hv.1.1.2.2.2.2.2.1
  set st0 : MemState := (zeroIRegFn 2 st.1, st.2.1, st.2.2)
  have hv0 := memValidPres_zeroIReg (r := 2) (by decide) (by decide) (by decide) ctx (K + 1) B Mlen st hv
  have hst0_ir : ∀ k < numIRegs, k ≠ 2 → getIReg st0.1 k = getIReg st.1 k := fun k hk h2 =>
    getIReg_set_ne hv.1.1.2.2.2.1 hk h2
  have hst0_2 : getIReg st0.1 2 = 0 := getIReg_set_eq hv.1.1.2.2.2.1 (by unfold numIRegs; omega)
  have hinv : ∀ n ≤ K + 1,
      let stn := (loadSeriesStepFn col off)^[n] st0
      ValidMemState ctx (K + 1) B Mlen stn ∧
      stn.2.2 = st.2.2 ∧
      getIReg stn.1 2 = n ∧
      (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → getIReg stn.1 k = getIReg st.1 k) ∧
      (∀ j < n, readEntry ctx stn.2.1 j col = st.2.2.getD (slot * (K + 1) + j) (rZero ctx.2.length)) ∧
      (∀ j < K + 1, n ≤ j → readEntry ctx stn.2.1 j col = readEntry ctx st.2.1 j col) ∧
      (∀ s < numSlots, s ≠ col → ∀ j < K + 1, readEntry ctx stn.2.1 j s = readEntry ctx st.2.1 j s) := by
    intro n hn
    induction n with
    | zero =>
      refine ⟨hv0, rfl, hst0_2, fun k hk _ _ h2 _ => hst0_ir k hk h2,
        fun j hj => by omega, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨hvn, hmemn, hr2n, hirn, hdone, hrem, hother⟩ := ih (by omega)
      set stn := (loadSeriesStepFn col off)^[n] st0
      rw [Function.iterate_succ_apply']
      set stA : MemState := (setIRegCap 3 (fun c => (getIReg c 6 + off) * getIReg c 4 + getIReg c 2) stn.1,
        stn.2.1, stn.2.2)
      set stB := memReadToSRegFn stA
      set stC := liftAoS (runScanFn 11 col 2 0) stB
      have hvA := memValidPres_setIRegCap (r := 3) (by decide) (by decide) (by decide)
        (fun c => (getIReg c 6 + off) * getIReg c 4 + getIReg c 2) ctx (K + 1) B Mlen stn hvn
      have h4n : getIReg stn.1 4 = K + 1 := hvn.1.1.2.2.2.2.2.1
      have hcapn : ctrlMemCap stn.1 = ctrlMemCap st.1 := by
        unfold ctrlMemCap
        rw [hirn 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide),
            hirn 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide),
            h4n, h4]
      have h6n : getIReg stn.1 6 = getIReg st.1 6 :=
        hirn 6 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide)
      have hbound_s : (slot + 1) * (K + 1) ≤ Mlen := hbound
      have hcap_s : (slot + 1) * (K + 1) ≤ ctrlMemCap st.1 := hcap
      have hpos_le : slot * (K + 1) + n < (slot + 1) * (K + 1) := by
        have h1 : (slot + 1) * (K + 1) = slot * (K + 1) + (K + 1) := by ring
        omega
      have hA_3 : getIReg stA.1 3 = slot * (K + 1) + n := by
        dsimp only [stA, setIRegCap]
        rw [getIReg_set_eq hvn.1.1.2.2.2.1 (by unfold numIRegs; omega),
            h6n, h4n, hr2n, hcapn]
        exact Nat.min_eq_left (by change slot * (K + 1) + n ≤ ctrlMemCap st.1; omega)
      have hA_ir : ∀ k < numIRegs, k ≠ 3 → getIReg stA.1 k = getIReg stn.1 k := fun k hk h3 =>
        getIReg_set_ne hvn.1.1.2.2.2.1 hk h3
      obtain ⟨hvB, hB_rs, hB_mem, hB_s0, hB_ir, _⟩ := memReadToSRegFn_spec hvA (by rw [hA_3]; omega)
      have hB_2 : getIReg stB.1 2 = n := by
        rw [hB_ir 2 (by unfold numIRegs; omega) (by decide) (by decide),
            hA_ir 2 (by unfold numIRegs; omega) (by decide), hr2n]
      have hvC := memValidPres_runScan 11 col 2 0 ctx (K + 1) B Mlen stB hvB
      have hC_ir : ∀ k < numIRegs, k ≠ 0 → getIReg stC.1 k = getIReg stB.1 k := fun k hk h0 =>
        runScanFn_getIReg_ne 11 col 2 0 hvB.1 hk h0
      have hC_4 : getIReg stC.1 4 = K + 1 := hvC.1.1.2.2.2.2.2.1
      have hvD := memValidPres_incIReg (r := 2) (by decide) (by decide) (by decide) ctx (K + 1) B Mlen stC hvC
      have hD_ir : ∀ k < numIRegs, k ≠ 2 → getIReg (incIRegFn 2 stC.1) k = getIReg stC.1 k := fun k hk h2 =>
        getIReg_set_ne hvC.1.1.2.2.2.1 hk h2
      have hD_2 : getIReg (incIRegFn 2 stC.1) 2 = n + 1 := by
        unfold incIRegFn
        rw [getIReg_set_eq hvC.1.1.2.2.2.1 (by unfold numIRegs; omega),
            hC_4, hC_ir 2 (by unfold numIRegs; omega) (by decide), hB_2,
            if_pos (by omega)]
      refine ⟨hvD, by change stB.2.2 = st.2.2; rw [hB_mem, hmemn], hD_2, fun k hk h0 h1 h2 h3 => ?_,
        fun j hj => ?_, fun j hj hge => ?_, fun s hs hsc j hj => ?_⟩
      · change getIReg (incIRegFn 2 stC.1) k = getIReg st.1 k
        rw [hD_ir k hk h2, hC_ir k hk h0, hB_ir k hk h0 h1, hA_ir k hk h3, hirn k hk h0 h1 h2 h3]
      · change readEntry ctx (runScanFn 11 col 2 0 (stB.1, stB.2.1)).2 j col = _
        rw [runScanFn_readEntry_writeAt hvB.1 (by omega) hcol (by unfold numIRegs; omega) (by decide),
            hB_2, hB_s0, hA_3, hB_rs, hmemn]
        by_cases hjn : j = n
        · subst hjn; simp
        · simp only [hjn, ↓reduceIte]; exact hdone j (by omega)
      · change readEntry ctx (runScanFn 11 col 2 0 (stB.1, stB.2.1)).2 j col = _
        rw [runScanFn_readEntry_writeAt hvB.1 hj hcol (by unfold numIRegs; omega) (by decide),
            hB_2, hB_rs, if_neg (by omega)]
        exact hrem j hj (by omega)
      · change readEntry ctx (runScanFn 11 col 2 0 (stB.1, stB.2.1)).2 j s = _
        rw [runScanFn_readEntry_ne hvB.1 hj hs hsc (by intro h17; cases h17), hB_rs]
        exact hother s hs hsc j hj
  obtain ⟨hvf, hmemf, _, hirf, hdonef, _, hotherf⟩ := hinv (K + 1) le_rfl
  have hv_res := memValidPres_zeroIReg (r := 2) (by decide) (by decide) (by decide) ctx (K + 1) B Mlen _ hvf
  refine ⟨by simpa [loadSeriesAtFn, h4] using hv_res,
    by simpa [loadSeriesAtFn, h4] using hmemf,
    fun k hk h0 h1 h2 h3 => by
      change getIReg (zeroIRegFn 2 ((loadSeriesStepFn col off)^[getIReg st.1 4] st0).1) k = _
      rw [h4]
      exact (getIReg_set_ne hvf.1.1.2.2.2.1 hk h2).trans (hirf k hk h0 h1 h2 h3),
    by simpa [loadSeriesAtFn, h4] using hdonef,
    by simpa [loadSeriesAtFn, h4] using hotherf⟩

/-- Exact semantics of `storeSeriesAtFn col off` when `(getIReg st.1 6 + off + 1) * (K + 1) ≤ Mlen`
and `≤ ctrlMemCap st.1`. -/
theorem storeSeriesAtFn_spec {col off : ℕ} {ctx : RingCtx} {K B Mlen : ℕ} {st : MemState}
    (hv : ValidMemState ctx (K + 1) B Mlen st)
    (hbound : (getIReg st.1 6 + off + 1) * (K + 1) ≤ Mlen)
    (hcap : (getIReg st.1 6 + off + 1) * (K + 1) ≤ ctrlMemCap st.1) :
    let res := storeSeriesAtFn col off st
    ValidMemState ctx (K + 1) B Mlen res ∧
    res.2.1 = st.2.1 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → getIReg res.1 k = getIReg st.1 k) ∧
    (∀ j < K + 1, res.2.2.getD ((getIReg st.1 6 + off) * (K + 1) + j) (rZero ctx.2.length) =
      readEntry ctx st.2.1 j col) ∧
    (∀ idx < Mlen, (idx < (getIReg st.1 6 + off) * (K + 1) ∨
        (getIReg st.1 6 + off + 1) * (K + 1) ≤ idx) →
      res.2.2.getD idx (rZero ctx.2.length) = st.2.2.getD idx (rZero ctx.2.length)) := by
  set slot := getIReg st.1 6 + off
  have h4 : getIReg st.1 4 = K + 1 := hv.1.1.2.2.2.2.2.1
  set st0 : MemState := (zeroIRegFn 2 st.1, st.2.1, st.2.2)
  have hv0 := memValidPres_zeroIReg (r := 2) (by decide) (by decide) (by decide) ctx (K + 1) B Mlen st hv
  have hst0_ir : ∀ k < numIRegs, k ≠ 2 → getIReg st0.1 k = getIReg st.1 k := fun k hk h2 =>
    getIReg_set_ne hv.1.1.2.2.2.1 hk h2
  have hst0_2 : getIReg st0.1 2 = 0 := getIReg_set_eq hv.1.1.2.2.2.1 (by unfold numIRegs; omega)
  have hinv : ∀ n ≤ K + 1,
      let stn := (storeSeriesStepFn col off)^[n] st0
      ValidMemState ctx (K + 1) B Mlen stn ∧
      stn.2.1 = st.2.1 ∧
      getIReg stn.1 2 = n ∧
      (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → getIReg stn.1 k = getIReg st.1 k) ∧
      (∀ j < n, stn.2.2.getD (slot * (K + 1) + j) (rZero ctx.2.length) = readEntry ctx st.2.1 j col) ∧
      (∀ idx < Mlen, (idx < slot * (K + 1) ∨ slot * (K + 1) + n ≤ idx) →
        stn.2.2.getD idx (rZero ctx.2.length) = st.2.2.getD idx (rZero ctx.2.length)) := by
    intro n hn
    induction n with
    | zero =>
      refine ⟨hv0, rfl, hst0_2, fun k hk _ _ h2 _ => hst0_ir k hk h2,
        fun j hj => by omega, fun _ _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨hvn, hrsn, hr2n, hirn, hdone, hother⟩ := ih (by omega)
      set stn := (storeSeriesStepFn col off)^[n] st0
      rw [Function.iterate_succ_apply']
      set stA : MemState := (setIRegCap 3 (fun c => (getIReg c 6 + off) * getIReg c 4 + getIReg c 2) stn.1,
        stn.2.1, stn.2.2)
      set stB := liftAoS (runScanFn 10 col 2 0) stA
      set stC := memWriteFromSRegFn stB
      have hvA := memValidPres_setIRegCap (r := 3) (by decide) (by decide) (by decide)
        (fun c => (getIReg c 6 + off) * getIReg c 4 + getIReg c 2) ctx (K + 1) B Mlen stn hvn
      have h4n : getIReg stn.1 4 = K + 1 := hvn.1.1.2.2.2.2.2.1
      have hcapn : ctrlMemCap stn.1 = ctrlMemCap st.1 := by
        unfold ctrlMemCap
        rw [hirn 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide),
            hirn 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide),
            h4n, h4]
      have h6n : getIReg stn.1 6 = getIReg st.1 6 :=
        hirn 6 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide)
      have hbound_s : (slot + 1) * (K + 1) ≤ Mlen := hbound
      have hcap_s : (slot + 1) * (K + 1) ≤ ctrlMemCap st.1 := hcap
      have hpos_le : slot * (K + 1) + n < (slot + 1) * (K + 1) := by
        have h1 : (slot + 1) * (K + 1) = slot * (K + 1) + (K + 1) := by ring
        omega
      have hA_3 : getIReg stA.1 3 = slot * (K + 1) + n := by
        dsimp only [stA, setIRegCap]
        rw [getIReg_set_eq hvn.1.1.2.2.2.1 (by unfold numIRegs; omega),
            h6n, h4n, hr2n, hcapn]
        exact Nat.min_eq_left (by change slot * (K + 1) + n ≤ ctrlMemCap st.1; omega)
      have hA_ir : ∀ k < numIRegs, k ≠ 3 → getIReg stA.1 k = getIReg stn.1 k := fun k hk h3 =>
        getIReg_set_ne hvn.1.1.2.2.2.1 hk h3
      have hA_2 : getIReg stA.1 2 = n := (hA_ir 2 (by unfold numIRegs; omega) (by decide)).trans hr2n
      rcases hB_eq : runScanFn 10 col 2 0 (stA.1, stA.2.1) with ⟨cB, rsB⟩
      obtain ⟨_, hB_rs, hB_ir, _, hB_s0⟩ := step_runScan_readAt hvA.1 hB_eq
        (by unfold numIRegs; omega) (by decide) (by unfold numSRegs; omega) (by rw [hA_2]; omega)
      have hstB_eq : stB = (cB, rsB, stA.2.2) := by simp [stB, liftAoS, hB_eq]
      have hvB := memValidPres_runScan 10 col 2 0 ctx (K + 1) B Mlen stA hvA
      have hB_ir' : ∀ k < numIRegs, k ≠ 0 → getIReg stB.1 k = getIReg stA.1 k := fun k hk h0 => by
        rw [hstB_eq]; exact hB_ir k hk h0
      have hB_3 : getIReg stB.1 3 = slot * (K + 1) + n :=
        (hB_ir' 3 (by unfold numIRegs; omega) (by decide)).trans hA_3
      obtain ⟨hvC, hC_rs, hC_mem, hC_ir, _⟩ := memWriteFromSRegFn_spec hvB (by rw [hB_3]; omega)
      have hC_4 : getIReg stC.1 4 = K + 1 := hvC.1.1.2.2.2.2.2.1
      have hvD := memValidPres_incIReg (r := 2) (by decide) (by decide) (by decide) ctx (K + 1) B Mlen stC hvC
      have hD_ir : ∀ k < numIRegs, k ≠ 2 → getIReg (incIRegFn 2 stC.1) k = getIReg stC.1 k := fun k hk h2 =>
        getIReg_set_ne hvC.1.1.2.2.2.1 hk h2
      have hD_2 : getIReg (incIRegFn 2 stC.1) 2 = n + 1 := by
        unfold incIRegFn
        rw [getIReg_set_eq hvC.1.1.2.2.2.1 (by unfold numIRegs; omega),
            hC_4, hC_ir 2 (by unfold numIRegs; omega) (by decide) (by decide),
            hB_ir' 2 (by unfold numIRegs; omega) (by decide), hA_2, if_pos (by omega)]
      have hB_rs' : stB.2.1 = st.2.1 := by rw [hstB_eq]; exact hB_rs.trans hrsn
      have hB_mem' : stB.2.2 = stn.2.2 := by rw [hstB_eq]
      have hB_s0' : getSReg stB.1 0 = readEntry ctx st.2.1 n col := by
        rw [hstB_eq]; dsimp only; rw [hB_s0, hA_2]; exact congrArg (fun r => readEntry ctx r n col) hrsn
      have hmemC_eq : stC.2.2 = listSet stn.2.2 (slot * (K + 1) + n) (readEntry ctx st.2.1 n col) := by
        rw [hC_mem, hB_3, hB_mem', hB_s0']
      refine ⟨hvD, by change stC.2.1 = st.2.1; rw [hC_rs, hB_rs'], hD_2,
        fun k hk h0 h1 h2 h3 => ?_, fun j hj => ?_, fun idx hidx hout => ?_⟩
      · change getIReg (incIRegFn 2 stC.1) k = getIReg st.1 k
        rw [hD_ir k hk h2, hC_ir k hk h0 h1, hB_ir' k hk h0, hA_ir k hk h3, hirn k hk h0 h1 h2 h3]
      · change stC.2.2.getD (slot * (K + 1) + j) (rZero ctx.2.length) = _
        rw [hmemC_eq, listSet_getD stn.2.2 _ _ _ _ (by rw [hvn.2.1]; omega)]
        by_cases hjn : j = n
        · subst hjn; simp
        · simp only [show slot * (K + 1) + j ≠ slot * (K + 1) + n by omega, ↓reduceIte]
          exact hdone j (by omega)
      · change stC.2.2.getD idx (rZero ctx.2.length) = _
        rw [hmemC_eq, listSet_getD stn.2.2 _ _ _ _ (by rw [hvn.2.1]; omega)]
        rw [if_neg (by omega)]
        exact hother idx hidx (by omega)
  obtain ⟨hvf, hrsf, _, hirf, hdonef, hotherf⟩ := hinv (K + 1) le_rfl
  have hv_res := memValidPres_zeroIReg (r := 2) (by decide) (by decide) (by decide) ctx (K + 1) B Mlen _ hvf
  refine ⟨by simpa [storeSeriesAtFn, h4] using hv_res,
    by simpa [storeSeriesAtFn, h4] using hrsf,
    fun k hk h0 h1 h2 h3 => by
      change getIReg (zeroIRegFn 2 ((storeSeriesStepFn col off)^[getIReg st.1 4] st0).1) k = _
      rw [h4]
      exact (getIReg_set_ne hvf.1.1.2.2.2.1 hk h2).trans (hirf k hk h0 h1 h2 h3),
    by simpa [storeSeriesAtFn, h4] using hdonef,
    fun idx hidx hout => by
      have hmul : slot * (K + 1) + (K + 1) = (getIReg st.1 6 + off + 1) * (K + 1) := by
        dsimp only [slot]; ring
      have h := hotherf idx hidx (by rw [hmul]; exact hout)
      simpa [storeSeriesAtFn, h4] using h⟩

/-- Load a `BddPair` of series from memory slots `(ireg[6], ireg[6] + 1)` into AoS pair `(p.1, p.2)`. -/
def loadPairFn (p : ℕ × ℕ) : MemState → MemState :=
  loadSeriesAtFn p.2 1 ∘ loadSeriesAtFn p.1 0

/-- Store an AoS `BddPair` `(p.1, p.2)` into memory slots `(ireg[6], ireg[6] + 1)`. -/
def storePairFn (p : ℕ × ℕ) : MemState → MemState :=
  storeSeriesAtFn p.2 1 ∘ storeSeriesAtFn p.1 0

lemma memValidPres_loadPair (p : ℕ × ℕ) : MemValidPres (loadPairFn p) :=
  (memValidPres_loadSeriesAt p.1 0).seq (memValidPres_loadSeriesAt p.2 1)

lemma memRealizes_loadPair (p : ℕ × ℕ) : MemRealizes (loadPairFn p) 1 2 :=
  ((memRealizes_loadSeriesAt p.1 0).seq (memValidPres_loadSeriesAt p.1 0)
    (memRealizes_loadSeriesAt p.2 1)).mono (by decide) (by decide)

lemma memValidPres_storePair (p : ℕ × ℕ) : MemValidPres (storePairFn p) :=
  (memValidPres_storeSeriesAt p.1 0).seq (memValidPres_storeSeriesAt p.2 1)

lemma memRealizes_storePair (p : ℕ × ℕ) : MemRealizes (storePairFn p) 1 2 :=
  ((memRealizes_storeSeriesAt p.1 0).seq (memValidPres_storeSeriesAt p.1 0)
    (memRealizes_storeSeriesAt p.2 1)).mono (by decide) (by decide)

/-! ### Jet-Ring Semantics & AoS `BddPair` Series Operations (Using `seriesMulFn`) -/

/-- The quotient jet ring `R⟦X⟧ / (X^(K+1))` over `R = (ℤ / M₀ ℤ)[X] / (ctxPoly ctx.1 ctx.2)`. -/
abbrev JetR (ctx : RingCtx) (K : ℕ) :=
  PowerSeries (AdjoinRoot (ctxPoly ctx.1 ctx.2)) ⧸
    Ideal.span ({(PowerSeries.X : PowerSeries (AdjoinRoot (ctxPoly ctx.1 ctx.2))) ^ (K + 1)} :
      Set (PowerSeries (AdjoinRoot (ctxPoly ctx.1 ctx.2))))

/-- Evaluate AoS column `col` as an element of `JetR ctx K`. -/
noncomputable def colJet (ctx : RingCtx) (K col : ℕ) (rs : List Row) : JetR ctx K :=
  ECIdentity.Uniqueness.cut (AdjoinRoot (ctxPoly ctx.1 ctx.2)) K
    (toPowerSeries (evalColSeries (ctxPoly ctx.1 ctx.2) ctx col K rs))

/-- Evaluate an AoS pair of columns `(p.1, p.2)` as `BddPair (JetR ctx K)`. -/
noncomputable def pairJet (ctx : RingCtx) (K : ℕ) (p : ℕ × ℕ) (rs : List Row) :
    BddPair (JetR ctx K) :=
  (colJet ctx K p.1 rs, colJet ctx K p.2 rs)

/-- Evaluate memory series slot `slot` (`mem[slot*(K+1) .. slot*(K+1)+K]`) as `JetR ctx K`. -/
noncomputable def memSeriesJet (ctx : RingCtx) (K slot : ℕ) (mem : List RingElem) : JetR ctx K :=
  ECIdentity.Uniqueness.cut (AdjoinRoot (ctxPoly ctx.1 ctx.2)) K
    (toPowerSeries fun j : Fin (K + 1) =>
      evalElem (ctxPoly ctx.1 ctx.2) (mem.getD (slot * (K + 1) + j.val) (rZero ctx.2.length)))

/-- Evaluate a memory `BddPair` at consecutive slots `(slot, slot + 1)` as `BddPair (JetR ctx K)`. -/
noncomputable def memPairJet (ctx : RingCtx) (K slot : ℕ) (mem : List RingElem) :
    BddPair (JetR ctx K) :=
  (memSeriesJet ctx K slot mem, memSeriesJet ctx K (slot + 1) mem)

lemma cut_toPowerSeries_seriesZero {R : Type*} [CommRing R] (K : ℕ) :
    ECIdentity.Uniqueness.cut R K (toPowerSeries (seriesZero (R := R) (K := K))) = 0 := by
  rw [← truncSeries_zero K, cut_toPowerSeries_truncSeries, map_zero]

lemma cut_toPowerSeries_seriesConst {R : Type*} [CommRing R] (K : ℕ) (a : R) :
    ECIdentity.Uniqueness.cut R K (toPowerSeries (seriesConst (R := R) (K := K) a)) =
      ECIdentity.Uniqueness.cut R K (PowerSeries.C a) := by
  have h : seriesConst (R := R) (K := K) a = truncSeries K (PowerSeries.C a) := by
    funext ⟨j, hj⟩
    simp only [seriesConst, truncSeries, PowerSeries.coeff_C]
  rw [h, cut_toPowerSeries_truncSeries]

lemma cut_toPowerSeries_seriesConst_one {R : Type*} [CommRing R] (K : ℕ) :
    ECIdentity.Uniqueness.cut R K (toPowerSeries (seriesConst (R := R) (K := K) 1)) = 1 := by
  rw [cut_toPowerSeries_seriesConst, map_one, map_one]

lemma cut_toPowerSeries_seriesAdd {R : Type*} [CommRing R] (K : ℕ) (f g : TruncSeries R K) :
    ECIdentity.Uniqueness.cut R K (toPowerSeries (seriesAdd f g)) =
      ECIdentity.Uniqueness.cut R K (toPowerSeries f) +
      ECIdentity.Uniqueness.cut R K (toPowerSeries g) := by
  conv_lhs => rw [← truncSeries_toPowerSeries f, ← truncSeries_toPowerSeries g, seriesAdd_agrees]
  rw [cut_toPowerSeries_truncSeries, map_add]

lemma cut_toPowerSeries_seriesSub {R : Type*} [CommRing R] (K : ℕ) (f g : TruncSeries R K) :
    ECIdentity.Uniqueness.cut R K (toPowerSeries (seriesSub f g)) =
      ECIdentity.Uniqueness.cut R K (toPowerSeries f) -
      ECIdentity.Uniqueness.cut R K (toPowerSeries g) := by
  conv_lhs => rw [← truncSeries_toPowerSeries f, ← truncSeries_toPowerSeries g, seriesSub_agrees]
  rw [cut_toPowerSeries_truncSeries, map_sub]

lemma cut_toPowerSeries_seriesMul' {R : Type*} [CommRing R] (K : ℕ) (f g : TruncSeries R K) :
    ECIdentity.Uniqueness.cut R K (toPowerSeries (seriesMul f g)) =
      ECIdentity.Uniqueness.cut R K (toPowerSeries f) *
      ECIdentity.Uniqueness.cut R K (toPowerSeries g) := by
  rw [cut_toPowerSeries_seriesMul, map_mul]

/-- Jet-level specification of `loadSeriesAtFn col off`. -/
lemma loadSeriesAtFn_jet {col off : ℕ} {ctx : RingCtx} {K B Mlen : ℕ} {st : MemState}
    (hv : ValidMemState ctx (K + 1) B Mlen st) (hcol : col < numSlots)
    (hbound : (getIReg st.1 6 + off + 1) * (K + 1) ≤ Mlen)
    (hcap : (getIReg st.1 6 + off + 1) * (K + 1) ≤ ctrlMemCap st.1) :
    let res := loadSeriesAtFn col off st
    ValidMemState ctx (K + 1) B Mlen res ∧
    res.2.2 = st.2.2 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → getIReg res.1 k = getIReg st.1 k) ∧
    colJet ctx K col res.2.1 = memSeriesJet ctx K (getIReg st.1 6 + off) st.2.2 ∧
    (∀ s < numSlots, s ≠ col → colJet ctx K s res.2.1 = colJet ctx K s st.2.1) := by
  obtain ⟨hv', hmem', hir', hcol', hoth'⟩ := loadSeriesAtFn_spec hv hcol hbound hcap
  refine ⟨hv', hmem', hir', ?_, fun s hs hsc => ?_⟩
  · unfold colJet memSeriesJet
    congr 2; funext ⟨j, hj⟩
    simp only [evalColSeries, hcol' j hj]
  · unfold colJet
    congr 2; funext ⟨j, hj⟩
    simp only [evalColSeries, hoth' s hs hsc j hj]

/-- Jet-level specification of `storeSeriesAtFn col off`. -/
lemma storeSeriesAtFn_jet {col off : ℕ} {ctx : RingCtx} {K B Mlen : ℕ} {st : MemState}
    (hv : ValidMemState ctx (K + 1) B Mlen st)
    (hbound : (getIReg st.1 6 + off + 1) * (K + 1) ≤ Mlen)
    (hcap : (getIReg st.1 6 + off + 1) * (K + 1) ≤ ctrlMemCap st.1) :
    let res := storeSeriesAtFn col off st
    ValidMemState ctx (K + 1) B Mlen res ∧
    res.2.1 = st.2.1 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → getIReg res.1 k = getIReg st.1 k) ∧
    memSeriesJet ctx K (getIReg st.1 6 + off) res.2.2 = colJet ctx K col st.2.1 ∧
    (∀ sl, sl ≠ getIReg st.1 6 + off → (sl + 1) * (K + 1) ≤ Mlen →
      memSeriesJet ctx K sl res.2.2 = memSeriesJet ctx K sl st.2.2) ∧
    (∀ idx < Mlen, (getIReg st.1 6 + off + 1) * (K + 1) ≤ idx →
      res.2.2.getD idx (rZero ctx.2.length) = st.2.2.getD idx (rZero ctx.2.length)) := by
  obtain ⟨hv', hrs', hir', hwr', hoth'⟩ := storeSeriesAtFn_spec hv hbound hcap
  refine ⟨hv', hrs', hir', ?_, fun sl hsl hslM => ?_, fun idx hidx hge => hoth' idx hidx (Or.inr hge)⟩
  · unfold memSeriesJet colJet
    congr 2; funext ⟨j, hj⟩
    simp only [evalColSeries, hwr' j hj]
  · unfold memSeriesJet
    congr 2; funext ⟨j, hj⟩
    have hidx : sl * (K + 1) + j < Mlen := by
      have : sl * (K + 1) + j < (sl + 1) * (K + 1) := by rw [Nat.add_mul, one_mul]; omega
      omega
    have hout : sl * (K + 1) + j < (getIReg st.1 6 + off) * (K + 1) ∨
        (getIReg st.1 6 + off + 1) * (K + 1) ≤ sl * (K + 1) + j := by
      rcases Nat.lt_or_gt_of_ne hsl with hlt | hgt
      · left
        have h1 : (sl + 1) * (K + 1) ≤ (getIReg st.1 6 + off) * (K + 1) :=
          Nat.mul_le_mul_right (K + 1) hlt
        have h2 : sl * (K + 1) + j < (sl + 1) * (K + 1) := by rw [Nat.add_mul, one_mul]; omega
        omega
      · right
        have h1 : (getIReg st.1 6 + off + 1) * (K + 1) ≤ sl * (K + 1) :=
          Nat.mul_le_mul_right (K + 1) hgt
        omega
    rw [hoth' _ hidx hout]

/-- Jet-level specification of `loadPairFn p` (`p.1 ≠ p.2`). -/
lemma loadPairFn_jet {p : ℕ × ℕ} (hp1 : p.1 < numSlots) (hp2 : p.2 < numSlots) (hne : p.1 ≠ p.2)
    {ctx : RingCtx} {K B Mlen : ℕ} {st : MemState}
    (hv : ValidMemState ctx (K + 1) B Mlen st)
    (hbound : (getIReg st.1 6 + 2) * (K + 1) ≤ Mlen)
    (hcap : (getIReg st.1 6 + 2) * (K + 1) ≤ ctrlMemCap st.1) :
    let res := loadPairFn p st
    ValidMemState ctx (K + 1) B Mlen res ∧
    res.2.2 = st.2.2 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → getIReg res.1 k = getIReg st.1 k) ∧
    pairJet ctx K p res.2.1 = memPairJet ctx K (getIReg st.1 6) st.2.2 ∧
    (∀ s < numSlots, s ≠ p.1 → s ≠ p.2 → colJet ctx K s res.2.1 = colJet ctx K s st.2.1) := by
  have hb0 : (getIReg st.1 6 + 0 + 1) * (K + 1) ≤ Mlen :=
    (Nat.mul_le_mul_right (K + 1) (by omega)).trans hbound
  have hc0 : (getIReg st.1 6 + 0 + 1) * (K + 1) ≤ ctrlMemCap st.1 :=
    (Nat.mul_le_mul_right (K + 1) (by omega)).trans hcap
  obtain ⟨hv1, hmem1, hir1, hcol1, hoth1⟩ := loadSeriesAtFn_jet (col := p.1) (off := 0) hv hp1 hb0 hc0
  set st1 := loadSeriesAtFn p.1 0 st
  have h6_1 : getIReg st1.1 6 = getIReg st.1 6 :=
    hir1 6 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide)
  have h4_1 : getIReg st1.1 4 = K + 1 := hv1.1.1.2.2.2.2.2.1
  have h4_0 : getIReg st.1 4 = K + 1 := hv.1.1.2.2.2.2.2.1
  have hcap1 : ctrlMemCap st1.1 = ctrlMemCap st.1 := by
    unfold ctrlMemCap
    rw [hir1 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide),
        hir1 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide),
        h4_1, h4_0]
  have hb1 : (getIReg st1.1 6 + 1 + 1) * (K + 1) ≤ Mlen := by rw [h6_1]; exact hbound
  have hc1 : (getIReg st1.1 6 + 1 + 1) * (K + 1) ≤ ctrlMemCap st1.1 := by rw [h6_1, hcap1]; exact hcap
  obtain ⟨hv2, hmem2, hir2, hcol2, hoth2⟩ := loadSeriesAtFn_jet (col := p.2) (off := 1) hv1 hp2 hb1 hc1
  refine ⟨hv2, hmem2.trans hmem1,
    fun k hk h0 h1 h2 h3 => (hir2 k hk h0 h1 h2 h3).trans (hir1 k hk h0 h1 h2 h3),
    ?_, fun s hs hs1 hs2 => (hoth2 s hs hs2).trans (hoth1 s hs hs1)⟩
  dsimp only [loadPairFn, Function.comp_apply, pairJet, memPairJet]
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · change colJet ctx K p.1 (loadSeriesAtFn p.2 1 st1).2.1 = _
    rw [hoth2 p.1 hp1 hne, hcol1, Nat.add_zero]
  · change colJet ctx K p.2 (loadSeriesAtFn p.2 1 st1).2.1 = _
    rw [hcol2, h6_1, hmem1]

/-- Jet-level specification of `storePairFn p`. -/
lemma storePairFn_jet {p : ℕ × ℕ} {ctx : RingCtx} {K B Mlen : ℕ} {st : MemState}
    (hv : ValidMemState ctx (K + 1) B Mlen st)
    (hbound : (getIReg st.1 6 + 2) * (K + 1) ≤ Mlen)
    (hcap : (getIReg st.1 6 + 2) * (K + 1) ≤ ctrlMemCap st.1) :
    let res := storePairFn p st
    ValidMemState ctx (K + 1) B Mlen res ∧
    res.2.1 = st.2.1 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → getIReg res.1 k = getIReg st.1 k) ∧
    memPairJet ctx K (getIReg st.1 6) res.2.2 = pairJet ctx K p st.2.1 ∧
    (∀ sl, sl ≠ getIReg st.1 6 → sl ≠ getIReg st.1 6 + 1 → (sl + 1) * (K + 1) ≤ Mlen →
      memSeriesJet ctx K sl res.2.2 = memSeriesJet ctx K sl st.2.2) ∧
    (∀ idx < Mlen, (getIReg st.1 6 + 2) * (K + 1) ≤ idx →
      res.2.2.getD idx (rZero ctx.2.length) = st.2.2.getD idx (rZero ctx.2.length)) := by
  have hb0 : (getIReg st.1 6 + 0 + 1) * (K + 1) ≤ Mlen :=
    (Nat.mul_le_mul_right (K + 1) (by omega)).trans hbound
  have hc0 : (getIReg st.1 6 + 0 + 1) * (K + 1) ≤ ctrlMemCap st.1 :=
    (Nat.mul_le_mul_right (K + 1) (by omega)).trans hcap
  obtain ⟨hv1, hrs1, hir1, hwr1, hoth1, hnz1⟩ := storeSeriesAtFn_jet (col := p.1) (off := 0) hv hb0 hc0
  set st1 := storeSeriesAtFn p.1 0 st
  have h6_1 : getIReg st1.1 6 = getIReg st.1 6 :=
    hir1 6 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide)
  have h4_1 : getIReg st1.1 4 = K + 1 := hv1.1.1.2.2.2.2.2.1
  have h4_0 : getIReg st.1 4 = K + 1 := hv.1.1.2.2.2.2.2.1
  have hcap1 : ctrlMemCap st1.1 = ctrlMemCap st.1 := by
    unfold ctrlMemCap
    rw [hir1 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide),
        hir1 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide),
        h4_1, h4_0]
  have hb1 : (getIReg st1.1 6 + 1 + 1) * (K + 1) ≤ Mlen := by rw [h6_1]; exact hbound
  have hc1 : (getIReg st1.1 6 + 1 + 1) * (K + 1) ≤ ctrlMemCap st1.1 := by rw [h6_1, hcap1]; exact hcap
  obtain ⟨hv2, hrs2, hir2, hwr2, hoth2, hnz2⟩ := storeSeriesAtFn_jet (col := p.2) (off := 1) hv1 hb1 hc1
  refine ⟨hv2, hrs2.trans hrs1,
    fun k hk h0 h1 h2 h3 => (hir2 k hk h0 h1 h2 h3).trans (hir1 k hk h0 h1 h2 h3),
    ?_, fun sl hsl0 hsl1 hslM => ?_, fun idx hidx hge => ?_⟩
  · dsimp only [storePairFn, Function.comp_apply, memPairJet, pairJet]
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · change memSeriesJet ctx K (getIReg st.1 6) (storeSeriesAtFn p.2 1 st1).2.2 = _
      have hkeep0 := hoth2 (getIReg st.1 6) (by rw [h6_1]; omega) (by omega)
      rw [hkeep0, ← Nat.add_zero (getIReg st.1 6), hwr1]
    · change memSeriesJet ctx K (getIReg st.1 6 + 1) (storeSeriesAtFn p.2 1 st1).2.2 = _
      rw [← h6_1, hwr2, hrs1]
  · change memSeriesJet ctx K sl (storeSeriesAtFn p.2 1 st1).2.2 = _
    rw [hoth2 sl (by rw [h6_1]; exact hsl1) hslM, hoth1 sl (by omega) hslM]
  · change (storeSeriesAtFn p.2 1 st1).2.2.getD idx (rZero ctx.2.length) = _
    rw [hnz2 idx hidx (by rw [h6_1]; exact hge),
        hnz1 idx hidx ((Nat.mul_le_mul_right (K + 1) (by omega)).trans hge)]

/-! ### AoS Column Layout and `BddPair` Series Operations (Using `seriesMulFn`) -/

/-- Fixed AoS pair registers (`0..5`), scratch series columns (`6..9`), and denominator column (`10`). -/
abbrev pAcc1 : ℕ × ℕ := (0, 1)
abbrev pAcc2 : ℕ × ℕ := (2, 3)
abbrev pTmp1 : ℕ × ℕ := (4, 5)
abbrev colS0 : ℕ := 6
abbrev colS1 : ℕ := 7
abbrev colS2 : ℕ := 8
abbrev colMul : ℕ := 9
abbrev colDen : ℕ := 10

/-- Set AoS pair `p` to `bpOne = (1, 1)`. -/
def bpOneAoSFn (p : ℕ × ℕ) : MemState → MemState :=
  liftAoS (runScanFn 18 p.2 1 0) ∘ liftAoS (runScanFn 18 p.1 1 0)

/-- Set AoS pair `p` to `bpZero = (1, 0)`. -/
def bpZeroAoSFn (p : ℕ × ℕ) : MemState → MemState :=
  liftAoS (runScanFn 0 p.2 0 0) ∘ liftAoS (runScanFn 18 p.1 1 0)

/-- Set AoS pair `p` to `bpPoly (col src) = (1, src)`. -/
def bpPolyAoSFn (p : ℕ × ℕ) (src : ℕ) : MemState → MemState :=
  liftAoS (runScanFn 1 p.2 src 0) ∘ liftAoS (runScanFn 18 p.1 1 0)

/-- Copy AoS pair `src` into AoS pair `dst` (for disjoint pairs). -/
def bpCopyAoSFn (dst src : ℕ × ℕ) : MemState → MemState :=
  liftAoS (runScanFn 1 dst.2 src.2 0) ∘ liftAoS (runScanFn 1 dst.1 src.1 0)

/-- In-place negate AoS pair `p`: `(p.1, -p.2)`. Uses `colS0`. -/
def bpNegAoSFn (p : ℕ × ℕ) : MemState → MemState :=
  liftAoS (runScanFn 4 p.2 colS0 p.2) ∘ liftAoS (runScanFn 0 colS0 0 0)

/-- In-place `bpMul`: `p := bpMul p q = (p.1 * q.1, p.2 * q.2)` via `seriesMulFn`. Uses `colS0, colMul`. -/
def bpMulAoSFn (p q : ℕ × ℕ) : MemState → MemState :=
  liftAoS (runScanFn 1 p.2 colS0 0) ∘
  liftAoS (seriesMulFn colS0 p.2 q.2 colMul) ∘
  liftAoS (runScanFn 1 p.1 colS0 0) ∘
  liftAoS (seriesMulFn colS0 p.1 q.1 colMul)

/-- In-place `bpPow2`: `p := bpPow2 p = (p.1 * p.1, p.2 * p.2)` via `seriesMulFn`. Uses `colS0, colMul`. -/
def bpPow2AoSFn (p : ℕ × ℕ) : MemState → MemState :=
  bpMulAoSFn p p

/-- In-place `bpAdd`: `p := bpAdd p q = (p.1 * q.1, p.2 * q.1 + p.1 * q.2)` via `seriesMulFn`.
Uses `colS0, colS1, colS2, colMul`. -/
def bpAddAoSFn (p q : ℕ × ℕ) : MemState → MemState :=
  liftAoS (runScanFn 3 p.2 colS1 colS2) ∘
  liftAoS (runScanFn 1 p.1 colS0 0) ∘
  liftAoS (seriesMulFn colS2 p.1 q.2 colMul) ∘
  liftAoS (seriesMulFn colS1 p.2 q.1 colMul) ∘
  liftAoS (seriesMulFn colS0 p.1 q.1 colMul)

/-- In-place `bpSub`: `p := bpSub p q = (p.1 * q.1, p.2 * q.1 - p.1 * q.2)` via `seriesMulFn`.
Uses `colS0, colS1, colS2, colMul`. -/
def bpSubAoSFn (p q : ℕ × ℕ) : MemState → MemState :=
  liftAoS (runScanFn 4 p.2 colS1 colS2) ∘
  liftAoS (runScanFn 1 p.1 colS0 0) ∘
  liftAoS (seriesMulFn colS2 p.1 q.2 colMul) ∘
  liftAoS (seriesMulFn colS1 p.2 q.1 colMul) ∘
  liftAoS (seriesMulFn colS0 p.1 q.1 colMul)

/-- In-place `bpByPivot`: `h := bpByPivot piv h = (h.1 * piv.2, h.2 * piv.1)` via `seriesMulFn`.
Uses `colS0, colMul` (assumes `piv` and `h` are disjoint pairs). -/
def bpByPivotAoSFn (piv h : ℕ × ℕ) : MemState → MemState :=
  liftAoS (runScanFn 1 h.2 colS0 0) ∘
  liftAoS (seriesMulFn colS0 h.2 piv.1 colMul) ∘
  liftAoS (runScanFn 1 h.1 colS0 0) ∘
  liftAoS (seriesMulFn colS0 h.1 piv.2 colMul)

lemma memValidPres_bpOneAoS (p : ℕ × ℕ) : MemValidPres (bpOneAoSFn p) :=
  (memValidPres_runScan 18 p.1 1 0).seq (memValidPres_runScan 18 p.2 1 0)

lemma memRealizes_bpOneAoS (p : ℕ × ℕ) : MemRealizes (bpOneAoSFn p) 0 1 :=
  ((memRealizes_runScan 18 p.1 1 0).seq (memValidPres_runScan 18 p.1 1 0)
    (memRealizes_runScan 18 p.2 1 0)).mono (by decide) (by decide)

lemma memValidPres_bpZeroAoS (p : ℕ × ℕ) : MemValidPres (bpZeroAoSFn p) :=
  (memValidPres_runScan 18 p.1 1 0).seq (memValidPres_runScan 0 p.2 0 0)

lemma memRealizes_bpZeroAoS (p : ℕ × ℕ) : MemRealizes (bpZeroAoSFn p) 0 1 :=
  ((memRealizes_runScan 18 p.1 1 0).seq (memValidPres_runScan 18 p.1 1 0)
    (memRealizes_runScan 0 p.2 0 0)).mono (by decide) (by decide)

lemma memValidPres_bpPolyAoS (p : ℕ × ℕ) (src : ℕ) : MemValidPres (bpPolyAoSFn p src) :=
  (memValidPres_runScan 18 p.1 1 0).seq (memValidPres_runScan 1 p.2 src 0)

lemma memRealizes_bpPolyAoS (p : ℕ × ℕ) (src : ℕ) : MemRealizes (bpPolyAoSFn p src) 0 1 :=
  ((memRealizes_runScan 18 p.1 1 0).seq (memValidPres_runScan 18 p.1 1 0)
    (memRealizes_runScan 1 p.2 src 0)).mono (by decide) (by decide)

lemma memValidPres_bpCopyAoS (dst src : ℕ × ℕ) : MemValidPres (bpCopyAoSFn dst src) :=
  (memValidPres_runScan 1 dst.1 src.1 0).seq (memValidPres_runScan 1 dst.2 src.2 0)

lemma memRealizes_bpCopyAoS (dst src : ℕ × ℕ) : MemRealizes (bpCopyAoSFn dst src) 0 1 :=
  ((memRealizes_runScan 1 dst.1 src.1 0).seq (memValidPres_runScan 1 dst.1 src.1 0)
    (memRealizes_runScan 1 dst.2 src.2 0)).mono (by decide) (by decide)

lemma memValidPres_bpNegAoS (p : ℕ × ℕ) : MemValidPres (bpNegAoSFn p) :=
  (memValidPres_runScan 0 colS0 0 0).seq (memValidPres_runScan 4 p.2 colS0 p.2)

lemma memRealizes_bpNegAoS (p : ℕ × ℕ) : MemRealizes (bpNegAoSFn p) 0 1 :=
  ((memRealizes_runScan 0 colS0 0 0).seq (memValidPres_runScan 0 colS0 0 0)
    (memRealizes_runScan 4 p.2 colS0 p.2)).mono (by decide) (by decide)

lemma memValidPres_bpMulAoS (p q : ℕ × ℕ) : MemValidPres (bpMulAoSFn p q) :=
  (((memValidPres_seriesMul colS0 p.1 q.1 colMul).seq (memValidPres_runScan 1 p.1 colS0 0)).seq
    (memValidPres_seriesMul colS0 p.2 q.2 colMul)).seq (memValidPres_runScan 1 p.2 colS0 0)

lemma memRealizes_bpMulAoS (p q : ℕ × ℕ) : MemRealizes (bpMulAoSFn p q) 0 2 :=
  (((memRealizes_seriesMul colS0 p.1 q.1 colMul).seq (memValidPres_seriesMul colS0 p.1 q.1 colMul)
      (memRealizes_runScan 1 p.1 colS0 0)).seq
    ((memValidPres_seriesMul colS0 p.1 q.1 colMul).seq (memValidPres_runScan 1 p.1 colS0 0))
    ((memRealizes_seriesMul colS0 p.2 q.2 colMul).seq (memValidPres_seriesMul colS0 p.2 q.2 colMul)
      (memRealizes_runScan 1 p.2 colS0 0))).mono (by decide) (by decide)

lemma memValidPres_bpPow2AoS (p : ℕ × ℕ) : MemValidPres (bpPow2AoSFn p) :=
  memValidPres_bpMulAoS p p

lemma memRealizes_bpPow2AoS (p : ℕ × ℕ) : MemRealizes (bpPow2AoSFn p) 0 2 :=
  memRealizes_bpMulAoS p p

lemma memValidPres_bpAddAoS (p q : ℕ × ℕ) : MemValidPres (bpAddAoSFn p q) :=
  ((((memValidPres_seriesMul colS0 p.1 q.1 colMul).seq
      (memValidPres_seriesMul colS1 p.2 q.1 colMul)).seq
    (memValidPres_seriesMul colS2 p.1 q.2 colMul)).seq
    (memValidPres_runScan 1 p.1 colS0 0)).seq
    (memValidPres_runScan 3 p.2 colS1 colS2)

lemma memRealizes_bpAddAoS (p q : ℕ × ℕ) : MemRealizes (bpAddAoSFn p q) 0 2 := by
  have h1 := memRealizes_seriesMul colS0 p.1 q.1 colMul
  have hp1 := memValidPres_seriesMul colS0 p.1 q.1 colMul
  have h2 := memRealizes_seriesMul colS1 p.2 q.1 colMul
  have hp2 := memValidPres_seriesMul colS1 p.2 q.1 colMul
  have h3 := memRealizes_seriesMul colS2 p.1 q.2 colMul
  have hp3 := memValidPres_seriesMul colS2 p.1 q.2 colMul
  have h4 := memRealizes_runScan 1 p.1 colS0 0
  have hp4 := memValidPres_runScan 1 p.1 colS0 0
  have h5 := memRealizes_runScan 3 p.2 colS1 colS2
  exact ((((h1.seq hp1 h2).seq (hp1.seq hp2) h3).seq ((hp1.seq hp2).seq hp3) h4).seq
    (((hp1.seq hp2).seq hp3).seq hp4) h5).mono (by decide) (by decide)

lemma memValidPres_bpSubAoS (p q : ℕ × ℕ) : MemValidPres (bpSubAoSFn p q) :=
  ((((memValidPres_seriesMul colS0 p.1 q.1 colMul).seq
      (memValidPres_seriesMul colS1 p.2 q.1 colMul)).seq
    (memValidPres_seriesMul colS2 p.1 q.2 colMul)).seq
    (memValidPres_runScan 1 p.1 colS0 0)).seq
    (memValidPres_runScan 4 p.2 colS1 colS2)

lemma memRealizes_bpSubAoS (p q : ℕ × ℕ) : MemRealizes (bpSubAoSFn p q) 0 2 := by
  have h1 := memRealizes_seriesMul colS0 p.1 q.1 colMul
  have hp1 := memValidPres_seriesMul colS0 p.1 q.1 colMul
  have h2 := memRealizes_seriesMul colS1 p.2 q.1 colMul
  have hp2 := memValidPres_seriesMul colS1 p.2 q.1 colMul
  have h3 := memRealizes_seriesMul colS2 p.1 q.2 colMul
  have hp3 := memValidPres_seriesMul colS2 p.1 q.2 colMul
  have h4 := memRealizes_runScan 1 p.1 colS0 0
  have hp4 := memValidPres_runScan 1 p.1 colS0 0
  have h5 := memRealizes_runScan 4 p.2 colS1 colS2
  exact ((((h1.seq hp1 h2).seq (hp1.seq hp2) h3).seq ((hp1.seq hp2).seq hp3) h4).seq
    (((hp1.seq hp2).seq hp3).seq hp4) h5).mono (by decide) (by decide)

lemma memValidPres_bpByPivotAoS (piv h : ℕ × ℕ) : MemValidPres (bpByPivotAoSFn piv h) :=
  (((memValidPres_seriesMul colS0 h.1 piv.2 colMul).seq (memValidPres_runScan 1 h.1 colS0 0)).seq
    (memValidPres_seriesMul colS0 h.2 piv.1 colMul)).seq (memValidPres_runScan 1 h.2 colS0 0)

lemma memRealizes_bpByPivotAoS (piv h : ℕ × ℕ) : MemRealizes (bpByPivotAoSFn piv h) 0 2 :=
  (((memRealizes_seriesMul colS0 h.1 piv.2 colMul).seq (memValidPres_seriesMul colS0 h.1 piv.2 colMul)
      (memRealizes_runScan 1 h.1 colS0 0)).seq
    ((memValidPres_seriesMul colS0 h.1 piv.2 colMul).seq (memValidPres_runScan 1 h.1 colS0 0))
    ((memRealizes_seriesMul colS0 h.2 piv.1 colMul).seq (memValidPres_seriesMul colS0 h.2 piv.1 colMul)
      (memRealizes_runScan 1 h.2 colS0 0))).mono (by decide) (by decide)

/-! ### Jet-Ring Exactness Lemmas for All AoS `BddPair` Operations -/

/-- Helper: `colJet` after `runScanFn` on untouched column `s ≠ a`. -/
lemma colJet_runScan_ne {op a b d K B : ℕ} {ctx : RingCtx} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs) {s : ℕ} (hs : s < numSlots) (hne : s ≠ a) (hne17 : op ≠ 17) :
    colJet ctx K s (runScanFn op a b d (c, rs)).2 = colJet ctx K s rs := by
  unfold colJet
  rw [evalColSeries_runScan_ne hv hs hne (fun h => absurd h hne17)]

lemma bpOneAoSFn_jet {p : ℕ × ℕ} (hp1 : p.1 < 6) (hp2 : p.2 < 6) (hne : p.1 ≠ p.2)
    {ctx : RingCtx} {K B Mlen : ℕ} {st : MemState} (hv : ValidMemState ctx (K + 1) B Mlen st)
    (hdeg : 0 < ctx.2.length) :
    let res := bpOneAoSFn p st
    ValidMemState ctx (K + 1) B Mlen res ∧
    res.2.2 = st.2.2 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → getIReg res.1 k = getIReg st.1 k) ∧
    pairJet ctx K p res.2.1 = (bpOne : BddPair (JetR ctx K)) ∧
    (∀ s < numSlots, s ≠ p.1 → s ≠ p.2 → colJet ctx K s res.2.1 = colJet ctx K s st.2.1) := by
  have hp1s : p.1 < numSlots := by unfold numSlots; omega
  have hp2s : p.2 < numSlots := by unfold numSlots; omega
  set st1 := liftAoS (runScanFn 18 p.1 1 0) st
  have hv1 := memValidPres_runScan 18 p.1 1 0 ctx (K + 1) B Mlen st hv
  have hv2 := memValidPres_runScan 18 p.2 1 0 ctx (K + 1) B Mlen st1 hv1
  refine ⟨hv2, rfl, fun k hk h0 _ => ?_, ?_, fun s hs hs1 hs2 => ?_⟩
  · exact (runScanFn_getIReg_ne 18 p.2 1 0 hv1.1 hk h0).trans (runScanFn_getIReg_ne 18 p.1 1 0 hv.1 hk h0)
  · dsimp only [bpOneAoSFn, liftAoS, Function.comp_apply, pairJet, bpOne]
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · change colJet ctx K p.1 (runScanFn 18 p.2 1 0 (st1.1, st1.2.1)).2 = 1
      rw [colJet_runScan_ne (op := 18) hv1.1 hp1s hne (by decide)]
      dsimp only [st1, liftAoS, colJet]
      rw [evalColSeries_runScan_constNat hv.1 hp1s hdeg, Nat.cast_one, cut_toPowerSeries_seriesConst_one]
    · change colJet ctx K p.2 (runScanFn 18 p.2 1 0 (st1.1, st1.2.1)).2 = 1
      unfold colJet
      rw [evalColSeries_runScan_constNat hv1.1 hp2s hdeg, Nat.cast_one, cut_toPowerSeries_seriesConst_one]
  · exact (colJet_runScan_ne (op := 18) hv1.1 hs hs2 (by decide)).trans
      (colJet_runScan_ne (op := 18) hv.1 hs hs1 (by decide))

lemma bpZeroAoSFn_jet {p : ℕ × ℕ} (hp1 : p.1 < 6) (hp2 : p.2 < 6) (hne : p.1 ≠ p.2)
    {ctx : RingCtx} {K B Mlen : ℕ} {st : MemState} (hv : ValidMemState ctx (K + 1) B Mlen st)
    (hdeg : 0 < ctx.2.length) :
    let res := bpZeroAoSFn p st
    ValidMemState ctx (K + 1) B Mlen res ∧
    res.2.2 = st.2.2 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → getIReg res.1 k = getIReg st.1 k) ∧
    pairJet ctx K p res.2.1 = (bpZero : BddPair (JetR ctx K)) ∧
    (∀ s < numSlots, s ≠ p.1 → s ≠ p.2 → colJet ctx K s res.2.1 = colJet ctx K s st.2.1) := by
  have hp1s : p.1 < numSlots := by unfold numSlots; omega
  have hp2s : p.2 < numSlots := by unfold numSlots; omega
  set st1 := liftAoS (runScanFn 18 p.1 1 0) st
  have hv1 := memValidPres_runScan 18 p.1 1 0 ctx (K + 1) B Mlen st hv
  have hv2 := memValidPres_runScan 0 p.2 0 0 ctx (K + 1) B Mlen st1 hv1
  refine ⟨hv2, rfl, fun k hk h0 _ => ?_, ?_, fun s hs hs1 hs2 => ?_⟩
  · exact (runScanFn_getIReg_ne 0 p.2 0 0 hv1.1 hk h0).trans (runScanFn_getIReg_ne 18 p.1 1 0 hv.1 hk h0)
  · dsimp only [bpZeroAoSFn, liftAoS, Function.comp_apply, pairJet, bpZero]
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · change colJet ctx K p.1 (runScanFn 0 p.2 0 0 (st1.1, st1.2.1)).2 = 1
      rw [colJet_runScan_ne (op := 0) hv1.1 hp1s hne (by decide)]
      dsimp only [st1, liftAoS, colJet]
      rw [evalColSeries_runScan_constNat hv.1 hp1s hdeg, Nat.cast_one, cut_toPowerSeries_seriesConst_one]
    · change colJet ctx K p.2 (runScanFn 0 p.2 0 0 (st1.1, st1.2.1)).2 = 0
      unfold colJet
      rw [evalColSeries_runScan_zero hv1.1 hp2s, cut_toPowerSeries_seriesZero]
  · exact (colJet_runScan_ne (op := 0) hv1.1 hs hs2 (by decide)).trans
      (colJet_runScan_ne (op := 18) hv.1 hs hs1 (by decide))

lemma bpPolyAoSFn_jet {p : ℕ × ℕ} {src : ℕ} (hp1 : p.1 < 6) (hp2 : p.2 < 6) (hne : p.1 ≠ p.2)
    (hsrc : src < numSlots) (hsrc1 : src ≠ p.1)
    {ctx : RingCtx} {K B Mlen : ℕ} {st : MemState} (hv : ValidMemState ctx (K + 1) B Mlen st)
    (hdeg : 0 < ctx.2.length) :
    let res := bpPolyAoSFn p src st
    ValidMemState ctx (K + 1) B Mlen res ∧
    res.2.2 = st.2.2 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → getIReg res.1 k = getIReg st.1 k) ∧
    pairJet ctx K p res.2.1 = bpPoly (colJet ctx K src st.2.1) ∧
    (∀ s < numSlots, s ≠ p.1 → s ≠ p.2 → colJet ctx K s res.2.1 = colJet ctx K s st.2.1) := by
  have hp1s : p.1 < numSlots := by unfold numSlots; omega
  have hp2s : p.2 < numSlots := by unfold numSlots; omega
  set st1 := liftAoS (runScanFn 18 p.1 1 0) st
  have hv1 := memValidPres_runScan 18 p.1 1 0 ctx (K + 1) B Mlen st hv
  have hv2 := memValidPres_runScan 1 p.2 src 0 ctx (K + 1) B Mlen st1 hv1
  refine ⟨hv2, rfl, fun k hk h0 _ => ?_, ?_, fun s hs hs1 hs2 => ?_⟩
  · exact (runScanFn_getIReg_ne 1 p.2 src 0 hv1.1 hk h0).trans (runScanFn_getIReg_ne 18 p.1 1 0 hv.1 hk h0)
  · dsimp only [bpPolyAoSFn, liftAoS, Function.comp_apply, pairJet, bpPoly]
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · change colJet ctx K p.1 (runScanFn 1 p.2 src 0 (st1.1, st1.2.1)).2 = 1
      rw [colJet_runScan_ne (op := 1) hv1.1 hp1s hne (by decide)]
      dsimp only [st1, liftAoS, colJet]
      rw [evalColSeries_runScan_constNat hv.1 hp1s hdeg, Nat.cast_one, cut_toPowerSeries_seriesConst_one]
    · change colJet ctx K p.2 (runScanFn 1 p.2 src 0 (st1.1, st1.2.1)).2 = _
      unfold colJet
      rw [evalColSeries_runScan_copy hv1.1 hp2s]
      dsimp only [st1, liftAoS]
      rw [evalColSeries_runScan_ne (op := 18) hv.1 hsrc hsrc1 (by intro h; cases h)]
  · exact (colJet_runScan_ne (op := 1) hv1.1 hs hs2 (by decide)).trans
      (colJet_runScan_ne (op := 18) hv.1 hs hs1 (by decide))

lemma bpCopyAoSFn_jet {dst src : ℕ × ℕ} (hd1 : dst.1 < 6) (hd2 : dst.2 < 6)
    (hs1 : src.1 < 6) (hs2 : src.2 < 6)
    (hne : dst.1 ≠ dst.2) (hd1s2 : src.2 ≠ dst.1)
    {ctx : RingCtx} {K B Mlen : ℕ} {st : MemState} (hv : ValidMemState ctx (K + 1) B Mlen st) :
    let res := bpCopyAoSFn dst src st
    ValidMemState ctx (K + 1) B Mlen res ∧
    res.2.2 = st.2.2 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → getIReg res.1 k = getIReg st.1 k) ∧
    pairJet ctx K dst res.2.1 = pairJet ctx K src st.2.1 ∧
    (∀ s < numSlots, s ≠ dst.1 → s ≠ dst.2 → colJet ctx K s res.2.1 = colJet ctx K s st.2.1) := by
  have hd1s : dst.1 < numSlots := by unfold numSlots; omega
  have hd2s : dst.2 < numSlots := by unfold numSlots; omega
  have hs2s : src.2 < numSlots := by unfold numSlots; omega
  have _ := hs1
  set st1 := liftAoS (runScanFn 1 dst.1 src.1 0) st
  have hv1 := memValidPres_runScan 1 dst.1 src.1 0 ctx (K + 1) B Mlen st hv
  have hv2 := memValidPres_runScan 1 dst.2 src.2 0 ctx (K + 1) B Mlen st1 hv1
  refine ⟨hv2, rfl, fun k hk h0 _ => ?_, ?_, fun s hs h1 h2 => ?_⟩
  · exact (runScanFn_getIReg_ne 1 dst.2 src.2 0 hv1.1 hk h0).trans (runScanFn_getIReg_ne 1 dst.1 src.1 0 hv.1 hk h0)
  · dsimp only [bpCopyAoSFn, liftAoS, Function.comp_apply, pairJet]
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · change colJet ctx K dst.1 (runScanFn 1 dst.2 src.2 0 (st1.1, st1.2.1)).2 = _
      rw [colJet_runScan_ne (op := 1) hv1.1 hd1s hne (by decide)]
      dsimp only [st1, liftAoS, colJet]; rw [evalColSeries_runScan_copy hv.1 hd1s]
    · change colJet ctx K dst.2 (runScanFn 1 dst.2 src.2 0 (st1.1, st1.2.1)).2 = _
      unfold colJet
      rw [evalColSeries_runScan_copy hv1.1 hd2s]
      dsimp only [st1, liftAoS]
      rw [evalColSeries_runScan_ne (op := 1) hv.1 hs2s hd1s2 (by intro h; cases h)]
  · exact (colJet_runScan_ne (op := 1) hv1.1 hs h2 (by decide)).trans
      (colJet_runScan_ne (op := 1) hv.1 hs h1 (by decide))

lemma bpNegAoSFn_jet {p : ℕ × ℕ} (hp1 : p.1 < 6) (hp2 : p.2 < 6) (hne : p.1 ≠ p.2)
    {ctx : RingCtx} {K B Mlen : ℕ} {st : MemState} (hv : ValidMemState ctx (K + 1) B Mlen st) :
    let res := bpNegAoSFn p st
    ValidMemState ctx (K + 1) B Mlen res ∧
    res.2.2 = st.2.2 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → getIReg res.1 k = getIReg st.1 k) ∧
    pairJet ctx K p res.2.1 = bpNeg (pairJet ctx K p st.2.1) ∧
    (∀ s < numSlots, s ≠ p.2 → s ≠ colS0 → colJet ctx K s res.2.1 = colJet ctx K s st.2.1) := by
  have hp1s : p.1 < numSlots := by unfold numSlots; omega
  have hp2s : p.2 < numSlots := by unfold numSlots; omega
  have hS0 : colS0 < numSlots := by unfold colS0 numSlots; omega
  set st1 := liftAoS (runScanFn 0 colS0 0 0) st
  have hv1 := memValidPres_runScan 0 colS0 0 0 ctx (K + 1) B Mlen st hv
  have hv2 := memValidPres_runScan 4 p.2 colS0 p.2 ctx (K + 1) B Mlen st1 hv1
  refine ⟨hv2, rfl, fun k hk h0 _ => ?_, ?_, fun s hs hs2 hs0 => ?_⟩
  · exact (runScanFn_getIReg_ne 4 p.2 colS0 p.2 hv1.1 hk h0).trans (runScanFn_getIReg_ne 0 colS0 0 0 hv.1 hk h0)
  · dsimp only [bpNegAoSFn, liftAoS, Function.comp_apply, pairJet, bpNeg]
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · exact (colJet_runScan_ne (op := 4) hv1.1 hp1s hne (by decide)).trans
        (colJet_runScan_ne (op := 0) hv.1 hp1s (by unfold colS0; omega) (by decide))
    · change colJet ctx K p.2 (runScanFn 4 p.2 colS0 p.2 (st1.1, st1.2.1)).2 = _
      unfold colJet
      rw [evalColSeries_runScan_sub hv1.1 hp2s, cut_toPowerSeries_seriesSub]
      dsimp only [st1, liftAoS]
      rw [evalColSeries_runScan_zero hv.1 hS0, cut_toPowerSeries_seriesZero,
          evalColSeries_runScan_ne (op := 0) hv.1 hp2s (by unfold colS0; omega) (by intro h; cases h), zero_sub]
  · exact (colJet_runScan_ne (op := 4) hv1.1 hs hs2 (by decide)).trans
      (colJet_runScan_ne (op := 0) hv.1 hs hs0 (by decide))

lemma bpMulAoSFn_jet {p q : ℕ × ℕ} (hp1 : p.1 < 6) (hp2 : p.2 < 6) (hq1 : q.1 < 6) (hq2 : q.2 < 6)
    (hpne : p.1 ≠ p.2) (hp1q2 : p.1 ≠ q.2)
    {ctx : RingCtx} {K B Mlen : ℕ} {st : MemState} (hv : ValidMemState ctx (K + 1) B Mlen st) :
    let res := bpMulAoSFn p q st
    ValidMemState ctx (K + 1) B Mlen res ∧
    res.2.2 = st.2.2 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → getIReg res.1 k = getIReg st.1 k) ∧
    pairJet ctx K p res.2.1 = bpMul (pairJet ctx K p st.2.1) (pairJet ctx K q st.2.1) ∧
    (∀ s < numSlots, s ≠ p.1 → s ≠ p.2 → s ≠ colS0 → s ≠ colMul →
      colJet ctx K s res.2.1 = colJet ctx K s st.2.1) := by
  have hp1s : p.1 < numSlots := by unfold numSlots; omega
  have hp2s : p.2 < numSlots := by unfold numSlots; omega
  have hq1s : q.1 < numSlots := by unfold numSlots; omega
  have hq2s : q.2 < numSlots := by unfold numSlots; omega
  have hS0 : colS0 < numSlots := by unfold colS0 numSlots; omega
  have hMul : colMul < numSlots := by unfold colMul numSlots; omega
  rcases h1 : seriesMulFn colS0 p.1 q.1 colMul (st.1, st.2.1) with ⟨c1, rs1⟩
  obtain ⟨hv1, hir1, _, hmul1, hfr1⟩ := step_seriesMul hv.1 h1 hS0 hp1s hq1s hMul
    (by unfold colS0; omega) (by unfold colS0; omega) (by decide)
    (by unfold colMul; omega) (by unfold colMul; omega)
  have hst1 : liftAoS (seriesMulFn colS0 p.1 q.1 colMul) st = (c1, rs1, st.2.2) := by
    simp [liftAoS, h1]
  have hv1M : ValidMemState ctx (K + 1) B Mlen (c1, rs1, st.2.2) := by
    rw [← hst1]; exact memValidPres_seriesMul colS0 p.1 q.1 colMul ctx (K + 1) B Mlen st hv
  rcases h2 : runScanFn 1 p.1 colS0 0 (c1, rs1) with ⟨c2, rs2⟩
  obtain ⟨hv2, hir2, _, hfr2⟩ := step_runScan_pure hv1 h2 (by omega) (by decide)
  have hcopy2 : evalColSeries (ctxPoly ctx.1 ctx.2) ctx p.1 K rs2 =
      evalColSeries (ctxPoly ctx.1 ctx.2) ctx colS0 K rs1 := by
    have h := evalColSeries_runScan_copy (a := p.1) (b := colS0) (c := 0) hv1 hp1s
    rwa [h2] at h
  have hst2 : liftAoS (runScanFn 1 p.1 colS0 0) (c1, rs1, st.2.2) = (c2, rs2, st.2.2) := by
    simp [liftAoS, h2]
  have hv2M : ValidMemState ctx (K + 1) B Mlen (c2, rs2, st.2.2) := by
    rw [← hst2]; exact memValidPres_runScan 1 p.1 colS0 0 ctx (K + 1) B Mlen _ hv1M
  rcases h3 : seriesMulFn colS0 p.2 q.2 colMul (c2, rs2) with ⟨c3, rs3⟩
  obtain ⟨hv3, hir3, _, hmul3, hfr3⟩ := step_seriesMul hv2 h3 hS0 hp2s hq2s hMul
    (by unfold colS0; omega) (by unfold colS0; omega) (by decide)
    (by unfold colMul; omega) (by unfold colMul; omega)
  have hst3 : liftAoS (seriesMulFn colS0 p.2 q.2 colMul) (c2, rs2, st.2.2) = (c3, rs3, st.2.2) := by
    simp [liftAoS, h3]
  have hv3M : ValidMemState ctx (K + 1) B Mlen (c3, rs3, st.2.2) := by
    rw [← hst3]; exact memValidPres_seriesMul colS0 p.2 q.2 colMul ctx (K + 1) B Mlen _ hv2M
  rcases h4 : runScanFn 1 p.2 colS0 0 (c3, rs3) with ⟨c4, rs4⟩
  obtain ⟨hv4, hir4, _, hfr4⟩ := step_runScan_pure hv3 h4 (by omega) (by decide)
  have hcopy4 : evalColSeries (ctxPoly ctx.1 ctx.2) ctx p.2 K rs4 =
      evalColSeries (ctxPoly ctx.1 ctx.2) ctx colS0 K rs3 := by
    have h := evalColSeries_runScan_copy (a := p.2) (b := colS0) (c := 0) hv3 hp2s
    rwa [h4] at h
  have hst4 : bpMulAoSFn p q st = (c4, rs4, st.2.2) := by
    change liftAoS (runScanFn 1 p.2 colS0 0) (liftAoS (seriesMulFn colS0 p.2 q.2 colMul)
      (liftAoS (runScanFn 1 p.1 colS0 0) (liftAoS (seriesMulFn colS0 p.1 q.1 colMul) st))) = _
    rw [hst1, hst2, hst3]; simp [liftAoS, h4]
  have hv4M : ValidMemState ctx (K + 1) B Mlen (c4, rs4, st.2.2) := by
    rw [← hst4]; exact memValidPres_bpMulAoS p q ctx (K + 1) B Mlen st hv
  rw [hst4]
  refine ⟨hv4M, rfl,
    fun k hk h0 h1 => (hir4 k hk h0).trans ((hir3 k hk h0 h1).trans ((hir2 k hk h0).trans (hir1 k hk h0 h1))),
    ?_, fun s hs hs1 hs2 hsS hsM => ?_⟩
  · unfold pairJet bpMul colJet; simp only [Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rw [hfr4 p.1 hp1s hpne, hfr3 p.1 hp1s (by unfold colS0; omega) (by unfold colMul; omega),
          hcopy2, hmul1, cut_toPowerSeries_seriesMul']
    · rw [hcopy4, hmul3,
          hfr2 p.2 hp2s hpne.symm, hfr1 p.2 hp2s (by unfold colS0; omega) (by unfold colMul; omega),
          hfr2 q.2 hq2s hp1q2.symm, hfr1 q.2 hq2s (by unfold colS0; omega) (by unfold colMul; omega),
          cut_toPowerSeries_seriesMul']
  · unfold colJet
    rw [hfr4 s hs hs2, hfr3 s hs hsS hsM, hfr2 s hs hs1, hfr1 s hs hsS hsM]

lemma bpPow2AoSFn_jet {p : ℕ × ℕ} (hp1 : p.1 < 6) (hp2 : p.2 < 6) (hpne : p.1 ≠ p.2)
    {ctx : RingCtx} {K B Mlen : ℕ} {st : MemState} (hv : ValidMemState ctx (K + 1) B Mlen st) :
    let res := bpPow2AoSFn p st
    ValidMemState ctx (K + 1) B Mlen res ∧
    res.2.2 = st.2.2 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → getIReg res.1 k = getIReg st.1 k) ∧
    pairJet ctx K p res.2.1 = bpPow (pairJet ctx K p st.2.1) 2 ∧
    (∀ s < numSlots, s ≠ p.1 → s ≠ p.2 → s ≠ colS0 → s ≠ colMul →
      colJet ctx K s res.2.1 = colJet ctx K s st.2.1) := by
  have h := bpMulAoSFn_jet hp1 hp2 hp1 hp2 hpne hpne hv
  simpa [bpPow2AoSFn, bpPow, bpMul, sq] using h

lemma bpAddAoSFn_jet {p q : ℕ × ℕ} (hp1 : p.1 < 6) (hp2 : p.2 < 6) (hq1 : q.1 < 6) (hq2 : q.2 < 6)
    (hpne : p.1 ≠ p.2)
    {ctx : RingCtx} {K B Mlen : ℕ} {st : MemState} (hv : ValidMemState ctx (K + 1) B Mlen st) :
    let res := bpAddAoSFn p q st
    ValidMemState ctx (K + 1) B Mlen res ∧
    res.2.2 = st.2.2 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → getIReg res.1 k = getIReg st.1 k) ∧
    pairJet ctx K p res.2.1 = bpAdd (pairJet ctx K p st.2.1) (pairJet ctx K q st.2.1) ∧
    (∀ s < numSlots, s ≠ p.1 → s ≠ p.2 → s ≠ colS0 → s ≠ colS1 → s ≠ colS2 → s ≠ colMul →
      colJet ctx K s res.2.1 = colJet ctx K s st.2.1) := by
  have hp1s : p.1 < numSlots := by unfold numSlots; omega
  have hp2s : p.2 < numSlots := by unfold numSlots; omega
  have hq1s : q.1 < numSlots := by unfold numSlots; omega
  have hq2s : q.2 < numSlots := by unfold numSlots; omega
  have hS0 : colS0 < numSlots := by unfold colS0 numSlots; omega
  have hS1 : colS1 < numSlots := by unfold colS1 numSlots; omega
  have hS2 : colS2 < numSlots := by unfold colS2 numSlots; omega
  have hMul : colMul < numSlots := by unfold colMul numSlots; omega
  rcases h1 : seriesMulFn colS0 p.1 q.1 colMul (st.1, st.2.1) with ⟨c1, rs1⟩
  obtain ⟨hv1, hir1, _, hmul1, hfr1⟩ := step_seriesMul hv.1 h1 hS0 hp1s hq1s hMul
    (by unfold colS0; omega) (by unfold colS0; omega) (by decide)
    (by unfold colMul; omega) (by unfold colMul; omega)
  rcases h2 : seriesMulFn colS1 p.2 q.1 colMul (c1, rs1) with ⟨c2, rs2⟩
  obtain ⟨hv2, hir2, _, hmul2, hfr2⟩ := step_seriesMul hv1 h2 hS1 hp2s hq1s hMul
    (by unfold colS1; omega) (by unfold colS1; omega) (by decide)
    (by unfold colMul; omega) (by unfold colMul; omega)
  rcases h3 : seriesMulFn colS2 p.1 q.2 colMul (c2, rs2) with ⟨c3, rs3⟩
  obtain ⟨hv3, hir3, _, hmul3, hfr3⟩ := step_seriesMul hv2 h3 hS2 hp1s hq2s hMul
    (by unfold colS2; omega) (by unfold colS2; omega) (by decide)
    (by unfold colMul; omega) (by unfold colMul; omega)
  rcases h4 : runScanFn 1 p.1 colS0 0 (c3, rs3) with ⟨c4, rs4⟩
  obtain ⟨hv4, hir4, _, hfr4⟩ := step_runScan_pure hv3 h4 (by omega) (by decide)
  have hcopy4 : evalColSeries (ctxPoly ctx.1 ctx.2) ctx p.1 K rs4 =
      evalColSeries (ctxPoly ctx.1 ctx.2) ctx colS0 K rs3 := by
    have h := evalColSeries_runScan_copy (a := p.1) (b := colS0) (c := 0) hv3 hp1s
    rwa [h4] at h
  rcases h5 : runScanFn 3 p.2 colS1 colS2 (c4, rs4) with ⟨c5, rs5⟩
  obtain ⟨hv5, hir5, _, hfr5⟩ := step_runScan_pure hv4 h5 (by omega) (by decide)
  have hadd5 : evalColSeries (ctxPoly ctx.1 ctx.2) ctx p.2 K rs5 =
      seriesAdd (evalColSeries (ctxPoly ctx.1 ctx.2) ctx colS1 K rs4)
                (evalColSeries (ctxPoly ctx.1 ctx.2) ctx colS2 K rs4) := by
    have h := evalColSeries_runScan_add (a := p.2) (b := colS1) (c := colS2) hv4 hp2s
    rwa [h5] at h
  have hst5 : bpAddAoSFn p q st = (c5, rs5, st.2.2) := by
    simp [bpAddAoSFn, liftAoS, h1, h2, h3, h4, h5]
  have hv5M : ValidMemState ctx (K + 1) B Mlen (c5, rs5, st.2.2) := by
    rw [← hst5]; exact memValidPres_bpAddAoS p q ctx (K + 1) B Mlen st hv
  rw [hst5]
  refine ⟨hv5M, rfl,
    fun k hk h0 h1 => (hir5 k hk h0).trans ((hir4 k hk h0).trans ((hir3 k hk h0 h1).trans
      ((hir2 k hk h0 h1).trans (hir1 k hk h0 h1)))),
    ?_, fun s hs hs1 hs2 hS0' hS1' hS2' hM' => ?_⟩
  · unfold pairJet bpAdd colJet; simp only [Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rw [hfr5 p.1 hp1s hpne, hcopy4, hfr3 colS0 hS0 (by decide) (by decide),
          hfr2 colS0 hS0 (by decide) (by decide), hmul1, cut_toPowerSeries_seriesMul']
    · rw [hadd5, cut_toPowerSeries_seriesAdd,
          hfr4 colS1 hS1 (by unfold colS1; omega), hfr3 colS1 hS1 (by decide) (by decide),
          hmul2, hfr1 p.2 hp2s (by unfold colS0; omega) (by unfold colMul; omega),
          hfr1 q.1 hq1s (by unfold colS0; omega) (by unfold colMul; omega),
          hfr4 colS2 hS2 (by unfold colS2; omega), hmul3,
          hfr2 p.1 hp1s (by unfold colS1; omega) (by unfold colMul; omega),
          hfr1 p.1 hp1s (by unfold colS0; omega) (by unfold colMul; omega),
          hfr2 q.2 hq2s (by unfold colS1; omega) (by unfold colMul; omega),
          hfr1 q.2 hq2s (by unfold colS0; omega) (by unfold colMul; omega),
          cut_toPowerSeries_seriesMul', cut_toPowerSeries_seriesMul']
  · unfold colJet
    rw [hfr5 s hs hs2, hfr4 s hs hs1, hfr3 s hs hS2' hM', hfr2 s hs hS1' hM', hfr1 s hs hS0' hM']

lemma bpSubAoSFn_jet {p q : ℕ × ℕ} (hp1 : p.1 < 6) (hp2 : p.2 < 6) (hq1 : q.1 < 6) (hq2 : q.2 < 6)
    (hpne : p.1 ≠ p.2)
    {ctx : RingCtx} {K B Mlen : ℕ} {st : MemState} (hv : ValidMemState ctx (K + 1) B Mlen st) :
    let res := bpSubAoSFn p q st
    ValidMemState ctx (K + 1) B Mlen res ∧
    res.2.2 = st.2.2 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → getIReg res.1 k = getIReg st.1 k) ∧
    pairJet ctx K p res.2.1 = bpSub (pairJet ctx K p st.2.1) (pairJet ctx K q st.2.1) ∧
    (∀ s < numSlots, s ≠ p.1 → s ≠ p.2 → s ≠ colS0 → s ≠ colS1 → s ≠ colS2 → s ≠ colMul →
      colJet ctx K s res.2.1 = colJet ctx K s st.2.1) := by
  have hp1s : p.1 < numSlots := by unfold numSlots; omega
  have hp2s : p.2 < numSlots := by unfold numSlots; omega
  have hq1s : q.1 < numSlots := by unfold numSlots; omega
  have hq2s : q.2 < numSlots := by unfold numSlots; omega
  have hS0 : colS0 < numSlots := by unfold colS0 numSlots; omega
  have hS1 : colS1 < numSlots := by unfold colS1 numSlots; omega
  have hS2 : colS2 < numSlots := by unfold colS2 numSlots; omega
  have hMul : colMul < numSlots := by unfold colMul numSlots; omega
  rcases h1 : seriesMulFn colS0 p.1 q.1 colMul (st.1, st.2.1) with ⟨c1, rs1⟩
  obtain ⟨hv1, hir1, _, hmul1, hfr1⟩ := step_seriesMul hv.1 h1 hS0 hp1s hq1s hMul
    (by unfold colS0; omega) (by unfold colS0; omega) (by decide)
    (by unfold colMul; omega) (by unfold colMul; omega)
  rcases h2 : seriesMulFn colS1 p.2 q.1 colMul (c1, rs1) with ⟨c2, rs2⟩
  obtain ⟨hv2, hir2, _, hmul2, hfr2⟩ := step_seriesMul hv1 h2 hS1 hp2s hq1s hMul
    (by unfold colS1; omega) (by unfold colS1; omega) (by decide)
    (by unfold colMul; omega) (by unfold colMul; omega)
  rcases h3 : seriesMulFn colS2 p.1 q.2 colMul (c2, rs2) with ⟨c3, rs3⟩
  obtain ⟨hv3, hir3, _, hmul3, hfr3⟩ := step_seriesMul hv2 h3 hS2 hp1s hq2s hMul
    (by unfold colS2; omega) (by unfold colS2; omega) (by decide)
    (by unfold colMul; omega) (by unfold colMul; omega)
  rcases h4 : runScanFn 1 p.1 colS0 0 (c3, rs3) with ⟨c4, rs4⟩
  obtain ⟨hv4, hir4, _, hfr4⟩ := step_runScan_pure hv3 h4 (by omega) (by decide)
  have hcopy4 : evalColSeries (ctxPoly ctx.1 ctx.2) ctx p.1 K rs4 =
      evalColSeries (ctxPoly ctx.1 ctx.2) ctx colS0 K rs3 := by
    have h := evalColSeries_runScan_copy (a := p.1) (b := colS0) (c := 0) hv3 hp1s
    rwa [h4] at h
  rcases h5 : runScanFn 4 p.2 colS1 colS2 (c4, rs4) with ⟨c5, rs5⟩
  obtain ⟨hv5, hir5, _, hfr5⟩ := step_runScan_pure hv4 h5 (by omega) (by decide)
  have hsub5 : evalColSeries (ctxPoly ctx.1 ctx.2) ctx p.2 K rs5 =
      seriesSub (evalColSeries (ctxPoly ctx.1 ctx.2) ctx colS1 K rs4)
                (evalColSeries (ctxPoly ctx.1 ctx.2) ctx colS2 K rs4) := by
    have h := evalColSeries_runScan_sub (a := p.2) (b := colS1) (c := colS2) hv4 hp2s
    rwa [h5] at h
  have hst5 : bpSubAoSFn p q st = (c5, rs5, st.2.2) := by
    simp [bpSubAoSFn, liftAoS, h1, h2, h3, h4, h5]
  have hv5M : ValidMemState ctx (K + 1) B Mlen (c5, rs5, st.2.2) := by
    rw [← hst5]; exact memValidPres_bpSubAoS p q ctx (K + 1) B Mlen st hv
  rw [hst5]
  refine ⟨hv5M, rfl,
    fun k hk h0 h1 => (hir5 k hk h0).trans ((hir4 k hk h0).trans ((hir3 k hk h0 h1).trans
      ((hir2 k hk h0 h1).trans (hir1 k hk h0 h1)))),
    ?_, fun s hs hs1 hs2 hS0' hS1' hS2' hM' => ?_⟩
  · unfold pairJet bpSub colJet; simp only [Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rw [hfr5 p.1 hp1s hpne, hcopy4, hfr3 colS0 hS0 (by decide) (by decide),
          hfr2 colS0 hS0 (by decide) (by decide), hmul1, cut_toPowerSeries_seriesMul']
    · rw [hsub5, cut_toPowerSeries_seriesSub,
          hfr4 colS1 hS1 (by unfold colS1; omega), hfr3 colS1 hS1 (by decide) (by decide),
          hmul2, hfr1 p.2 hp2s (by unfold colS0; omega) (by unfold colMul; omega),
          hfr1 q.1 hq1s (by unfold colS0; omega) (by unfold colMul; omega),
          hfr4 colS2 hS2 (by unfold colS2; omega), hmul3,
          hfr2 p.1 hp1s (by unfold colS1; omega) (by unfold colMul; omega),
          hfr1 p.1 hp1s (by unfold colS0; omega) (by unfold colMul; omega),
          hfr2 q.2 hq2s (by unfold colS1; omega) (by unfold colMul; omega),
          hfr1 q.2 hq2s (by unfold colS0; omega) (by unfold colMul; omega),
          cut_toPowerSeries_seriesMul', cut_toPowerSeries_seriesMul']
  · unfold colJet
    rw [hfr5 s hs hs2, hfr4 s hs hs1, hfr3 s hs hS2' hM', hfr2 s hs hS1' hM', hfr1 s hs hS0' hM']

lemma bpByPivotAoSFn_jet {piv h : ℕ × ℕ} (hp1 : piv.1 < 6) (hp2 : piv.2 < 6)
    (hh1 : h.1 < 6) (hh2 : h.2 < 6) (hhne : h.1 ≠ h.2) (hh1p1 : h.1 ≠ piv.1)
    {ctx : RingCtx} {K B Mlen : ℕ} {st : MemState} (hv : ValidMemState ctx (K + 1) B Mlen st) :
    let res := bpByPivotAoSFn piv h st
    ValidMemState ctx (K + 1) B Mlen res ∧
    res.2.2 = st.2.2 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → getIReg res.1 k = getIReg st.1 k) ∧
    pairJet ctx K h res.2.1 = bpByPivot (pairJet ctx K piv st.2.1) (pairJet ctx K h st.2.1) ∧
    (∀ s < numSlots, s ≠ h.1 → s ≠ h.2 → s ≠ colS0 → s ≠ colMul →
      colJet ctx K s res.2.1 = colJet ctx K s st.2.1) := by
  have h1 := bpMulAoSFn_jet (p := h) (q := (piv.2, piv.1)) hh1 hh2 hp2 hp1 hhne hh1p1 hv
  simpa [bpByPivotAoSFn, bpMulAoSFn, bpByPivot, bpMul, pairJet] using h1


end DenomMemoSeriesVM

end Sqrt12.DenomMemoVM
