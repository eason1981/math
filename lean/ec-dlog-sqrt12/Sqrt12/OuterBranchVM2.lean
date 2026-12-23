import Sqrt12.OuterBranchVM1
import Mathlib.Tactic

/-!
# Outer Branch Preparation VM — Part 2: `MemStep` Realization (`OuterBranchVM2`)

Proves `SmallMemValidPres` and `SpaceRuns` for `OuterBranchVM1.anchorAndColFn` via the
`MemStep` + `runMemSteps` list-pipeline combinator.
-/

namespace Sqrt12.OuterBranchVM2

open Finset BigOperators Polynomial PowerSeries
open ECSolve ECSolve.Primary ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT ECSolve.TraceCRT.BinaryPT.StackVM
open ECSolve.TraceCRT.BinaryPT.SingleTape
open ECIdentity ECIdentity.Rate ECIdentity.Uniqueness
open SqrtTwelveRate
open Sqrt12.TwoZoneTape Sqrt12.TwoZoneDSL Sqrt12.PTKit Sqrt12.ParamsPT Sqrt12.SeriesOps
open Sqrt12.ArrayScanVM Sqrt12.OuterArrayVM Sqrt12.ChartSeedLinear Sqrt12.ChartLiftVM
open Sqrt12.DenomMemoVM
open Sqrt12.OuterParams Sqrt12.OuterBudgets Sqrt12.OuterFieldBridge Sqrt12.OuterVMKit
open Sqrt12.OuterBranchVM1

/-! ## Section 1: `MemStep` Combinator & `Keep59` Lemmas -/

section MemStepKit

/-- Bundled validity + `SmallMemRealizes` for list-pipeline composition. -/
structure MemStep {α : Type} [Pack α] (F : α × MemState → α × MemState) : Prop where
  vp : SmallMemValidPres F
  rel : SmallMemRealizes F

lemma MemStep.id {α : Type} [Pack α] : MemStep (fun p : α × MemState => p) :=
  ⟨SmallMemValidPres.id, SmallMemRealizes.id⟩

lemma MemStep.pipe {α : Type} [Pack α] {F G : α × MemState → α × MemState}
    (hF : MemStep F) (hG : MemStep G) : MemStep (fun p => G (F p)) :=
  ⟨hF.vp.seq hG.vp, hF.rel.seq hF.vp hG.rel⟩

lemma memStep_runMemSteps {α : Type} [Pack α] :
    ∀ (fs : List (α × MemState → α × MemState)),
      (∀ f ∈ fs, MemStep f) → MemStep (runMemSteps fs)
  | [], _ => MemStep.id
  | f :: fs, h =>
      (h f List.mem_cons_self).pipe (memStep_runMemSteps fs fun g hg => h g (List.mem_cons_of_mem f hg))

lemma MemStep.sr {α : Type} [Pack α] (k : ℕ) {f : α → RingElem}
    (hf : P (fun x : α => encode x) f) : MemStep (setSR k f) :=
  ⟨fun ctx L B Mlen _ x st hv hwx => by
    have hcl : ValidElem ctx (rClamp st.1.1.1 st.1.1.2.length (f x)) := by
      rw [hv.1.1.1]; exact rClamp_valid hv.1.1.2.1.1 (f x)
    exact ⟨⟨⟨validCtrl_setSReg (k := k) hv.1.1 hcl, hv.1.2⟩, hv.2.1, hv.2.2.1, hv.2.2.2⟩, hwx⟩,
   by
    have hc := (P.input (fun p : α × Ctrl => encode p)).snd
    have hcl := P_rClamp hc.fst.fst hc.fst.snd.length hc.fst.snd.length_small (hf.pull (P.input _).fst)
    exact SmallMemRealizes.ofPT ((P.input _).fst.pair (P_setSReg hc k hcl))⟩

lemma MemStep.store {α : Type} [Pack α] (col : ℕ) {slotFn : α → ℕ}
    (hslot : P (fun x : α => encode x) slotFn) : MemStep (storeColToMemFn col slotFn) :=
  ⟨validPres_storeColToMem col slotFn, realizes_storeColToMem col hslot⟩

lemma MemStep.load {α : Type} [Pack α] (col : ℕ) {slotFn : α → ℕ}
    (hslot : P (fun x : α => encode x) slotFn) : MemStep (loadMemToColFn col slotFn) :=
  ⟨validPres_loadMemToCol col slotFn, realizes_loadMemToCol col hslot⟩

lemma MemStep.aos {α : Type} [Pack α] {F : Ctrl × List Row → Ctrl × List Row} {deg : ℕ}
    (hvp : ValidPres F)
    (h59 : ∀ ctx L B c rs, ValidState ctx L B c rs →
      getIReg (F (c, rs)).1 5 = getIReg c 5 ∧ getIReg (F (c, rs)).1 9 = getIReg c 9)
    (hrel : Realizes F deg) (hdeg : deg ≤ 4 := by decide) :
    MemStep (doAoS (α := α) F) :=
  ⟨fun ctx L B Mlen _ _ st hv hwx => ⟨MemValidPres.ofAoS hvp h59 ctx L B Mlen st hv, hwx⟩,
   SmallMemRealizes.ofAoS hrel hdeg⟩

lemma MemStep.ofCtrl {α : Type} [Pack α] {f : α × Ctrl → Ctrl}
    (hvp : ∀ ctx L B Mlen x st, ValidMemState ctx L B Mlen st →
      ValidCtrl ctx L B (f (x, st.1)) ∧
      getIReg (f (x, st.1)) 5 = getIReg st.1 5 ∧ getIReg (f (x, st.1)) 9 = getIReg st.1 9)
    (hf : P (fun p : α × Ctrl => encode p) f) :
    MemStep (fun p : α × MemState => (p.1, (f (p.1, p.2.1), p.2.2.1, p.2.2.2))) :=
  ⟨fun ctx L B Mlen _ x st hv hwx => by
    obtain ⟨hvc, h5, h9⟩ := hvp ctx L B Mlen x st hv
    exact ⟨⟨⟨hvc, hv.1.2⟩, hv.2.1, hv.2.2.1, by simp [h5, h9, hv.2.2.2]⟩, hwx⟩,
   SmallMemRealizes.ofPT (f := fun p : α × Ctrl => (p.1, f p)) ((P.input _).fst.pair hf)⟩

lemma MemStep.ite {α : Type} [Pack α] {cond : α × Ctrl → Bool}
    {F_T F_F : α × MemState → α × MemState}
    (hcond : P (fun p : α × Ctrl => encode p) cond)
    (hT : MemStep F_T) (hF : MemStep F_F) :
    MemStep (fun p : α × MemState => if cond (p.1, p.2.1) then F_T p else F_F p) :=
  ⟨fun ctx L B Mlen Wx x st hv hwx => by
    by_cases h : cond (x, st.1) = true
    · simp only [h, ↓reduceIte]; exact hT.vp ctx L B Mlen Wx x st hv hwx
    · simp only [h]; exact hF.vp ctx L B Mlen Wx x st hv hwx,
   SmallMemRealizes.ifElse hcond hT.rel hF.rel⟩

/-! ### `Keep59` via Clean Bundled `AoS59` Composition (Zero Term Nesting!) -/

/-- Bundled `ValidPres` + `ireg 5, 9` preservation for AoS functions. -/
structure AoS59 (F : Ctrl × List Row → Ctrl × List Row) : Prop where
  vp : ValidPres F
  k59 : ∀ ctx L B c rs, ValidState ctx L B c rs →
    getIReg (F (c, rs)).1 5 = getIReg c 5 ∧ getIReg (F (c, rs)).1 9 = getIReg c 9

lemma AoS59.rcomp {F₂ F₁ : Ctrl × List Row → Ctrl × List Row}
    (h₂ : AoS59 F₂) (h₁ : AoS59 F₁) : AoS59 (F₂ ∘ F₁) :=
  ⟨h₂.vp.compR h₁.vp, fun ctx L B c rs hv => by
    obtain ⟨a, b⟩ := h₁.k59 ctx L B c rs hv
    obtain ⟨c', d'⟩ := h₂.k59 ctx L B (F₁ (c, rs)).1 (F₁ (c, rs)).2 (h₁.vp ctx L B c rs hv)
    exact ⟨c'.trans a, d'.trans b⟩⟩

lemma AoS59.for1 {r : ℕ} (hr4 : r ≠ 4) (hr5 : r ≠ 5) (hr9 : r ≠ 9)
    {F : Ctrl × List Row → Ctrl × List Row} (h : AoS59 F) : AoS59 (forReg1UpFn r F) :=
  ⟨ValidPres.forReg1Up hr4 h.vp, fun ctx L B c rs hv => by
    unfold forReg1UpFn
    have h5l : 5 < c.2.1.length := by rw [hv.1.2.2.2.1]; unfold numIRegs; omega
    have h9l : 9 < c.2.1.length := by rw [hv.1.2.2.2.1]; unfold numIRegs; omega
    have hv0 : ValidState ctx L B (oneIRegFn r c) rs := ⟨validCtrl_oneIRegFn hv.1 hr4, hv.2⟩
    let step : Ctrl × List Row → Ctrl × List Row := fun s => let s' := F s; (incIRegFn r s'.1, s'.2)
    have hinv : ∀ n, ValidState ctx L B (step^[n] (oneIRegFn r c, rs)).1 (step^[n] (oneIRegFn r c, rs)).2 ∧
        getIReg (step^[n] (oneIRegFn r c, rs)).1 5 = getIReg c 5 ∧
        getIReg (step^[n] (oneIRegFn r c, rs)).1 9 = getIReg c 9 := by
      intro n; induction n with
      | zero => exact ⟨hv0, getIReg_setIReg_ne h5l hr5.symm, getIReg_setIReg_ne h9l hr9.symm⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        set st := step^[n] (oneIRegFn r c, rs)
        have h1 := h.vp ctx L B st.1 st.2 ih.1
        obtain ⟨a, b⟩ := h.k59 ctx L B st.1 st.2 ih.1
        have h5l' : 5 < (F st).1.2.1.length := by rw [h1.1.2.2.2.1]; unfold numIRegs; omega
        have h9l' : 9 < (F st).1.2.1.length := by rw [h1.1.2.2.2.1]; unfold numIRegs; omega
        exact ⟨⟨validCtrl_incIRegFn h1.1 hr4, h1.2⟩,
          (getIReg_setIReg_ne h5l' hr5.symm).trans (a.trans ih.2.1),
          (getIReg_setIReg_ne h9l' hr9.symm).trans (b.trans ih.2.2)⟩
    exact (hinv (getIReg c 4 - 1)).2⟩

lemma AoS59.forDown {r : ℕ} (hr4 : r ≠ 4) (hr5 : r ≠ 5) (hr9 : r ≠ 9)
    {F : Ctrl × List Row → Ctrl × List Row} (h : AoS59 F) : AoS59 (forRegDownFn r F) :=
  ⟨ValidPres.forRegDown hr4 h.vp, fun ctx L B c rs hv => by
    unfold forRegDownFn
    have h5l : 5 < c.2.1.length := by rw [hv.1.2.2.2.1]; unfold numIRegs; omega
    have h9l : 9 < c.2.1.length := by rw [hv.1.2.2.2.1]; unfold numIRegs; omega
    have hv0 : ValidState ctx L B (lastIRegFn r c) rs := ⟨validCtrl_lastIRegFn hv.1 hr4, hv.2⟩
    let step : Ctrl × List Row → Ctrl × List Row := fun s => F (decIRegFn r s.1, s.2)
    have hinv : ∀ n, ValidState ctx L B (step^[n] (lastIRegFn r c, rs)).1 (step^[n] (lastIRegFn r c, rs)).2 ∧
        getIReg (step^[n] (lastIRegFn r c, rs)).1 5 = getIReg c 5 ∧
        getIReg (step^[n] (lastIRegFn r c, rs)).1 9 = getIReg c 9 := by
      intro n; induction n with
      | zero => exact ⟨hv0, getIReg_setIReg_ne h5l hr5.symm, getIReg_setIReg_ne h9l hr9.symm⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        set st := step^[n] (lastIRegFn r c, rs)
        have h5l' : 5 < st.1.2.1.length := by rw [ih.1.1.2.2.2.1]; unfold numIRegs; omega
        have h9l' : 9 < st.1.2.1.length := by rw [ih.1.1.2.2.2.1]; unfold numIRegs; omega
        have hvd : ValidState ctx L B (decIRegFn r st.1) st.2 := ⟨validCtrl_decIRegFn ih.1.1 hr4, ih.1.2⟩
        obtain ⟨a, b⟩ := h.k59 ctx L B _ _ hvd
        exact ⟨h.vp ctx L B _ _ hvd,
          a.trans ((getIReg_setIReg_ne h5l' hr5.symm).trans ih.2.1),
          b.trans ((getIReg_setIReg_ne h9l' hr9.symm).trans ih.2.2)⟩
    exact (hinv (getIReg c 4 - 1)).2⟩

lemma aos59_runScan (op a b d : ℕ) : AoS59 (runScanFn op a b d) :=
  ⟨ValidPres.runScan op a b d, fun _ _ _ _ _ hv =>
    ⟨runScanFn_getIReg_ne op a b d hv (by unfold numIRegs; omega) (by decide),
     runScanFn_getIReg_ne op a b d hv (by unfold numIRegs; omega) (by decide)⟩⟩

lemma aos59_seriesMul (dst a b scr : ℕ) : AoS59 (seriesMulFn dst a b scr) :=
  ⟨validPres_seriesMul dst a b scr, fun _ _ _ _ _ hv =>
    ⟨seriesMulFn_getIReg_ne hv (by unfold numIRegs; omega) (by decide) (by decide),
     seriesMulFn_getIReg_ne hv (by unfold numIRegs; omega) (by decide) (by decide)⟩⟩

lemma aos59_zeroSReg (k : ℕ) : AoS59 (fun st => (zeroSRegFn k st.1, st.2)) :=
  ⟨validPres_zeroSReg k, fun _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩

lemma aos59_oneSReg_A (k : ℕ) : AoS59 (fun st => (ArrayScanVM.oneSRegFn k st.1, st.2)) :=
  ⟨ArrayScanVM.validPres_oneSReg k, fun _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩

lemma aos59_oneSReg_D (k : ℕ) : AoS59 (fun st => (DenomMemoVM.oneSRegFn k st.1, st.2)) :=
  ⟨DenomMemoVM.validPres_oneSReg k, fun _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩

lemma aos59_negMulSReg (d a b : ℕ) : AoS59 (fun st => (negMulSRegFn d a b st.1, st.2)) :=
  ⟨validPres_negMulSReg d a b, fun _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩

lemma aos59_zeroIReg (r : ℕ) (hr4 : r ≠ 4) (hr5 : r ≠ 5) (hr9 : r ≠ 9) :
    AoS59 (fun st => (zeroIRegFn r st.1, st.2)) :=
  ⟨fun _ _ _ _ _ hv => ⟨validCtrl_zeroIRegFn hv.1 hr4, hv.2⟩,
   fun _ _ _ _ _ hv =>
    ⟨getIReg_set_ne hv.1.2.2.2.1 (by unfold numIRegs; omega) hr5.symm,
     getIReg_set_ne hv.1.2.2.2.1 (by unfold numIRegs; omega) hr9.symm⟩⟩

lemma aos59_lastIReg (r : ℕ) (hr4 : r ≠ 4) (hr5 : r ≠ 5) (hr9 : r ≠ 9) :
    AoS59 (fun st => (lastIRegFn r st.1, st.2)) :=
  ⟨fun _ _ _ _ _ hv => ⟨validCtrl_lastIRegFn hv.1 hr4, hv.2⟩,
   fun _ _ _ _ _ hv =>
    ⟨getIReg_set_ne hv.1.2.2.2.1 (by unfold numIRegs; omega) hr5.symm,
     getIReg_set_ne hv.1.2.2.2.1 (by unfold numIRegs; omega) hr9.symm⟩⟩

lemma aos59_seriesInv (dst src scr inv0Reg : ℕ) : AoS59 (seriesInvFn dst src scr inv0Reg) := by
  unfold seriesInvFn
  have hi := (aos59_runScan 9 scr 1 0).rcomp ((aos59_zeroSReg 1).rcomp
    ((aos59_runScan 2 scr inv0Reg 0).rcomp (aos59_runScan 2 dst inv0Reg 0)))
  have hb := (aos59_runScan 9 scr 1 0).rcomp ((aos59_zeroSReg 1).rcomp ((aos59_runScan 11 scr 8 1).rcomp
    ((aos59_zeroIReg 8 (by decide) (by decide) (by decide)).rcomp ((aos59_runScan 11 dst 1 1).rcomp
      ((aos59_negMulSReg 1 inv0Reg 0).rcomp ((aos59_runScan 13 src scr 0).rcomp (aos59_zeroSReg 0)))))))
  exact (hb.for1 (by decide) (by decide) (by decide)).rcomp hi

lemma aos59_seriesComp (dst f g tmp scr : ℕ) : AoS59 (seriesCompFn dst f g tmp scr) := by
  unfold seriesCompFn
  have hi := (aos59_runScan 2 dst 0 0).rcomp ((aos59_runScan 10 f 8 0).rcomp
    (aos59_lastIReg 8 (by decide) (by decide) (by decide)))
  have hb := (aos59_runScan 19 dst 0 0).rcomp ((aos59_runScan 10 f 2 0).rcomp
    ((aos59_runScan 1 dst tmp 0).rcomp (aos59_seriesMul tmp dst g scr)))
  exact (hb.forDown (by decide) (by decide) (by decide)).rcomp hi

lemma aos59_makeLinear (dst c0 c1 : ℕ) : AoS59 (makeLinearFn dst c0 c1) := by
  unfold makeLinearFn
  have hc : AoS59 (fun st => (makeLinearCtrlFn c0 c1 st.1, st.2)) :=
    ⟨fun ctx L B c rs hv => by
      have hM := hv.1.2.1.1; have hMs : modSafe c.1.1 = ctx.1 := by rw [hv.1.1, modSafe_eq hM]
      have h4 : getIReg c 4 = L := hv.1.2.2.2.2.2.1
      have hsub : ValidElem ctx (rSub (modSafe c.1.1) (getSReg c c1) (getSReg c c0)) := by
        rw [hMs]; exact rSub_valid hM (getSReg_valid hv.1 c1).1
      exact ⟨validCtrl_setIReg (validCtrl_setSReg (k := 0) hv.1 hsub) (by decide)
        (by change min 1 (getIReg c 4) ≤ B; rw [h4]; exact (Nat.min_le_right 1 L).trans hv.1.2.2.1), hv.2⟩,
     fun _ _ _ c _ hv =>
      ⟨getIReg_set_ne (by simp [setSReg, hv.1.2.2.2.1]) (by unfold numIRegs; omega) (by decide),
       getIReg_set_ne (by simp [setSReg, hv.1.2.2.2.1]) (by unfold numIRegs; omega) (by decide)⟩⟩
  exact (aos59_runScan 11 dst 2 0).rcomp (hc.rcomp (aos59_runScan 2 dst c0 0))

lemma aos59_jacobiTrunc (dst tSlot : ℕ) : AoS59 (jacobiTruncFn dst tSlot) := by
  unfold jacobiTruncFn
  have hci : AoS59 (fun st => (jacobiCtrlInitFn st.1, st.2)) :=
    ⟨fun ctx L B c rs hv => by
      have hM := hv.1.2.1.1; have hMs : modSafe c.1.1 = ctx.1 := by rw [hv.1.1, modSafe_eq hM]
      have ho : ValidElem ctx (rOne (modSafe c.1.1) c.1.2.length) := by rw [hMs, hv.1.1]; exact rOne_valid hM
      exact ⟨validCtrl_setSReg (k := 5) (validCtrl_setSReg (k := 4) hv.1 ho) ho, hv.2⟩,
     fun _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩
  have hcs : AoS59 (fun st => (jacobiCtrlStepFn st.1, st.2)) :=
    ⟨fun ctx L B c rs hv => by
      have hM := hv.1.2.1.1; have hMs : modSafe c.1.1 = ctx.1 := by rw [hv.1.1, modSafe_eq hM]
      have h4 : ValidElem ctx (rNeg (modSafe c.1.1) (getSReg c 4)) := by rw [hMs]; exact rNeg_valid hM (getSReg_valid hv.1 4).1
      have h5a : ValidElem ctx (rAdd (modSafe c.1.1) (getSReg c 5) (rOne (modSafe c.1.1) c.1.2.length)) := by
        rw [hMs]; exact rAdd_valid hM (getSReg_valid hv.1 5).1
      have h5 : ValidElem ctx (rAdd (modSafe c.1.1)
          (rAdd (modSafe c.1.1) (getSReg c 5) (rOne (modSafe c.1.1) c.1.2.length))
          (rOne (modSafe c.1.1) c.1.2.length)) := by
        rw [hMs]; exact rAdd_valid hM (by rw [← hMs]; exact h5a.1)
      have h6 : ValidElem ctx (rMulSafe (modSafe c.1.1) c.1.2
          (rNeg (modSafe c.1.1) (getSReg c 4))
          (rAdd (modSafe c.1.1) (rAdd (modSafe c.1.1) (getSReg c 5) (rOne (modSafe c.1.1) c.1.2.length))
            (rOne (modSafe c.1.1) c.1.2.length))) := by
        rw [hMs, hv.1.1]; exact rMulSafe_valid hM _ _
      exact ⟨validCtrl_setSReg (k := 6) (validCtrl_setSReg (k := 5) (validCtrl_setSReg (k := 4) hv.1 h4) h5) h6, hv.2⟩,
     fun _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩
  have hst : AoS59 (jacobiStepFn dst tSlot) := by
    unfold jacobiStepFn
    exact (aos59_runScan 6 dst 6 11).rcomp (hcs.rcomp ((aos59_runScan 1 11 12 0).rcomp
      ((aos59_seriesMul 12 11 10 15).rcomp ((aos59_runScan 1 10 12 0).rcomp (aos59_seriesMul 12 10 tSlot 15)))))
  exact (hst.for1 (by decide) (by decide) (by decide)).rcomp
    (hci.rcomp ((aos59_runScan 18 11 1 0).rcomp ((aos59_runScan 18 10 1 0).rcomp (aos59_runScan 18 dst 1 0))))

lemma aos59_thetaTrunc (dst tSlot uSlot uInvSlot : ℕ) : AoS59 (thetaTruncFn dst tSlot uSlot uInvSlot) := by
  unfold thetaTruncFn
  have hneg : AoS59 (fun st => (negSRegFn 2 st.1, st.2)) :=
    ⟨validPres_negSReg 2, fun _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩
  have hst : AoS59 (thetaTruncStepFn dst tSlot uSlot uInvSlot) := by
    unfold thetaTruncStepFn
    exact (aos59_runScan 6 dst 2 19).rcomp (hneg.rcomp
      ((aos59_seriesMul 19 15 18 21).rcomp ((aos59_runScan 4 18 17 16).rcomp
        ((aos59_runScan 1 17 20 0).rcomp ((aos59_seriesMul 20 17 uInvSlot 21).rcomp
          ((aos59_runScan 1 16 20 0).rcomp ((aos59_seriesMul 20 16 uSlot 21).rcomp
            ((aos59_runScan 1 15 20 0).rcomp ((aos59_seriesMul 20 15 14 21).rcomp
              ((aos59_runScan 1 14 20 0).rcomp (aos59_seriesMul 20 14 tSlot 21)))))))))))
  exact (hst.for1 (by decide) (by decide) (by decide)).rcomp
    ((aos59_oneSReg_A 2).rcomp ((aos59_runScan 18 17 1 0).rcomp ((aos59_runScan 1 16 uSlot 0).rcomp
      ((aos59_runScan 18 15 1 0).rcomp ((aos59_runScan 18 14 1 0).rcomp
        ((aos59_runScan 4 dst 18 uSlot).rcomp (aos59_runScan 18 18 1 0)))))))

lemma aos59_seriesRev : AoS59 seriesRevFn := by
  unfold seriesRevFn
  have hc : AoS59 (fun st => (seriesRevCtrlFn st.1, st.2)) :=
    ⟨fun ctx L B c rs hv => by
      have hM := hv.1.2.1.1; have hMs : modSafe c.1.1 = ctx.1 := by rw [hv.1.1, modSafe_eq hM]
      unfold seriesRevCtrlFn
      refine ⟨validCtrl_setSReg (k := 3) hv.1 ?_, hv.2⟩
      split_ifs
      · exact getSReg_valid hv.1 5
      · rw [hMs]; exact rNeg_valid hM (by rw [hv.1.1]; exact (rMulSafe_valid hM _ _).1),
     fun _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩
  have hst : AoS59 seriesRevStepFn := by
    unfold seriesRevStepFn
    exact (aos59_runScan 12 1 3 3).rcomp (hc.rcomp ((aos59_runScan 10 10 3 0).rcomp (aos59_seriesComp 10 0 1 11 12)))
  exact (hst.for1 (by decide) (by decide) (by decide)).rcomp (aos59_runScan 0 1 0 0)

lemma aos59_quadHensel : AoS59 quadHenselFn := by
  unfold quadHenselFn
  have hc : AoS59 (fun st => (quadHenselCtrlFn st.1, st.2)) :=
    ⟨fun ctx L B c rs hv => by
      have hM := hv.1.2.1.1; have hMs : modSafe c.1.1 = ctx.1 := by rw [hv.1.1, modSafe_eq hM]
      exact ⟨validCtrl_setSReg (k := 3) hv.1 (by rw [hMs]; exact rNeg_valid hM (by rw [hv.1.1]; exact (rMulSafe_valid hM _ _).1)), hv.2⟩,
     fun _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩
  have hst : AoS59 quadHenselStepFn := by
    unfold quadHenselStepFn
    exact (aos59_runScan 12 2 3 3).rcomp (hc.rcomp ((aos59_runScan 10 12 3 0).rcomp
      ((aos59_runScan 4 12 12 1).rcomp ((aos59_runScan 3 12 10 11).rcomp
        ((aos59_seriesMul 11 0 2 15).rcomp (aos59_seriesMul 10 2 2 15))))))
  exact (hst.for1 (by decide) (by decide) (by decide)).rcomp (aos59_runScan 2 2 4 0)

lemma aos59_branchWeights (dst yIn yCur yOpp numSlot denSlot invSlot scr inv0Reg : ℕ) :
    AoS59 (branchWeightsFn dst yIn yCur yOpp numSlot denSlot invSlot scr inv0Reg) := by
  unfold branchWeightsFn
  exact (aos59_seriesMul dst numSlot invSlot scr).rcomp ((aos59_seriesInv invSlot denSlot scr inv0Reg).rcomp
    ((aos59_runScan 4 denSlot yCur yOpp).rcomp (aos59_runScan 4 numSlot yIn yOpp)))

lemma aos59_tateTailTrunc : AoS59 tateTailTruncFn := by
  unfold tateTailTruncFn
  have hst : AoS59 tateTailStepFn := by
    unfold tateTailStepFn
    exact (aos59_runScan 3 7 7 16).rcomp ((aos59_seriesMul 16 13 15 17).rcomp
      ((aos59_runScan 8 15 2 14).rcomp ((aos59_runScan 4 14 14 15).rcomp
        ((aos59_runScan 18 15 2 0).rcomp ((aos59_runScan 3 14 9 10).rcomp
          ((aos59_seriesMul 13 8 12 17).rcomp ((aos59_seriesInv 12 11 17 2).rcomp
            ((aos59_oneSReg_A 2).rcomp ((aos59_runScan 4 11 18 8).rcomp
              ((aos59_runScan 1 10 16 0).rcomp ((aos59_seriesMul 16 10 6 17).rcomp
                ((aos59_runScan 1 9 16 0).rcomp ((aos59_seriesMul 16 9 5 17).rcomp
                  ((aos59_runScan 1 8 16 0).rcomp (aos59_seriesMul 16 8 0 17)))))))))))))))
  exact (hst.for1 (by decide) (by decide) (by decide)).rcomp
    ((aos59_runScan 18 18 1 0).rcomp ((aos59_runScan 0 7 0 0).rcomp
      ((aos59_runScan 18 10 1 0).rcomp ((aos59_runScan 18 9 1 0).rcomp (aos59_runScan 18 8 1 0)))))

lemma aos59_pointBranchRecurse : AoS59 pointBranchRecurseFn := by
  unfold pointBranchRecurseFn
  have hta : AoS59 targetAbscissaFn := by
    unfold targetAbscissaFn
    exact (aos59_seriesMul 4 9 10 17).rcomp ((aos59_runScan 4 10 3 2).rcomp
      ((aos59_seriesMul 9 8 8 17).rcomp ((aos59_seriesInv 8 1 17 2).rcomp (aos59_oneSReg_A 2))))
  have hij : AoS59 (fun st => (initJ0InvCtrlFn st.1, st.2)) :=
    ⟨validPres_initJ0InvCtrl, fun _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩
  have hcp : AoS59 (fun st => (copySRegFn 2 6 st.1, st.2)) :=
    ⟨validPres_copySReg 2 6, fun _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩
  have hst : AoS59 pointBranchStepFn := by
    unfold pointBranchStepFn
    exact (aos59_runScan 12 5 3 3).rcomp ((aos59_negMulSReg 3 4 0).rcomp
      ((aos59_runScan 10 14 3 0).rcomp ((aos59_runScan 4 14 5 16).rcomp
        ((aos59_seriesMul 16 15 14 17).rcomp ((aos59_runScan 4 14 4 7).rcomp
          ((aos59_seriesMul 15 14 14 17).rcomp ((aos59_runScan 4 14 18 5).rcomp
            ((aos59_runScan 18 18 1 0).rcomp (aos59_tateTailTrunc.rcomp
              ((aos59_seriesInv 6 5 17 2).rcomp hcp))))))))))
  exact (hst.for1 (by decide) (by decide) (by decide)).rcomp ((aos59_runScan 2 5 5 0).rcomp (hta.rcomp hij))

lemma aos59_chartLift : AoS59 chartLiftFn := by
  unfold chartLiftFn
  have h0 : AoS59 chartStepInitFn := by
    unfold chartStepInitFn
    exact (aos59_thetaTrunc 7 5 3 6).rcomp (aos59_seriesInv 6 3 23 5)
  have he0 : AoS59 chartStepE0Fn := by
    unfold chartStepE0Fn
    exact (aos59_runScan 10 22 3 3).rcomp ((aos59_runScan 4 22 22 13).rcomp
      ((aos59_seriesMul 13 0 12 23).rcomp ((aos59_seriesMul 12 11 11 23).rcomp
        ((aos59_seriesMul 11 7 7 23).rcomp ((aos59_seriesMul 22 13 10 23).rcomp
          ((aos59_seriesMul 13 12 3 23).rcomp ((aos59_seriesMul 12 11 4 23).rcomp
            ((aos59_seriesMul 11 4 4 23).rcomp ((aos59_thetaTrunc 10 5 8 9).rcomp
              ((aos59_seriesMul 9 6 6 23).rcomp (aos59_seriesMul 8 3 3 23)))))))))))
  have he1 : AoS59 chartStepE1Fn := by
    unfold chartStepE1Fn
    exact (aos59_runScan 10 13 3 7).rcomp ((aos59_runScan 4 13 11 13).rcomp
      ((aos59_seriesMul 11 12 10 23).rcomp ((aos59_seriesMul 12 11 8 23).rcomp
        ((aos59_seriesMul 11 12 12 23).rcomp ((aos59_seriesMul 12 11 11 23).rcomp
          ((aos59_seriesMul 11 4 4 23).rcomp ((aos59_runScan 1 22 11 0).rcomp
            ((aos59_seriesMul 13 1 12 23).rcomp ((aos59_seriesMul 12 11 7 23).rcomp
              ((aos59_seriesMul 11 12 12 23).rcomp ((aos59_thetaTrunc 10 5 8 9).rcomp
                ((aos59_runScan 1 9 13 0).rcomp ((aos59_seriesMul 13 9 6 23).rcomp
                  ((aos59_runScan 1 8 13 0).rcomp (aos59_seriesMul 13 8 3 23)))))))))))))))
  have hjac : AoS59 (fun st => (chartJacSolveCtrlFn st.1, st.2)) :=
    ⟨validPres_chartJacSolveCtrl, fun _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩
  have he2 : AoS59 chartStepE2UpdateFn := by
    unfold chartStepE2UpdateFn
    exact (aos59_runScan 12 5 3 2).rcomp ((aos59_runScan 12 4 3 7).rcomp
      ((aos59_runScan 12 3 3 3).rcomp (hjac.rcomp
        ((aos59_runScan 10 13 3 2).rcomp ((aos59_runScan 4 13 13 22).rcomp
          ((aos59_seriesMul 13 12 10 23).rcomp ((aos59_seriesMul 12 8 11 23).rcomp
            ((aos59_seriesMul 8 12 13 23).rcomp ((aos59_seriesMul 12 9 8 23).rcomp
              ((aos59_seriesMul 9 8 8 23).rcomp ((aos59_seriesMul 8 12 12 23).rcomp
                ((aos59_seriesMul 13 12 4 23).rcomp ((aos59_seriesMul 12 4 4 23).rcomp
                  ((aos59_seriesMul 22 2 12 23).rcomp ((aos59_seriesMul 12 22 22 23).rcomp
                    ((aos59_thetaTrunc 10 5 8 9).rcomp ((aos59_runScan 1 9 13 0).rcomp
                      ((aos59_seriesMul 13 9 6 23).rcomp ((aos59_runScan 1 8 13 0).rcomp
                        ((aos59_seriesMul 13 8 3 23).rcomp (aos59_seriesMul 11 8 8 23)))))))))))))))))))))
  have hst : AoS59 chartStepFn := by
    unfold chartStepFn
    exact he2.rcomp (he1.rcomp (he0.rcomp h0))
  exact (hst.for1 (by decide) (by decide) (by decide)).rcomp
    ((aos59_runScan 0 5 0 0).rcomp ((aos59_runScan 18 4 1 0).rcomp (aos59_runScan 2 3 4 0)))

end MemStepKit

/-! ## Section 2: `MemStep` Realization of `anchorAndColFn` via `memStep_runMemSteps` -/

section Realization

private lemma bsi_proj_P {I : Type} {X : I → Tree} {b : I → BranchScalarInput} (hb : P X b) :
    P X (fun i => (b i).p) ∧ P X (fun i => (b i).s) ∧
    P X (fun i => (b i).aDst) ∧ P X (fun i => (b i).rDst) ∧ P X (fun i => (b i).sDst) ∧
    P X (fun i => (b i).a0) ∧ P X (fun i => (b i).r0) ∧ P X (fun i => (b i).s0) ∧
    P X (fun i => (b i).z0) ∧ P X (fun i => (b i).z0Inv) ∧ P X (fun i => (b i).detInv) ∧
    P X (fun i => (b i).nodalX0) ∧ P X (fun i => (b i).epsBits) ∧
    P X (fun i => (b i).xDst) ∧ P X (fun i => (b i).yDst) ∧ P X (fun i => (b i).x0) ∧
    P X (fun i => (b i).zBr) ∧ P X (fun i => (b i).zBrInv) ∧
    P X (fun i => (b i).inv1Sub) ∧ P X (fun i => (b i).inv1Add) ∧
    P X (fun i => (b i).ordT) ∧ P X (fun i => (b i).ordF) ∧
    P X (fun i => (b i).ordU0T) ∧ P X (fun i => (b i).ordU0F) := by
  have r := hb.raw
  exact ⟨P.of_raw r.left.left.left,
    P.of_raw r.left.left.right.right.left,
    P.of_raw r.left.right.right.left,
    P.of_raw r.left.right.right.right.left,
    P.of_raw r.left.right.right.right.right.left,
    P.of_raw r.left.right.right.right.right.right.left,
    P.of_raw r.left.right.right.right.right.right.right.left,
    P.of_raw r.left.right.right.right.right.right.right.right,
    P.of_raw r.right.left.left,
    P.of_raw r.right.left.right.left,
    P.of_raw r.right.left.right.right.left,
    P.of_raw r.right.left.right.right.right.left,
    P.of_raw r.right.left.right.right.right.right,
    P.of_raw r.right.right.left.left,
    P.of_raw r.right.right.left.right.left,
    P.of_raw r.right.right.left.right.right.left,
    P.of_raw r.right.right.left.right.right.right.left,
    P.of_raw r.right.right.left.right.right.right.right.left,
    P.of_raw r.right.right.left.right.right.right.right.right.left,
    P.of_raw r.right.right.left.right.right.right.right.right.right,
    P.of_raw r.right.right.right.left.left,
    P.of_raw r.right.right.right.left.right.left,
    P.of_raw r.right.right.right.left.right.right.left,
    P.of_raw r.right.right.right.left.right.right.right.left⟩

private lemma ms_aos {α : Type} [Pack α] {F : Ctrl × List Row → Ctrl × List Row} {deg : ℕ}
    (h59 : AoS59 F) (hrel : Realizes F deg) (hdeg : deg ≤ 4 := by decide) :
    MemStep (doAoS (α := α) F) :=
  MemStep.aos h59.vp h59.k59 hrel hdeg

lemma memStep_prepC1Inv : MemStep prepC1InvFn := by
  unfold prepC1InvFn
  refine memStep_runMemSteps _ fun f hf => ?_
  have hbp := (bsi_proj_P (P.input (fun p : BranchScalarInput × Ctrl => encode p)).fst).1
  have hc := (P.input (fun p : BranchScalarInput × Ctrl => encode p)).snd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · refine MemStep.ofCtrl (f := fun p : BranchScalarInput × Ctrl => setIReg p.2 2 (min 1 (getIReg p.2 4)))
      (fun ctx L B _ _ st hv => ?_)
      (P_setIReg hc 2 (P_nmin (P.const _ 1) (P_getIReg hc 4)))
    have h4 : getIReg st.1 4 = L := hv.1.1.2.2.2.2.2.1
    exact ⟨validCtrl_setIReg hv.1.1 (by decide) (by rw [h4]; exact (Nat.min_le_right 1 L).trans hv.1.1.2.2.1),
      getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide),
      getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide)⟩
  · exact ms_aos (aos59_runScan 10 0 2 0) (Realizes.runScan 10 0 2 0)
  · refine MemStep.ofCtrl (f := fun p : BranchScalarInput × Ctrl =>
        setSReg p.2 5 (rHenselInv p.1.p p.2.1.1 p.2.1.2 (getSReg p.2 0)))
      (fun ctx L B _ x st hv => ?_)
      (P_setSReg hc 5 (P_rHenselInv hbp hc.fst.fst hc.fst.snd (P_getSReg hc 0)))
    have hve : ValidElem ctx (rHenselInv x.p st.1.1.1 st.1.1.2 (getSReg st.1 0)) := by
      rw [hv.1.1.1]; exact rHenselInv_valid hv.1.1.2.1.1 x.p _
    exact ⟨validCtrl_setSReg (k := 5) hv.1.1 hve, rfl, rfl⟩

lemma memStep_anchorLines : MemStep anchorLinesFn := by
  unfold anchorLinesFn
  refine memStep_runMemSteps _ fun f hf => ?_
  have bp := bsi_proj_P (P.input (fun x : BranchScalarInput => encode x))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact MemStep.sr 2 bp.2.2.2.2.2.1
  · exact MemStep.sr 3 bp.2.2.1
  · exact ms_aos (aos59_makeLinear 7 2 3) (realizes_makeLinear 7 2 3)
  · exact MemStep.store 7 (P.const _ bwPa)
  · exact MemStep.sr 2 bp.2.2.2.2.2.2.1
  · exact MemStep.sr 3 bp.2.2.2.1
  · exact ms_aos (aos59_makeLinear 8 2 3) (realizes_makeLinear 8 2 3)
  · exact MemStep.store 8 (P.const _ bwPr)
  · exact MemStep.sr 2 bp.2.2.2.2.2.2.2.1
  · exact MemStep.sr 3 bp.2.2.2.2.1
  · exact ms_aos (aos59_makeLinear 9 2 3) (realizes_makeLinear 9 2 3)
  · exact MemStep.store 9 (P.const _ bwPs)

lemma memStep_anchorChartLift : MemStep anchorChartLiftFn := by
  unfold anchorChartLiftFn
  refine memStep_runMemSteps _ fun f hf => ?_
  have bp := bsi_proj_P (P.input (fun x : BranchScalarInput => encode x))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ms_aos (aos59_runScan 1 0 7 0) (Realizes.runScan 1 0 7 0)
  · exact ms_aos (aos59_seriesMul 10 7 7 15) (realizes_seriesMul 10 7 7 15)
  · exact ms_aos (aos59_seriesMul 1 9 10 15) (realizes_seriesMul 1 9 10 15)
  · exact ms_aos (aos59_seriesMul 11 10 10 15) (realizes_seriesMul 11 10 10 15)
  · exact ms_aos (aos59_seriesMul 12 8 9 15) (realizes_seriesMul 12 8 9 15)
  · exact ms_aos (aos59_runScan 4 13 12 7) (Realizes.runScan 4 13 12 7)
  · exact ms_aos (aos59_seriesMul 2 11 13 15) (realizes_seriesMul 2 11 13 15)
  · exact MemStep.sr 4 bp.2.2.2.2.2.2.2.2.1
  · exact MemStep.sr 5 bp.2.2.2.2.2.2.2.2.2.1
  · exact MemStep.sr 6 bp.2.2.2.2.2.2.2.2.2.2.1
  · exact ms_aos aos59_chartLift realizes_chartLift
  · exact MemStep.store 5 (P.const _ bwTS)
  · exact MemStep.store 4 (P.const _ bwRevG)
  · exact ms_aos (aos59_jacobiTrunc 6 5) (realizes_jacobiTrunc 6 5)
  · exact MemStep.store 6 (P.const _ bwRevLam)
  · exact ms_aos (aos59_oneSReg_D 2) (DenomMemoVM.realizes_oneSReg 2)
  · exact ms_aos (aos59_seriesInv 7 6 15 2) (realizes_seriesInv 7 6 15 2)
  · exact ms_aos (aos59_seriesMul 8 4 7 15) (realizes_seriesMul 8 4 7 15)
  · exact MemStep.store 8 (P.const _ bwGamma)

lemma memStep_anchorHomeRHom : MemStep anchorHomeRHomFn := by
  unfold anchorHomeRHomFn
  refine memStep_runMemSteps _ fun f hf => ?_
  have bp := bsi_proj_P (P.input (fun x : BranchScalarInput => encode x))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ms_aos (aos59_runScan 1 0 5 0) (Realizes.runScan 1 0 5 0)
  · exact ms_aos (aos59_runScan 1 5 3 0) (Realizes.runScan 1 5 3 0)
  · exact MemStep.sr 2 bp.2.2.2.2.2.2.2.2.2.1
  · exact ms_aos (aos59_seriesInv 6 5 15 2) (realizes_seriesInv 6 5 15 2)
  · exact ms_aos aos59_tateTailTrunc realizes_tateTailTrunc
  · exact ms_aos (aos59_runScan 18 2 1 0) (Realizes.runScan 18 2 1 0)
  · exact ms_aos (aos59_runScan 4 1 2 5) (Realizes.runScan 4 1 2 5)
  · exact MemStep.sr 2 (bp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.listGetD (P.const _ 0) (P.const _ []))
  · exact ms_aos (aos59_seriesInv 2 1 15 2) (realizes_seriesInv 2 1 15 2)
  · exact ms_aos (aos59_seriesMul 1 2 2 15) (realizes_seriesMul 1 2 2 15)
  · exact ms_aos (aos59_seriesMul 2 1 5 15) (realizes_seriesMul 2 1 5 15)
  · exact ms_aos (aos59_runScan 3 7 2 7) (Realizes.runScan 3 7 2 7)
  · exact MemStep.load 1 (P.const _ bwGamma)
  · exact ms_aos (aos59_seriesMul 2 1 1 15) (realizes_seriesMul 2 1 1 15)
  · exact ms_aos (aos59_seriesMul 3 2 7 15) (realizes_seriesMul 3 2 7 15)
  · exact MemStep.sr 2 bp.2.2.2.2.2.2.2.2.2.2.2.1
  · exact ms_aos (aos59_runScan 2 4 2 0) (Realizes.runScan 2 4 2 0)
  · exact ms_aos (aos59_runScan 4 7 4 3) (Realizes.runScan 4 7 4 3)
  · exact MemStep.store 7 (P.const _ bwRHom)

lemma memStep_anchorRevAndWeight : MemStep anchorRevAndWeightFn := by
  unfold anchorRevAndWeightFn
  refine memStep_runMemSteps _ fun f hf => ?_
  have bp := bsi_proj_P (P.input (fun p : BranchScalarInput × Ctrl => encode p)).fst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact MemStep.load 0 (P.const _ bwTS)
  · exact memStep_prepC1Inv
  · exact ms_aos aos59_seriesRev realizes_seriesRev
  · exact MemStep.store 1 (P.const _ bwSt)
  · exact MemStep.load 0 (P.const _ bwRevG)
  · exact ms_aos (aos59_seriesComp 2 0 1 11 12) (realizes_seriesComp 2 0 1 11 12)
  · exact MemStep.store 2 (P.const _ bwRevG)
  · exact MemStep.load 0 (P.const _ bwRevLam)
  · exact ms_aos (aos59_seriesComp 2 0 1 11 12) (realizes_seriesComp 2 0 1 11 12)
  · exact MemStep.store 2 (P.const _ bwRevLam)
  · exact MemStep.ite (bp.2.2.2.2.2.2.2.2.2.2.2.2.1.listGetD (P.const _ 0) (P.const _ false))
      (ms_aos (aos59_runScan 0 2 0 0) (Realizes.runScan 0 2 0 0))
      (ms_aos (aos59_runScan 18 2 1 0) (Realizes.runScan 18 2 1 0))
  · exact MemStep.store 2 (P.const _ bwWeight)

lemma memStep_anchorPrep : MemStep anchorPrepFn := by
  unfold anchorPrepFn
  refine memStep_runMemSteps _ fun f hf => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact memStep_anchorLines
  · exact memStep_anchorChartLift
  · exact memStep_anchorHomeRHom
  · exact memStep_anchorRevAndWeight

lemma anchorPrepFn_fst (p : BranchScalarInput × MemState) : (anchorPrepFn p).1 = p.1 := by
  have h1 : ∀ q, (anchorLinesFn q).1 = q.1 :=
    runMemSteps_fst _ fun f hf q => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have h2 : ∀ q, (anchorChartLiftFn q).1 = q.1 :=
    runMemSteps_fst _ fun f hf q => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have h3 : ∀ q, (anchorHomeRHomFn q).1 = q.1 :=
    runMemSteps_fst _ fun f hf q => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hp1 : ∀ q, (prepC1InvFn q).1 = q.1 :=
    runMemSteps_fst _ fun f hf q => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> rfl
  have h4 : ∀ q, (anchorRevAndWeightFn q).1 = q.1 :=
    runMemSteps_fst _ fun f hf q => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · exact hp1 q
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · dsimp only; split_ifs <;> rfl
      · rfl
  exact runMemSteps_fst _ (fun f hf q => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact h1 q
    · exact h2 q
    · exact h3 q
    · exact h4 q) p

lemma memStep_colPointPart : MemStep colPointPartFn := by
  unfold colPointPartFn
  refine memStep_runMemSteps _ fun f hf => ?_
  have hq := P.input (fun q : ColLoopSmall => encode q)
  have bp := bsi_proj_P hq.fst
  have hi := hq.snd
  have hs := bp.2.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact MemStep.load 0 (P.const _ bwTS)
  · exact MemStep.load 1 (P.const _ bwGamma)
  · exact MemStep.load 2 (P.const _ bwRHom)
  · have hp := P.input (fun p : ColLoopSmall × Ctrl => encode p)
    have hc := hp.snd
    have bp' := bsi_proj_P hp.fst.fst
    have hi' := hp.fst.snd
    have hM := P_modSafe hc.fst.fst
    have hml := hc.fst.snd.length
    have hms := hc.fst.snd.length_small
    have hnx := P_rClamp hc.fst.fst hml hms bp'.2.2.2.2.2.2.2.2.2.2.2.1
    have hx0 := PTKit.P.rAdd hM (P_rClamp hc.fst.fst hml hms (bp'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.listGetD hi' (P.const _ []))) hnx
    have hx1 := PTKit.P.rAdd hM (P_rClamp hc.fst.fst hml hms (bp'.2.2.2.2.2.2.2.2.2.2.2.2.2.1.listGetD hi' (P.const _ []))) hnx
    refine MemStep.ofCtrl (f := fun p : ColLoopSmall × Ctrl =>
        let b := p.1.1; let i := p.1.2; let c := p.2
        let M := modSafe c.1.1; let m := c.1.2.length
        setSReg (setSReg c 2 (rAdd M (rClamp c.1.1 m (b.x0.getD i [])) (rClamp c.1.1 m b.nodalX0)))
          3 (rAdd M (rClamp c.1.1 m (b.xDst.getD i [])) (rClamp c.1.1 m b.nodalX0)))
      (fun ctx L B _ q st hv => ?_) (P_setSReg (P_setSReg hc 2 hx0) 3 hx1)
    have hM' := hv.1.1.2.1.1; have hMs : modSafe st.1.1.1 = ctx.1 := by rw [hv.1.1.1, modSafe_eq hM']
    have hx0v : ValidElem ctx (rAdd (modSafe st.1.1.1) (rClamp st.1.1.1 st.1.1.2.length (q.1.x0.getD q.2 []))
        (rClamp st.1.1.1 st.1.1.2.length q.1.nodalX0)) := by
      rw [hMs]; exact rAdd_valid hM' (by rw [hv.1.1.1]; exact (rClamp_valid hM' _).1)
    have hx1v : ValidElem ctx (rAdd (modSafe st.1.1.1) (rClamp st.1.1.1 st.1.1.2.length (q.1.xDst.getD q.2 []))
        (rClamp st.1.1.1 st.1.1.2.length q.1.nodalX0)) := by
      rw [hMs]; exact rAdd_valid hM' (by rw [hv.1.1.1]; exact (rClamp_valid hM' _).1)
    exact ⟨validCtrl_setSReg (k := 3) (validCtrl_setSReg (k := 2) hv.1.1 hx0v) hx1v, rfl, rfl⟩
  · exact ms_aos (aos59_makeLinear 3 2 3) (realizes_makeLinear 3 2 3)
  · exact MemStep.sr 5 (bp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.listGetD hi (P.const _ []))
  · exact MemStep.sr 6 (bp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.listGetD hi (P.const _ []))
  · exact MemStep.sr 7 (bp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.listGetD hi (P.const _ []))
  · exact ms_aos aos59_pointBranchRecurse realizes_pointBranchRecurse
  · exact MemStep.sr 2 (bp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.listGetD hi (P.const _ []))
  · exact ms_aos (aos59_seriesInv 6 5 15 2) (realizes_seriesInv 6 5 15 2)
  · exact ms_aos (aos59_thetaTrunc 7 0 5 6) (realizes_thetaTrunc 7 0 5 6)
  · exact MemStep.store 5 ((P.const _ 11).nadd hi)
  · exact MemStep.store 6 (((P.const _ 11).nadd hs).nadd hi)
  · exact MemStep.load 1 (P.const _ bwSt)
  · exact ms_aos (aos59_seriesComp 2 5 1 11 12) (realizes_seriesComp 2 5 1 11 12)
  · exact MemStep.store 2 (((P.const _ 11).nadd ((P.const _ 2).nmul hs)).nadd hi)
  · exact ms_aos (aos59_seriesComp 2 7 1 11 12) (realizes_seriesComp 2 7 1 11 12)
  · exact MemStep.store 2 (((P.const _ 11).nadd ((P.const _ 3).nmul hs)).nadd hi)

lemma memStep_colWeightPart : MemStep colWeightPartFn := by
  unfold colWeightPartFn
  refine memStep_runMemSteps _ fun f hf => ?_
  have hq := P.input (fun q : ColLoopSmall => encode q)
  have bp := bsi_proj_P hq.fst
  have hi := hq.snd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact MemStep.load 3 (P.const _ bwPa)
  · exact MemStep.load 4 (P.const _ bwPr)
  · exact MemStep.load 5 (P.const _ bwPs)
  · exact MemStep.sr 2 (bp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.listGetD hi (P.const _ []))
  · exact MemStep.sr 3 (bp.2.2.2.2.2.2.2.2.2.2.2.2.2.1.listGetD hi (P.const _ []))
  · exact ms_aos (aos59_makeLinear 6 2 3) (realizes_makeLinear 6 2 3)
  · exact ms_aos (aos59_seriesMul 7 4 6 15) (realizes_seriesMul 7 4 6 15)
  · exact ms_aos (aos59_runScan 3 0 7 3) (Realizes.runScan 3 0 7 3)
  · exact ms_aos (aos59_seriesMul 7 6 6 15) (realizes_seriesMul 7 6 6 15)
  · exact ms_aos (aos59_seriesMul 8 7 6 15) (realizes_seriesMul 8 7 6 15)
  · exact ms_aos (aos59_seriesMul 9 5 7 15) (realizes_seriesMul 9 5 7 15)
  · exact ms_aos (aos59_runScan 3 1 8 9) (Realizes.runScan 3 1 8 9)
  · exact MemStep.sr 4 (bp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.listGetD hi (P.const _ []))
  · exact MemStep.sr 5 (bp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.listGetD hi (P.const _ []))
  · exact ms_aos aos59_quadHensel realizes_quadHensel
  · exact ms_aos (aos59_runScan 1 3 2 0) (Realizes.runScan 1 3 2 0)
  · exact MemStep.sr 4 (bp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.listGetD hi (P.const _ []))
  · exact MemStep.sr 5 (bp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.listGetD hi (P.const _ []))
  · exact ms_aos aos59_quadHensel realizes_quadHensel
  · exact ms_aos (aos59_runScan 1 4 2 0) (Realizes.runScan 1 4 2 0)
  · exact MemStep.sr 2 (bp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.listGetD hi (P.const _ []))
  · exact ms_aos (aos59_runScan 2 5 2 0) (Realizes.runScan 2 5 2 0)
  · have hp := P.input (fun p : ColLoopSmall × Ctrl => encode p)
    have bp' := bsi_proj_P hp.fst.fst
    have hi' := hp.fst.snd
    have hc := hp.snd
    have hM := P_modSafe hc.fst.fst
    have hml := hc.fst.snd.length
    have hms := hc.fst.snd.length_small
    have hOT := P_rClamp hc.fst.fst hml hms (bp'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.listGetD hi' (P.const _ []))
    have hOF := P_rClamp hc.fst.fst hml hms (bp'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.listGetD hi' (P.const _ []))
    have hInvT := MemStep.ofCtrl (f := fun p : ColLoopSmall × Ctrl =>
        let c := p.2; let M := modSafe c.1.1; let m := c.1.2.length
        setSReg c 2 (rHenselInv p.1.1.p c.1.1 c.1.2
          (rSub M (rClamp c.1.1 m (p.1.1.ordT.getD p.1.2 [])) (rClamp c.1.1 m (p.1.1.ordF.getD p.1.2 [])))))
      (fun ctx L B _ q st hv => by
        have hve : ValidElem ctx (rHenselInv q.1.p st.1.1.1 st.1.1.2
            (rSub (modSafe st.1.1.1) (rClamp st.1.1.1 st.1.1.2.length (q.1.ordT.getD q.2 []))
              (rClamp st.1.1.1 st.1.1.2.length (q.1.ordF.getD q.2 [])))) := by
          rw [hv.1.1.1]; exact rHenselInv_valid hv.1.1.2.1.1 q.1.p _
        exact ⟨validCtrl_setSReg (k := 2) hv.1.1 hve, rfl, rfl⟩)
      (P_setSReg hc 2 (P_rHenselInv bp'.1 hc.fst.fst hc.fst.snd (PTKit.P.rSub hM hOT hOF)))
    have hInvF := MemStep.ofCtrl (f := fun p : ColLoopSmall × Ctrl =>
        let c := p.2; let M := modSafe c.1.1; let m := c.1.2.length
        setSReg c 2 (rHenselInv p.1.1.p c.1.1 c.1.2
          (rSub M (rClamp c.1.1 m (p.1.1.ordF.getD p.1.2 [])) (rClamp c.1.1 m (p.1.1.ordT.getD p.1.2 [])))))
      (fun ctx L B _ q st hv => by
        have hve : ValidElem ctx (rHenselInv q.1.p st.1.1.1 st.1.1.2
            (rSub (modSafe st.1.1.1) (rClamp st.1.1.1 st.1.1.2.length (q.1.ordF.getD q.2 []))
              (rClamp st.1.1.1 st.1.1.2.length (q.1.ordT.getD q.2 [])))) := by
          rw [hv.1.1.1]; exact rHenselInv_valid hv.1.1.2.1.1 q.1.p _
        exact ⟨validCtrl_setSReg (k := 2) hv.1.1 hve, rfl, rfl⟩)
      (P_setSReg hc 2 (P_rHenselInv bp'.1 hc.fst.fst hc.fst.snd (PTKit.P.rSub hM hOF hOT)))
    have hBrT := hInvT.pipe (ms_aos (aos59_branchWeights 6 5 3 4 7 8 9 15 2) (realizes_branchWeights 6 5 3 4 7 8 9 15 2))
    have hBrF := hInvF.pipe (ms_aos (aos59_branchWeights 6 5 4 3 7 8 9 15 2) (realizes_branchWeights 6 5 4 3 7 8 9 15 2))
    exact MemStep.ite (bp'.2.2.2.2.2.2.2.2.2.2.2.2.1.listGetD hi' (P.const _ false)) hBrT hBrF
  · exact MemStep.load 7 (P.const _ bwWeight)
  · exact ms_aos (aos59_seriesMul 8 7 6 15) (realizes_seriesMul 8 7 6 15)
  · exact MemStep.store 8 (P.const _ bwWeight)

private lemma doAoS_fst {α : Type} (F : Ctrl × List Row → Ctrl × List Row) (p : α × MemState) :
    (doAoS F p).1 = p.1 := rfl
private lemma setSR_fst {α : Type} (k : ℕ) (v : α → RingElem) (p : α × MemState) :
    (setSR k v p).1 = p.1 := rfl
private lemma loadMemToColFn_fst {α : Type} (col : ℕ) (slotFn : α → ℕ) (p : α × MemState) :
    (loadMemToColFn col slotFn p).1 = p.1 := rfl
private lemma storeColToMemFn_fst {α : Type} (col : ℕ) (slotFn : α → ℕ) (p : α × MemState) :
    (storeColToMemFn col slotFn p).1 = p.1 := rfl

lemma colPointPartFn_fst (p : ColLoopSmall × MemState) : (colPointPartFn p).1 = p.1 :=
  runMemSteps_fst _ (fun f hf q => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | with_reducible exact loadMemToColFn_fst _ _ q
      | with_reducible exact storeColToMemFn_fst _ _ q
      | with_reducible exact setSR_fst _ _ q
      | with_reducible exact doAoS_fst _ q
      | rfl) p

lemma colWeightPartFn_fst (p : ColLoopSmall × MemState) : (colWeightPartFn p).1 = p.1 :=
  runMemSteps_fst _ (fun f hf q => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | with_reducible exact loadMemToColFn_fst _ _ q
      | with_reducible exact storeColToMemFn_fst _ _ q
      | with_reducible exact setSR_fst _ _ q
      | with_reducible exact doAoS_fst _ q
      | (dsimp only; split_ifs <;> with_reducible exact doAoS_fst _ _)) p

lemma memStep_colLoopStep_bounded (b0 : BranchScalarInput) :
    ∀ ctx L B Mlen Wx i st, ValidMemState ctx L B Mlen st →
      (encode (b0, i)).width ≤ Wx → (encode (b0, b0.s)).width ≤ Wx →
      ValidMemState ctx L B Mlen (colLoopStepFn ((b0, i), st)).2 ∧
      (encode (colLoopStepFn ((b0, i), st)).1).width ≤ Wx := by
  intro ctx L B Mlen Wx i st hv hwi hws
  have h1 := memStep_colPointPart.vp ctx L B Mlen Wx (b0, i) st hv hwi
  have hpt1_eq : (colPointPartFn ((b0, i), st)).1 = (b0, i) := colPointPartFn_fst _
  rcases hp1 : colPointPartFn ((b0, i), st) with ⟨x1, st1⟩
  rw [hp1] at h1 hpt1_eq
  dsimp only at h1 hpt1_eq
  subst hpt1_eq
  have hcol_eq : colLoopStepFn ((b0, i), st) =
      let p2 := if 0 < i then colWeightPartFn ((b0, i), st1) else ((b0, i), st1)
      ((p2.1.1, min (p2.1.2 + 1) p2.1.1.s), p2.2) := by
    change runMemSteps [colPointPartFn,
      (fun p => if 0 < p.1.2 then colWeightPartFn p else p),
      (fun p => ((p.1.1, min (p.1.2 + 1) p.1.1.s), p.2))] ((b0, i), st) = _
    rw [runMemSteps_cons, hp1, runMemSteps_cons, runMemSteps_cons, runMemSteps_nil]
  rw [hcol_eq]
  have h2 : ValidMemState ctx L B Mlen (if 0 < i then colWeightPartFn ((b0, i), st1) else ((b0, i), st1)).2 ∧
      (if 0 < i then colWeightPartFn ((b0, i), st1) else ((b0, i), st1)).1 = (b0, i) := by
    by_cases h0 : 0 < i
    · simp only [h0, ↓reduceIte]
      exact ⟨(memStep_colWeightPart.vp ctx L B Mlen Wx (b0, i) st1 h1.1 h1.2).1, colWeightPartFn_fst _⟩
    · simp only [h0, ↓reduceIte]
      exact ⟨h1.1, trivial⟩
  dsimp only
  rw [h2.2]
  refine ⟨h2.1, ?_⟩
  have hsz : (min (i + 1) b0.s).size ≤ b0.s.size := Nat.size_le_size (Nat.min_le_right _ _)
  have hw_le : (encode (b0, min (i + 1) b0.s)).width ≤ (encode (b0, b0.s)).width := by
    change (encode b0).width + (encode (min (i + 1) b0.s)).width + 1 ≤ (encode b0).width + (encode b0.s).width + 1
    rw [width_encode_nat, width_encode_nat]; omega
  exact hw_le.trans hws

/-- Full `SpaceRuns` for `colLoopFn` (valid whenever `b.s ≤ Wx` and `(encode b).width ≤ Wx`)! -/
theorem colLoopFn_spaceRuns :
    ∃ M : StackVM.Machine, ∃ C k : ℕ,
      ∀ (ctx : RingCtx) (L B Mlen Wx : ℕ) (b : BranchScalarInput) (st : MemState) (s u : Word),
        ValidMemState ctx L B Mlen st →
        (encode b).width ≤ Wx →
        b.s ≤ Wx →
        let res := colLoopFn (b, st)
        SpaceRuns M
          (smallMemStore b st s u)
          (smallMemStore res.1 res.2 s u)
          (C * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx + 2) ^ k)
          (arrayWidthBound ctx L + memWidthBound ctx Mlen + s.length + u.length +
            C * (D_unit ctx B + Wx + 2) ^ k) := by
  have hp := P.input (fun p : ColLoopSmall × Ctrl => encode p)
  have hs_P := (bsi_proj_P hp.fst.fst).2.1
  have hinc_rel : SmallMemRealizes (fun p : ColLoopSmall × MemState =>
      ((p.1.1, min (p.1.2 + 1) p.1.1.s), p.2)) :=
    SmallMemRealizes.ofPT (f := fun p : ColLoopSmall × Ctrl => ((p.1.1, min (p.1.2 + 1) p.1.1.s), p.2))
      ((hp.fst.fst.pair (P_nmin (hp.fst.snd.nadd (P.const _ 1)) hs_P)).pair hp.snd)
  have hcond_gt0 : P (fun p : ColLoopSmall × Ctrl => encode p) (fun p => decide (0 < p.1.2)) :=
    (P.const _ 0).nlt hp.fst.snd
  have hwt_ite : MemStep (fun p : ColLoopSmall × MemState =>
      if 0 < p.1.2 then colWeightPartFn p else p) := by
    have h := MemStep.ite hcond_gt0 memStep_colWeightPart MemStep.id
    simpa only [decide_eq_true_eq] using h
  have hbody1 := memStep_colPointPart.pipe hwt_ite
  have hstep_rel : SmallMemRealizes colLoopStepFn := by
    have hseq := hbody1.rel.seq hbody1.vp hinc_rel
    exact hseq
  have hcond_lt : P (fun p : ColLoopSmall × Ctrl => encode p) (fun p => decide (p.1.2 < p.1.1.s)) :=
    hp.fst.snd.nlt hs_P
  obtain ⟨M_c, k_c, hMc⟩ := P_spaceRuns_tight (X := fun p : ColLoopSmall × Ctrl => encode p)
    (f := fun p => (decide (p.1.2 < p.1.1.s), p)) (hcond_lt.pair hp)
  obtain ⟨M_b, C_b, k_b, hMb⟩ := hstep_rel
  have hwrap_P : P (fun p : BranchScalarInput × Ctrl => encode p)
      (fun p => ((p.1, (0 : ℕ)), p.2)) := ((P.input _).fst.pair (P.const _ 0)).pair (P.input _).snd
  have hunwrap_P : P (fun p : ColLoopSmall × Ctrl => encode p)
      (fun p => (p.1.1, p.2)) := hp.fst.fst.pair hp.snd
  obtain ⟨M_w, k_w, hMw⟩ := P_spaceRuns_tight (X := fun p : BranchScalarInput × Ctrl => encode p) hwrap_P
  obtain ⟨M_u, k_u, hMu⟩ := P_spaceRuns_tight (X := fun p : ColLoopSmall × Ctrl => encode p) hunwrap_P
  let kMax := max (max k_c k_b) (max k_w k_u) + 2
  refine ⟨M_w.seq ((ctrlWhile M_c M_b).seq M_u),
    100 * 4 ^ kMax + 4 ^ kMax * C_b + 100, kMax + 2,
    fun ctx L B Mlen Wx b st s u hv hwb hbs => ?_⟩
  let Wx' : ℕ := 2 * Wx + 4
  have hbase_pos : 1 ≤ D_unit ctx B + Wx + 2 := by omega
  have hbase'_le : D_unit ctx B + Wx' + 3 ≤ 4 * (D_unit ctx B + Wx + 2) := by dsimp only [Wx']; omega
  have hpow4 : ∀ e ≤ kMax, (D_unit ctx B + Wx' + 3) ^ e ≤ 4 ^ kMax * (D_unit ctx B + Wx + 2) ^ kMax := by
    intro e he
    calc (D_unit ctx B + Wx' + 3) ^ e
        ≤ (4 * (D_unit ctx B + Wx + 2)) ^ e := Nat.pow_le_pow_left hbase'_le e
      _ = 4 ^ e * (D_unit ctx B + Wx + 2) ^ e := mul_pow 4 _ e
      _ ≤ 4 ^ kMax * (D_unit ctx B + Wx + 2) ^ kMax :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) he)
            (Nat.pow_le_pow_right hbase_pos he)
  have hpow3 : ∀ e ≤ kMax, (D_unit ctx B + Wx' + 2) ^ e ≤ 4 ^ kMax * (D_unit ctx B + Wx + 2) ^ kMax := fun e he =>
    (Nat.pow_le_pow_left (by omega) e).trans (hpow4 e he)
  have hws_le : (encode (b, b.s)).width ≤ Wx' := by
    change (encode b).width + (encode b.s).width + 1 ≤ 2 * Wx + 4
    rw [width_encode_nat]
    have hsz : b.s.size ≤ b.s := by
      cases hb : b.s with
      | zero => simp
      | succ m => exact Nat.size_le.mpr (by have := Nat.lt_two_pow_self (n := m + 1); omega)
    omega
  have hw0_le : (encode (b, (0 : ℕ))).width ≤ Wx' := by
    change (encode b).width + (encode (0 : ℕ)).width + 1 ≤ 2 * Wx + 4
    rw [width_encode_nat]; simp; omega
  have hiter : ∀ j ≤ b.s,
      (colLoopStepFn^[j] ((b, 0), st)).1 = (b, j) ∧
      ValidMemState ctx L B Mlen (colLoopStepFn^[j] ((b, 0), st)).2 ∧
      (encode (colLoopStepFn^[j] ((b, 0), st)).1).width ≤ Wx' := by
    intro j hj
    induction j with
    | zero => exact ⟨rfl, hv, hw0_le⟩
    | succ j ih =>
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      rcases heq : colLoopStepFn^[j] ((b, 0), st) with ⟨q, stj⟩
      rw [heq] at h1 h2 h3; dsimp only at h1 h2 h3; subst h1
      have hstep := memStep_colLoopStep_bounded b ctx L B Mlen Wx' j stj h2 h3 hws_le
      have hfst : (colLoopStepFn ((b, j), stj)).1 = (b, j + 1) := by
        unfold colLoopStepFn
        simp only [runMemSteps_cons, runMemSteps_nil]
        have ha : (colPointPartFn ((b, j), stj)).1 = (b, j) := colPointPartFn_fst _
        have hb : (if 0 < (colPointPartFn ((b, j), stj)).1.2
            then colWeightPartFn (colPointPartFn ((b, j), stj)) else colPointPartFn ((b, j), stj)).1 = (b, j) := by
          rw [ha]; by_cases h0 : 0 < j
          · simp only [h0, ↓reduceIte]; rw [colWeightPartFn_fst, ha]
          · simp only [h0, ↓reduceIte]; exact ha
        rw [hb]; simp [Nat.min_eq_left hj]
      exact ⟨hfst, hstep.1, hstep.2⟩
  let tail0 := arrayBits (st.2.1.map encode) ++ (arrayBits (st.2.2.map encode) ++ s)
  let B0 := (D_unit ctx B + Wx + 2) ^ kMax
  have hB0_ge : D_unit ctx B + Wx + 2 ≤ B0 := Nat.le_self_pow (by dsimp only [kMax]; omega) _
  let W_big := arrayWidthBound ctx L + memWidthBound ctx Mlen + s.length + u.length +
    (50 * 4 ^ kMax + 4 ^ kMax * C_b + 50) * B0
  have hcw_le : ctrlWidthBound ctx B ≤ D_unit ctx B := by unfold D_unit; omega
  have hw_rs0 : (arrayBits (st.2.1.map encode)).length ≤ arrayWidthBound ctx L := by
    have h1 := arrayBits_length_le (st.2.1.map encode) (rowWidthBound ctx) (fun t ht => by
      rw [List.mem_map] at ht; obtain ⟨r, hr, rfl⟩ := ht; exact width_encode_row_le (hv.1.2.2 r hr))
    rw [List.length_map, hv.1.2.1] at h1; exact h1
  have hw_mem0 : (arrayBits (st.2.2.map encode)).length ≤ memWidthBound ctx Mlen :=
    arrayBits_mem_length_le hv.2.1 hv.2.2.1
  have hWrap : SpaceRuns M_w (smallMemStore b st s u) (smallMemStore (b, (0 : ℕ)) st s u)
      (4 ^ kMax * B0) W_big := by
    have hw_c : (encode st.1).width ≤ ctrlWidthBound ctx B := width_encode_ctrl_le hv.1.1
    have hwp : (encode (b, st.1)).width + 2 ≤ D_unit ctx B + Wx' + 3 := by
      change (encode b).width + (encode st.1).width + 1 + 2 ≤ _; dsimp only [Wx']; omega
    have hpow := (Nat.pow_le_pow_left hwp k_w).trans (hpow4 k_w (by dsimp only [kMax]; omega))
    refine (hMw (b, st.1) tail0 u).mono hpow ?_
    dsimp only [tail0, W_big]; simp only [List.length_append]
    have h1 : 2 * (encode (b, st.1)).width ≤ 8 * B0 := by omega
    have h2 : 2 * ((encode (b, st.1)).width + 2) ^ k_w ≤ 2 * 4 ^ kMax * B0 := by
      have := Nat.mul_le_mul_left 2 hpow; change _ ≤ 2 * (4 ^ kMax * B0) at this; linarith
    have h3 : (50 * 4 ^ kMax + 4 ^ kMax * C_b + 50) * B0 =
        50 * 4 ^ kMax * B0 + 4 ^ kMax * C_b * B0 + 50 * B0 := by ring
    have h4 : 2 * 4 ^ kMax * B0 ≤ 50 * 4 ^ kMax * B0 := Nat.mul_le_mul_right _ (by omega)
    omega
  let cs : ℕ → ColLoopSmall × Ctrl := fun j =>
    ((colLoopStepFn^[j] ((b, 0), st)).1, (colLoopStepFn^[j] ((b, 0), st)).2.1)
  let rests : ℕ → Word := fun j =>
    arrayBits ((colLoopStepFn^[j] ((b, 0), st)).2.2.1.map encode) ++
      (arrayBits ((colLoopStepFn^[j] ((b, 0), st)).2.2.2.map encode) ++ s)
  have hCond_runs : ∀ j ≤ b.s, SpaceRuns M_c (io ((encode (cs j)).bits ++ rests j) u)
      (io ((encode (decide ((cs j).1.2 < (cs j).1.1.s), cs j)).bits ++ rests j) u)
      (4 ^ kMax * B0) W_big := fun j hj => by
    obtain ⟨_, hvj, hwj⟩ := hiter j hj
    have hw_c : (encode (cs j).2).width ≤ ctrlWidthBound ctx B := width_encode_ctrl_le hvj.1.1
    have hwp : (encode (cs j)).width + 2 ≤ D_unit ctx B + Wx' + 3 := by
      change (encode (colLoopStepFn^[j] ((b, 0), st)).1).width + (encode (cs j).2).width + 1 + 2 ≤ _; omega
    have hpow := (Nat.pow_le_pow_left hwp k_c).trans (hpow4 k_c (by dsimp only [kMax]; omega))
    have hw_rs : (arrayBits ((colLoopStepFn^[j] ((b, 0), st)).2.2.1.map encode)).length ≤ arrayWidthBound ctx L := by
      have h1 := arrayBits_length_le _ (rowWidthBound ctx) (fun t ht => by
        rw [List.mem_map] at ht; obtain ⟨r, hr, rfl⟩ := ht; exact width_encode_row_le (hvj.1.2.2 r hr))
      rw [List.length_map, hvj.1.2.1] at h1; exact h1
    have hw_mem : (arrayBits ((colLoopStepFn^[j] ((b, 0), st)).2.2.2.map encode)).length ≤ memWidthBound ctx Mlen :=
      arrayBits_mem_length_le hvj.2.1 hvj.2.2.1
    refine (hMc (cs j) (rests j) u).mono hpow ?_
    dsimp only [rests, W_big]; simp only [List.length_append]
    have h1 : 2 * (encode (cs j)).width ≤ 8 * B0 := by omega
    have h2 : 2 * ((encode (cs j)).width + 2) ^ k_c ≤ 2 * 4 ^ kMax * B0 := by
      have := Nat.mul_le_mul_left 2 hpow; change _ ≤ 2 * (4 ^ kMax * B0) at this; linarith
    have h3 : (50 * 4 ^ kMax + 4 ^ kMax * C_b + 50) * B0 =
        50 * 4 ^ kMax * B0 + 4 ^ kMax * C_b * B0 + 50 * B0 := by ring
    have h4 : 2 * 4 ^ kMax * B0 ≤ 50 * 4 ^ kMax * B0 := Nat.mul_le_mul_right _ (by omega)
    omega
  have hBody_runs : ∀ j < b.s, SpaceRuns M_b (io ((encode (cs j)).bits ++ rests j) u)
      (io ((encode (cs (j + 1))).bits ++ rests (j + 1)) u)
      (4 ^ kMax * C_b * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0) W_big := fun j hj => by
    obtain ⟨_, hvj, hwj⟩ := hiter j hj.le
    have hpow := hpow3 k_b (by dsimp only [kMax]; omega)
    have hr := hMb ctx L B Mlen Wx' (colLoopStepFn^[j] ((b, 0), st)).1 (colLoopStepFn^[j] ((b, 0), st)).2 s u hvj hwj
    have hnext : colLoopStepFn ((colLoopStepFn^[j] ((b, 0), st)).1, (colLoopStepFn^[j] ((b, 0), st)).2) =
        colLoopStepFn^[j + 1] ((b, 0), st) := by rw [Function.iterate_succ_apply']
    rw [hnext] at hr
    refine hr.mono ?_ ?_
    · calc C_b * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx' + 2) ^ k_b
          ≤ C_b * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (4 ^ kMax * B0) :=
            Nat.mul_le_mul_left _ hpow
        _ = 4 ^ kMax * C_b * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0 := by ring
    · dsimp only [W_big]
      have h1 : C_b * (D_unit ctx B + Wx' + 2) ^ k_b ≤ 4 ^ kMax * C_b * B0 := by
        calc C_b * (D_unit ctx B + Wx' + 2) ^ k_b ≤ C_b * (4 ^ kMax * B0) := Nat.mul_le_mul_left _ hpow
          _ = 4 ^ kMax * C_b * B0 := by ring
      have h2 : (50 * 4 ^ kMax + 4 ^ kMax * C_b + 50) * B0 =
          50 * 4 ^ kMax * B0 + 4 ^ kMax * C_b * B0 + 50 * B0 := by ring
      omega
  have hWhile := ctrlWhile_space M_c M_b (fun p : ColLoopSmall × Ctrl => decide (p.1.2 < p.1.1.s))
    cs rests u b.s _ _ W_big
    (fun j hj => by simp [cs, (hiter j hj.le).1, hj])
    (by simp [cs, (hiter b.s le_rfl).1])
    hCond_runs hBody_runs
  have hUnwrap : SpaceRuns M_u (io ((encode (cs b.s)).bits ++ rests b.s) u)
      (smallMemStore (colLoopFn (b, st)).1 (colLoopFn (b, st)).2 s u)
      (4 ^ kMax * B0) W_big := by
    obtain ⟨_, hvf, hwf⟩ := hiter b.s le_rfl
    have hw_c : (encode (cs b.s).2).width ≤ ctrlWidthBound ctx B := width_encode_ctrl_le hvf.1.1
    have hwp : (encode (cs b.s)).width + 2 ≤ D_unit ctx B + Wx' + 3 := by
      change (encode (colLoopStepFn^[b.s] ((b, 0), st)).1).width + (encode (cs b.s).2).width + 1 + 2 ≤ _; omega
    have hpow := (Nat.pow_le_pow_left hwp k_u).trans (hpow4 k_u (by dsimp only [kMax]; omega))
    have hw_rs : (arrayBits ((colLoopStepFn^[b.s] ((b, 0), st)).2.2.1.map encode)).length ≤ arrayWidthBound ctx L := by
      have h1 := arrayBits_length_le _ (rowWidthBound ctx) (fun t ht => by
        rw [List.mem_map] at ht; obtain ⟨r, hr, rfl⟩ := ht; exact width_encode_row_le (hvf.1.2.2 r hr))
      rw [List.length_map, hvf.1.2.1] at h1; exact h1
    have hw_mem : (arrayBits ((colLoopStepFn^[b.s] ((b, 0), st)).2.2.2.map encode)).length ≤ memWidthBound ctx Mlen :=
      arrayBits_mem_length_le hvf.2.1 hvf.2.2.1
    refine (hMu (cs b.s) (rests b.s) u).mono hpow ?_
    dsimp only [rests, W_big]; simp only [List.length_append]
    have h1 : 2 * (encode (cs b.s)).width ≤ 8 * B0 := by omega
    have h2 : 2 * ((encode (cs b.s)).width + 2) ^ k_u ≤ 2 * 4 ^ kMax * B0 := by
      have := Nat.mul_le_mul_left 2 hpow; change _ ≤ 2 * (4 ^ kMax * B0) at this; linarith
    have h3 : (50 * 4 ^ kMax + 4 ^ kMax * C_b + 50) * B0 =
        50 * 4 ^ kMax * B0 + 4 ^ kMax * C_b * B0 + 50 * B0 := by ring
    have h4 : 2 * 4 ^ kMax * B0 ≤ 50 * 4 ^ kMax * B0 := Nat.mul_le_mul_right _ (by omega)
    omega
  have hAll := seq_space hWrap (seq_space hWhile hUnwrap)
  have hfac : 1 ≤ (Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4 := by
    have := Nat.one_le_pow 4 (L + 1) (Nat.succ_pos L); omega
  refine hAll.mono ?_ ?_
  · have hB0_pos : 1 ≤ B0 := Nat.one_le_pow _ _ hbase_pos
    have hstep_le :
        4 ^ kMax * C_b * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0 + 4 ^ kMax * B0 + 6 ≤
        (10 * 4 ^ kMax + 4 ^ kMax * C_b + 10) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0 := by
      have h1 : 4 ^ kMax * B0 + 6 ≤ (10 * 4 ^ kMax + 10) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0 := by
        have ha : 4 ^ kMax * B0 + 6 ≤ (10 * 4 ^ kMax + 10) * B0 := by
          have : (10 * 4 ^ kMax + 10) * B0 = 10 * 4 ^ kMax * B0 + 10 * B0 := by ring
          have : 4 ^ kMax * B0 ≤ 10 * 4 ^ kMax * B0 := Nat.mul_le_mul_right _ (by omega)
          omega
        calc 4 ^ kMax * B0 + 6 ≤ ((10 * 4 ^ kMax + 10) * 1) * B0 := by rwa [mul_one]
          _ ≤ ((10 * 4 ^ kMax + 10) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4)) * B0 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hfac)
      have h2 : (10 * 4 ^ kMax + 4 ^ kMax * C_b + 10) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0 =
          (10 * 4 ^ kMax + 10) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0 +
          4 ^ kMax * C_b * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0 := by ring
      omega
    have htot_le :
        4 ^ kMax * B0 + (b.s * (4 ^ kMax * C_b * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0 +
          4 ^ kMax * B0 + 6) + 4 ^ kMax * B0 + 4 + 4 ^ kMax * B0) ≤
        (b.s + 1) * ((100 * 4 ^ kMax + 4 ^ kMax * C_b + 100) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0) := by
      have hm := Nat.mul_le_mul_left b.s hstep_le
      have hm2 : b.s * ((10 * 4 ^ kMax + 4 ^ kMax * C_b + 10) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0) ≤
          b.s * ((100 * 4 ^ kMax + 4 ^ kMax * C_b + 100) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
      have hrem : 3 * (4 ^ kMax * B0) + 4 ≤
          (100 * 4 ^ kMax + 4 ^ kMax * C_b + 100) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0 := by
        have ha : 3 * (4 ^ kMax * B0) + 4 ≤ (100 * 4 ^ kMax + 4 ^ kMax * C_b + 100) * B0 := by
          have : (100 * 4 ^ kMax + 4 ^ kMax * C_b + 100) * B0 =
              100 * 4 ^ kMax * B0 + 4 ^ kMax * C_b * B0 + 100 * B0 := by ring
          have : 3 * (4 ^ kMax * B0) ≤ 100 * 4 ^ kMax * B0 := by
            have : 3 * 4 ^ kMax ≤ 100 * 4 ^ kMax := by omega
            calc 3 * (4 ^ kMax * B0) = (3 * 4 ^ kMax) * B0 := by ring
              _ ≤ (100 * 4 ^ kMax) * B0 := Nat.mul_le_mul_right _ this
              _ = 100 * 4 ^ kMax * B0 := by ring
          omega
        calc 3 * (4 ^ kMax * B0) + 4 ≤ ((100 * 4 ^ kMax + 4 ^ kMax * C_b + 100) * 1) * B0 := by rwa [mul_one]
          _ ≤ ((100 * 4 ^ kMax + 4 ^ kMax * C_b + 100) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4)) * B0 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hfac)
      have hmul_s : (b.s + 1) * ((100 * 4 ^ kMax + 4 ^ kMax * C_b + 100) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0) =
          b.s * ((100 * 4 ^ kMax + 4 ^ kMax * C_b + 100) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0) +
          (100 * 4 ^ kMax + 4 ^ kMax * C_b + 100) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0 := by ring
      omega
    have hbs1 : b.s + 1 ≤ (D_unit ctx B + Wx + 2) ^ 2 := by
      calc b.s + 1 ≤ D_unit ctx B + Wx + 2 := by omega
        _ ≤ (D_unit ctx B + Wx + 2) ^ 2 := Nat.le_self_pow (by decide) _
    calc _ ≤ (D_unit ctx B + Wx + 2) ^ 2 *
            ((100 * 4 ^ kMax + 4 ^ kMax * C_b + 100) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * B0) :=
            htot_le.trans (Nat.mul_le_mul_right _ hbs1)
      _ = (100 * 4 ^ kMax + 4 ^ kMax * C_b + 100) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) *
            (D_unit ctx B + Wx + 2) ^ (kMax + 2) := by
            dsimp only [B0]; rw [pow_add]; ring
  · dsimp only [W_big, B0]
    have hpow_inc : (D_unit ctx B + Wx + 2) ^ kMax ≤ (D_unit ctx B + Wx + 2) ^ (kMax + 2) :=
      Nat.pow_le_pow_right hbase_pos (by omega)
    have h1 := Nat.mul_le_mul_left (50 * 4 ^ kMax + 4 ^ kMax * C_b + 50) hpow_inc
    have h2 : (50 * 4 ^ kMax + 4 ^ kMax * C_b + 50) * (D_unit ctx B + Wx + 2) ^ (kMax + 2) + 4 ≤
        (100 * 4 ^ kMax + 4 ^ kMax * C_b + 100) * (D_unit ctx B + Wx + 2) ^ (kMax + 2) := by
      have hge1 : 1 ≤ (D_unit ctx B + Wx + 2) ^ (kMax + 2) := Nat.one_le_pow _ _ hbase_pos
      have heq : (100 * 4 ^ kMax + 4 ^ kMax * C_b + 100) * (D_unit ctx B + Wx + 2) ^ (kMax + 2) =
          (50 * 4 ^ kMax + 4 ^ kMax * C_b + 50) * (D_unit ctx B + Wx + 2) ^ (kMax + 2) +
          (50 * 4 ^ kMax + 50) * (D_unit ctx B + Wx + 2) ^ (kMax + 2) := by ring
      have : 4 ≤ (50 * 4 ^ kMax + 50) * (D_unit ctx B + Wx + 2) ^ (kMax + 2) :=
        le_trans (by omega) (Nat.mul_le_mul_left _ hge1)
      omega
    omega

/-- Combined `SpaceRuns` for `anchorAndColFn`! -/
theorem anchorAndColFn_spaceRuns :
    ∃ M : StackVM.Machine, ∃ C k : ℕ,
      ∀ (ctx : RingCtx) (L B Mlen Wx : ℕ) (b : BranchScalarInput) (st : MemState) (s u : Word),
        ValidMemState ctx L B Mlen st →
        (encode b).width ≤ Wx →
        b.s ≤ Wx →
        let res := anchorAndColFn (b, st)
        SpaceRuns M
          (smallMemStore b st s u)
          (smallMemStore res.1 res.2 s u)
          (C * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx + 2) ^ k)
          (arrayWidthBound ctx L + memWidthBound ctx Mlen + s.length + u.length +
            C * (D_unit ctx B + Wx + 2) ^ k) := by
  obtain ⟨M₁, C₁, k₁, hM₁⟩ := memStep_anchorPrep.rel
  obtain ⟨M₂, C₂, k₂, hM₂⟩ := colLoopFn_spaceRuns
  refine ⟨M₁.seq M₂, C₁ + C₂, max k₁ k₂, fun ctx L B Mlen Wx b st s u hv hwb hbs => ?_⟩
  have hbase_pos : 1 ≤ D_unit ctx B + Wx + 2 := by omega
  have hk₁ := Nat.pow_le_pow_right hbase_pos (le_max_left k₁ k₂)
  have hk₂ := Nat.pow_le_pow_right hbase_pos (le_max_right k₁ k₂)
  obtain ⟨hv1, hw1⟩ := memStep_anchorPrep.vp ctx L B Mlen Wx b st hv hwb
  have hfst1 : (anchorPrepFn (b, st)).1 = b := anchorPrepFn_fst (b, st)
  have hr1 := hM₁ ctx L B Mlen Wx b st s u hv hwb
  have hr2 := hM₂ ctx L B Mlen Wx (anchorPrepFn (b, st)).1 (anchorPrepFn (b, st)).2 s u hv1 hw1 (by rw [hfst1]; exact hbs)
  refine (seq_space hr1 hr2).mono ?_ ?_
  · have h1 := Nat.mul_le_mul_left (C₁ * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4)) hk₁
    have h2 := Nat.mul_le_mul_left (C₂ * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4)) hk₂
    have hadd : (C₁ + C₂) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx + 2) ^ max k₁ k₂ =
        C₁ * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx + 2) ^ max k₁ k₂ +
        C₂ * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx + 2) ^ max k₁ k₂ := by ring
    omega
  · have h1 : C₁ * (D_unit ctx B + Wx + 2) ^ k₁ ≤ (C₁ + C₂) * (D_unit ctx B + Wx + 2) ^ max k₁ k₂ :=
      Nat.mul_le_mul (Nat.le_add_right _ _) hk₁
    have h2 : C₂ * (D_unit ctx B + Wx + 2) ^ k₂ ≤ (C₁ + C₂) * (D_unit ctx B + Wx + 2) ^ max k₁ k₂ :=
      Nat.mul_le_mul (Nat.le_add_left _ _) hk₂
    omega

end Realization

end Sqrt12.OuterBranchVM2

#print axioms Sqrt12.OuterBranchVM2.memStep_anchorPrep
#print axioms Sqrt12.OuterBranchVM2.colLoopFn_spaceRuns
#print axioms Sqrt12.OuterBranchVM2.anchorAndColFn_spaceRuns
