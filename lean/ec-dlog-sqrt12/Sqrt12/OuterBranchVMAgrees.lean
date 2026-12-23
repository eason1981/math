import Sqrt12.OuterBranchVM2
import Mathlib.Tactic

/-!
# Outer Branch Preparation VM — Exact Algebraic Agreement (`OuterBranchVMAgrees`)

Proves exact algebraic agreement of `OuterBranchVM1`'s `anchorPrepFn`, `colPointPartFn`,
`colWeightPartFn`, `colLoopFn`, and `anchorAndColFn` with `OuterFieldBridge.bigSphereFamily D hz₂`
and `ECSolve.Expand.pathBases` over `ctx = (V.presentation.p, fRemOfPres V.presentation)`:

1. **Section 1 (`MemStep` & Field Helpers):**
   - `evalElem_rHenselInv_field`: exact inversion via `rHenselInv` at `e = 0` over `AdjoinRoot (ctxPoly B.p (fRemOfPres B))`.
   - Clean `memSeriesTrunc` + `ctrlMemCap` step helpers (`step_setSR`, `step_doAoS_59`, `step_storeCol`, `step_loadCol`).
   - `seriesInv_agrees_unit` and `seriesInv_agrees_of_mul_eq_one`.
2. **Section 2 (`mkBranchScalarInput` ↔ `bigSphereFamily` Bridge):**
   - Exact `evalElem` equalities connecting every scalar and list entry of `mkBranchScalarInput D εIdx`
     to `T := bigSphereFamily D hz₂` and `ε := decodeEpsFn b.s εIdx`.
3. **Section 3 (`anchorPrepFn_agrees`):**
   - Decomposed into `anchorLinesFn_agrees`, `anchorChartLiftFn_agrees`, `anchorHomeRHomFn_agrees`,
     `anchorRevAndWeightFn_agrees`, and assembled into `anchorPrepFn_agrees`.
4. **Section 4 (`colLoopFn_agrees` & `anchorAndColFn_agrees`):**
   - `colPointPartFn_agrees`: exact point branch `P.arg hs i`, inverse `(P.arg hs i)⁻¹`,
     single theta `P.single hs i`, and their reversions by `S_t`.
   - `colWeightPartFn_agrees`: exact quadratic Hensel ordinates `T.Y i true`, `T.Y i false`,
     branch Lagrange basis `Project.basis T.y₀ T.Y i (ε i)`, and running product in `bwWeight`.
   - `colLoopFn_agrees` and **`anchorAndColFn_agrees`**.
-/

namespace Sqrt12.OuterBranchVMAgrees

open Finset BigOperators Polynomial PowerSeries
open ECSolve ECSolve.Primary ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT
open ECIdentity ECIdentity.Rate ECIdentity.Uniqueness ECIdentity.TateAddition ECIdentity.NodalDet
open SqrtTwelveRate
open Sqrt12.SeriesOps Sqrt12.ArrayScanVM Sqrt12.OuterArrayVM Sqrt12.ChartSeedLinear Sqrt12.ChartLiftVM
open Sqrt12.DenomMemoVM Sqrt12.CurveSetupPT Sqrt12.OuterParams Sqrt12.OuterBudgets Sqrt12.OuterPrepPT
open Sqrt12.OuterFieldBridge Sqrt12.OuterVMKit Sqrt12.OuterBranchVM1 Sqrt12.OuterBranchVM2
open Sqrt12.PTKit Sqrt12.PadicLift Sqrt12.CurveNetBridge Sqrt12.CurveNetBridgePT Sqrt12.BranchPrepPT Sqrt12.ParamsPT

/-! ## Section 1: Field Inversion, Series Inversion, & `MemState` Step Helpers -/

section Helpers

private lemma evalElem_rHenselInv_pow_one {p q : ℕ} [Fact p.Prime] {fRem a : RingElem}
    [Fact (Irreducible (ctxPoly p (rModP p fRem)))]
    (hq : q = p ^ (0 + 1)) (hm : 0 < fRem.length) (ha : a.length = fRem.length)
    (hred_ne : reduce (ctxPoly_map_redCoeff p 0 fRem) (evalElem (ctxPoly (p ^ (0 + 1)) fRem) a) ≠ 0) :
    evalElem (ctxPoly q fRem) (rHenselInv p q fRem a) =
      Ring.inverse (evalElem (ctxPoly q fRem) a) := by
  subst hq
  exact ArrayScanVM.evalElem_rHenselInv (p := p) (e := 0) hm ha hred_ne

private lemma reduce_zero_ne_zero {p q : ℕ} [Fact p.Prime] {fRem a : RingElem}
    (hq : q = p ^ (0 + 1)) (hne : evalElem (ctxPoly q fRem) a ≠ 0) :
    reduce (ctxPoly_map_redCoeff p 0 fRem) (evalElem (ctxPoly (p ^ (0 + 1)) fRem) a) ≠ 0 := by
  subst hq
  intro h0
  obtain ⟨y, hy⟩ := (reduce_eq_zero_iff_exists_p_mul (ctxPoly_monic (p ^ (0 + 1)) fRem)
    (ctxPoly_map_redCoeff p 0 fRem) _).mp h0
  have hp0 : ((p : ZMod (p ^ (0 + 1))) : LiftedRing p 0 (ctxPoly (p ^ (0 + 1)) fRem)) = 0 := by
    have : (p : ZMod (p ^ (0 + 1))) = 0 := by
      rw [ZMod.natCast_eq_zero_iff, pow_one]
    rw [this, map_zero]
  have hp0' : (p : LiftedRing p 0 (ctxPoly (p ^ (0 + 1)) fRem)) = 0 := by
    simpa only [map_natCast] using hp0
  rw [hp0', zero_mul] at hy
  exact hne hy

/-- Exact finite-field inversion for `rHenselInv` at `e = 0` over `AdjoinRoot (ctxPoly B.p (fRemOfPres B))`. -/
theorem evalElem_rHenselInv_field (B : Presentation) {a : RingElem}
    (ha : a.length = (fRemOfPres B).length)
    (hne : evalElem (ctxPoly B.p (fRemOfPres B)) a ≠ 0) :
    evalElem (ctxPoly B.p (fRemOfPres B)) (rHenselInv B.p B.p (fRemOfPres B) a) =
      (evalElem (ctxPoly B.p (fRemOfPres B)) a)⁻¹ := by
  haveI : Fact B.p.Prime := ⟨B.prime_p⟩
  haveI : Fact (Irreducible (ctxPoly B.p (fRemOfPres B))) := fRemOfPres_irreducible B
  haveI : Fact (Irreducible (ctxPoly B.p (rModP B.p (fRemOfPres B)))) := by
    rw [rModP_fRemOfPres B]; exact fRemOfPres_irreducible B
  have hm : 0 < (fRemOfPres B).length := by
    rw [fRemOfPres_length]; exact B.degree_pos
  have hp1 : B.p = B.p ^ (0 + 1) := (pow_one B.p).symm
  have hred_ne : reduce (ctxPoly_map_redCoeff B.p 0 (fRemOfPres B))
      (evalElem (ctxPoly (B.p ^ (0 + 1)) (fRemOfPres B)) a) ≠ 0 :=
    reduce_zero_ne_zero hp1 hne
  have hinv := evalElem_rHenselInv_pow_one hp1 hm ha hred_ne
  rw [hinv]
  obtain ⟨u, hu⟩ := isUnit_iff_ne_zero.mpr hne
  have hune : (u : AdjoinRoot (ctxPoly B.p (fRemOfPres B))) ≠ 0 := by rwa [hu]
  rw [← hu, Ring.inverse_unit]
  apply mul_left_cancel₀ hune
  rw [Units.mul_inv, mul_inv_cancel₀ hune]

/-- `seriesInv` on a power-series unit `U` equals `truncSeries K U⁻¹.val`. -/
lemma seriesInv_agrees_unit {R : Type*} [CommRing R] {K : ℕ} (U : (R⟦X⟧)ˣ) (inv0 : R)
    (h0 : PowerSeries.constantCoeff U.val * inv0 = 1) :
    seriesInv (truncSeries K U.val) inv0 = truncSeries K U⁻¹.val := by
  rw [seriesInv_agrees U.val inv0 h0]
  congr 1
  set hu : IsUnit U.val := PowerSeries.isUnit_iff_constantCoeff.mpr (IsUnit.of_mul_eq_one inv0 h0)
  apply U.isUnit.mul_left_cancel
  have h1 : U.val * ((hu.unit⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) = 1 := by
    calc U.val * ((hu.unit⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧)
        = (hu.unit : R⟦X⟧) * ((hu.unit⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) := by rw [hu.unit_spec]
      _ = 1 := Units.mul_inv hu.unit
  rw [h1, Units.mul_inv]

/-- `seriesInv` on any `F : R⟦X⟧` with explicit right inverse `G : R⟦X⟧` (`F * G = 1`)
equals `truncSeries K G`. -/
lemma seriesInv_agrees_of_mul_eq_one {R : Type*} [CommRing R] {K : ℕ} {F G : R⟦X⟧} {inv0 : R}
    (hFG : F * G = 1) (h0 : PowerSeries.constantCoeff F * inv0 = 1) :
    seriesInv (truncSeries K F) inv0 = truncSeries K G := by
  rw [seriesInv_agrees F inv0 h0]
  congr 1
  set hu : IsUnit F := PowerSeries.isUnit_iff_constantCoeff.mpr (IsUnit.of_mul_eq_one inv0 h0)
  apply hu.mul_left_cancel
  have h1 : F * ((hu.unit⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) = 1 := by
    calc F * ((hu.unit⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧)
        = (hu.unit : R⟦X⟧) * ((hu.unit⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) := by rw [hu.unit_spec]
      _ = 1 := Units.mul_inv hu.unit
  rw [h1, hFG]

/-- `truncSeries K (line a b)` matches `makeLinearFn` output formula. -/
lemma line_eq_C_add_C_mul_X {K : Type*} [Field K] (a b : K) :
    ECSolve.Chart.line a b = PowerSeries.C a + PowerSeries.C (b - a) * PowerSeries.X := by
  unfold ECSolve.Chart.line
  ring

/-- `seriesConst a = truncSeries K (PowerSeries.C a)`. -/
lemma seriesConst_eq_truncSeries_C {R : Type*} [CommRing R] (K : ℕ) (a : R) :
    seriesConst (K := K) a = truncSeries K (PowerSeries.C a) := by
  funext ⟨j, hj⟩
  simp [seriesConst, truncSeries, PowerSeries.coeff_C]

/-- `seriesOne = truncSeries K 1`. -/
lemma seriesOne_eq_truncSeries_one {R : Type*} [CommRing R] (K : ℕ) :
    seriesOne (R := R) (K := K) = truncSeries K 1 := by
  funext ⟨j, hj⟩
  simp [seriesOne, seriesConst, truncSeries, PowerSeries.coeff_one]

/-- `seriesZero = truncSeries K 0`. -/
lemma seriesZero_eq_truncSeries_zero {R : Type*} [CommRing R] (K : ℕ) :
    seriesZero (R := R) (K := K) = truncSeries K 0 := by
  funext ⟨j, hj⟩
  simp [seriesZero, truncSeries]

/-- `seriesComp (truncSeries K F) S_tr` equals `truncSeries K (F.subst (liftTrunc S_tr))`
whenever `S_tr 0 = 0`. -/
lemma seriesComp_trunc_eq_subst {R : Type*} [CommRing R] {K : ℕ}
    (F : R⟦X⟧) (S_tr : TruncSeries R K) (hS0 : S_tr ⟨0, Nat.succ_pos K⟩ = 0) :
    seriesComp (truncSeries K F) S_tr = truncSeries K (F.subst (liftTrunc S_tr)) := by
  have hc0 : PowerSeries.constantCoeff (liftTrunc S_tr) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, liftTrunc, PowerSeries.coeff_mk,
      coeffOrZero_of_lt _ (Nat.succ_pos K)]
    exact hS0
  have h := seriesComp_agrees (K := K) F (liftTrunc S_tr) hc0
  rwa [truncSeries_liftTrunc] at h

/-- Step helper for `setSR k f` tracking `ValidMemState`, `ctrlMemCap`, `rs`, `mem`, and `sreg`. -/
lemma step_setSR {α : Type} {k : ℕ} {f : α → RingElem} {ctx : RingCtx} {K B Mlen : ℕ}
    {x : α} {st : MemState}
    (hv : ValidMemState ctx (K + 1) B Mlen st) (hk : k < numSRegs) (hfx : ValidElem ctx (f x)) :
    let res := setSR k f (x, st)
    res.1 = x ∧
    ValidMemState ctx (K + 1) B Mlen res.2 ∧
    res.2.2.1 = st.2.1 ∧
    res.2.2.2 = st.2.2 ∧
    ctrlMemCap res.2.1 = ctrlMemCap st.1 ∧
    getSReg res.2.1 k = f x ∧
    (∀ j < numSRegs, j ≠ k → getSReg res.2.1 j = getSReg st.1 j) := by
  have hcl : rClamp st.1.1.1 st.1.1.2.length (f x) = f x := by
    rw [hv.1.1.1]; exact rClamp_eq_of_valid hv.1.1.2.1.1 hfx
  refine ⟨rfl,
    ⟨⟨validCtrl_setSReg (k := k) hv.1.1 (by rw [hcl]; exact hfx), hv.1.2⟩,
      hv.2.1, hv.2.2.1, hv.2.2.2⟩,
    rfl, rfl, rfl, ?_, ?_⟩
  · change getSReg (setSReg st.1 k (rClamp st.1.1.1 st.1.1.2.length (f x))) k = f x
    rw [hcl, getSReg_set_eq hv.1.1.2.2.2.2.2.2.1 hk]
  · intro j hj hne
    change getSReg (setSReg st.1 k (rClamp st.1.1.1 st.1.1.2.length (f x))) j = getSReg st.1 j
    exact getSReg_set_ne hv.1.1.2.2.2.2.2.2.1 hj hne

/-- Step helper for `doAoS F` given `AoS59 F`: preserves `x`, `ValidMemState`, `mem`, and `ctrlMemCap`. -/
lemma step_doAoS_59 {α : Type} {F : Ctrl × List Row → Ctrl × List Row} (h59 : AoS59 F)
    {ctx : RingCtx} {K B Mlen : ℕ} {x : α} {st : MemState}
    (hv : ValidMemState ctx (K + 1) B Mlen st) :
    let res := doAoS F (x, st)
    res.1 = x ∧
    ValidMemState ctx (K + 1) B Mlen res.2 ∧
    res.2.2.2 = st.2.2 ∧
    ctrlMemCap res.2.1 = ctrlMemCap st.1 ∧
    (res.2.1, res.2.2.1) = F (st.1, st.2.1) := by
  have hv' := MemValidPres.ofAoS h59.vp h59.k59 ctx (K + 1) B Mlen st hv
  obtain ⟨h5, h9⟩ := h59.k59 ctx (K + 1) B st.1 st.2.1 hv.1
  have hcap : ctrlMemCap (doAoS F (x, st)).2.1 = ctrlMemCap st.1 := by
    unfold ctrlMemCap doAoS liftAoS
    dsimp only
    rw [h5, h9, show getIReg (F (st.1, st.2.1)).1 4 = K + 1 from hv'.1.1.2.2.2.2.2.1,
      show getIReg st.1 4 = K + 1 from hv.1.1.2.2.2.2.2.1]
  exact ⟨rfl, hv', rfl, hcap, rfl⟩

/-- Step helper for `storeColToMemFn` adding `ctrlMemCap` preservation. -/
lemma step_storeCol {α : Type} {col : ℕ} {slotFn : α → ℕ} {ctx : RingCtx}
    {K B Mlen : ℕ} {x : α} {st : MemState}
    (hv : ValidMemState ctx (K + 1) B Mlen st)
    (hbound : (slotFn x + 1) * (K + 1) ≤ Mlen)
    (hcap : (slotFn x + 1) * (K + 1) ≤ ctrlMemCap st.1) :
    let res := storeColToMemFn col slotFn (x, st)
    res.1 = x ∧
    ValidMemState ctx (K + 1) B Mlen res.2 ∧
    res.2.2.1 = st.2.1 ∧
    ctrlMemCap res.2.1 = ctrlMemCap st.1 ∧
    memSeriesTrunc ctx K (slotFn x) res.2.2.2 = evalColSeries (ctxPoly ctx.1 ctx.2) ctx col K st.2.1 ∧
    (∀ sl, sl ≠ slotFn x → (sl + 1) * (K + 1) ≤ Mlen →
      memSeriesTrunc ctx K sl res.2.2.2 = memSeriesTrunc ctx K sl st.2.2) := by
  have hsp := storeColToMemFn_spec (col := col) (slotFn := slotFn) hv hbound hcap
  have h1 := memValidPres_setIRegCap (r := 6) (by decide) (by decide) (by decide) (fun _ => slotFn x)
    ctx (K + 1) B Mlen st hv
  have h6 : getIReg (setIRegCap 6 (fun _ => slotFn x) st.1) 6 = slotFn x := by
    unfold setIRegCap
    rw [getIReg_set_eq hv.1.1.2.2.2.1 (by unfold numIRegs; omega)]
    exact Nat.min_eq_left (by nlinarith)
  have hcap1 : ctrlMemCap (setIRegCap 6 (fun _ => slotFn x) st.1) = ctrlMemCap st.1 := by
    unfold ctrlMemCap setIRegCap
    rw [getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide),
      getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide),
      getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide)]
  obtain ⟨_, _, hir2, _, _⟩ := storeSeriesAtFn_spec (col := col) (off := 0) h1
    (by rw [h6, add_zero]; exact hbound) (by rw [h6, add_zero, hcap1]; exact hcap)
  have hcap_eq : ctrlMemCap (storeColToMemFn col slotFn (x, st)).2.1 = ctrlMemCap st.1 := by
    unfold ctrlMemCap storeColToMemFn
    dsimp only
    rw [hir2 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide),
      hir2 4 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide),
      hir2 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide)]
    exact hcap1
  exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hcap_eq, hsp.2.2.2.1, hsp.2.2.2.2⟩

/-- Step helper for `loadMemToColFn` adding `ctrlMemCap` preservation. -/
lemma step_loadCol {α : Type} {col : ℕ} {slotFn : α → ℕ} {ctx : RingCtx}
    {K B Mlen : ℕ} {x : α} {st : MemState}
    (hv : ValidMemState ctx (K + 1) B Mlen st) (hcol : col < numSlots)
    (hbound : (slotFn x + 1) * (K + 1) ≤ Mlen)
    (hcap : (slotFn x + 1) * (K + 1) ≤ ctrlMemCap st.1) :
    let res := loadMemToColFn col slotFn (x, st)
    res.1 = x ∧
    ValidMemState ctx (K + 1) B Mlen res.2 ∧
    res.2.2.2 = st.2.2 ∧
    ctrlMemCap res.2.1 = ctrlMemCap st.1 ∧
    evalColSeries (ctxPoly ctx.1 ctx.2) ctx col K res.2.2.1 = memSeriesTrunc ctx K (slotFn x) st.2.2 ∧
    (∀ s < numSlots, s ≠ col →
      evalColSeries (ctxPoly ctx.1 ctx.2) ctx s K res.2.2.1 = evalColSeries (ctxPoly ctx.1 ctx.2) ctx s K st.2.1) := by
  have hsp := loadMemToColFn_spec (col := col) (slotFn := slotFn) hv hcol hbound hcap
  have h1 := memValidPres_setIRegCap (r := 6) (by decide) (by decide) (by decide) (fun _ => slotFn x)
    ctx (K + 1) B Mlen st hv
  have h6 : getIReg (setIRegCap 6 (fun _ => slotFn x) st.1) 6 = slotFn x := by
    unfold setIRegCap
    rw [getIReg_set_eq hv.1.1.2.2.2.1 (by unfold numIRegs; omega)]
    exact Nat.min_eq_left (by nlinarith)
  have hcap1 : ctrlMemCap (setIRegCap 6 (fun _ => slotFn x) st.1) = ctrlMemCap st.1 := by
    unfold ctrlMemCap setIRegCap
    rw [getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide),
      getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide),
      getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide)]
  obtain ⟨_, _, hir2, _, _⟩ := loadSeriesAtFn_spec (col := col) (off := 0) h1 hcol
    (by rw [h6, add_zero]; exact hbound) (by rw [h6, add_zero, hcap1]; exact hcap)
  have hcap_eq : ctrlMemCap (loadMemToColFn col slotFn (x, st)).2.1 = ctrlMemCap st.1 := by
    unfold ctrlMemCap loadMemToColFn
    dsimp only
    rw [hir2 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide),
      hir2 4 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide),
      hir2 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide)]
    exact hcap1
  exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hcap_eq, hsp.2.2.2.1, hsp.2.2.2.2⟩

/-- Helper: slot `< branchWorkSlots s` satisfies `(sl + 1) * (K + 1) ≤ branchWorkSlots s * (K + 1)`. -/
lemma slot_mul_le_work {sl s K : ℕ} (h : sl < branchWorkSlots s) :
    (sl + 1) * (K + 1) ≤ branchWorkSlots s * (K + 1) :=
  Nat.mul_le_mul_right (K + 1) h

lemma bw_lt_work {s : ℕ} (sl : ℕ) (hsl : sl < 11) : sl < branchWorkSlots s := by
  unfold branchWorkSlots; omega

lemma bwU_lt_work {s i : ℕ} (hi : i < s) : bwU i < branchWorkSlots s := by
  unfold bwU branchWorkSlots; omega

lemma bwUInv_lt_work {s i : ℕ} (hi : i < s) : bwUInv s i < branchWorkSlots s := by
  unfold bwUInv branchWorkSlots; omega

lemma bwRevU_lt_work {s i : ℕ} (hi : i < s) : bwRevU s i < branchWorkSlots s := by
  unfold bwRevU branchWorkSlots; omega

lemma bwRevAx_lt_work {s i : ℕ} (hi : i < s) : bwRevAx s i < branchWorkSlots s := by
  unfold bwRevAx branchWorkSlots; omega

lemma bwRevAy_lt_work {s i j : ℕ} (hi : i < s) (hj : j < s) : bwRevAy s i j < branchWorkSlots s := by
  unfold bwRevAy branchWorkSlots
  have h1 : (i + 1) * s ≤ s * s := Nat.mul_le_mul_right s hi
  have h2 : (i + 1) * s = i * s + s := by ring
  omega

end Helpers

/-! ## Section 2: `mkBranchScalarInput` ↔ `bigSphereFamily` Scalar Bridge -/

section ScalarBridge

lemma map_a0 {K₁ K₂ : Type*} [Field K₁] [Field K₂] (φ : K₁ ≃+* K₂) (x : K₁) :
    Chart.a₀ (φ x) = φ (Chart.a₀ x) := by
  unfold Chart.a₀ Chart.initial
  simp [map_div₀, map_mul, map_sub, map_pow, map_one]

lemma map_s0 {K₁ K₂ : Type*} [Field K₁] [Field K₂] (φ : K₁ ≃+* K₂) (x : K₁) :
    Chart.s₀ (φ x) = φ (Chart.s₀ x) := by
  unfold Chart.s₀ Chart.a₀ Chart.initial
  simp [map_div₀, map_mul, map_sub, map_pow, map_one]

lemma map_r0 {K₁ K₂ : Type*} [Field K₁] [Field K₂] (φ : K₁ ≃+* K₂) (x : K₁) :
    Chart.r₀ (φ x) = φ (Chart.r₀ x) := by
  unfold Chart.r₀ Chart.a₀ Chart.initial
  simp [map_div₀, map_mul, map_add, map_sub, map_pow, map_one]

lemma map_chartJacDet {K₁ K₂ : Type*} [Field K₁] [Field K₂] (φ : K₁ ≃+* K₂) (x : K₁) :
    ChartLiftVM.chartJacDet (φ x) = φ (ChartLiftVM.chartJacDet x) := by
  unfold ChartLiftVM.chartJacDet
  simp [map_mul, map_add, map_sub, map_pow, map_one]

lemma map_nodalPlus {K₁ K₂ : Type*} [Field K₁] [Field K₂] (φ : K₁ ≃+* K₂) (x z : K₁) :
    Family.nodalPlus (φ x) (φ z) = φ (Family.nodalPlus x z) := by
  unfold Family.nodalPlus
  simp [map_div₀, map_mul, map_sub, map_pow, map_one]

lemma map_nodalOrd {K₁ K₂ : Type*} [Field K₁] [Field K₂] (φ : K₁ ≃+* K₂) (x z : K₁) :
    Family.nodalOrd (φ x) (φ z) = φ (Family.nodalOrd x z) := by
  unfold Family.nodalOrd
  rw [map_nodalPlus, map_nodalX, map_nodalX, map_a0]
  simp [map_div₀, map_mul, map_sub, map_pow]

set_option maxHeartbeats 1200000 in
/-- Exact scalar agreement between `mkBranchScalarInput D εIdx` and `T := bigSphereFamily D hz₂`. -/
theorem mkBranchScalarInput_eval (D : BigInput) (εIdx : ℕ)
    {z₂ : Fin 2 → (Primary.projected D.val.val).1.K} (hz₂ : Chart.Seeds z₂ 0) :
    let b := mkBranchScalarInput D εIdx
    let fLift := ctxPoly b.p b.fRem
    let T := bigSphereFamily D hz₂
    let ε := decodeEpsFn b.s εIdx
    evalElem fLift b.aDst = T.F.a ∧
    evalElem fLift b.rDst = T.F.r ∧
    evalElem fLift b.sDst = T.F.s ∧
    evalElem fLift b.a0 = Chart.a₀ (T.z T.o) ∧
    evalElem fLift b.r0 = Chart.r₀ (T.z T.o) ∧
    evalElem fLift b.s0 = Chart.s₀ (T.z T.o) ∧
    evalElem fLift b.z0 = T.z T.o ∧
    evalElem fLift b.z0Inv = (T.z T.o)⁻¹ ∧
    evalElem fLift b.detInv = (ChartLiftVM.chartJacDet (T.z T.o))⁻¹ ∧
    evalElem fLift b.nodalX0 = nodalX (T.z T.o) ∧
    (∀ i : Fin b.s, b.epsBits.getD i.val false = ε i) ∧
    (∀ i : Fin b.s, evalElem fLift (b.xDst.getD i.val []) = T.x i) ∧
    (∀ i : Fin b.s, evalElem fLift (b.yDst.getD i.val []) = T.y₀ i) ∧
    (∀ i : Fin b.s, evalElem fLift (b.x0.getD i.val []) = T.x₀ i) ∧
    (∀ i : Fin b.s, evalElem fLift (b.zBr.getD i.val []) = T.branch ε i) ∧
    (∀ i : Fin b.s, evalElem fLift (b.zBrInv.getD i.val []) = (T.branch ε i)⁻¹) ∧
    (∀ i : Fin b.s, evalElem fLift (b.inv1Sub.getD i.val []) = (1 - T.branch ε i)⁻¹) ∧
    (∀ i : Fin b.s, evalElem fLift (b.inv1Add.getD i.val []) = (1 + T.branch ε i)⁻¹) ∧
    (∀ i : Fin b.s, evalElem fLift (b.ordT.getD i.val []) = PowerSeries.constantCoeff (T.Y i true)) ∧
    (∀ i : Fin b.s, evalElem fLift (b.ordF.getD i.val []) = PowerSeries.constantCoeff (T.Y i false)) ∧
    (∀ i : Fin b.s, evalElem fLift (b.ordU0T.getD i.val []) =
      (2 * PowerSeries.constantCoeff (T.Y i true) +
        (Chart.r₀ (T.z T.o) * T.x₀ i + Chart.a₀ (T.z T.o)))⁻¹) ∧
    (∀ i : Fin b.s, evalElem fLift (b.ordU0F.getD i.val []) =
      (2 * PowerSeries.constantCoeff (T.Y i false) +
        (Chart.r₀ (T.z T.o) * T.x₀ i + Chart.a₀ (T.z T.o)))⁻¹) := by
  intro b fLift T ε
  let V := (Primary.projected D.val.val).1
  let B_pres := V.presentation
  let C := bigChartInput D
  let n := ECIdentity.Rate.bits D.val.val.q
  let s := sphereCols (aComp n) (dComp n) (gComp n)
  let o : Fin s := ⟨0, sphereCols_pos _ _ _⟩
  let zK := sphereSeedsLinear B_pres C.a C.r C.s s
  let tCol := sphereShiftedCol C (aComp n) (dComp n) (gComp n) (BComp n) (YComp n)
  have hTo : T.o = o := rfl
  have hTz : ∀ i : Fin s, T.z i = presEquiv B_pres (zK i) := fun _ => rfl
  have hTzo : T.z T.o = presEquiv B_pres (zK o) := rfl
  have hent_eq : ∀ i : Fin s,
      Columns.entry C.evalW Chart.Input.first C.a (tCol i) =
        ⟨(C.frame hz₂).W (tCol i), (C.frame hz₂).x (tCol i), (C.frame hz₂).y (tCol i)⟩ := fun i => by
    rw [C.evalW_eq hz₂]
    exact Columns.entry_eq (C.frame hz₂) (tCol i)
  have hgetD_ofFn : ∀ {α : Type} (g : Fin s → α) (dflt : α) (i : Fin s),
      (List.ofFn g).getD i.val dflt = g i := fun g dflt i => by
    rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn]
  have hTx : ∀ i : Fin s,
      presEquiv B_pres (if i = o then 0 else (Columns.entry C.evalW Chart.Input.first C.a (tCol i)).x) =
        T.x i := fun i => by
    by_cases hi : i = o
    · subst hi; simp only [↓reduceIte, map_zero]; exact T.x0.symm
    · simp only [hi, ↓reduceIte, hent_eq i]; rfl
  have hTy0 : ∀ i : Fin s,
      presEquiv B_pres (if i = o then 0 else (Columns.entry C.evalW Chart.Input.first C.a (tCol i)).y) =
        T.y₀ i := fun i => by
    unfold Family.Data.y₀
    by_cases hi : i = o
    · subst hi; simp [hTo]
    · simp only [hi, hTo, ↓reduceIte, hent_eq i]; rfl
  have hTx0 : ∀ i : Fin s,
      presEquiv B_pres (nodalX (zK i) - nodalX (zK o)) = T.x₀ i := fun i => by
    unfold Family.Data.x₀
    rw [map_sub, ← map_nodalX, ← map_nodalX, hTz, hTzo]
  have hTbr : ∀ i : Fin s,
      presEquiv B_pres (if i = o then zK o else if ε i then zK i else (zK i)⁻¹) =
        T.branch ε i := fun i => by
    unfold Family.Data.branch
    by_cases hi : i = o
    · subst hi; simp [hTo, hTz]
    · simp only [hi, hTo, ↓reduceIte]
      split_ifs <;> simp [hTz]
  have hToT : ∀ i : Fin s,
      presEquiv B_pres (if i = o then (1 : V.K) else Family.nodalOrd (zK o) (zK i)) =
        PowerSeries.constantCoeff (T.Y i true) := fun i => by
    by_cases hi : i = o
    · subst hi; simp [Family.Data.Y, hTo]
    · rw [if_neg hi, T.Y_start (by rw [hTo]; exact hi) true, if_pos rfl,
        ← map_nodalOrd, hTzo, hTz]
  have hToF : ∀ i : Fin s,
      presEquiv B_pres (if i = o then (0 : V.K) else Family.nodalOrd (zK o) (zK i)⁻¹) =
        PowerSeries.constantCoeff (T.Y i false) := fun i => by
    by_cases hi : i = o
    · subst hi; simp [Family.Data.Y, hTo]
    · rw [if_neg hi, T.Y_start (by rw [hTo]; exact hi) false, if_neg Bool.false_ne_true,
        ← map_nodalOrd, map_inv₀, hTzo, hTz]
  have hev : ∀ x : B_pres.K, evalElem fLift (elemToRingElem B_pres x) = presEquiv B_pres x :=
    fun x => evalElem_elemToRingElem B_pres x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hev C.a
  · exact hev C.r
  · exact hev C.s
  · exact (hev (Chart.a₀ (zK o))).trans (by rw [← map_a0, hTzo])
  · exact (hev (Chart.r₀ (zK o))).trans (by rw [← map_r0, hTzo])
  · exact (hev (Chart.s₀ (zK o))).trans (by rw [← map_s0, hTzo])
  · exact (hev (zK o)).trans hTzo.symm
  · exact (hev (zK o)⁻¹).trans (by rw [map_inv₀, hTzo])
  · exact (hev (ChartLiftVM.chartJacDet (zK o))⁻¹).trans (by rw [map_inv₀, ← map_chartJacDet, hTzo])
  · exact (hev (nodalX (zK o))).trans (by rw [← map_nodalX, hTzo])
  · intro i
    change (decodeEpsBits s εIdx).getD i.val false = decodeEpsFn s εIdx i
    unfold decodeEpsBits
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact i.isLt),
      List.getElem_map, List.getElem_range]; rfl
  · intro i
    exact (congrArg (evalElem fLift) (hgetD_ofFn _ [] i)).trans ((hev _).trans (hTx i))
  · intro i
    exact (congrArg (evalElem fLift) (hgetD_ofFn _ [] i)).trans ((hev _).trans (hTy0 i))
  · intro i
    exact (congrArg (evalElem fLift) (hgetD_ofFn _ [] i)).trans ((hev _).trans (hTx0 i))
  · intro i
    exact (congrArg (evalElem fLift) (hgetD_ofFn _ [] i)).trans ((hev _).trans (hTbr i))
  · intro i
    exact (congrArg (evalElem fLift) (hgetD_ofFn _ [] i)).trans ((hev _).trans (by
      dsimp only; rw [map_inv₀]
      exact congrArg (fun x : AdjoinRoot (ctxPoly B_pres.p (fRemOfPres B_pres)) => x⁻¹) (hTbr i)))
  · intro i
    exact (congrArg (evalElem fLift) (hgetD_ofFn _ [] i)).trans ((hev _).trans (by
      dsimp only; rw [map_inv₀, map_sub, map_one]
      exact congrArg (fun x : AdjoinRoot (ctxPoly B_pres.p (fRemOfPres B_pres)) => (1 - x)⁻¹) (hTbr i)))
  · intro i
    exact (congrArg (evalElem fLift) (hgetD_ofFn _ [] i)).trans ((hev _).trans (by
      dsimp only; rw [map_inv₀, map_add, map_one]
      exact congrArg (fun x : AdjoinRoot (ctxPoly B_pres.p (fRemOfPres B_pres)) => (1 + x)⁻¹) (hTbr i)))
  · intro i
    exact (congrArg (evalElem fLift) (hgetD_ofFn _ [] i)).trans ((hev _).trans (hToT i))
  · intro i
    exact (congrArg (evalElem fLift) (hgetD_ofFn _ [] i)).trans ((hev _).trans (hToF i))
  · intro i
    refine (congrArg (evalElem fLift) (hgetD_ofFn _ [] i)).trans ((hev _).trans ?_)
    dsimp only
    simp only [map_inv₀, map_add, map_mul, map_ofNat]
    rw [hToT i, ← map_r0, ← map_a0, hTx0 i, hTzo]
  · intro i
    refine (congrArg (evalElem fLift) (hgetD_ofFn _ [] i)).trans ((hev _).trans ?_)
    dsimp only
    simp only [map_inv₀, map_add, map_mul, map_ofNat]
    rw [hToF i, ← map_r0, ← map_a0, hTx0 i, hTzo]

private lemma mkBranchScalarInput_x0_len (D : BigInput) (εIdx : ℕ) :
    (mkBranchScalarInput D εIdx).x0.length = (mkBranchScalarInput D εIdx).s := List.length_ofFn
private lemma mkBranchScalarInput_xDst_len (D : BigInput) (εIdx : ℕ) :
    (mkBranchScalarInput D εIdx).xDst.length = (mkBranchScalarInput D εIdx).s := List.length_ofFn
private lemma mkBranchScalarInput_yDst_len (D : BigInput) (εIdx : ℕ) :
    (mkBranchScalarInput D εIdx).yDst.length = (mkBranchScalarInput D εIdx).s := List.length_ofFn
private lemma mkBranchScalarInput_zBr_len (D : BigInput) (εIdx : ℕ) :
    (mkBranchScalarInput D εIdx).zBr.length = (mkBranchScalarInput D εIdx).s := List.length_ofFn
private lemma mkBranchScalarInput_zBrInv_len (D : BigInput) (εIdx : ℕ) :
    (mkBranchScalarInput D εIdx).zBrInv.length = (mkBranchScalarInput D εIdx).s := List.length_ofFn
private lemma mkBranchScalarInput_inv1Add_len (D : BigInput) (εIdx : ℕ) :
    (mkBranchScalarInput D εIdx).inv1Add.length = (mkBranchScalarInput D εIdx).s := List.length_ofFn
private lemma mkBranchScalarInput_ordT_len (D : BigInput) (εIdx : ℕ) :
    (mkBranchScalarInput D εIdx).ordT.length = (mkBranchScalarInput D εIdx).s := List.length_ofFn
private lemma mkBranchScalarInput_ordF_len (D : BigInput) (εIdx : ℕ) :
    (mkBranchScalarInput D εIdx).ordF.length = (mkBranchScalarInput D εIdx).s := List.length_ofFn
private lemma mkBranchScalarInput_ordU0T_len (D : BigInput) (εIdx : ℕ) :
    (mkBranchScalarInput D εIdx).ordU0T.length = (mkBranchScalarInput D εIdx).s := List.length_ofFn
private lemma mkBranchScalarInput_ordU0F_len (D : BigInput) (εIdx : ℕ) :
    (mkBranchScalarInput D εIdx).ordU0F.length = (mkBranchScalarInput D εIdx).s := List.length_ofFn

end ScalarBridge

/-! ## Section 3: Exact Agreement of `anchorPrepFn` -/

section AnchorPrepAgrees

/-- Step 1a (`anchorLinesFn`): populates `bwPa, bwPr, bwPs` and cols `7, 8, 9` with `P.a, P.r, P.s`. -/
lemma anchorLinesFn_agrees (D : BigInput) (εIdx : ℕ)
    {z₂ : Fin 2 → (Primary.projected D.val.val).1.K} (hz₂ : Chart.Seeds z₂ 0)
    {K B Mlen : ℕ} {st : MemState}
    (hK : 0 < K)
    (hv : ValidMemState ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) (K + 1) B Mlen st)
    (hMlen : branchWorkSlots (mkBranchScalarInput D εIdx).s * (K + 1) ≤ Mlen)
    (hCap : branchWorkSlots (mkBranchScalarInput D εIdx).s * (K + 1) ≤ ctrlMemCap st.1) :
    let b := mkBranchScalarInput D εIdx
    let ctx : RingCtx := (b.p, b.fRem)
    let fLift := ctxPoly ctx.1 ctx.2
    let T := bigSphereFamily D hz₂
    let P := T.path (decodeEpsFn b.s εIdx)
    let res := anchorLinesFn (b, st)
    res.1 = b ∧
    ValidMemState ctx (K + 1) B Mlen res.2 ∧
    ctrlMemCap res.2.1 = ctrlMemCap st.1 ∧
    evalColSeries fLift ctx 7 K res.2.2.1 = truncSeries K P.a ∧
    evalColSeries fLift ctx 8 K res.2.2.1 = truncSeries K P.r ∧
    evalColSeries fLift ctx 9 K res.2.2.1 = truncSeries K P.s ∧
    memSeriesTrunc ctx K bwPa res.2.2.2 = truncSeries K P.a ∧
    memSeriesTrunc ctx K bwPr res.2.2.2 = truncSeries K P.r ∧
    memSeriesTrunc ctx K bwPs res.2.2.2 = truncSeries K P.s ∧
    (∀ sl < branchWorkSlots b.s, sl ≠ bwPa → sl ≠ bwPr → sl ≠ bwPs →
      memSeriesTrunc ctx K sl res.2.2.2 = memSeriesTrunc ctx K sl st.2.2) := by
  intro b ctx fLift T P res
  obtain ⟨_, _, _, _, _, _, hvaD, hvrD, hvsD, hva0, hvr0, hvs0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    mkBranchScalarInput_valid D εIdx
  obtain ⟨haD, hrD, hsD, ha0, hr0, hs0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    mkBranchScalarInput_eval D εIdx hz₂
  have hpa_b : (bwPa + 1) * (K + 1) ≤ Mlen := (slot_mul_le_work (bw_lt_work bwPa (by decide))).trans hMlen
  have hpr_b : (bwPr + 1) * (K + 1) ≤ Mlen := (slot_mul_le_work (bw_lt_work bwPr (by decide))).trans hMlen
  have hps_b : (bwPs + 1) * (K + 1) ≤ Mlen := (slot_mul_le_work (bw_lt_work bwPs (by decide))).trans hMlen
  have hpa_c : (bwPa + 1) * (K + 1) ≤ ctrlMemCap st.1 := (slot_mul_le_work (bw_lt_work bwPa (by decide))).trans hCap
  have hpr_c : (bwPr + 1) * (K + 1) ≤ ctrlMemCap st.1 := (slot_mul_le_work (bw_lt_work bwPr (by decide))).trans hCap
  have hps_c : (bwPs + 1) * (K + 1) ≤ ctrlMemCap st.1 := (slot_mul_le_work (bw_lt_work bwPs (by decide))).trans hCap
  -- Unfold the 12-step `runMemSteps` cleanly one step at a time:
  rcases e1 : setSR 2 (·.a0) (b, st) with ⟨x1, s1⟩
  have h1 := step_setSR (x := b) (k := 2) (f := fun b : BranchScalarInput => b.a0) hv (by unfold numSRegs; omega) hva0
  rw [e1] at h1; obtain ⟨rfl, hv1, _, hm1, hc1, hsr1_2, _⟩ := h1
  rcases e2 : setSR 3 (·.aDst) (b, s1) with ⟨x2, s2⟩
  have h2 := step_setSR (x := b) (k := 3) (f := fun b : BranchScalarInput => b.aDst) hv1 (by unfold numSRegs; omega) hvaD
  rw [e2] at h2; obtain ⟨rfl, hv2, _, hm2, hc2, hsr2_3, hsr2_o⟩ := h2
  rcases e3 : doAoS (makeLinearFn 7 2 3) (b, s2) with ⟨x3, s3⟩
  have h3 := step_doAoS_59 (x := b) (aos59_makeLinear 7 2 3) hv2
  rw [e3] at h3; obtain ⟨rfl, hv3, hm3, hc3, haos3⟩ := h3
  have hml3 := makeLinearFn_agrees (dst := 7) (c0Reg := 2) (c1Reg := 3) hv2.1 (by unfold numSlots; omega) hK
  rw [← haos3] at hml3
  have hcol7_3 : evalColSeries fLift ctx 7 K s3.2.1 = truncSeries K P.a := by
    rw [hml3.2.1, hsr2_o 2 (by unfold numSRegs; omega) (by decide), hsr1_2, hsr2_3, ha0, haD]
    have hline := line_eq_C_add_C_mul_X (Chart.a₀ (T.z T.o)) T.F.a
    exact congrArg (truncSeries K) hline.symm
  rcases e4 : storeColToMemFn 7 (fun _ => bwPa) (b, s3) with ⟨x4, s4⟩
  have h4 := step_storeCol (x := b) (col := 7) (slotFn := fun _ : BranchScalarInput => bwPa) hv3 hpa_b (by rw [hc3, hc2, hc1]; exact hpa_c)
  rw [e4] at h4; obtain ⟨rfl, hv4, hrs4, hc4, hmem4, hpres4⟩ := h4
  -- r
  rcases e5 : setSR 2 (·.r0) (b, s4) with ⟨x5, s5⟩
  have h5 := step_setSR (x := b) (k := 2) (f := fun b : BranchScalarInput => b.r0) hv4 (by unfold numSRegs; omega) hvr0
  rw [e5] at h5; obtain ⟨rfl, hv5, hrs5, hm5, hc5, hsr5_2, _⟩ := h5
  rcases e6 : setSR 3 (·.rDst) (b, s5) with ⟨x6, s6⟩
  have h6 := step_setSR (x := b) (k := 3) (f := fun b : BranchScalarInput => b.rDst) hv5 (by unfold numSRegs; omega) hvrD
  rw [e6] at h6; obtain ⟨rfl, hv6, hrs6, hm6, hc6, hsr6_3, hsr6_o⟩ := h6
  rcases e7 : doAoS (makeLinearFn 8 2 3) (b, s6) with ⟨x7, s7⟩
  have h7 := step_doAoS_59 (x := b) (aos59_makeLinear 8 2 3) hv6
  rw [e7] at h7; obtain ⟨rfl, hv7, hm7, hc7, haos7⟩ := h7
  have hml7 := makeLinearFn_agrees (dst := 8) (c0Reg := 2) (c1Reg := 3) hv6.1 (by unfold numSlots; omega) hK
  rw [← haos7] at hml7
  have hcol8_7 : evalColSeries fLift ctx 8 K s7.2.1 = truncSeries K P.r := by
    rw [hml7.2.1, hsr6_o 2 (by unfold numSRegs; omega) (by decide), hsr5_2, hsr6_3, hr0, hrD]
    have hline := line_eq_C_add_C_mul_X (Chart.r₀ (T.z T.o)) T.F.r
    exact congrArg (truncSeries K) hline.symm
  have hcol7_7 : evalColSeries fLift ctx 7 K s7.2.1 = truncSeries K P.a := by
    rw [hml7.2.2 7 (by unfold numSlots; omega) (by decide), hrs6, hrs5, hrs4, hcol7_3]
  rcases e8 : storeColToMemFn 8 (fun _ => bwPr) (b, s7) with ⟨x8, s8⟩
  have h8 := step_storeCol (x := b) (col := 8) (slotFn := fun _ : BranchScalarInput => bwPr) hv7 hpr_b
    (by rw [hc7, hc6, hc5, hc4, hc3, hc2, hc1]; exact hpr_c)
  rw [e8] at h8; obtain ⟨rfl, hv8, hrs8, hc8, hmem8, hpres8⟩ := h8
  -- s
  rcases e9 : setSR 2 (·.s0) (b, s8) with ⟨x9, s9⟩
  have h9 := step_setSR (x := b) (k := 2) (f := fun b : BranchScalarInput => b.s0) hv8 (by unfold numSRegs; omega) hvs0
  rw [e9] at h9; obtain ⟨rfl, hv9, hrs9, hm9, hc9, hsr9_2, _⟩ := h9
  rcases e10 : setSR 3 (·.sDst) (b, s9) with ⟨x10, s10⟩
  have h10 := step_setSR (x := b) (k := 3) (f := fun b : BranchScalarInput => b.sDst) hv9 (by unfold numSRegs; omega) hvsD
  rw [e10] at h10; obtain ⟨rfl, hv10, hrs10, hm10, hc10, hsr10_3, hsr10_o⟩ := h10
  rcases e11 : doAoS (makeLinearFn 9 2 3) (b, s10) with ⟨x11, s11⟩
  have h11 := step_doAoS_59 (x := b) (aos59_makeLinear 9 2 3) hv10
  rw [e11] at h11; obtain ⟨rfl, hv11, hm11, hc11, haos11⟩ := h11
  have hml11 := makeLinearFn_agrees (dst := 9) (c0Reg := 2) (c1Reg := 3) hv10.1 (by unfold numSlots; omega) hK
  rw [← haos11] at hml11
  have hcol9_11 : evalColSeries fLift ctx 9 K s11.2.1 = truncSeries K P.s := by
    rw [hml11.2.1, hsr10_o 2 (by unfold numSRegs; omega) (by decide), hsr9_2, hsr10_3, hs0, hsD]
    have hline := line_eq_C_add_C_mul_X (Chart.s₀ (T.z T.o)) T.F.s
    exact congrArg (truncSeries K) hline.symm
  have hcol8_11 : evalColSeries fLift ctx 8 K s11.2.1 = truncSeries K P.r := by
    rw [hml11.2.2 8 (by unfold numSlots; omega) (by decide), hrs10, hrs9, hrs8, hcol8_7]
  have hcol7_11 : evalColSeries fLift ctx 7 K s11.2.1 = truncSeries K P.a := by
    rw [hml11.2.2 7 (by unfold numSlots; omega) (by decide), hrs10, hrs9, hrs8, hcol7_7]
  rcases e12 : storeColToMemFn 9 (fun _ => bwPs) (b, s11) with ⟨x12, s12⟩
  have h12 := step_storeCol (x := b) (col := 9) (slotFn := fun _ : BranchScalarInput => bwPs) hv11 hps_b
    (by rw [hc11, hc10, hc9, hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1]; exact hps_c)
  rw [e12] at h12; obtain ⟨rfl, hv12, hrs12, hc12, hmem12, hpres12⟩ := h12
  have hres : res = (b, s12) := by
    dsimp only [res, anchorLinesFn]
    simp only [runMemSteps_cons, runMemSteps_nil]
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]
  rw [hres]
  refine ⟨rfl, hv12, by rw [hc12, hc11, hc10, hc9, hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1],
    by rw [hrs12, hcol7_11], by rw [hrs12, hcol8_11], by rw [hrs12, hcol9_11],
    ?_, ?_, ?_, ?_⟩
  · rw [hpres12 bwPa (show bwPa ≠ bwPs by decide) hpa_b, hm11, hm10, hm9,
      hpres8 bwPa (show bwPa ≠ bwPr by decide) hpa_b, hm7, hm6, hm5, hmem4, hcol7_3]
  · rw [hpres12 bwPr (show bwPr ≠ bwPs by decide) hpr_b, hm11, hm10, hm9, hmem8, hcol8_7]
  · rw [hmem12, hcol9_11]
  · intro sl hsl ha hr hs
    have hsb := (slot_mul_le_work hsl).trans hMlen
    rw [hpres12 sl hs hsb, hm11, hm10, hm9, hpres8 sl hr hsb, hm7, hm6, hm5,
      hpres4 sl ha hsb, hm3, hm2, hm1]

set_option maxHeartbeats 600000 in
/-- Step 1b (`anchorChartLiftFn`): computes `M.U, M.g, M.t, M.lam, M.γ`, stores `bwTS, bwRevG (M.g),
bwRevLam (M.lam), bwGamma`, and leaves `M.U` in col 3 and `M.t` in col 5. -/
lemma anchorChartLiftFn_agrees (D : BigInput) (εIdx : ℕ)
    {z₂ : Fin 2 → (Primary.projected D.val.val).1.K} (hz₂ : Chart.Seeds z₂ 0)
    {K B Mlen : ℕ} {st : MemState}
    (hv : ValidMemState ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) (K + 1) B Mlen st)
    (hMlen : branchWorkSlots (mkBranchScalarInput D εIdx).s * (K + 1) ≤ Mlen)
    (hCap : branchWorkSlots (mkBranchScalarInput D εIdx).s * (K + 1) ≤ ctrlMemCap st.1)
    (hc7 : evalColSeries (ctxPoly (mkBranchScalarInput D εIdx).p (mkBranchScalarInput D εIdx).fRem)
      ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) 7 K st.2.1 =
      truncSeries K (bigSphereFamily D hz₂ |>.path (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx)).a)
    (hc8 : evalColSeries (ctxPoly (mkBranchScalarInput D εIdx).p (mkBranchScalarInput D εIdx).fRem)
      ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) 8 K st.2.1 =
      truncSeries K (bigSphereFamily D hz₂ |>.path (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx)).r)
    (hc9 : evalColSeries (ctxPoly (mkBranchScalarInput D εIdx).p (mkBranchScalarInput D εIdx).fRem)
      ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) 9 K st.2.1 =
      truncSeries K (bigSphereFamily D hz₂ |>.path (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx)).s) :
    let b := mkBranchScalarInput D εIdx
    let ctx : RingCtx := (b.p, b.fRem)
    let fLift := ctxPoly ctx.1 ctx.2
    let T := bigSphereFamily D hz₂
    let ε := decodeEpsFn b.s εIdx
    let M := (T.path ε).main (T.seed ε)
    let res := anchorChartLiftFn (b, st)
    res.1 = b ∧
    ValidMemState ctx (K + 1) B Mlen res.2 ∧
    ctrlMemCap res.2.1 = ctrlMemCap st.1 ∧
    evalColSeries fLift ctx 3 K res.2.2.1 = truncSeries K M.U.val ∧
    evalColSeries fLift ctx 5 K res.2.2.1 = truncSeries K M.t ∧
    memSeriesTrunc ctx K bwTS res.2.2.2 = truncSeries K M.t ∧
    memSeriesTrunc ctx K bwRevG res.2.2.2 = truncSeries K M.g.val ∧
    memSeriesTrunc ctx K bwRevLam res.2.2.2 = truncSeries K M.lam.val ∧
    memSeriesTrunc ctx K bwGamma res.2.2.2 = truncSeries K M.γ.val ∧
    (∀ sl < branchWorkSlots b.s, sl ≠ bwTS → sl ≠ bwRevG → sl ≠ bwRevLam → sl ≠ bwGamma →
      memSeriesTrunc ctx K sl res.2.2.2 = memSeriesTrunc ctx K sl st.2.2) := by
  intro b ctx fLift T ε M res
  let P := T.path ε
  obtain ⟨_, hm, _, _, _, _, _, _, _, _, _, _, hvz0, hvz0I, hvdetI, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    mkBranchScalarInput_valid D εIdx
  obtain ⟨_, _, _, _, _, _, hz0, hz0I, hdetI, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    mkBranchScalarInput_eval D εIdx hz₂
  have hts_b : (bwTS + 1) * (K + 1) ≤ Mlen := (slot_mul_le_work (bw_lt_work bwTS (by decide))).trans hMlen
  have hrg_b : (bwRevG + 1) * (K + 1) ≤ Mlen := (slot_mul_le_work (bw_lt_work bwRevG (by decide))).trans hMlen
  have hrl_b : (bwRevLam + 1) * (K + 1) ≤ Mlen := (slot_mul_le_work (bw_lt_work bwRevLam (by decide))).trans hMlen
  have hgm_b : (bwGamma + 1) * (K + 1) ≤ Mlen := (slot_mul_le_work (bw_lt_work bwGamma (by decide))).trans hMlen
  have hts_c : (bwTS + 1) * (K + 1) ≤ ctrlMemCap st.1 := (slot_mul_le_work (bw_lt_work bwTS (by decide))).trans hCap
  have hrg_c : (bwRevG + 1) * (K + 1) ≤ ctrlMemCap st.1 := (slot_mul_le_work (bw_lt_work bwRevG (by decide))).trans hCap
  have hrl_c : (bwRevLam + 1) * (K + 1) ≤ ctrlMemCap st.1 := (slot_mul_le_work (bw_lt_work bwRevLam (by decide))).trans hCap
  have hgm_c : (bwGamma + 1) * (K + 1) ≤ ctrlMemCap st.1 := (slot_mul_le_work (bw_lt_work bwGamma (by decide))).trans hCap
  -- Steps 1..7: build Chart.entries P.a P.r P.s in cols 0, 1, 2
  rcases e1 : doAoS (runScanFn 1 0 7 0) (b, st) with ⟨x1, s1⟩
  obtain ⟨rfl, hv1, hm1, hc1, haos1⟩ := step_doAoS_59 (aos59_runScan 1 0 7 0) hv |> fun h => by rw [e1] at h; exact h
  obtain ⟨_, _, _, hne1⟩ := step_runScan_pure hv.1 haos1.symm (by omega) (by omega)
  have hc0_1 : evalColSeries fLift ctx 0 K s1.2.1 = truncSeries K P.a := by
    have h := evalColSeries_runScan_copy hv.1 (a := 0) (b := 7) (c := 0) (by unfold numSlots; omega)
    rw [haos1.symm] at h; rw [h, hc7]
  have hc7_1 : evalColSeries fLift ctx 7 K s1.2.1 = truncSeries K P.a := by
    rw [hne1 7 (by unfold numSlots; omega) (by decide), hc7]
  have hc8_1 : evalColSeries fLift ctx 8 K s1.2.1 = truncSeries K P.r := by
    rw [hne1 8 (by unfold numSlots; omega) (by decide), hc8]
  have hc9_1 : evalColSeries fLift ctx 9 K s1.2.1 = truncSeries K P.s := by
    rw [hne1 9 (by unfold numSlots; omega) (by decide), hc9]
  rcases e2 : doAoS (seriesMulFn 10 7 7 15) (b, s1) with ⟨x2, s2⟩
  obtain ⟨rfl, hv2, hm2, hc2, haos2⟩ := step_doAoS_59 (aos59_seriesMul 10 7 7 15) hv1 |> fun h => by rw [e2] at h; exact h
  obtain ⟨_, _, _, hval2, hne2⟩ := step_seriesMul hv1.1 haos2.symm
  have hc10_2 : evalColSeries fLift ctx 10 K s2.2.1 = truncSeries K (P.a ^ 2) := by
    rw [hval2, hc7_1]; exact (seriesMul_agrees P.a P.a).trans (congrArg (truncSeries K) (sq P.a).symm)
  rcases e3 : doAoS (seriesMulFn 1 9 10 15) (b, s2) with ⟨x3, s3⟩
  obtain ⟨rfl, hv3, hm3, hc3, haos3⟩ := step_doAoS_59 (aos59_seriesMul 1 9 10 15) hv2 |> fun h => by rw [e3] at h; exact h
  obtain ⟨_, _, _, hval3, hne3⟩ := step_seriesMul hv2.1 haos3.symm
  have hc1_3 : evalColSeries fLift ctx 1 K s3.2.1 = truncSeries K (P.s * P.a ^ 2) := by
    rw [hval3, hne2 9 (by unfold numSlots; omega) (by decide) (by decide), hc9_1, hc10_2]
    exact seriesMul_agrees P.s (P.a ^ 2)
  rcases e4 : doAoS (seriesMulFn 11 10 10 15) (b, s3) with ⟨x4, s4⟩
  obtain ⟨rfl, hv4, hm4, hc4, haos4⟩ := step_doAoS_59 (aos59_seriesMul 11 10 10 15) hv3 |> fun h => by rw [e4] at h; exact h
  obtain ⟨_, _, _, hval4, hne4⟩ := step_seriesMul hv3.1 haos4.symm
  have hc11_4 : evalColSeries fLift ctx 11 K s4.2.1 = truncSeries K (P.a ^ 4) := by
    rw [hval4, hne3 10 (by unfold numSlots; omega) (by decide) (by decide), hc10_2]
    exact (seriesMul_agrees (P.a ^ 2) (P.a ^ 2)).trans (congrArg (truncSeries K) (pow_add P.a 2 2).symm)
  rcases e5 : doAoS (seriesMulFn 12 8 9 15) (b, s4) with ⟨x5, s5⟩
  obtain ⟨rfl, hv5, hm5, hc5, haos5⟩ := step_doAoS_59 (aos59_seriesMul 12 8 9 15) hv4 |> fun h => by rw [e5] at h; exact h
  obtain ⟨_, _, _, hval5, hne5⟩ := step_seriesMul hv4.1 haos5.symm
  have hc12_5 : evalColSeries fLift ctx 12 K s5.2.1 = truncSeries K (P.r * P.s) := by
    rw [hval5,
      hne4 8 (by unfold numSlots; omega) (by decide) (by decide),
      hne3 8 (by unfold numSlots; omega) (by decide) (by decide),
      hne2 8 (by unfold numSlots; omega) (by decide) (by decide), hc8_1,
      hne4 9 (by unfold numSlots; omega) (by decide) (by decide),
      hne3 9 (by unfold numSlots; omega) (by decide) (by decide),
      hne2 9 (by unfold numSlots; omega) (by decide) (by decide), hc9_1]
    exact seriesMul_agrees P.r P.s
  rcases e6 : doAoS (runScanFn 4 13 12 7) (b, s5) with ⟨x6, s6⟩
  obtain ⟨rfl, hv6, hm6, hc6, haos6⟩ := step_doAoS_59 (aos59_runScan 4 13 12 7) hv5 |> fun h => by rw [e6] at h; exact h
  obtain ⟨_, _, _, hne6⟩ := step_runScan_pure hv5.1 haos6.symm (by omega) (by omega)
  have hc13_6 : evalColSeries fLift ctx 13 K s6.2.1 = truncSeries K (P.r * P.s - P.a) := by
    have h := evalColSeries_runScan_sub hv5.1 (a := 13) (b := 12) (c := 7) (by unfold numSlots; omega)
    rw [haos6.symm] at h
    rw [h, hc12_5,
      hne5 7 (by unfold numSlots; omega) (by decide) (by decide),
      hne4 7 (by unfold numSlots; omega) (by decide) (by decide),
      hne3 7 (by unfold numSlots; omega) (by decide) (by decide),
      hne2 7 (by unfold numSlots; omega) (by decide) (by decide), hc7_1]
    exact seriesSub_agrees (P.r * P.s) P.a
  rcases e7 : doAoS (seriesMulFn 2 11 13 15) (b, s6) with ⟨x7, s7⟩
  obtain ⟨rfl, hv7, hm7, hc7', haos7⟩ := step_doAoS_59 (aos59_seriesMul 2 11 13 15) hv6 |> fun h => by rw [e7] at h; exact h
  obtain ⟨_, _, _, hval7, hne7⟩ := step_seriesMul hv6.1 haos7.symm
  have hc0_7 : evalColSeries fLift ctx 0 K s7.2.1 = truncSeries K (Chart.entries P.a P.r P.s 0) := by
    rw [hne7 0 (by unfold numSlots; omega) (by decide) (by decide),
      hne6 0 (by unfold numSlots; omega) (by decide),
      hne5 0 (by unfold numSlots; omega) (by decide) (by decide),
      hne4 0 (by unfold numSlots; omega) (by decide) (by decide),
      hne3 0 (by unfold numSlots; omega) (by decide) (by decide),
      hne2 0 (by unfold numSlots; omega) (by decide) (by decide), hc0_1]; rfl
  have hc1_7 : evalColSeries fLift ctx 1 K s7.2.1 = truncSeries K (Chart.entries P.a P.r P.s 1) := by
    rw [hne7 1 (by unfold numSlots; omega) (by decide) (by decide),
      hne6 1 (by unfold numSlots; omega) (by decide),
      hne5 1 (by unfold numSlots; omega) (by decide) (by decide),
      hne4 1 (by unfold numSlots; omega) (by decide) (by decide), hc1_3]; rfl
  have hc2_7 : evalColSeries fLift ctx 2 K s7.2.1 = truncSeries K (Chart.entries P.a P.r P.s 2) := by
    rw [hval7,
      hne6 11 (by unfold numSlots; omega) (by decide),
      hne5 11 (by unfold numSlots; omega) (by decide) (by decide), hc11_4, hc13_6]
    exact seriesMul_agrees (P.a ^ 4) (P.r * P.s - P.a)
  -- Steps 8..10: set sreg 4, 5, 6 = z0, z0Inv, detInv
  rcases e8 : setSR 4 (·.z0) (b, s7) with ⟨x8, s8⟩
  obtain ⟨rfl, hv8, hrs8, hm8, hc8', hsr8_4, _⟩ :=
    step_setSR (k := 4) (f := fun b : BranchScalarInput => b.z0) hv7 (by unfold numSRegs; omega) hvz0 |> fun h => by rw [e8] at h; exact h
  rcases e9 : setSR 5 (·.z0Inv) (b, s8) with ⟨x9, s9⟩
  obtain ⟨rfl, hv9, hrs9, hm9, hc9', hsr9_5, hsr9_o⟩ :=
    step_setSR (k := 5) (f := fun b : BranchScalarInput => b.z0Inv) hv8 (by unfold numSRegs; omega) hvz0I |> fun h => by rw [e9] at h; exact h
  rcases e10 : setSR 6 (·.detInv) (b, s9) with ⟨x10, s10⟩
  obtain ⟨rfl, hv10, hrs10, hm10, hc10, hsr10_6, hsr10_o⟩ :=
    step_setSR (k := 6) (f := fun b : BranchScalarInput => b.detInv) hv9 (by unfold numSRegs; omega) hvdetI |> fun h => by rw [e10] at h; exact h
  -- Step 11: `chartLiftFn`
  rcases e11 : doAoS chartLiftFn (b, s10) with ⟨x11, s11⟩
  obtain ⟨rfl, hv11, hm11, hc11, haos11⟩ := step_doAoS_59 aos59_chartLift hv10 |> fun h => by rw [e11] at h; exact h
  have hcl := chartLiftFn_agrees hv10.1 hm
  rw [← haos11] at hcl
  have hcp := chartLift_agrees_parameters (deg := K) (T.seed ε).anchor (P.entries_start (T.seed ε).anchor)
  have hbr0 : T.branch ε T.o = T.z T.o := T.branch_anchor ε
  have hu_eq : evalElem fLift (getSReg s10.1 4) = T.branch ε T.o := by
    rw [hsr10_o 4 (by unfold numSRegs; omega) (by decide), hsr9_o 4 (by unfold numSRegs; omega) (by decide),
      hsr8_4, hz0, hbr0]
  have huinv_eq : evalElem fLift (getSReg s10.1 5) = (T.branch ε T.o)⁻¹ := by
    rw [hsr10_o 5 (by unfold numSRegs; omega) (by decide), hsr9_5, hz0I, hbr0]
  have hdet_eq : evalElem fLift (getSReg s10.1 6) = (ChartLiftVM.chartJacDet (T.branch ε T.o))⁻¹ := by
    rw [hsr10_6, hdetI, hbr0]
  have hM3 : evalColSeries fLift ctx 3 K s11.2.1 = truncSeries K M.U.val := by
    rw [hcl.2.2.1, hrs10, hrs9, hrs8, hc0_7, hc1_7, hc2_7, hu_eq, huinv_eq, hdet_eq]; exact hcp.1
  have hM4 : evalColSeries fLift ctx 4 K s11.2.1 = truncSeries K M.g.val := by
    rw [hcl.2.2.2.1, hrs10, hrs9, hrs8, hc0_7, hc1_7, hc2_7, hu_eq, huinv_eq, hdet_eq]; exact hcp.2.1
  have hM5 : evalColSeries fLift ctx 5 K s11.2.1 = truncSeries K M.t := by
    rw [hcl.2.2.2.2, hrs10, hrs9, hrs8, hc0_7, hc1_7, hc2_7, hu_eq, huinv_eq, hdet_eq]; exact hcp.2.2
  have hcap11 : ctrlMemCap s11.1 = ctrlMemCap st.1 := by
    rw [hc11, hc10, hc9', hc8', hc7', hc6, hc5, hc4, hc3, hc2, hc1]
  have hmem11 : s11.2.2 = st.2.2 := by
    rw [hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
  -- Steps 12..13: store 5 → bwTS, 4 → bwRevG
  rcases e12 : storeColToMemFn 5 (fun _ => bwTS) (b, s11) with ⟨x12, s12⟩
  obtain ⟨rfl, hv12, hrs12, hc12, hmem12, hpres12⟩ :=
    step_storeCol (col := 5) (slotFn := fun _ : BranchScalarInput => bwTS) hv11 hts_b (by rw [hcap11]; exact hts_c) |> fun h => by rw [e12] at h; exact h
  rcases e13 : storeColToMemFn 4 (fun _ => bwRevG) (b, s12) with ⟨x13, s13⟩
  obtain ⟨rfl, hv13, hrs13, hc13, hmem13, hpres13⟩ :=
    step_storeCol (col := 4) (slotFn := fun _ : BranchScalarInput => bwRevG) hv12 hrg_b (by rw [hc12, hcap11]; exact hrg_c) |> fun h => by rw [e13] at h; exact h
  -- Step 14: `jacobiTruncFn 6 5`
  rcases e14 : doAoS (jacobiTruncFn 6 5) (b, s13) with ⟨x14, s14⟩
  obtain ⟨rfl, hv14, hm14, hc14, haos14⟩ := step_doAoS_59 (aos59_jacobiTrunc 6 5) hv13 |> fun h => by rw [e14] at h; exact h
  have hjac := jacobiTruncFn_agrees (dst := 6) (tSlot := 5) hv13.1 hm (by decide) (by decide) (by decide) M.ht
    (by rw [hrs13, hrs12]; exact hM5)
  rw [← haos14] at hjac
  have hM6 : evalColSeries fLift ctx 6 K s14.2.1 = truncSeries K M.lam.val := by
    rw [hjac.2.1]; exact congrArg (truncSeries K) M.lam_eq.symm
  have hM3_14 : evalColSeries fLift ctx 3 K s14.2.1 = truncSeries K M.U.val := by
    rw [hjac.2.2 3 (by decide) (by decide), hrs13, hrs12, hM3]
  have hM4_14 : evalColSeries fLift ctx 4 K s14.2.1 = truncSeries K M.g.val := by
    rw [hjac.2.2 4 (by decide) (by decide), hrs13, hrs12, hM4]
  have hM5_14 : evalColSeries fLift ctx 5 K s14.2.1 = truncSeries K M.t := by
    rw [hjac.2.2 5 (by decide) (by decide), hrs13, hrs12, hM5]
  -- Step 15: store 6 → bwRevLam
  rcases e15 : storeColToMemFn 6 (fun _ => bwRevLam) (b, s14) with ⟨x15, s15⟩
  obtain ⟨rfl, hv15, hrs15, hc15, hmem15, hpres15⟩ :=
    step_storeCol (col := 6) (slotFn := fun _ : BranchScalarInput => bwRevLam) hv14 hrl_b
      (by rw [hc14, hc13, hc12, hcap11]; exact hrl_c) |> fun h => by rw [e15] at h; exact h
  -- Steps 16..19: oneSReg 2, seriesInv 7 6 15 2, seriesMul 8 4 7 15, store 8 → bwGamma
  rcases e16 : doAoS (fun st => (DenomMemoVM.oneSRegFn 2 st.1, st.2)) (b, s15) with ⟨x16, s16⟩
  obtain ⟨rfl, hv16, hm16, hc16, haos16⟩ := step_doAoS_59 (aos59_oneSReg_D 2) hv15 |> fun h => by rw [e16] at h; exact h
  have hrs16 : s16.2.1 = s15.2.1 := congrArg Prod.snd haos16
  have hsr16_2 : evalElem fLift (getSReg s16.1 2) = 1 := by
    rw [show s16.1 = DenomMemoVM.oneSRegFn 2 s15.1 from congrArg Prod.fst haos16]
    unfold DenomMemoVM.oneSRegFn
    rw [getSReg_set_eq hv15.1.1.2.2.2.2.2.2.1 (by unfold numSRegs; omega),
      hv15.1.1.1, modSafe_eq hv15.1.1.2.1.1, evalElem_rOne fLift hm]
  rcases e17 : doAoS (seriesInvFn 7 6 15 2) (b, s16) with ⟨x17, s17⟩
  obtain ⟨rfl, hv17, hm17, hc17, haos17⟩ := step_doAoS_59 (aos59_seriesInv 7 6 15 2) hv16 |> fun h => by rw [e17] at h; exact h
  obtain ⟨_, _, _, hval17, hne17⟩ := step_seriesInv hv16.1 haos17.symm
  have hc7_17 : evalColSeries fLift ctx 7 K s17.2.1 = truncSeries K M.lam⁻¹.val := by
    rw [hval17, hrs16, hrs15, hM6, hsr16_2]
    exact seriesInv_agrees_unit M.lam 1 (by rw [M.lam_eq, lambda_constant M.ht, mul_one])
  rcases e18 : doAoS (seriesMulFn 8 4 7 15) (b, s17) with ⟨x18, s18⟩
  obtain ⟨rfl, hv18, hm18, hc18, haos18⟩ := step_doAoS_59 (aos59_seriesMul 8 4 7 15) hv17 |> fun h => by rw [e18] at h; exact h
  obtain ⟨_, _, _, hval18, hne18⟩ := step_seriesMul hv17.1 haos18.symm
  have hc8_18 : evalColSeries fLift ctx 8 K s18.2.1 = truncSeries K M.γ.val := by
    rw [hval18, hne17 4 (by unfold numSlots; omega) (by decide) (by decide),
      hrs16, hrs15, hM4_14, hc7_17]
    exact seriesMul_agrees M.g.val M.lam⁻¹.val
  rcases e19 : storeColToMemFn 8 (fun _ => bwGamma) (b, s18) with ⟨x19, s19⟩
  obtain ⟨rfl, hv19, hrs19, hc19, hmem19, hpres19⟩ :=
    step_storeCol (col := 8) (slotFn := fun _ : BranchScalarInput => bwGamma) hv18 hgm_b
      (by rw [hc18, hc17, hc16, hc15, hc14, hc13, hc12, hcap11]; exact hgm_c) |> fun h => by rw [e19] at h; exact h
  have hres : res = (b, s19) := by
    dsimp only [res, anchorChartLiftFn]
    simp only [runMemSteps_cons, runMemSteps_nil]
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19]
  rw [hres]
  refine ⟨rfl, hv19,
    by rw [hc19, hc18, hc17, hc16, hc15, hc14, hc13, hc12, hcap11],
    by rw [hrs19, hne18 3 (by unfold numSlots; omega) (by decide) (by decide),
         hne17 3 (by unfold numSlots; omega) (by decide) (by decide), hrs16, hrs15, hM3_14],
    by rw [hrs19, hne18 5 (by unfold numSlots; omega) (by decide) (by decide),
         hne17 5 (by unfold numSlots; omega) (by decide) (by decide), hrs16, hrs15, hM5_14],
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpres19 bwTS (show bwTS ≠ bwGamma by decide) hts_b, hm18, hm17, hm16,
      hpres15 bwTS (show bwTS ≠ bwRevLam by decide) hts_b, hm14,
      hpres13 bwTS (show bwTS ≠ bwRevG by decide) hts_b, hmem12, hM5]
  · rw [hpres19 bwRevG (show bwRevG ≠ bwGamma by decide) hrg_b, hm18, hm17, hm16,
      hpres15 bwRevG (show bwRevG ≠ bwRevLam by decide) hrg_b, hm14, hmem13, hrs12, hM4]
  · rw [hpres19 bwRevLam (show bwRevLam ≠ bwGamma by decide) hrl_b, hm18, hm17, hm16, hmem15, hM6]
  · rw [hmem19, hc8_18]
  · intro sl hsl hts hrg hrl hgm
    have hsb := (slot_mul_le_work hsl).trans hMlen
    rw [hpres19 sl hgm hsb, hm18, hm17, hm16, hpres15 sl hrl hsb, hm14,
      hpres13 sl hrg hsb, hpres12 sl hts hsb, hmem11]

set_option maxHeartbeats 600000 in
/-- Step 2a (`anchorHomeRHomFn`): computes `r_hom := C (nodalX (T.z T.o)) - M.γ^2 * M.home`
and stores it into `bwRHom`. -/
lemma anchorHomeRHomFn_agrees (D : BigInput) (εIdx : ℕ)
    {z₂ : Fin 2 → (Primary.projected D.val.val).1.K} (hz₂ : Chart.Seeds z₂ 0)
    {K B Mlen : ℕ} {st : MemState}
    (hv : ValidMemState ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) (K + 1) B Mlen st)
    (hMlen : branchWorkSlots (mkBranchScalarInput D εIdx).s * (K + 1) ≤ Mlen)
    (hCap : branchWorkSlots (mkBranchScalarInput D εIdx).s * (K + 1) ≤ ctrlMemCap st.1)
    (hc3 : evalColSeries (ctxPoly (mkBranchScalarInput D εIdx).p (mkBranchScalarInput D εIdx).fRem)
      ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) 3 K st.2.1 =
      truncSeries K ((bigSphereFamily D hz₂ |>.path (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx)).main
        ((bigSphereFamily D hz₂).seed (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx))).U.val)
    (hc5 : evalColSeries (ctxPoly (mkBranchScalarInput D εIdx).p (mkBranchScalarInput D εIdx).fRem)
      ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) 5 K st.2.1 =
      truncSeries K ((bigSphereFamily D hz₂ |>.path (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx)).main
        ((bigSphereFamily D hz₂).seed (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx))).t)
    (hmgm : memSeriesTrunc ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) K bwGamma st.2.2 =
      truncSeries K ((bigSphereFamily D hz₂ |>.path (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx)).main
        ((bigSphereFamily D hz₂).seed (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx))).γ.val) :
    let b := mkBranchScalarInput D εIdx
    let ctx : RingCtx := (b.p, b.fRem)
    let T := bigSphereFamily D hz₂
    let ε := decodeEpsFn b.s εIdx
    let M := (T.path ε).main (T.seed ε)
    let res := anchorHomeRHomFn (b, st)
    res.1 = b ∧
    ValidMemState ctx (K + 1) B Mlen res.2 ∧
    ctrlMemCap res.2.1 = ctrlMemCap st.1 ∧
    memSeriesTrunc ctx K bwRHom res.2.2.2 =
      truncSeries K (PowerSeries.C (nodalX (T.z T.o)) - M.γ.val ^ 2 * M.home) ∧
    (∀ sl < branchWorkSlots b.s, sl ≠ bwRHom →
      memSeriesTrunc ctx K sl res.2.2.2 = memSeriesTrunc ctx K sl st.2.2) := by
  intro b ctx T ε M res
  let fLift := ctxPoly ctx.1 ctx.2
  obtain ⟨_, hm, _, hs_pos, _, _, _, _, _, _, _, _, _, hvz0I, _, hvnx, _, _, _, _, _, hv1Sub, _, _, _, _, _, _, _⟩ :=
    mkBranchScalarInput_valid D εIdx
  obtain ⟨_, _, _, _, _, _, _, hz0I, _, hnx0, _, _, _, _, _, _, h1sub, _, _, _, _, _⟩ :=
    mkBranchScalarInput_eval D εIdx hz₂
  have hgm_b : (bwGamma + 1) * (K + 1) ≤ Mlen := (slot_mul_le_work (bw_lt_work bwGamma (by decide))).trans hMlen
  have hrh_b : (bwRHom + 1) * (K + 1) ≤ Mlen := (slot_mul_le_work (bw_lt_work bwRHom (by decide))).trans hMlen
  have hgm_c : (bwGamma + 1) * (K + 1) ≤ ctrlMemCap st.1 := (slot_mul_le_work (bw_lt_work bwGamma (by decide))).trans hCap
  have hrh_c : (bwRHom + 1) * (K + 1) ≤ ctrlMemCap st.1 := (slot_mul_le_work (bw_lt_work bwRHom (by decide))).trans hCap
  have hbr0 : T.branch ε T.o = T.z T.o := T.branch_anchor ε
  -- Steps 1..4: col 0 := M.t, col 5 := M.U, col 6 := M.U⁻¹
  rcases e1 : doAoS (runScanFn 1 0 5 0) (b, st) with ⟨x1, s1⟩
  obtain ⟨rfl, hv1, hm1, hc1, haos1⟩ := step_doAoS_59 (aos59_runScan 1 0 5 0) hv |> fun h => by rw [e1] at h; exact h
  obtain ⟨_, _, _, hne1⟩ := step_runScan_pure hv.1 haos1.symm (by omega) (by omega)
  have hc0_1 : evalColSeries fLift ctx 0 K s1.2.1 = truncSeries K M.t := by
    have h := evalColSeries_runScan_copy hv.1 (a := 0) (b := 5) (c := 0) (by unfold numSlots; omega)
    rw [haos1.symm] at h; rw [h, hc5]
  rcases e2 : doAoS (runScanFn 1 5 3 0) (b, s1) with ⟨x2, s2⟩
  obtain ⟨rfl, hv2, hm2, hc2, haos2⟩ := step_doAoS_59 (aos59_runScan 1 5 3 0) hv1 |> fun h => by rw [e2] at h; exact h
  obtain ⟨_, _, _, hne2⟩ := step_runScan_pure hv1.1 haos2.symm (by omega) (by omega)
  have hc5_2 : evalColSeries fLift ctx 5 K s2.2.1 = truncSeries K M.U.val := by
    have h := evalColSeries_runScan_copy hv1.1 (a := 5) (b := 3) (c := 0) (by unfold numSlots; omega)
    rw [haos2.symm] at h; rw [h, hne1 3 (by unfold numSlots; omega) (by decide), hc3]
  have hc0_2 : evalColSeries fLift ctx 0 K s2.2.1 = truncSeries K M.t := by
    rw [hne2 0 (by unfold numSlots; omega) (by decide), hc0_1]
  rcases e3 : setSR 2 (·.z0Inv) (b, s2) with ⟨x3, s3⟩
  obtain ⟨rfl, hv3, hrs3, hm3, hc3', hsr3_2, _⟩ :=
    step_setSR (k := 2) (f := fun b : BranchScalarInput => b.z0Inv) hv2 (by unfold numSRegs; omega) hvz0I |> fun h => by rw [e3] at h; exact h
  rcases e4 : doAoS (seriesInvFn 6 5 15 2) (b, s3) with ⟨x4, s4⟩
  obtain ⟨rfl, hv4, hm4, hc4, haos4⟩ := step_doAoS_59 (aos59_seriesInv 6 5 15 2) hv3 |> fun h => by rw [e4] at h; exact h
  obtain ⟨_, _, _, hval4, hne4⟩ := step_seriesInv hv3.1 haos4.symm
  have hc6_4 : evalColSeries fLift ctx 6 K s4.2.1 = truncSeries K M.U⁻¹.val := by
    rw [hval4, hrs3, hc5_2, hsr3_2, hz0I]
    exact seriesInv_agrees_unit M.U (T.z T.o)⁻¹ (by rw [M.hu, hbr0, mul_inv_cancel₀ T.seeds.anchor.live])
  have hc0_4 : evalColSeries fLift ctx 0 K s4.2.1 = truncSeries K M.t := by
    rw [hne4 0 (by unfold numSlots; omega) (by decide) (by decide), hrs3, hc0_2]
  have hc5_4 : evalColSeries fLift ctx 5 K s4.2.1 = truncSeries K M.U.val := by
    rw [hne4 5 (by unfold numSlots; omega) (by decide) (by decide), hrs3, hc5_2]
  -- Step 5: `tateTailTruncFn` → col 7 = tailSeries M.t M.U
  rcases e5 : doAoS tateTailTruncFn (b, s4) with ⟨x5, s5⟩
  obtain ⟨rfl, hv5, hm5, hc5', haos5⟩ := step_doAoS_59 aos59_tateTailTrunc hv4 |> fun h => by rw [e5] at h; exact h
  have htt := tateTailTruncFn_agrees hv4.1 hm
  rw [← haos5] at htt
  have hc7_5 : evalColSeries fLift ctx 7 K s5.2.1 = truncSeries K (tailSeries M.t M.U) := by
    rw [htt.2.2.2.2, hc0_4, hc5_4, hc6_4]
    exact tateTailTrunc_agrees M.ht M.U
  have hc5_5 : evalColSeries fLift ctx 5 K s5.2.1 = truncSeries K M.U.val := by
    rw [htt.2.2.2.1 5 (by decide), hc5_4]
  -- Steps 6..12: compute M.home = (unit (1 - M.U))⁻¹^2 * M.U + tailSeries M.t M.U in col 7
  rcases e6 : doAoS (runScanFn 18 2 1 0) (b, s5) with ⟨x6, s6⟩
  obtain ⟨rfl, hv6, hm6, hc6, haos6⟩ := step_doAoS_59 (aos59_runScan 18 2 1 0) hv5 |> fun h => by rw [e6] at h; exact h
  obtain ⟨_, _, _, hne6⟩ := step_runScan_pure hv5.1 haos6.symm (by omega) (by omega)
  have hc2_6 : evalColSeries fLift ctx 2 K s6.2.1 = truncSeries K 1 := by
    have h := evalColSeries_runScan_constNat hv5.1 (a := 2) (b := 1) (c := 0) (by unfold numSlots; omega) hm
    rw [haos6.symm] at h; rw [h, Nat.cast_one]; exact seriesOne_eq_truncSeries_one K
  rcases e7 : doAoS (runScanFn 4 1 2 5) (b, s6) with ⟨x7, s7⟩
  obtain ⟨rfl, hv7, hm7, hc7', haos7⟩ := step_doAoS_59 (aos59_runScan 4 1 2 5) hv6 |> fun h => by rw [e7] at h; exact h
  obtain ⟨_, _, _, hne7⟩ := step_runScan_pure hv6.1 haos7.symm (by omega) (by omega)
  have hc1_7 : evalColSeries fLift ctx 1 K s7.2.1 = truncSeries K (1 - M.U.val) := by
    have h := evalColSeries_runScan_sub hv6.1 (a := 1) (b := 2) (c := 5) (by unfold numSlots; omega)
    rw [haos7.symm] at h; rw [h, hc2_6, hne6 5 (by unfold numSlots; omega) (by decide), hc5_5]
    exact seriesSub_agrees 1 M.U.val
  have hinv1Sub0_v : ValidElem ctx (b.inv1Sub.getD 0 []) := by
    have hlen : 0 < b.inv1Sub.length := by change 0 < (List.ofFn _).length; rw [List.length_ofFn]; exact hs_pos
    rw [List.getD_eq_getElem _ _ hlen]
    exact hv1Sub _ (List.getElem_mem hlen)
  rcases e8 : setSR 2 (fun b => b.inv1Sub.getD 0 []) (b, s7) with ⟨x8, s8⟩
  obtain ⟨rfl, hv8, hrs8, hm8, hc8', hsr8_2, _⟩ :=
    step_setSR (k := 2) (f := fun b : BranchScalarInput => b.inv1Sub.getD 0 []) hv7 (by unfold numSRegs; omega) hinv1Sub0_v
    |> fun h => by rw [e8] at h; exact h
  rcases e9 : doAoS (seriesInvFn 2 1 15 2) (b, s8) with ⟨x9, s9⟩
  obtain ⟨rfl, hv9, hm9, hc9', haos9⟩ := step_doAoS_59 (aos59_seriesInv 2 1 15 2) hv8 |> fun h => by rw [e9] at h; exact h
  obtain ⟨_, _, _, hval9, hne9⟩ := step_seriesInv hv8.1 haos9.symm
  set dU := Chart.unit (1 - M.U.val)
  have hdU_val : dU.val = 1 - M.U.val :=
    Chart.unit_ok (T.seed ε).anchor.unit (by rw [map_sub, map_one, M.hu])
  have hc2_9 : evalColSeries fLift ctx 2 K s9.2.1 = truncSeries K dU⁻¹.val := by
    rw [hval9, hrs8, hc1_7, hsr8_2, h1sub ⟨0, hs_pos⟩]
    have hinv := seriesInv_agrees_unit (K := K) dU (1 - T.branch ε ⟨0, hs_pos⟩)⁻¹ (by
      rw [hdU_val, map_sub, map_one, M.hu]; exact mul_inv_cancel₀ ((T.seed ε).unit ⟨0, hs_pos⟩))
    rw [hdU_val] at hinv
    exact hinv
  rcases e10 : doAoS (seriesMulFn 1 2 2 15) (b, s9) with ⟨x10, s10⟩
  obtain ⟨rfl, hv10, hm10, hc10, haos10⟩ := step_doAoS_59 (aos59_seriesMul 1 2 2 15) hv9 |> fun h => by rw [e10] at h; exact h
  obtain ⟨_, _, _, hval10, hne10⟩ := step_seriesMul hv9.1 haos10.symm
  have hc1_10 : evalColSeries fLift ctx 1 K s10.2.1 = truncSeries K (dU⁻¹.val ^ 2) := by
    rw [hval10, hc2_9]; exact (seriesMul_agrees dU⁻¹.val dU⁻¹.val).trans (congrArg (truncSeries K) (sq dU⁻¹.val).symm)
  rcases e11 : doAoS (seriesMulFn 2 1 5 15) (b, s10) with ⟨x11, s11⟩
  obtain ⟨rfl, hv11, hm11, hc11, haos11⟩ := step_doAoS_59 (aos59_seriesMul 2 1 5 15) hv10 |> fun h => by rw [e11] at h; exact h
  obtain ⟨_, _, _, hval11, hne11⟩ := step_seriesMul hv10.1 haos11.symm
  have hc2_11 : evalColSeries fLift ctx 2 K s11.2.1 = truncSeries K (dU⁻¹.val ^ 2 * M.U.val) := by
    rw [hval11, hc1_10,
      hne10 5 (by unfold numSlots; omega) (by decide) (by decide),
      hne9 5 (by unfold numSlots; omega) (by decide) (by decide), hrs8,
      hne7 5 (by unfold numSlots; omega) (by decide),
      hne6 5 (by unfold numSlots; omega) (by decide), hc5_5]
    exact seriesMul_agrees (dU⁻¹.val ^ 2) M.U.val
  rcases e12 : doAoS (runScanFn 3 7 2 7) (b, s11) with ⟨x12, s12⟩
  obtain ⟨rfl, hv12, hm12, hc12, haos12⟩ := step_doAoS_59 (aos59_runScan 3 7 2 7) hv11 |> fun h => by rw [e12] at h; exact h
  have hc7_12 : evalColSeries fLift ctx 7 K s12.2.1 = truncSeries K M.home := by
    have h := evalColSeries_runScan_add hv11.1 (a := 7) (b := 2) (c := 7) (by unfold numSlots; omega)
    rw [haos12.symm] at h
    rw [h, hc2_11,
      hne11 7 (by unfold numSlots; omega) (by decide) (by decide),
      hne10 7 (by unfold numSlots; omega) (by decide) (by decide),
      hne9 7 (by unfold numSlots; omega) (by decide) (by decide), hrs8,
      hne7 7 (by unfold numSlots; omega) (by decide),
      hne6 7 (by unfold numSlots; omega) (by decide), hc7_5]
    exact seriesAdd_agrees (dU⁻¹.val ^ 2 * M.U.val) (tailSeries M.t M.U)
  have hcap12 : ctrlMemCap s12.1 = ctrlMemCap st.1 := by
    rw [hc12, hc11, hc10, hc9', hc8', hc7', hc6, hc5', hc4, hc3', hc2, hc1]
  have hmem12 : s12.2.2 = st.2.2 := by
    rw [hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
  -- Steps 13..19: load bwGamma → 1, compute C nodalX0 - γ^2 * home in col 7, store to bwRHom
  rcases e13 : loadMemToColFn 1 (fun _ => bwGamma) (b, s12) with ⟨x13, s13⟩
  obtain ⟨rfl, hv13, hm13, hc13, hrd13, hother13⟩ :=
    step_loadCol (col := 1) (slotFn := fun _ : BranchScalarInput => bwGamma) hv12
      (by unfold numSlots; omega) hgm_b (by rw [hcap12]; exact hgm_c) |> fun h => by rw [e13] at h; exact h
  rcases e14 : doAoS (seriesMulFn 2 1 1 15) (b, s13) with ⟨x14, s14⟩
  obtain ⟨rfl, hv14, hm14, hc14, haos14⟩ := step_doAoS_59 (aos59_seriesMul 2 1 1 15) hv13 |> fun h => by rw [e14] at h; exact h
  obtain ⟨_, _, _, hval14, hne14⟩ := step_seriesMul hv13.1 haos14.symm
  have hc2_14 : evalColSeries fLift ctx 2 K s14.2.1 = truncSeries K (M.γ.val ^ 2) := by
    rw [hval14, hrd13, hmem12, hmgm]; exact (seriesMul_agrees M.γ.val M.γ.val).trans (congrArg (truncSeries K) (sq M.γ.val).symm)
  rcases e15 : doAoS (seriesMulFn 3 2 7 15) (b, s14) with ⟨x15, s15⟩
  obtain ⟨rfl, hv15, hm15, hc15, haos15⟩ := step_doAoS_59 (aos59_seriesMul 3 2 7 15) hv14 |> fun h => by rw [e15] at h; exact h
  obtain ⟨_, _, _, hval15, _⟩ := step_seriesMul hv14.1 haos15.symm
  have hc3_15 : evalColSeries fLift ctx 3 K s15.2.1 = truncSeries K (M.γ.val ^ 2 * M.home) := by
    rw [hval15, hc2_14, hne14 7 (by unfold numSlots; omega) (by decide) (by decide),
      hother13 7 (by unfold numSlots; omega) (by decide), hc7_12]
    exact seriesMul_agrees (M.γ.val ^ 2) M.home
  rcases e16 : setSR 2 (·.nodalX0) (b, s15) with ⟨x16, s16⟩
  obtain ⟨rfl, hv16, hrs16, hm16, hc16, hsr16_2, _⟩ :=
    step_setSR (k := 2) (f := fun b : BranchScalarInput => b.nodalX0) hv15 (by unfold numSRegs; omega) hvnx
    |> fun h => by rw [e16] at h; exact h
  rcases e17 : doAoS (runScanFn 2 4 2 0) (b, s16) with ⟨x17, s17⟩
  obtain ⟨rfl, hv17, hm17, hc17, haos17⟩ := step_doAoS_59 (aos59_runScan 2 4 2 0) hv16 |> fun h => by rw [e17] at h; exact h
  obtain ⟨_, _, _, hne17⟩ := step_runScan_pure hv16.1 haos17.symm (by omega) (by omega)
  have hc4_17 : evalColSeries fLift ctx 4 K s17.2.1 = truncSeries K (PowerSeries.C (nodalX (T.z T.o))) := by
    have h := evalColSeries_runScan_constSReg hv16.1 (a := 4) (b := 2) (c := 0) (by unfold numSlots; omega)
    rw [haos17.symm] at h; rw [h, hsr16_2, hnx0]; exact seriesConst_eq_truncSeries_C K _
  rcases e18 : doAoS (runScanFn 4 7 4 3) (b, s17) with ⟨x18, s18⟩
  obtain ⟨rfl, hv18, hm18, hc18, haos18⟩ := step_doAoS_59 (aos59_runScan 4 7 4 3) hv17 |> fun h => by rw [e18] at h; exact h
  have hc7_18 : evalColSeries fLift ctx 7 K s18.2.1 =
      truncSeries K (PowerSeries.C (nodalX (T.z T.o)) - M.γ.val ^ 2 * M.home) := by
    have h := evalColSeries_runScan_sub hv17.1 (a := 7) (b := 4) (c := 3) (by unfold numSlots; omega)
    rw [haos18.symm] at h
    rw [h, hc4_17, hne17 3 (by unfold numSlots; omega) (by decide), hrs16, hc3_15]
    exact seriesSub_agrees (PowerSeries.C (nodalX (T.z T.o))) (M.γ.val ^ 2 * M.home)
  rcases e19 : storeColToMemFn 7 (fun _ => bwRHom) (b, s18) with ⟨x19, s19⟩
  obtain ⟨rfl, hv19, _, hc19, hmem19, hpres19⟩ :=
    step_storeCol (col := 7) (slotFn := fun _ : BranchScalarInput => bwRHom) hv18 hrh_b
      (by rw [hc18, hc17, hc16, hc15, hc14, hc13, hcap12]; exact hrh_c) |> fun h => by rw [e19] at h; exact h
  have hres : res = (b, s19) := by
    dsimp only [res, anchorHomeRHomFn]
    simp only [runMemSteps_cons, runMemSteps_nil]
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19]
  rw [hres]
  refine ⟨rfl, hv19, by rw [hc19, hc18, hc17, hc16, hc15, hc14, hc13, hcap12],
    by rw [hmem19, hc7_18],
    fun sl hsl hne => by
      rw [hpres19 sl hne ((slot_mul_le_work hsl).trans hMlen), hm18, hm17, hm16, hm15, hm14, hm13, hmem12]⟩

/-- Helper: `prepC1InvFn` loads `(PowerSeries.coeff 1 M.t)⁻¹` into `sreg 5` while preserving `rs`, `mem`, and `ctrlMemCap`. -/
lemma prepC1InvFn_agrees (D : BigInput) (εIdx : ℕ)
    {z₂ : Fin 2 → (Primary.projected D.val.val).1.K} (hz₂ : Chart.Seeds z₂ 0)
    {K B Mlen : ℕ} {st : MemState}
    (hK : 0 < K)
    (hv : ValidMemState ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) (K + 1) B Mlen st)
    (hc0 : evalColSeries (ctxPoly (mkBranchScalarInput D εIdx).p (mkBranchScalarInput D εIdx).fRem)
      ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) 0 K st.2.1 =
      truncSeries K ((bigSphereFamily D hz₂ |>.path (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx)).main
        ((bigSphereFamily D hz₂).seed (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx))).t) :
    let b := mkBranchScalarInput D εIdx
    let ctx : RingCtx := (b.p, b.fRem)
    let fLift := ctxPoly ctx.1 ctx.2
    let T := bigSphereFamily D hz₂
    let ε := decodeEpsFn b.s εIdx
    let M := (T.path ε).main (T.seed ε)
    let res := prepC1InvFn (b, st)
    res.1 = b ∧
    ValidMemState ctx (K + 1) B Mlen res.2 ∧
    res.2.2.1 = st.2.1 ∧
    res.2.2.2 = st.2.2 ∧
    ctrlMemCap res.2.1 = ctrlMemCap st.1 ∧
    evalElem fLift (getSReg res.2.1 5) = (PowerSeries.coeff 1 M.t)⁻¹ := by
  intro b ctx fLift T ε M res
  set V := (Primary.projected D.val.val).1
  have h4 : getIReg st.1 4 = K + 1 := hv.1.1.2.2.2.2.2.1
  set c1 := setIReg st.1 2 (min 1 (getIReg st.1 4))
  have hv1 : ValidMemState ctx (K + 1) B Mlen (c1, st.2.1, st.2.2) := by
    have hvc : ValidCtrl ctx (K + 1) B c1 :=
      validCtrl_setIReg hv.1.1 (by decide) (by rw [h4]; exact (Nat.min_le_right 1 _).trans hv.1.1.2.2.1)
    have h5 : getIReg c1 5 = getIReg st.1 5 :=
      getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide)
    have h9 : getIReg c1 9 = getIReg st.1 9 :=
      getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide)
    exact ⟨⟨hvc, hv.1.2⟩, hv.2.1, hv.2.2.1, by simp [h5, h9, hv.2.2.2]⟩
  have hir2_1 : getIReg c1 2 = 1 := by
    dsimp only [c1]; rw [getIReg_set_eq hv.1.1.2.2.2.1 (by unfold numIRegs; omega), h4]; exact Nat.min_eq_left (by omega)
  have hcap1 : ctrlMemCap c1 = ctrlMemCap st.1 := by
    unfold ctrlMemCap; dsimp only [c1]
    rw [getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide),
      getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide),
      getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide)]
  rcases e2 : doAoS (runScanFn 10 0 2 0) (b, (c1, st.2.1, st.2.2)) with ⟨x2, s2⟩
  obtain ⟨rfl, hv2, hm2, hc2, haos2⟩ := step_doAoS_59 (aos59_runScan 10 0 2 0) hv1 |> fun h => by rw [e2] at h; exact h
  obtain ⟨_, hrs2, _, _, hread2⟩ := step_runScan_readAt hv1.1 haos2.symm (hidx := by rw [hir2_1]; omega)
  have hsr0_2 : evalElem fLift (getSReg s2.1 0) = PowerSeries.coeff 1 M.t := by
    rw [hread2, hir2_1]
    have := congrFun hc0 ⟨1, by omega⟩
    simpa [evalColSeries, truncSeries] using this
  have hne_c1 : evalElem fLift (getSReg s2.1 0) ≠ 0 := by
    rw [hsr0_2]
    exact buildSphereFamilyLinear_t_coeff_one_ne_zero (bigChartInput D) hz₂
      (((smallOrderAndLog_none D.val.property D.property).2.1.route (Primary.projected D.val.val).2
        V.Q).ready.smooth V.smooth)
      ((smallOrderAndLog_none D.val.property D.property).2.1.route (Primary.projected D.val.val).2
        V.Q).ready.base_long
      (aComp _) (dComp _) (gComp _) (BComp _) (YComp _) (bigInput_hord D) (bigInput_hq D) ε
  have hres : res = setC1InvFn (b, s2) := by
    dsimp only [res, prepC1InvFn]
    simp only [runMemSteps_cons, runMemSteps_nil]
    change setC1InvFn (doAoS (runScanFn 10 0 2 0) (b, (c1, st.2.1, st.2.2))) = _
    rw [e2]
  rw [hres]
  have hve_inv : ValidElem ctx (rHenselInv b.p s2.1.1.1 s2.1.1.2 (getSReg s2.1 0)) := by
    rw [hv2.1.1.1]; exact rHenselInv_valid hv2.1.1.2.1.1 b.p _
  refine ⟨rfl, ⟨⟨validCtrl_setSReg (k := 5) hv2.1.1 hve_inv, hv2.1.2⟩, hv2.2.1, hv2.2.2.1, hv2.2.2.2⟩,
    hrs2, hm2, hc2.trans hcap1, ?_⟩
  change evalElem fLift (getSReg (setSReg s2.1 5 (rHenselInv b.p s2.1.1.1 s2.1.1.2 (getSReg s2.1 0))) 5) = _
  rw [getSReg_set_eq hv2.1.1.2.2.2.2.2.2.1 (by unfold numSRegs; omega), hv2.1.1.1]
  have hlen0 : (getSReg s2.1 0).length = (fRemOfPres V.presentation).length := (getSReg_valid hv2.1.1 0).1
  exact (evalElem_rHenselInv_field V.presentation hlen0 hne_c1).trans (congrArg Inv.inv hsr0_2)

/-- Step 2b (`anchorRevAndWeightFn`): computes `S_t`, reverts `M.g` and `M.lam`, and initializes
`bwWeight` to `truncSeries K (Project.basis T.y₀ T.Y T.o (ε T.o))`. -/
lemma anchorRevAndWeightFn_agrees (D : BigInput) (εIdx : ℕ)
    {z₂ : Fin 2 → (Primary.projected D.val.val).1.K} (hz₂ : Chart.Seeds z₂ 0)
    {K B Mlen : ℕ} {st : MemState}
    (hK : 0 < K)
    (hv : ValidMemState ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) (K + 1) B Mlen st)
    (hMlen : branchWorkSlots (mkBranchScalarInput D εIdx).s * (K + 1) ≤ Mlen)
    (hCap : branchWorkSlots (mkBranchScalarInput D εIdx).s * (K + 1) ≤ ctrlMemCap st.1)
    (hmTS : memSeriesTrunc ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) K bwTS st.2.2 =
      truncSeries K ((bigSphereFamily D hz₂ |>.path (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx)).main
        ((bigSphereFamily D hz₂).seed (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx))).t)
    (hmG : memSeriesTrunc ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) K bwRevG st.2.2 =
      truncSeries K ((bigSphereFamily D hz₂ |>.path (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx)).main
        ((bigSphereFamily D hz₂).seed (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx))).g.val)
    (hmLam : memSeriesTrunc ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) K bwRevLam st.2.2 =
      truncSeries K ((bigSphereFamily D hz₂ |>.path (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx)).main
        ((bigSphereFamily D hz₂).seed (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx))).lam.val) :
    let b := mkBranchScalarInput D εIdx
    let ctx : RingCtx := (b.p, b.fRem)
    let T := bigSphereFamily D hz₂
    let ε := decodeEpsFn b.s εIdx
    let M := (T.path ε).main (T.seed ε)
    let S_tr := seriesRev (truncSeries K M.t) (PowerSeries.coeff 1 M.t)⁻¹
    let res := anchorRevAndWeightFn (b, st)
    res.1 = b ∧
    ValidMemState ctx (K + 1) B Mlen res.2 ∧
    ctrlMemCap res.2.1 = ctrlMemCap st.1 ∧
    memSeriesTrunc ctx K bwSt res.2.2.2 = S_tr ∧
    memSeriesTrunc ctx K bwRevG res.2.2.2 = seriesComp (truncSeries K M.g.val) S_tr ∧
    memSeriesTrunc ctx K bwRevLam res.2.2.2 = seriesComp (truncSeries K M.lam.val) S_tr ∧
    memSeriesTrunc ctx K bwWeight res.2.2.2 = truncSeries K (Project.basis T.y₀ T.Y T.o (ε T.o)) ∧
    (∀ sl < branchWorkSlots b.s, sl ≠ bwSt → sl ≠ bwRevG → sl ≠ bwRevLam → sl ≠ bwWeight →
      memSeriesTrunc ctx K sl res.2.2.2 = memSeriesTrunc ctx K sl st.2.2) := by
  intro b ctx T ε M S_tr res
  let fLift := ctxPoly ctx.1 ctx.2
  obtain ⟨_, hm, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    mkBranchScalarInput_valid D εIdx
  obtain ⟨_, _, _, _, _, _, _, _, _, _, heps, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    mkBranchScalarInput_eval D εIdx hz₂
  have hts_b : (bwTS + 1) * (K + 1) ≤ Mlen := (slot_mul_le_work (bw_lt_work bwTS (by decide))).trans hMlen
  have hst_b : (bwSt + 1) * (K + 1) ≤ Mlen := (slot_mul_le_work (bw_lt_work bwSt (by decide))).trans hMlen
  have hrg_b : (bwRevG + 1) * (K + 1) ≤ Mlen := (slot_mul_le_work (bw_lt_work bwRevG (by decide))).trans hMlen
  have hrl_b : (bwRevLam + 1) * (K + 1) ≤ Mlen := (slot_mul_le_work (bw_lt_work bwRevLam (by decide))).trans hMlen
  have hwt_b : (bwWeight + 1) * (K + 1) ≤ Mlen := (slot_mul_le_work (bw_lt_work bwWeight (by decide))).trans hMlen
  have hts_c : (bwTS + 1) * (K + 1) ≤ ctrlMemCap st.1 := (slot_mul_le_work (bw_lt_work bwTS (by decide))).trans hCap
  have hst_c : (bwSt + 1) * (K + 1) ≤ ctrlMemCap st.1 := (slot_mul_le_work (bw_lt_work bwSt (by decide))).trans hCap
  have hrg_c : (bwRevG + 1) * (K + 1) ≤ ctrlMemCap st.1 := (slot_mul_le_work (bw_lt_work bwRevG (by decide))).trans hCap
  have hrl_c : (bwRevLam + 1) * (K + 1) ≤ ctrlMemCap st.1 := (slot_mul_le_work (bw_lt_work bwRevLam (by decide))).trans hCap
  have hwt_c : (bwWeight + 1) * (K + 1) ≤ ctrlMemCap st.1 := (slot_mul_le_work (bw_lt_work bwWeight (by decide))).trans hCap
  -- Step 1: load bwTS → 0
  rcases e1 : loadMemToColFn 0 (fun _ => bwTS) (b, st) with ⟨x1, s1⟩
  obtain ⟨rfl, hv1, hm1, hc1, hrd1, _⟩ :=
    step_loadCol (col := 0) (slotFn := fun _ : BranchScalarInput => bwTS) hv (by unfold numSlots; omega) hts_b hts_c
    |> fun h => by rw [e1] at h; exact h
  -- Step 2: prepC1InvFn
  rcases e2 : prepC1InvFn (b, s1) with ⟨x2, s2⟩
  have h2 := prepC1InvFn_agrees D εIdx hz₂ hK hv1 (by rw [hrd1, hmTS])
  dsimp only at h2
  rw [show prepC1InvFn (mkBranchScalarInput D εIdx, s1) = (x2, s2) from e2] at h2
  obtain ⟨rfl, hv2, hrs2, hm2, hc2, hsr2_5⟩ := h2
  -- Step 3: seriesRevFn
  rcases e3 : doAoS seriesRevFn (b, s2) with ⟨x3, s3⟩
  obtain ⟨rfl, hv3, hm3, hc3, haos3⟩ := step_doAoS_59 aos59_seriesRev hv2 |> fun h => by rw [e3] at h; exact h
  have hrev3 := seriesRevFn_agrees hv2.1
  rw [← haos3] at hrev3
  have hc1_3 : evalColSeries fLift ctx 1 K s3.2.1 = S_tr := by
    rw [hrev3.2.2, hrs2, hrd1, hmTS, hsr2_5]; rfl
  -- Step 4: store 1 → bwSt
  rcases e4 : storeColToMemFn 1 (fun _ => bwSt) (b, s3) with ⟨x4, s4⟩
  obtain ⟨rfl, hv4, hrs4, hc4, hmem4, hpres4⟩ :=
    step_storeCol (col := 1) (slotFn := fun _ : BranchScalarInput => bwSt) hv3 hst_b
      (by rw [hc3, hc2, hc1]; exact hst_c) |> fun h => by rw [e4] at h; exact h
  -- Steps 5..7: load bwRevG → 0, seriesComp 2 0 1 11 12, store 2 → bwRevG
  rcases e5 : loadMemToColFn 0 (fun _ => bwRevG) (b, s4) with ⟨x5, s5⟩
  obtain ⟨rfl, hv5, hm5, hc5, hrd5, hother5⟩ :=
    step_loadCol (col := 0) (slotFn := fun _ : BranchScalarInput => bwRevG) hv4 (by unfold numSlots; omega) hrg_b
      (by rw [hc4, hc3, hc2, hc1]; exact hrg_c) |> fun h => by rw [e5] at h; exact h
  rcases e6 : doAoS (seriesCompFn 2 0 1 11 12) (b, s5) with ⟨x6, s6⟩
  obtain ⟨rfl, hv6, hm6, hc6, haos6⟩ := step_doAoS_59 (aos59_seriesComp 2 0 1 11 12) hv5 |> fun h => by rw [e6] at h; exact h
  obtain ⟨_, _, _, hval6, hne6⟩ := step_seriesComp hv5.1 haos6.symm
  have hc2_6 : evalColSeries fLift ctx 2 K s6.2.1 = seriesComp (truncSeries K M.g.val) S_tr := by
    rw [hval6, hrd5, hpres4 bwRevG (show bwRevG ≠ bwSt by decide) hrg_b, hm3, hm2, hm1, hmG,
      hother5 1 (by unfold numSlots; omega) (by decide), hrs4, hc1_3]; rfl
  have hc1_6 : evalColSeries fLift ctx 1 K s6.2.1 = S_tr := by
    rw [hne6 1 (by unfold numSlots; omega) (by decide) (by decide) (by decide),
      hother5 1 (by unfold numSlots; omega) (by decide), hrs4, hc1_3]
  rcases e7 : storeColToMemFn 2 (fun _ => bwRevG) (b, s6) with ⟨x7, s7⟩
  obtain ⟨rfl, hv7, hrs7, hc7, hmem7, hpres7⟩ :=
    step_storeCol (col := 2) (slotFn := fun _ : BranchScalarInput => bwRevG) hv6 hrg_b
      (by rw [hc6, hc5, hc4, hc3, hc2, hc1]; exact hrg_c) |> fun h => by rw [e7] at h; exact h
  -- Steps 8..10: load bwRevLam → 0, seriesComp 2 0 1 11 12, store 2 → bwRevLam
  rcases e8 : loadMemToColFn 0 (fun _ => bwRevLam) (b, s7) with ⟨x8, s8⟩
  obtain ⟨rfl, hv8, hm8, hc8, hrd8, hother8⟩ :=
    step_loadCol (col := 0) (slotFn := fun _ : BranchScalarInput => bwRevLam) hv7 (by unfold numSlots; omega) hrl_b
      (by rw [hc7, hc6, hc5, hc4, hc3, hc2, hc1]; exact hrl_c) |> fun h => by rw [e8] at h; exact h
  rcases e9 : doAoS (seriesCompFn 2 0 1 11 12) (b, s8) with ⟨x9, s9⟩
  obtain ⟨rfl, hv9, hm9, hc9, haos9⟩ := step_doAoS_59 (aos59_seriesComp 2 0 1 11 12) hv8 |> fun h => by rw [e9] at h; exact h
  obtain ⟨_, _, _, hval9, _⟩ := step_seriesComp hv8.1 haos9.symm
  have hc2_9 : evalColSeries fLift ctx 2 K s9.2.1 = seriesComp (truncSeries K M.lam.val) S_tr := by
    rw [hval9, hrd8, hpres7 bwRevLam (show bwRevLam ≠ bwRevG by decide) hrl_b, hm6, hm5,
      hpres4 bwRevLam (show bwRevLam ≠ bwSt by decide) hrl_b, hm3, hm2, hm1, hmLam,
      hother8 1 (by unfold numSlots; omega) (by decide), hrs7, hc1_6]; rfl
  rcases e10 : storeColToMemFn 2 (fun _ => bwRevLam) (b, s9) with ⟨x10, s10⟩
  obtain ⟨rfl, hv10, _, hc10, hmem10, hpres10⟩ :=
    step_storeCol (col := 2) (slotFn := fun _ : BranchScalarInput => bwRevLam) hv9 hrl_b
      (by rw [hc9, hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1]; exact hrl_c) |> fun h => by rw [e10] at h; exact h
  -- Steps 11..12: init bwWeight to Project.basis T.y₀ T.Y T.o (ε T.o)
  let initWt : BranchScalarInput × MemState → BranchScalarInput × MemState := fun p =>
    if p.1.epsBits.getD 0 false then doAoS (runScanFn 0 2 0 0) p else doAoS (runScanFn 18 2 1 0) p
  rcases e11 : initWt (b, s10) with ⟨x11, s11⟩
  have h11 : x11 = b ∧ ValidMemState ctx (K + 1) B Mlen s11 ∧ s11.2.2 = s10.2.2 ∧
      ctrlMemCap s11.1 = ctrlMemCap s10.1 ∧
      evalColSeries fLift ctx 2 K s11.2.1 = truncSeries K (Project.basis T.y₀ T.Y T.o (ε T.o)) := by
    have heps0 : b.epsBits.getD 0 false = ε T.o := heps T.o
    have hbasis0 : Project.basis T.y₀ T.Y T.o (ε T.o) = if ε T.o then 0 else 1 := by
      unfold Project.basis Family.Data.y₀ Family.Data.Y
      cases ε T.o <;> simp
    rw [hbasis0]
    dsimp only [initWt] at e11
    rw [heps0] at e11
    cases h : ε T.o
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at e11 ⊢
      obtain ⟨hx, hv11, hm11, hc11, haos11⟩ := step_doAoS_59 (aos59_runScan 18 2 1 0) hv10 |> fun hh => by rw [e11] at hh; exact hh
      have hc2_11 := evalColSeries_runScan_constNat hv10.1 (a := 2) (b := 1) (c := 0) (by unfold numSlots; omega) hm
      rw [haos11.symm] at hc2_11
      refine ⟨hx, hv11, hm11, hc11, ?_⟩
      rw [hc2_11, Nat.cast_one]
      exact seriesOne_eq_truncSeries_one K
    · simp only [h, ↓reduceIte] at e11 ⊢
      obtain ⟨hx, hv11, hm11, hc11, haos11⟩ := step_doAoS_59 (aos59_runScan 0 2 0 0) hv10 |> fun hh => by rw [e11] at hh; exact hh
      have hc2_11 := evalColSeries_runScan_zero hv10.1 (a := 2) (b := 0) (c := 0) (by unfold numSlots; omega)
      rw [haos11.symm] at hc2_11
      refine ⟨hx, hv11, hm11, hc11, ?_⟩
      rw [hc2_11]
      exact seriesZero_eq_truncSeries_zero K
  obtain ⟨rfl, hv11, hm11, hc11, hc2_11⟩ := h11
  rcases e12 : storeColToMemFn 2 (fun _ => bwWeight) (b, s11) with ⟨x12, s12⟩
  obtain ⟨rfl, hv12, _, hc12, hmem12, hpres12⟩ :=
    step_storeCol (col := 2) (slotFn := fun _ : BranchScalarInput => bwWeight) hv11 hwt_b
      (by rw [hc11, hc10, hc9, hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1]; exact hwt_c) |> fun h => by rw [e12] at h; exact h
  have hres : res = (b, s12) := by
    dsimp only [res, anchorRevAndWeightFn]
    simp only [runMemSteps_cons, runMemSteps_nil]
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
    change storeColToMemFn 2 (fun _ => bwWeight) (initWt (b, s10)) = _
    rw [e11, e12]
  rw [hres]
  refine ⟨rfl, hv12, by rw [hc12, hc11, hc10, hc9, hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1],
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpres12 bwSt (show bwSt ≠ bwWeight by decide) hst_b, hm11,
      hpres10 bwSt (show bwSt ≠ bwRevLam by decide) hst_b, hm9, hm8,
      hpres7 bwSt (show bwSt ≠ bwRevG by decide) hst_b, hm6, hm5, hmem4, hc1_3]
  · rw [hpres12 bwRevG (show bwRevG ≠ bwWeight by decide) hrg_b, hm11,
      hpres10 bwRevG (show bwRevG ≠ bwRevLam by decide) hrg_b, hm9, hm8, hmem7, hc2_6]
  · rw [hpres12 bwRevLam (show bwRevLam ≠ bwWeight by decide) hrl_b, hm11, hmem10, hc2_9]
  · rw [hmem12, hc2_11]
  · intro sl hsl hst hrg hrl hwt
    have hsb := (slot_mul_le_work hsl).trans hMlen
    rw [hpres12 sl hwt hsb, hm11, hpres10 sl hrl hsb, hm9, hm8, hpres7 sl hrg hsb,
      hm6, hm5, hpres4 sl hst hsb, hm3, hm2, hm1]

/-- **Exact algebraic agreement of `anchorPrepFn`** with `bigSphereFamily D hz₂`:
populates `bwTS`, `bwWeight`, `bwRevG`, `bwRevLam`, `bwSt`, `bwGamma`, `bwRHom`, `bwPa`, `bwPr`, `bwPs`,
and preserves all other slots `< branchWorkSlots b.s` (including `bwD0Pow = 2`). -/
theorem anchorPrepFn_agrees (D : BigInput) (εIdx : ℕ)
    {z₂ : Fin 2 → (Primary.projected D.val.val).1.K} (hz₂ : Chart.Seeds z₂ 0)
    {K B Mlen : ℕ} {st : MemState}
    (hK : 0 < K)
    (hv : ValidMemState ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) (K + 1) B Mlen st)
    (hMlen : branchWorkSlots (mkBranchScalarInput D εIdx).s * (K + 1) ≤ Mlen)
    (hCap : branchWorkSlots (mkBranchScalarInput D εIdx).s * (K + 1) ≤ ctrlMemCap st.1) :
    let b := mkBranchScalarInput D εIdx
    let ctx : RingCtx := (b.p, b.fRem)
    let T := bigSphereFamily D hz₂
    let ε := decodeEpsFn b.s εIdx
    let P := T.path ε
    let M := P.main (T.seed ε)
    let S_tr := seriesRev (truncSeries K M.t) (PowerSeries.coeff 1 M.t)⁻¹
    let res := anchorPrepFn (b, st)
    res.1 = b ∧
    ValidMemState ctx (K + 1) B Mlen res.2 ∧
    ctrlMemCap res.2.1 = ctrlMemCap st.1 ∧
    memSeriesTrunc ctx K bwTS res.2.2.2 = truncSeries K M.t ∧
    memSeriesTrunc ctx K bwWeight res.2.2.2 = truncSeries K (Project.basis T.y₀ T.Y T.o (ε T.o)) ∧
    memSeriesTrunc ctx K bwRevG res.2.2.2 = seriesComp (truncSeries K M.g.val) S_tr ∧
    memSeriesTrunc ctx K bwRevLam res.2.2.2 = seriesComp (truncSeries K M.lam.val) S_tr ∧
    memSeriesTrunc ctx K bwSt res.2.2.2 = S_tr ∧
    memSeriesTrunc ctx K bwGamma res.2.2.2 = truncSeries K M.γ.val ∧
    memSeriesTrunc ctx K bwRHom res.2.2.2 =
      truncSeries K (PowerSeries.C (nodalX (T.z T.o)) - M.γ.val ^ 2 * M.home) ∧
    memSeriesTrunc ctx K bwPa res.2.2.2 = truncSeries K P.a ∧
    memSeriesTrunc ctx K bwPr res.2.2.2 = truncSeries K P.r ∧
    memSeriesTrunc ctx K bwPs res.2.2.2 = truncSeries K P.s ∧
    (∀ sl < branchWorkSlots b.s, sl = bwD0Pow ∨ 11 ≤ sl →
      memSeriesTrunc ctx K sl res.2.2.2 = memSeriesTrunc ctx K sl st.2.2) := by
  intro b ctx T ε P M S_tr res
  rcases e1 : anchorLinesFn (b, st) with ⟨x1, s1⟩
  have h1 := anchorLinesFn_agrees D εIdx hz₂ hK hv hMlen hCap
  dsimp only at h1; rw [show anchorLinesFn (mkBranchScalarInput D εIdx, st) = (x1, s1) from e1] at h1
  obtain ⟨rfl, hv1, hc1, hc7_1, hc8_1, hc9_1, hpa1, hpr1, hps1, hpres1⟩ := h1
  rcases e2 : anchorChartLiftFn (b, s1) with ⟨x2, s2⟩
  have h2 := anchorChartLiftFn_agrees D εIdx hz₂ hv1 hMlen (by rw [hc1]; exact hCap) hc7_1 hc8_1 hc9_1
  dsimp only at h2; rw [show anchorChartLiftFn (mkBranchScalarInput D εIdx, s1) = (x2, s2) from e2] at h2
  obtain ⟨rfl, hv2, hc2, hc3_2, hc5_2, hts2, hrg2, hrl2, hgm2, hpres2⟩ := h2
  rcases e3 : anchorHomeRHomFn (b, s2) with ⟨x3, s3⟩
  have h3 := anchorHomeRHomFn_agrees D εIdx hz₂ hv2 hMlen (by rw [hc2, hc1]; exact hCap) hc3_2 hc5_2 hgm2
  dsimp only at h3; rw [show anchorHomeRHomFn (mkBranchScalarInput D εIdx, s2) = (x3, s3) from e3] at h3
  obtain ⟨rfl, hv3, hc3, hrh3, hpres3⟩ := h3
  rcases e4 : anchorRevAndWeightFn (b, s3) with ⟨x4, s4⟩
  have hts3 : memSeriesTrunc ctx K bwTS s3.2.2 = truncSeries K M.t :=
    (hpres3 bwTS (bw_lt_work _ (by decide)) (by decide)).trans hts2
  have hrg3 : memSeriesTrunc ctx K bwRevG s3.2.2 = truncSeries K M.g.val :=
    (hpres3 bwRevG (bw_lt_work _ (by decide)) (by decide)).trans hrg2
  have hrl3 : memSeriesTrunc ctx K bwRevLam s3.2.2 = truncSeries K M.lam.val :=
    (hpres3 bwRevLam (bw_lt_work _ (by decide)) (by decide)).trans hrl2
  have h4 := anchorRevAndWeightFn_agrees D εIdx hz₂ hK hv3 hMlen (by rw [hc3, hc2, hc1]; exact hCap)
    hts3 hrg3 hrl3
  dsimp only at h4; rw [show anchorRevAndWeightFn (mkBranchScalarInput D εIdx, s3) = (x4, s4) from e4] at h4
  obtain ⟨rfl, hv4, hc4, hst4, hrg4, hrl4, hwt4, hpres4⟩ := h4
  have hres : res = (b, s4) := by
    dsimp only [res, anchorPrepFn]
    simp only [runMemSteps_cons, runMemSteps_nil]
    rw [e1]
    change anchorRevAndWeightFn (anchorHomeRHomFn (anchorChartLiftFn (b, s1))) = (b, s4)
    rw [e2]
    change anchorRevAndWeightFn (anchorHomeRHomFn (b, s2)) = (b, s4)
    rw [e3]
    change anchorRevAndWeightFn (b, s3) = (b, s4)
    exact e4
  rw [hres]
  refine ⟨rfl, hv4, by rw [hc4, hc3, hc2, hc1],
    (hpres4 bwTS (bw_lt_work _ (by decide)) (by decide) (by decide) (by decide) (by decide)).trans hts3,
    hwt4, hrg4, hrl4, hst4,
    (hpres4 bwGamma (bw_lt_work _ (by decide)) (by decide) (by decide) (by decide) (by decide)).trans
      ((hpres3 bwGamma (bw_lt_work _ (by decide)) (by decide)).trans hgm2),
    (hpres4 bwRHom (bw_lt_work _ (by decide)) (by decide) (by decide) (by decide) (by decide)).trans hrh3,
    (hpres4 bwPa (bw_lt_work _ (by decide)) (by decide) (by decide) (by decide) (by decide)).trans
      ((hpres3 bwPa (bw_lt_work _ (by decide)) (by decide)).trans
        ((hpres2 bwPa (bw_lt_work _ (by decide)) (by decide) (by decide) (by decide) (by decide)).trans hpa1)),
    (hpres4 bwPr (bw_lt_work _ (by decide)) (by decide) (by decide) (by decide) (by decide)).trans
      ((hpres3 bwPr (bw_lt_work _ (by decide)) (by decide)).trans
        ((hpres2 bwPr (bw_lt_work _ (by decide)) (by decide) (by decide) (by decide) (by decide)).trans hpr1)),
    (hpres4 bwPs (bw_lt_work _ (by decide)) (by decide) (by decide) (by decide) (by decide)).trans
      ((hpres3 bwPs (bw_lt_work _ (by decide)) (by decide)).trans
        ((hpres2 bwPs (bw_lt_work _ (by decide)) (by decide) (by decide) (by decide) (by decide)).trans hps1)),
    fun sl hsl hor => by
      have hne : sl ≠ bwTS ∧ sl ≠ bwWeight ∧ sl ≠ bwRevG ∧ sl ≠ bwRevLam ∧ sl ≠ bwSt ∧
          sl ≠ bwGamma ∧ sl ≠ bwRHom ∧ sl ≠ bwPa ∧ sl ≠ bwPr ∧ sl ≠ bwPs := by
        rcases hor with rfl | hge
        · decide
        · unfold bwTS bwWeight bwRevG bwRevLam bwSt bwGamma bwRHom bwPa bwPr bwPs; omega
      rw [hpres4 sl hsl hne.2.2.2.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.1,
        hpres3 sl hsl hne.2.2.2.2.2.2.1,
        hpres2 sl hsl hne.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.2.1,
        hpres1 sl hsl hne.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2.2]⟩

end AnchorPrepAgrees

/-! ## Section 4: Column Loop (`colPointPartFn`, `colWeightPartFn`, `colLoopFn`) & `anchorAndColFn_agrees` -/

section ColLoopAgrees

/-- `pointBranchRecurseFn` preserves column `0` (`t_S`). -/
lemma pointBranchRecurseFn_col0 {ctx : RingCtx} {K B : ℕ} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs) (hm : 0 < ctx.2.length) :
    evalColSeries (ctxPoly ctx.1 ctx.2) ctx 0 K (pointBranchRecurseFn (c, rs)).2 =
      evalColSeries (ctxPoly ctx.1 ctx.2) ctx 0 K rs := by
  have hstep0 : ∀ (c0 : Ctrl) (rs0 : List Row), ValidState ctx (K + 1) B c0 rs0 →
      evalColSeries (ctxPoly ctx.1 ctx.2) ctx 0 K (pointBranchStepFn (c0, rs0)).2 =
        evalColSeries (ctxPoly ctx.1 ctx.2) ctx 0 K rs0 := fun c0 rs0 hv0 => by
    unfold pointBranchStepFn; dsimp only [Function.comp_apply]
    set c1 := copySRegFn 2 6 c0
    have hv1 : ValidState ctx (K + 1) B c1 rs0 := validPres_copySReg 2 6 ctx (K + 1) B c0 rs0 hv0
    rcases e1 : seriesInvFn 6 5 17 2 (c1, rs0) with ⟨c2, rs2⟩
    obtain ⟨hv2, _, _, _, hne2⟩ := step_seriesInv hv1 e1
    rcases e2 : tateTailTruncFn (c2, rs2) with ⟨c3, rs3⟩
    have htt := tateTailTruncFn_agrees hv2 hm
    rw [e2] at htt
    rcases e3 : runScanFn 18 18 1 0 (c3, rs3) with ⟨c4, rs4⟩
    obtain ⟨hv4, _, _, hne4⟩ := step_runScan_pure htt.1 e3 (by omega) (by omega)
    rcases e4 : runScanFn 4 14 18 5 (c4, rs4) with ⟨c5, rs5⟩
    obtain ⟨hv5, _, _, hne5⟩ := step_runScan_pure hv4 e4 (by omega) (by omega)
    rcases e5 : seriesMulFn 15 14 14 17 (c5, rs5) with ⟨c6, rs6⟩
    obtain ⟨hv6, _, _, _, hne6⟩ := step_seriesMul hv5 e5
    rcases e6 : runScanFn 4 14 4 7 (c6, rs6) with ⟨c7, rs7⟩
    obtain ⟨hv7, _, _, hne7⟩ := step_runScan_pure hv6 e6 (by omega) (by omega)
    rcases e7 : seriesMulFn 16 15 14 17 (c7, rs7) with ⟨c8, rs8⟩
    obtain ⟨hv8, _, _, _, hne8⟩ := step_seriesMul hv7 e7
    rcases e8 : runScanFn 4 14 5 16 (c8, rs8) with ⟨c9, rs9⟩
    obtain ⟨hv9, _, _, hne9⟩ := step_runScan_pure hv8 e8 (by omega) (by omega)
    rcases e9 : runScanFn 10 14 3 0 (c9, rs9) with ⟨c10, rs10⟩
    have hrs10 : rs10 = rs9 := by
      have h := runScanFn_rows_eq (op := 10) (a := 14) (b := 3) (c := 0) (Or.inl rfl) c9 rs9
      rwa [e9] at h
    have hv10 : ValidState ctx (K + 1) B c10 rs10 := validPres_of_eq (ValidPres.runScan 10 14 3 0) hv9 e9
    set c11 := negMulSRegFn 3 4 0 c10
    have hv11 : ValidState ctx (K + 1) B c11 rs10 := validPres_negMulSReg 3 4 0 ctx (K + 1) B c10 rs10 hv10
    rcases e10 : runScanFn 12 5 3 3 (c11, rs10) with ⟨c12, rs12⟩
    obtain ⟨_, _, _, hne12⟩ := step_runScan_pure hv11 e10 (by omega) (by omega)
    rw [hne12 0 (by unfold numSlots; omega) (by decide), hrs10,
      hne9 0 (by unfold numSlots; omega) (by decide),
      hne8 0 (by unfold numSlots; omega) (by decide) (by decide),
      hne7 0 (by unfold numSlots; omega) (by decide),
      hne6 0 (by unfold numSlots; omega) (by decide) (by decide),
      hne5 0 (by unfold numSlots; omega) (by decide),
      hne4 0 (by unfold numSlots; omega) (by decide),
      htt.2.2.2.1 0 (by decide),
      hne2 0 (by unfold numSlots; omega) (by decide) (by decide)]
  unfold pointBranchRecurseFn forReg1UpFn; dsimp only [Function.comp_apply]
  have hv0 : ValidState ctx (K + 1) B (initJ0InvCtrlFn c) rs := validPres_initJ0InvCtrl ctx (K + 1) B c rs hv
  rcases ea : targetAbscissaFn (initJ0InvCtrlFn c, rs) with ⟨ca, rsa⟩
  have hta := targetAbscissaFn_agrees hv0 hm
  rw [ea] at hta
  rcases eb : runScanFn 2 5 5 0 (ca, rsa) with ⟨cb, rsb⟩
  obtain ⟨hvb, _, _, hneb⟩ := step_runScan_pure hta.1 eb (by omega) (by omega)
  let step : Ctrl × List Row → Ctrl × List Row := fun s =>
    let s' := pointBranchStepFn s; (incIRegFn 3 s'.1, s'.2)
  have hinv : ∀ n, ValidState ctx (K + 1) B (step^[n] (oneIRegFn 3 cb, rsb)).1 (step^[n] (oneIRegFn 3 cb, rsb)).2 ∧
      evalColSeries (ctxPoly ctx.1 ctx.2) ctx 0 K (step^[n] (oneIRegFn 3 cb, rsb)).2 =
        evalColSeries (ctxPoly ctx.1 ctx.2) ctx 0 K rsb := by
    intro n; induction n with
    | zero => exact ⟨⟨validCtrl_oneIRegFn hvb.1 (by decide), hvb.2⟩, rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases hprev : step^[n] (oneIRegFn 3 cb, rsb) with ⟨cn, rsn⟩
      rw [hprev] at ih
      have hvn1 := validPres_pointBranchStep ctx (K + 1) B cn rsn ih.1
      have hs0 := hstep0 cn rsn ih.1
      dsimp only [step]
      rcases hpb : pointBranchStepFn (cn, rsn) with ⟨c', rs'⟩
      rw [hpb] at hvn1 hs0
      exact ⟨⟨validCtrl_incIRegFn hvn1.1 (by decide), hvn1.2⟩, hs0.trans ih.2⟩
  exact (hinv (getIReg cb 4 - 1)).2.trans
    ((hneb 0 (by unfold numSlots; omega) (by decide)).trans (hta.2.2.1 0 (by decide)))

set_option maxHeartbeats 3000000 in
/-- Exact algebraic agreement of `colPointPartFn` for column `i : Fin b.s`:
stores `U_i`, `U_i⁻¹`, `U_i ∘ S_t`, `θ(t_S, U_i) ∘ S_t` into `bwU i`, `bwUInv s i`, `bwRevU s i`, `bwRevAx s i`,
preserving all other slots `< branchWorkSlots b.s`. -/
theorem colPointPartFn_agrees (D : BigInput) (εIdx : ℕ)
    {z₂ : Fin 2 → (Primary.projected D.val.val).1.K} (hz₂ : Chart.Seeds z₂ 0)
    {K B Mlen : ℕ} {st : MemState}
    (i : Fin (sphereCols (aComp (ECIdentity.Rate.bits D.val.val.q))
      (dComp (ECIdentity.Rate.bits D.val.val.q)) (gComp (ECIdentity.Rate.bits D.val.val.q))))
    (hK : 0 < K)
    (hv : ValidMemState ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) (K + 1) B Mlen st)
    (hMlen : branchWorkSlots (mkBranchScalarInput D εIdx).s * (K + 1) ≤ Mlen)
    (hCap : branchWorkSlots (mkBranchScalarInput D εIdx).s * (K + 1) ≤ ctrlMemCap st.1)
    (hmTS : memSeriesTrunc ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) K bwTS st.2.2 =
      truncSeries K ((bigSphereFamily D hz₂ |>.path (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx)).main
        ((bigSphereFamily D hz₂).seed (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx))).t)
    (hmGm : memSeriesTrunc ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) K bwGamma st.2.2 =
      truncSeries K ((bigSphereFamily D hz₂ |>.path (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx)).main
        ((bigSphereFamily D hz₂).seed (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx))).γ.val)
    (hmRH : memSeriesTrunc ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) K bwRHom st.2.2 =
      truncSeries K (PowerSeries.C (nodalX ((bigSphereFamily D hz₂).z (bigSphereFamily D hz₂).o)) -
        ((bigSphereFamily D hz₂ |>.path (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx)).main
          ((bigSphereFamily D hz₂).seed (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx))).γ.val ^ 2 *
        ((bigSphereFamily D hz₂ |>.path (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx)).main
          ((bigSphereFamily D hz₂).seed (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx))).home))
    (hmSt : memSeriesTrunc ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) K bwSt st.2.2 =
      seriesRev (truncSeries K ((bigSphereFamily D hz₂ |>.path (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx)).main
        ((bigSphereFamily D hz₂).seed (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx))).t)
        (PowerSeries.coeff 1 ((bigSphereFamily D hz₂ |>.path (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx)).main
          ((bigSphereFamily D hz₂).seed (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx))).t)⁻¹) :
    let b := mkBranchScalarInput D εIdx
    let ctx : RingCtx := (b.p, b.fRem)
    let T := bigSphereFamily D hz₂
    let ε := decodeEpsFn b.s εIdx
    let P := T.path ε
    let hs := T.seed ε
    let M := P.main hs
    let S_tr := seriesRev (truncSeries K M.t) (PowerSeries.coeff 1 M.t)⁻¹
    let res := colPointPartFn ((b, i.val), st)
    res.1 = (b, i.val) ∧
    ValidMemState ctx (K + 1) B Mlen res.2 ∧
    ctrlMemCap res.2.1 = ctrlMemCap st.1 ∧
    memSeriesTrunc ctx K (bwU i.val) res.2.2.2 = truncSeries K (P.arg hs i).val ∧
    memSeriesTrunc ctx K (bwUInv b.s i.val) res.2.2.2 = truncSeries K (P.arg hs i)⁻¹.val ∧
    memSeriesTrunc ctx K (bwRevU b.s i.val) res.2.2.2 = seriesComp (truncSeries K (P.arg hs i).val) S_tr ∧
    memSeriesTrunc ctx K (bwRevAx b.s i.val) res.2.2.2 = seriesComp (truncSeries K (P.single hs i).val) S_tr ∧
    (∀ sl < branchWorkSlots b.s,
      sl ≠ bwU i.val → sl ≠ bwUInv b.s i.val → sl ≠ bwRevU b.s i.val → sl ≠ bwRevAx b.s i.val →
      memSeriesTrunc ctx K sl res.2.2.2 = memSeriesTrunc ctx K sl st.2.2) := by
  intro b ctx T ε P hs M S_tr res
  let fLift := ctxPoly ctx.1 ctx.2
  obtain ⟨hctx, hm, _, _, _, _, _, _, _, _, _, _, _, _, _, hv_nx, hv_xDL, _, hv_x0L, hv_zBL, hv_zBIL, _, hv_1AL, _, _, _, _, _, _⟩ :=
    mkBranchScalarInput_valid D εIdx
  obtain ⟨_, _, _, _, _, _, _, _, _, hnx0, _, hxDst, _, hx0, hzBr, hzBrInv, _, h1add_ev, _, _, _, _⟩ :=
    mkBranchScalarInput_eval D εIdx hz₂
  have hM : 0 < ctx.1 := hctx.1
  have hts_b := (slot_mul_le_work (bw_lt_work bwTS (by decide))).trans hMlen
  have hgm_b := (slot_mul_le_work (bw_lt_work bwGamma (by decide))).trans hMlen
  have hrh_b := (slot_mul_le_work (bw_lt_work bwRHom (by decide))).trans hMlen
  have hst_b := (slot_mul_le_work (bw_lt_work bwSt (by decide))).trans hMlen
  have hu_b := (slot_mul_le_work (bwU_lt_work i.isLt)).trans hMlen
  have hui_b := (slot_mul_le_work (bwUInv_lt_work i.isLt)).trans hMlen
  have hru_b := (slot_mul_le_work (bwRevU_lt_work i.isLt)).trans hMlen
  have hra_b := (slot_mul_le_work (bwRevAx_lt_work i.isLt)).trans hMlen
  have hts_c := (slot_mul_le_work (bw_lt_work bwTS (by decide))).trans hCap
  have hgm_c := (slot_mul_le_work (bw_lt_work bwGamma (by decide))).trans hCap
  have hrh_c := (slot_mul_le_work (bw_lt_work bwRHom (by decide))).trans hCap
  have hst_c := (slot_mul_le_work (bw_lt_work bwSt (by decide))).trans hCap
  have hu_c := (slot_mul_le_work (bwU_lt_work i.isLt)).trans hCap
  have hui_c := (slot_mul_le_work (bwUInv_lt_work i.isLt)).trans hCap
  have hru_c := (slot_mul_le_work (bwRevU_lt_work i.isLt)).trans hCap
  have hra_c := (slot_mul_le_work (bwRevAx_lt_work i.isLt)).trans hCap
  have hv_list : ∀ (xs : List RingElem), xs.length = b.s → (∀ e ∈ xs, ValidElem ctx e) →
      ValidElem ctx (xs.getD i.val []) := fun xs hlen hall => by
    have hi : i.val < xs.length := by rw [hlen]; exact i.isLt
    rw [List.getD_eq_getElem _ _ hi]
    exact hall _ (List.getElem_mem hi)
  have hv_x0 := hv_list b.x0 (mkBranchScalarInput_x0_len D εIdx) hv_x0L
  have hv_xD := hv_list b.xDst (mkBranchScalarInput_xDst_len D εIdx) hv_xDL
  have hv_zB := hv_list b.zBr (mkBranchScalarInput_zBr_len D εIdx) hv_zBL
  have hv_zBI := hv_list b.zBrInv (mkBranchScalarInput_zBrInv_len D εIdx) hv_zBIL
  have hv_1A := hv_list b.inv1Add (mkBranchScalarInput_inv1Add_len D εIdx) hv_1AL
  -- Steps 1..3: load bwTS → 0, bwGamma → 1, bwRHom → 2
  rcases e1 : loadMemToColFn 0 (fun _ : ColLoopSmall => bwTS) ((b, i.val), st) with ⟨x1, s1⟩
  obtain ⟨rfl, hv1, hm1, hc1, hrd1, _⟩ :=
    step_loadCol (col := 0) (slotFn := fun _ : ColLoopSmall => bwTS) hv (by unfold numSlots; omega) hts_b hts_c
    |> fun h => by rw [e1] at h; exact h
  rcases e2 : loadMemToColFn 1 (fun _ : ColLoopSmall => bwGamma) ((b, i.val), s1) with ⟨x2, s2⟩
  obtain ⟨rfl, hv2, hm2, hc2, hrd2, hoth2⟩ :=
    step_loadCol (col := 1) (slotFn := fun _ : ColLoopSmall => bwGamma) hv1 (by unfold numSlots; omega) hgm_b
      (by rw [hc1]; exact hgm_c) |> fun h => by rw [e2] at h; exact h
  rcases e3 : loadMemToColFn 2 (fun _ : ColLoopSmall => bwRHom) ((b, i.val), s2) with ⟨x3, s3⟩
  obtain ⟨rfl, hv3, hm3, hc3, hrd3, hoth3⟩ :=
    step_loadCol (col := 2) (slotFn := fun _ : ColLoopSmall => bwRHom) hv2 (by unfold numSlots; omega) hrh_b
      (by rw [hc2, hc1]; exact hrh_c) |> fun h => by rw [e3] at h; exact h
  -- Step 4: set sreg 2 = x0[i] + nodalX0, sreg 3 = xDst[i] + nodalX0
  let setXAbs : ColLoopSmall × MemState → ColLoopSmall × MemState := fun p =>
    let b := p.1.1; let idx := p.1.2; let c := p.2.1
    let M₀ := modSafe c.1.1; let m := c.1.2.length
    let x0i := rAdd M₀ (rClamp c.1.1 m (b.x0.getD idx [])) (rClamp c.1.1 m b.nodalX0)
    let x1i := rAdd M₀ (rClamp c.1.1 m (b.xDst.getD idx [])) (rClamp c.1.1 m b.nodalX0)
    (p.1, (setSReg (setSReg c 2 x0i) 3 x1i, p.2.2.1, p.2.2.2))
  rcases e4 : setXAbs ((b, i.val), s3) with ⟨x4, s4⟩
  have h4 : x4 = (b, i.val) ∧ ValidMemState ctx (K + 1) B Mlen s4 ∧ s4.2.1 = s3.2.1 ∧ s4.2.2 = s3.2.2 ∧
      ctrlMemCap s4.1 = ctrlMemCap s3.1 ∧
      evalElem fLift (getSReg s4.1 2) = T.x₀ i + nodalX (T.z T.o) ∧
      evalElem fLift (getSReg s4.1 3) = T.x i + nodalX (T.z T.o) := by
    dsimp only [setXAbs] at e4
    have hx0_eq : rAdd (modSafe s3.1.1.1) (rClamp s3.1.1.1 s3.1.1.2.length (b.x0.getD i.val []))
        (rClamp s3.1.1.1 s3.1.1.2.length b.nodalX0) = rAdd ctx.1 (b.x0.getD i.val []) b.nodalX0 := by
      rw [hv3.1.1.1, modSafe_eq hM, rClamp_eq_of_valid hM hv_x0, rClamp_eq_of_valid hM hv_nx]
    have hx1_eq : rAdd (modSafe s3.1.1.1) (rClamp s3.1.1.1 s3.1.1.2.length (b.xDst.getD i.val []))
        (rClamp s3.1.1.1 s3.1.1.2.length b.nodalX0) = rAdd ctx.1 (b.xDst.getD i.val []) b.nodalX0 := by
      rw [hv3.1.1.1, modSafe_eq hM, rClamp_eq_of_valid hM hv_xD, rClamp_eq_of_valid hM hv_nx]
    rw [hx0_eq, hx1_eq] at e4
    rcases Prod.mk.inj e4 with ⟨rfl, rfl⟩
    have hv0a := rAdd_valid (b := b.nodalX0) hM hv_x0.1
    have hv1a := rAdd_valid (b := b.nodalX0) hM hv_xD.1
    refine ⟨rfl, ⟨⟨validCtrl_setSReg (k := 3) (validCtrl_setSReg (k := 2) hv3.1.1 hv0a) hv1a, hv3.1.2⟩,
      hv3.2.1, hv3.2.2.1, hv3.2.2.2⟩, rfl, rfl, rfl, ?_, ?_⟩
    · rw [getSReg_set_ne (by simp [setSReg, hv3.1.1.2.2.2.2.2.2.1]) (by unfold numSRegs; omega) (by decide),
        getSReg_set_eq hv3.1.1.2.2.2.2.2.2.1 (by unfold numSRegs; omega),
        evalElem_rAdd fLift (by rw [hv_x0.1, hv_nx.1]), hx0 i, hnx0]; rfl
    · rw [getSReg_set_eq (by simp [setSReg, hv3.1.1.2.2.2.2.2.2.1]) (by unfold numSRegs; omega),
        evalElem_rAdd fLift (by rw [hv_xD.1, hv_nx.1]), hxDst i, hnx0]; rfl
  obtain ⟨rfl, hv4, hrs4, hm4, hc4, hsr4_2, hsr4_3⟩ := h4
  -- Step 5: makeLinearFn 3 2 3 → col 3 = P.ξ i + C (nodalX (T.z T.o))
  rcases e5 : doAoS (makeLinearFn 3 2 3) ((b, i.val), s4) with ⟨x5, s5⟩
  obtain ⟨rfl, hv5, hm5, hc5, haos5⟩ := step_doAoS_59 (aos59_makeLinear 3 2 3) hv4 |> fun h => by rw [e5] at h; exact h
  have hml5 := makeLinearFn_agrees (dst := 3) (c0Reg := 2) (c1Reg := 3) hv4.1 (by unfold numSlots; omega) hK
  rw [← haos5] at hml5
  let xAbs := P.ξ i + PowerSeries.C (nodalX (T.z T.o))
  have hc3_5 : evalColSeries fLift ctx 3 K s5.2.1 = truncSeries K xAbs := by
    rw [hml5.2.1, hsr4_2, hsr4_3]
    have hline : PowerSeries.C (T.x₀ i + nodalX (T.z T.o)) +
        PowerSeries.C (T.x i + nodalX (T.z T.o) - (T.x₀ i + nodalX (T.z T.o))) * PowerSeries.X = xAbs := by
      change PowerSeries.C (T.x₀ i + nodalX (T.z T.o)) +
          PowerSeries.C (T.x i + nodalX (T.z T.o) - (T.x₀ i + nodalX (T.z T.o))) * PowerSeries.X =
        ECSolve.Chart.line (T.x₀ i) (T.x i) + PowerSeries.C (nodalX (T.z T.o))
      rw [line_eq_C_add_C_mul_X, map_add, add_sub_add_right_eq_sub]; ring
    exact congrArg (truncSeries K) hline
  -- Steps 6..8: set sreg 5 = zBr[i], sreg 6 = zBrInv[i], sreg 7 = inv1Add[i]
  rcases e6 : setSR 5 (fun q : ColLoopSmall => q.1.zBr.getD q.2 []) ((b, i.val), s5) with ⟨x6, s6⟩
  obtain ⟨rfl, hv6, hrs6, hm6, hc6, hsr6_5, _⟩ :=
    step_setSR (k := 5) (f := fun q : ColLoopSmall => q.1.zBr.getD q.2 []) hv5 (by unfold numSRegs; omega) hv_zB
    |> fun h => by rw [e6] at h; exact h
  rcases e7 : setSR 6 (fun q : ColLoopSmall => q.1.zBrInv.getD q.2 []) ((b, i.val), s6) with ⟨x7, s7⟩
  obtain ⟨rfl, hv7, hrs7, hm7, hc7, hsr7_6, hsr7_o⟩ :=
    step_setSR (k := 6) (f := fun q : ColLoopSmall => q.1.zBrInv.getD q.2 []) hv6 (by unfold numSRegs; omega) hv_zBI
    |> fun h => by rw [e7] at h; exact h
  rcases e8 : setSR 7 (fun q : ColLoopSmall => q.1.inv1Add.getD q.2 []) ((b, i.val), s7) with ⟨x8, s8⟩
  obtain ⟨rfl, hv8, hrs8, hm8, hc8, hsr8_7, hsr8_o⟩ :=
    step_setSR (k := 7) (f := fun q : ColLoopSmall => q.1.inv1Add.getD q.2 []) hv7 (by unfold numSRegs; omega) hv_1A
    |> fun h => by rw [e8] at h; exact h
  -- Step 9: pointBranchRecurseFn → col 5 = truncSeries K (P.arg hs i).val
  rcases e9 : doAoS pointBranchRecurseFn ((b, i.val), s8) with ⟨x9, s9⟩
  obtain ⟨rfl, hv9, hm9, hc9, haos9⟩ := step_doAoS_59 aos59_pointBranchRecurse hv8 |> fun h => by rw [e9] at h; exact h
  let fPres := ctxPoly (Primary.projected D.val.val).1.presentation.p
    (fRemOfPres (Primary.projected D.val.val).1.presentation)
  set rHom := PowerSeries.C (nodalX (T.z T.o)) - M.γ.val ^ 2 * M.home
  have hrHom0 : PowerSeries.constantCoeff rHom = 0 := by
    dsimp only [rHom]
    rw [map_sub, PowerSeries.constantCoeff_C, map_mul, map_pow, M.γ_one, one_pow, one_mul,
      M.home_start hs.anchor, T.branch_anchor ε, sub_self]
  set uUnit := Units.mk0 (T.branch ε i) (hs.live i)
  have h1sub : (1 - uUnit.val) * (1 - T.branch ε i)⁻¹ = 1 := mul_inv_cancel₀ (hs.unit i)
  have h1add : (1 + uUnit.val) * (1 + T.branch ε i)⁻¹ = 1 := mul_inv_cancel₀ (hs.neg i)
  have hxAbs0 : PowerSeries.constantCoeff xAbs = nodalAbscissa uUnit.val (1 - T.branch ε i)⁻¹ := by
    dsimp only [xAbs, nodalAbscissa, uUnit]
    rw [map_add, P.hξ i, PowerSeries.constantCoeff_C, T.branch_anchor ε, sub_add_cancel, nodalX, div_eq_mul_inv, inv_pow]; rfl
  have hc0_8 : evalColSeries fLift ctx 0 K s8.2.1 = truncSeries K M.t := by
    rw [hrs8, hrs7, hrs6, hml5.2.2 0 (by unfold numSlots; omega) (by decide), hrs4,
      hoth3 0 (by unfold numSlots; omega) (by decide), hoth2 0 (by unfold numSlots; omega) (by decide), hrd1, hmTS]
  have hc1_8 : evalColSeries fLift ctx 1 K s8.2.1 = truncSeries K M.γ.val := by
    rw [hrs8, hrs7, hrs6, hml5.2.2 1 (by unfold numSlots; omega) (by decide), hrs4,
      hoth3 1 (by unfold numSlots; omega) (by decide), hrd2, hm1, hmGm]
  have hc2_8 : evalColSeries fLift ctx 2 K s8.2.1 = truncSeries K rHom := by
    rw [hrs8, hrs7, hrs6, hml5.2.2 2 (by unfold numSlots; omega) (by decide), hrs4, hrd3, hm2, hm1, hmRH]; rfl
  have hpb := pointBranchRecurseFn_agrees_and_unique hv8.1 hm M.ht M.γ_one hrHom0 uUnit h1sub h1add hxAbs0
    hc0_8 hc1_8 hc2_8 (by rw [hrs8, hrs7, hrs6, hc3_5]; rfl)
    (by rw [hsr8_o 5 (by unfold numSRegs; omega) (by decide), hsr7_o 5 (by unfold numSRegs; omega) (by decide),
         hsr6_5]; exact hzBr i)
    (by rw [hsr8_o 6 (by unfold numSRegs; omega) (by decide), hsr7_6]
        change evalElem fLift (b.zBrInv.getD i.val []) = (T.branch ε i)⁻¹
        exact hzBrInv i)
    (by rw [hsr8_7]; exact h1add_ev i)
  let hγu : IsUnit M.γ.val := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [M.γ_one]; exact isUnit_one)
  have hinv_eq : (hγu.unit⁻¹).val = M.γ⁻¹.val := by
    apply M.γ.isUnit.mul_left_cancel
    have h1 : M.γ.val * (hγu.unit⁻¹).val = 1 := by
      calc M.γ.val * (hγu.unit⁻¹).val = hγu.unit.val * (hγu.unit⁻¹).val := by rw [hγu.unit_spec]
        _ = 1 := Units.mul_inv hγu.unit
    rw [h1, Units.mul_inv]
  have hXtgt_eq : (hγu.unit⁻¹).val ^ 2 * (xAbs - rHom) = P.target hs i := by
    rw [hinv_eq]
    have hdiff : xAbs - rHom = P.ξ i + M.γ.val ^ 2 * M.home := by dsimp only [xAbs, rHom]; ring
    rw [hdiff, mul_add, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul, add_comm]
    rfl
  obtain ⟨U_ps, ⟨hU0, hUX, _, hcol5_U⟩, _⟩ := hpb
  have hUX' : IsSeriesX M.t U_ps (P.target hs i) := by
    rw [← hXtgt_eq]; exact hUX
  have hU_eq : U_ps = P.arg hs i :=
    (P.unique hs i).unique ⟨hU0, hUX'⟩ ⟨P.arg_start hs i, P.arg_X hs i⟩
  have hc5_9 : evalColSeries fLift ctx 5 K s9.2.1 = truncSeries K (P.arg hs i).val := by
    rw [show s9.2.1 = (pointBranchRecurseFn (s8.1, s8.2.1)).2 from congrArg Prod.snd haos9]
    exact hcol5_U.trans (congrArg (fun u : (PowerSeries (AdjoinRoot fPres))ˣ => truncSeries K u.val) hU_eq)
  have hc0_9 : evalColSeries fLift ctx 0 K s9.2.1 = truncSeries K M.t := by
    rw [show s9.2.1 = (pointBranchRecurseFn (s8.1, s8.2.1)).2 from congrArg Prod.snd haos9]
    exact (pointBranchRecurseFn_col0 hv8.1 hm).trans hc0_8
  -- Steps 10..12: setSR 2 zBrInv, seriesInv 6 5 15 2, thetaTrunc 7 0 5 6
  rcases e10 : setSR 2 (fun q : ColLoopSmall => q.1.zBrInv.getD q.2 []) ((b, i.val), s9) with ⟨x10, s10⟩
  obtain ⟨rfl, hv10, hrs10, hm10, hc10, hsr10_2, _⟩ :=
    step_setSR (k := 2) (f := fun q : ColLoopSmall => q.1.zBrInv.getD q.2 []) hv9 (by unfold numSRegs; omega) hv_zBI
    |> fun h => by rw [e10] at h; exact h
  rcases e11 : doAoS (seriesInvFn 6 5 15 2) ((b, i.val), s10) with ⟨x11, s11⟩
  obtain ⟨rfl, hv11, hm11, hc11, haos11⟩ := step_doAoS_59 (aos59_seriesInv 6 5 15 2) hv10 |> fun h => by rw [e11] at h; exact h
  obtain ⟨_, _, _, hval11, hne11⟩ := step_seriesInv hv10.1 haos11.symm
  have hc6_11 : evalColSeries fLift ctx 6 K s11.2.1 = truncSeries K (P.arg hs i)⁻¹.val := by
    rw [hval11, hrs10, hc5_9, hsr10_2, hzBrInv i]
    exact seriesInv_agrees_unit (P.arg hs i) (T.branch ε i)⁻¹
      (by rw [P.arg_start hs i]; exact mul_inv_cancel₀ (hs.live i))
  have hc5_11 : evalColSeries fLift ctx 5 K s11.2.1 = truncSeries K (P.arg hs i).val := by
    rw [hne11 5 (by unfold numSlots; omega) (by decide) (by decide), hrs10, hc5_9]
  have hc0_11 : evalColSeries fLift ctx 0 K s11.2.1 = truncSeries K M.t := by
    rw [hne11 0 (by unfold numSlots; omega) (by decide) (by decide), hrs10, hc0_9]
  rcases e12 : doAoS (thetaTruncFn 7 0 5 6) ((b, i.val), s11) with ⟨x12, s12⟩
  obtain ⟨rfl, hv12, hm12, hc12, haos12⟩ := step_doAoS_59 (aos59_thetaTrunc 7 0 5 6) hv11 |> fun h => by rw [e12] at h; exact h
  have hth12 := thetaTruncFn_agrees (dst := 7) (tSlot := 0) (uSlot := 5) (uInvSlot := 6) hv11.1 hm
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [← haos12] at hth12
  have hc7_12 : evalColSeries fLift ctx 7 K s12.2.1 = truncSeries K (P.single hs i).val := by
    rw [hth12.2.2.2.2, hc0_11, hc5_11, hc6_11]
    exact (thetaTruncFast_eq M.ht (P.arg hs i)).trans (congrArg (truncSeries K) (P.single_eq hs i).symm)
  have hc5_12 : evalColSeries fLift ctx 5 K s12.2.1 = truncSeries K (P.arg hs i).val := by
    rw [hth12.2.2.2.1 5 (by unfold numSlots; omega) (by decide) (Or.inl (by decide)), hc5_11]
  have hc6_12 : evalColSeries fLift ctx 6 K s12.2.1 = truncSeries K (P.arg hs i)⁻¹.val := by
    rw [hth12.2.2.2.1 6 (by unfold numSlots; omega) (by decide) (Or.inl (by decide)), hc6_11]
  have hcap12 : ctrlMemCap s12.1 = ctrlMemCap st.1 := by
    rw [hc12, hc11, hc10, hc9, hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1]
  have hmem12 : s12.2.2 = st.2.2 := by
    rw [hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
  -- Steps 13..19: store U, U⁻¹, load bwSt → 1, comp U ∘ St → bwRevU, comp Ax ∘ St → bwRevAx
  rcases e13 : storeColToMemFn 5 (fun q : ColLoopSmall => bwU q.2) ((b, i.val), s12) with ⟨x13, s13⟩
  obtain ⟨rfl, hv13, hrs13, hc13, hmem13, hpres13⟩ :=
    step_storeCol (x := (b, i.val)) (col := 5) (slotFn := fun q : ColLoopSmall => bwU q.2) hv12 hu_b (by rw [hcap12]; exact hu_c)
    |> fun h => by rw [e13] at h; exact h
  rcases e14 : storeColToMemFn 6 (fun q : ColLoopSmall => bwUInv q.1.s q.2) ((b, i.val), s13) with ⟨x14, s14⟩
  obtain ⟨rfl, hv14, hrs14, hc14, hmem14, hpres14⟩ :=
    step_storeCol (x := (b, i.val)) (col := 6) (slotFn := fun q : ColLoopSmall => bwUInv q.1.s q.2) hv13 hui_b
      (by rw [hc13, hcap12]; exact hui_c) |> fun h => by rw [e14] at h; exact h
  rcases e15 : loadMemToColFn 1 (fun _ : ColLoopSmall => bwSt) ((b, i.val), s14) with ⟨x15, s15⟩
  obtain ⟨rfl, hv15, hm15, hc15, hrd15, hoth15⟩ :=
    step_loadCol (x := (b, i.val)) (col := 1) (slotFn := fun _ : ColLoopSmall => bwSt) hv14 (by unfold numSlots; omega) hst_b
      (by rw [hc14, hc13, hcap12]; exact hst_c) |> fun h => by rw [e15] at h; exact h
  have hi_lt_bs : i.val < b.s := i.isLt
  have hc1_15 : evalColSeries fLift ctx 1 K s15.2.1 = S_tr := by
    rw [hrd15, hpres14 bwSt (by dsimp only; unfold bwSt bwUInv; omega) hst_b,
      hpres13 bwSt (by dsimp only; unfold bwSt bwU; omega) hst_b, hmem12, hmSt]
  rcases e16 : doAoS (seriesCompFn 2 5 1 11 12) ((b, i.val), s15) with ⟨x16, s16⟩
  obtain ⟨rfl, hv16, hm16, hc16, haos16⟩ := step_doAoS_59 (aos59_seriesComp 2 5 1 11 12) hv15 |> fun h => by rw [e16] at h; exact h
  obtain ⟨_, _, _, hval16, hne16⟩ := step_seriesComp hv15.1 haos16.symm
  have hc2_16 : evalColSeries fLift ctx 2 K s16.2.1 = seriesComp (truncSeries K (P.arg hs i).val) S_tr := by
    rw [hval16, hoth15 5 (by unfold numSlots; omega) (by decide), hrs14, hrs13, hc5_12, hc1_15]; rfl
  rcases e17 : storeColToMemFn 2 (fun q : ColLoopSmall => bwRevU q.1.s q.2) ((b, i.val), s16) with ⟨x17, s17⟩
  obtain ⟨rfl, hv17, hrs17, hc17, hmem17, hpres17⟩ :=
    step_storeCol (x := (b, i.val)) (col := 2) (slotFn := fun q : ColLoopSmall => bwRevU q.1.s q.2) hv16 hru_b
      (by rw [hc16, hc15, hc14, hc13, hcap12]; exact hru_c) |> fun h => by rw [e17] at h; exact h
  rcases e18 : doAoS (seriesCompFn 2 7 1 11 12) ((b, i.val), s17) with ⟨x18, s18⟩
  obtain ⟨rfl, hv18, hm18, hc18, haos18⟩ := step_doAoS_59 (aos59_seriesComp 2 7 1 11 12) hv17 |> fun h => by rw [e18] at h; exact h
  obtain ⟨_, _, _, hval18, _⟩ := step_seriesComp hv17.1 haos18.symm
  have hc2_18 : evalColSeries fLift ctx 2 K s18.2.1 = seriesComp (truncSeries K (P.single hs i).val) S_tr := by
    rw [hval18, hrs17, hne16 7 (by unfold numSlots; omega) (by decide) (by decide) (by decide),
      hoth15 7 (by unfold numSlots; omega) (by decide), hrs14, hrs13, hc7_12,
      hne16 1 (by unfold numSlots; omega) (by decide) (by decide) (by decide), hc1_15]; rfl
  rcases e19 : storeColToMemFn 2 (fun q : ColLoopSmall => bwRevAx q.1.s q.2) ((b, i.val), s18) with ⟨x19, s19⟩
  obtain ⟨rfl, hv19, _, hc19, hmem19, hpres19⟩ :=
    step_storeCol (x := (b, i.val)) (col := 2) (slotFn := fun q : ColLoopSmall => bwRevAx q.1.s q.2) hv18 hra_b
      (by rw [hc18, hc17, hc16, hc15, hc14, hc13, hcap12]; exact hra_c) |> fun h => by rw [e19] at h; exact h
  have hres : res = ((b, i.val), s19) := by
    dsimp only [res, colPointPartFn]
    simp only [runMemSteps_cons, runMemSteps_nil]
    rw [e1, e2, e3]
    change storeColToMemFn 2 (fun q : ColLoopSmall => bwRevAx q.1.s q.2)
      (doAoS (seriesCompFn 2 7 1 11 12)
        (storeColToMemFn 2 (fun q : ColLoopSmall => bwRevU q.1.s q.2)
          (doAoS (seriesCompFn 2 5 1 11 12)
            (loadMemToColFn 1 (fun _ : ColLoopSmall => bwSt)
              (storeColToMemFn 6 (fun q : ColLoopSmall => bwUInv q.1.s q.2)
                (storeColToMemFn 5 (fun q : ColLoopSmall => bwU q.2)
                  (doAoS (thetaTruncFn 7 0 5 6)
                    (doAoS (seriesInvFn 6 5 15 2)
                      (setSR 2 (fun q : ColLoopSmall => q.1.zBrInv.getD q.2 [])
                        (doAoS pointBranchRecurseFn
                          (setSR 7 (fun q : ColLoopSmall => q.1.inv1Add.getD q.2 [])
                            (setSR 6 (fun q : ColLoopSmall => q.1.zBrInv.getD q.2 [])
                              (setSR 5 (fun q : ColLoopSmall => q.1.zBr.getD q.2 [])
                                (doAoS (makeLinearFn 3 2 3)
                                  (setXAbs ((b, i.val), s3)))))))))))))))) = _
    rw [e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19]
  rw [hres]
  have hne_u_ui : bwU i.val ≠ bwUInv b.s i.val := by unfold bwU bwUInv; omega
  have hne_u_ru : bwU i.val ≠ bwRevU b.s i.val := by unfold bwU bwRevU; omega
  have hne_u_ra : bwU i.val ≠ bwRevAx b.s i.val := by unfold bwU bwRevAx; omega
  have hne_ui_ru : bwUInv b.s i.val ≠ bwRevU b.s i.val := by unfold bwUInv bwRevU; omega
  have hne_ui_ra : bwUInv b.s i.val ≠ bwRevAx b.s i.val := by unfold bwUInv bwRevAx; omega
  have hne_ru_ra : bwRevU b.s i.val ≠ bwRevAx b.s i.val := by unfold bwRevU bwRevAx; omega
  refine ⟨rfl, hv19, by rw [hc19, hc18, hc17, hc16, hc15, hc14, hc13, hcap12],
    by rw [hpres19 _ hne_u_ra hu_b, hm18, hpres17 _ hne_u_ru hu_b, hm16, hm15, hpres14 _ hne_u_ui hu_b, hmem13, hc5_12],
    by rw [hpres19 _ hne_ui_ra hui_b, hm18, hpres17 _ hne_ui_ru hui_b, hm16, hm15, hmem14, hrs13, hc6_12],
    by rw [hpres19 _ hne_ru_ra hru_b, hm18, hmem17, hc2_16],
    by rw [hmem19, hc2_18],
    fun sl hsl h1 h2 h3 h4 => by
      have hsb := (slot_mul_le_work hsl).trans hMlen
      rw [hpres19 sl h4 hsb, hm18, hpres17 sl h3 hsb, hm16, hm15, hpres14 sl h2 hsb, hpres13 sl h1 hsb, hmem12]⟩

/-- `quadHenselFn` preserves column `3`. -/
lemma quadHenselFn_col3 {ctx : RingCtx} {K B : ℕ} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs) :
    evalColSeries (ctxPoly ctx.1 ctx.2) ctx 3 K (quadHenselFn (c, rs)).2 =
      evalColSeries (ctxPoly ctx.1 ctx.2) ctx 3 K rs := by
  have hstep3 : ∀ (c0 : Ctrl) (rs0 : List Row), ValidState ctx (K + 1) B c0 rs0 →
      evalColSeries (ctxPoly ctx.1 ctx.2) ctx 3 K (quadHenselStepFn (c0, rs0)).2 =
        evalColSeries (ctxPoly ctx.1 ctx.2) ctx 3 K rs0 := fun c0 rs0 hv0 => by
    unfold quadHenselStepFn; dsimp only [Function.comp_apply]
    rcases e1 : seriesMulFn 10 2 2 15 (c0, rs0) with ⟨c1, rs1⟩
    obtain ⟨hv1, _, _, _, hne1⟩ := step_seriesMul hv0 e1
    rcases e2 : seriesMulFn 11 0 2 15 (c1, rs1) with ⟨c2, rs2⟩
    obtain ⟨hv2, _, _, _, hne2⟩ := step_seriesMul hv1 e2
    rcases e3 : runScanFn 3 12 10 11 (c2, rs2) with ⟨c3, rs3⟩
    obtain ⟨hv3, _, _, hne3⟩ := step_runScan_pure hv2 e3 (by omega) (by omega)
    rcases e4 : runScanFn 4 12 12 1 (c3, rs3) with ⟨c4, rs4⟩
    obtain ⟨hv4, _, _, hne4⟩ := step_runScan_pure hv3 e4 (by omega) (by omega)
    rcases e5 : runScanFn 10 12 3 0 (c4, rs4) with ⟨c5, rs5⟩
    have hrs5 : rs5 = rs4 := by
      have h := runScanFn_rows_eq (op := 10) (a := 12) (b := 3) (c := 0) (Or.inl rfl) c4 rs4
      rwa [e5] at h
    have hv5 : ValidState ctx (K + 1) B c5 rs5 := validPres_of_eq (ValidPres.runScan 10 12 3 0) hv4 e5
    set c6 := quadHenselCtrlFn c5
    have hv6 : ValidState ctx (K + 1) B c6 rs5 := validPres_quadHenselCtrl ctx (K + 1) B c5 rs5 hv5
    rcases e7 : runScanFn 12 2 3 3 (c6, rs5) with ⟨c7, rs7⟩
    obtain ⟨_, _, _, hne7⟩ := step_runScan_pure hv6 e7 (by omega) (by omega)
    rw [hne7 3 (by unfold numSlots; omega) (by decide), hrs5,
      hne4 3 (by unfold numSlots; omega) (by decide),
      hne3 3 (by unfold numSlots; omega) (by decide),
      hne2 3 (by unfold numSlots; omega) (by decide) (by decide),
      hne1 3 (by unfold numSlots; omega) (by decide) (by decide)]
  unfold quadHenselFn forReg1UpFn; dsimp only [Function.comp_apply]
  rcases e0 : runScanFn 2 2 4 0 (c, rs) with ⟨c0, rs0⟩
  obtain ⟨hv0, _, _, hne0⟩ := step_runScan_pure hv e0 (by omega) (by omega)
  let step : Ctrl × List Row → Ctrl × List Row := fun s =>
    let s' := quadHenselStepFn s; (incIRegFn 3 s'.1, s'.2)
  have hinv : ∀ n, ValidState ctx (K + 1) B (step^[n] (oneIRegFn 3 c0, rs0)).1 (step^[n] (oneIRegFn 3 c0, rs0)).2 ∧
      evalColSeries (ctxPoly ctx.1 ctx.2) ctx 3 K (step^[n] (oneIRegFn 3 c0, rs0)).2 =
        evalColSeries (ctxPoly ctx.1 ctx.2) ctx 3 K rs0 := by
    intro n; induction n with
    | zero => exact ⟨⟨validCtrl_oneIRegFn hv0.1 (by decide), hv0.2⟩, rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases hprev : step^[n] (oneIRegFn 3 c0, rs0) with ⟨cn, rsn⟩
      rw [hprev] at ih
      have hvn1 := validPres_quadHenselStep ctx (K + 1) B cn rsn ih.1
      have hs3 := hstep3 cn rsn ih.1
      dsimp only [step]
      rcases hqh : quadHenselStepFn (cn, rsn) with ⟨c', rs'⟩
      rw [hqh] at hvn1 hs3
      exact ⟨⟨validCtrl_incIRegFn hvn1.1 (by decide), hvn1.2⟩, hs3.trans ih.2⟩
  exact (hinv (getIReg c0 4 - 1)).2.trans (hne0 3 (by unfold numSlots; omega) (by decide))

set_option maxHeartbeats 3000000 in
/-- Exact algebraic agreement of `colWeightPartFn` for any off-anchor column `i : Fin b.s` (`0 < i.val`):
multiplies `bwWeight` by `truncSeries K (Project.basis T.y₀ T.Y i (ε i))`, preserving all other slots. -/
theorem colWeightPartFn_agrees (D : BigInput) (εIdx : ℕ)
    {z₂ : Fin 2 → (Primary.projected D.val.val).1.K} (hz₂ : Chart.Seeds z₂ 0)
    {K B Mlen : ℕ} {st : MemState}
    (i : Fin (sphereCols (aComp (ECIdentity.Rate.bits D.val.val.q))
      (dComp (ECIdentity.Rate.bits D.val.val.q)) (gComp (ECIdentity.Rate.bits D.val.val.q))))
    (hi0 : 0 < i.val) (hK : 0 < K)
    (hv : ValidMemState ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) (K + 1) B Mlen st)
    (hMlen : branchWorkSlots (mkBranchScalarInput D εIdx).s * (K + 1) ≤ Mlen)
    (hCap : branchWorkSlots (mkBranchScalarInput D εIdx).s * (K + 1) ≤ ctrlMemCap st.1)
    (hmPa : memSeriesTrunc ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) K bwPa st.2.2 =
      truncSeries K (bigSphereFamily D hz₂ |>.path (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx)).a)
    (hmPr : memSeriesTrunc ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) K bwPr st.2.2 =
      truncSeries K (bigSphereFamily D hz₂ |>.path (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx)).r)
    (hmPs : memSeriesTrunc ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) K bwPs st.2.2 =
      truncSeries K (bigSphereFamily D hz₂ |>.path (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx)).s) :
    let b := mkBranchScalarInput D εIdx
    let ctx : RingCtx := (b.p, b.fRem)
    let T := bigSphereFamily D hz₂
    let ε := decodeEpsFn b.s εIdx
    let res := colWeightPartFn ((b, i.val), st)
    res.1 = (b, i.val) ∧
    ValidMemState ctx (K + 1) B Mlen res.2 ∧
    ctrlMemCap res.2.1 = ctrlMemCap st.1 ∧
    memSeriesTrunc ctx K bwWeight res.2.2.2 =
      seriesMul (memSeriesTrunc ctx K bwWeight st.2.2)
        (truncSeries (R := AdjoinRoot (ctxPoly (Primary.projected D.val.val).1.presentation.p
          (fRemOfPres (Primary.projected D.val.val).1.presentation))) K (Project.basis T.y₀ T.Y i (ε i))) ∧
    (∀ sl < branchWorkSlots b.s, sl ≠ bwWeight →
      memSeriesTrunc ctx K sl res.2.2.2 = memSeriesTrunc ctx K sl st.2.2) := by
  intro b ctx T ε res
  let V := (Primary.projected D.val.val).1
  let fLift := ctxPoly ctx.1 ctx.2
  let fPres := ctxPoly V.presentation.p (fRemOfPres V.presentation)
  let P := T.path ε
  obtain ⟨hctx, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hv_xDL, hv_yDL, hv_x0L, _, _, _, _, hv_oTL, hv_oFL, hv_uTL, hv_uFL, _, _⟩ :=
    mkBranchScalarInput_valid D εIdx
  obtain ⟨_, _, _, _, _, _, _, _, _, _, heps, hxDst, hyDst, hx0, _, _, _, _, hoT_ev, hoF_ev, hu0T_ev, hu0F_ev⟩ :=
    mkBranchScalarInput_eval D εIdx hz₂
  have hM : 0 < ctx.1 := hctx.1
  have ho0 : T.o.val = 0 := rfl
  have hine : i ≠ T.o := fun h => by have := congrArg Fin.val h; rw [ho0] at this; omega
  have hpa_b := (slot_mul_le_work (bw_lt_work bwPa (by decide))).trans hMlen
  have hpr_b := (slot_mul_le_work (bw_lt_work bwPr (by decide))).trans hMlen
  have hps_b := (slot_mul_le_work (bw_lt_work bwPs (by decide))).trans hMlen
  have hwt_b := (slot_mul_le_work (bw_lt_work bwWeight (by decide))).trans hMlen
  have hpa_c := (slot_mul_le_work (bw_lt_work bwPa (by decide))).trans hCap
  have hpr_c := (slot_mul_le_work (bw_lt_work bwPr (by decide))).trans hCap
  have hps_c := (slot_mul_le_work (bw_lt_work bwPs (by decide))).trans hCap
  have hwt_c := (slot_mul_le_work (bw_lt_work bwWeight (by decide))).trans hCap
  have hv_list : ∀ (xs : List RingElem), xs.length = b.s → (∀ e ∈ xs, ValidElem ctx e) →
      ValidElem ctx (xs.getD i.val []) := fun xs hlen hall => by
    have hi : i.val < xs.length := by rw [hlen]; exact i.isLt
    rw [List.getD_eq_getElem _ _ hi]
    exact hall _ (List.getElem_mem hi)
  have hv_x0 := hv_list b.x0 (mkBranchScalarInput_x0_len D εIdx) hv_x0L
  have hv_xD := hv_list b.xDst (mkBranchScalarInput_xDst_len D εIdx) hv_xDL
  have hv_yD := hv_list b.yDst (mkBranchScalarInput_yDst_len D εIdx) hv_yDL
  have hv_oT := hv_list b.ordT (mkBranchScalarInput_ordT_len D εIdx) hv_oTL
  have hv_oF := hv_list b.ordF (mkBranchScalarInput_ordF_len D εIdx) hv_oFL
  have hv_uT := hv_list b.ordU0T (mkBranchScalarInput_ordU0T_len D εIdx) hv_uTL
  have hv_uF := hv_list b.ordU0F (mkBranchScalarInput_ordU0F_len D εIdx) hv_uFL
  -- Key algebraic facts about the quadratic roots `T.Y i true` and `T.Y i false`:
  have hTL_eq : (T.L i : PowerSeries _) = P.r * P.ξ i + P.a := by
    unfold Family.Data.L
    split_ifs with h
    · exact absurd h hine
    · rw [Polynomial.coe_add, Polynomial.coe_mul, Family.lin_series, Family.lin_series, Family.lin_series]; rfl
  have hTN_eq : (T.N i : PowerSeries _) = P.ξ i ^ 3 + P.s * P.ξ i ^ 2 := by
    unfold Family.Data.N
    split_ifs with h
    · exact absurd h hine
    · rw [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_pow, Family.lin_series, Family.lin_series]; rfl
  have hL0_eq : PowerSeries.constantCoeff (T.L i : PowerSeries _) =
      Chart.r₀ (T.z T.o) * T.x₀ i + Chart.a₀ (T.z T.o) := by
    rw [hTL_eq, map_add, map_mul, P.hr, P.ha, T.branch_anchor ε]
    change Chart.r₀ (T.z T.o) * PowerSeries.constantCoeff (ECSolve.Chart.line (T.x₀ i) (T.x i)) + Chart.a₀ (T.z T.o) = _
    rw [ECSolve.Chart.line_at_zero]
  set oT := PowerSeries.constantCoeff (T.Y i true)
  set oF := PowerSeries.constantCoeff (T.Y i false)
  have hoT_ne_oF : oT - oF ≠ 0 := by
    have hu := PowerSeries.isUnit_iff_constantCoeff.mp (T.unit_Y i)
    rw [map_sub] at hu
    exact hu.ne_zero
  have hoF_ne_oT : oF - oT ≠ 0 := fun h => hoT_ne_oF (by linear_combination -h)
  have hsum_roots : oT + oF + PowerSeries.constantCoeff (T.L i : PowerSeries _) = 0 := by
    have hdiff : (T.Y i true - T.Y i false) * (T.Y i true + T.Y i false + (T.L i : PowerSeries _)) = 0 := by
      have h1 := T.branch_equation i true
      have h2 := T.branch_equation i false
      linear_combination h1 - h2
    have h0 := congrArg PowerSeries.constantCoeff hdiff
    rw [map_mul, map_sub, map_add, map_add, map_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left hoT_ne_oF
  have h2oT_ne : 2 * oT + (Chart.r₀ (T.z T.o) * T.x₀ i + Chart.a₀ (T.z T.o)) ≠ 0 := by
    rw [← hL0_eq]
    have : 2 * oT + PowerSeries.constantCoeff (T.L i : PowerSeries _) = oT - oF := by
      linear_combination hsum_roots
    rw [this]; exact hoT_ne_oF
  have h2oF_ne : 2 * oF + (Chart.r₀ (T.z T.o) * T.x₀ i + Chart.a₀ (T.z T.o)) ≠ 0 := by
    rw [← hL0_eq]
    have : 2 * oF + PowerSeries.constantCoeff (T.L i : PowerSeries _) = oF - oT := by
      linear_combination hsum_roots
    rw [this]; exact hoF_ne_oT
  -- Steps 1..12: load bwPa, bwPr, bwPs; build P.ξ i (col 6), T.L i (col 0), T.N i (col 1)
  rcases e1 : loadMemToColFn 3 (fun _ : ColLoopSmall => bwPa) ((b, i.val), st) with ⟨x1, s1⟩
  obtain ⟨rfl, hv1, hm1, hc1, hrd1, _⟩ :=
    step_loadCol (col := 3) (slotFn := fun _ : ColLoopSmall => bwPa) hv (by unfold numSlots; omega) hpa_b hpa_c
    |> fun h => by rw [e1] at h; exact h
  rcases e2 : loadMemToColFn 4 (fun _ : ColLoopSmall => bwPr) ((b, i.val), s1) with ⟨x2, s2⟩
  obtain ⟨rfl, hv2, hm2, hc2, hrd2, hoth2⟩ :=
    step_loadCol (col := 4) (slotFn := fun _ : ColLoopSmall => bwPr) hv1 (by unfold numSlots; omega) hpr_b
      (by rw [hc1]; exact hpr_c) |> fun h => by rw [e2] at h; exact h
  rcases e3 : loadMemToColFn 5 (fun _ : ColLoopSmall => bwPs) ((b, i.val), s2) with ⟨x3, s3⟩
  obtain ⟨rfl, hv3, hm3, hc3, hrd3, hoth3⟩ :=
    step_loadCol (col := 5) (slotFn := fun _ : ColLoopSmall => bwPs) hv2 (by unfold numSlots; omega) hps_b
      (by rw [hc2, hc1]; exact hps_c) |> fun h => by rw [e3] at h; exact h
  rcases e4 : setSR 2 (fun q : ColLoopSmall => q.1.x0.getD q.2 []) ((b, i.val), s3) with ⟨x4, s4⟩
  obtain ⟨rfl, hv4, hrs4, hm4, hc4, hsr4_2, _⟩ :=
    step_setSR (k := 2) (f := fun q : ColLoopSmall => q.1.x0.getD q.2 []) hv3 (by unfold numSRegs; omega) hv_x0
    |> fun h => by rw [e4] at h; exact h
  rcases e5 : setSR 3 (fun q : ColLoopSmall => q.1.xDst.getD q.2 []) ((b, i.val), s4) with ⟨x5, s5⟩
  obtain ⟨rfl, hv5, hrs5, hm5, hc5, hsr5_3, hsr5_o⟩ :=
    step_setSR (k := 3) (f := fun q : ColLoopSmall => q.1.xDst.getD q.2 []) hv4 (by unfold numSRegs; omega) hv_xD
    |> fun h => by rw [e5] at h; exact h
  rcases e6 : doAoS (makeLinearFn 6 2 3) ((b, i.val), s5) with ⟨x6, s6⟩
  obtain ⟨rfl, hv6, hm6, hc6, haos6⟩ := step_doAoS_59 (aos59_makeLinear 6 2 3) hv5 |> fun h => by rw [e6] at h; exact h
  have hml6 := makeLinearFn_agrees (dst := 6) (c0Reg := 2) (c1Reg := 3) hv5.1 (by unfold numSlots; omega) hK
  rw [← haos6] at hml6
  have hc6_6 : evalColSeries fLift ctx 6 K s6.2.1 = truncSeries K (P.ξ i) := by
    rw [hml6.2.1, hsr5_o 2 (by unfold numSRegs; omega) (by decide), hsr4_2, hsr5_3, hx0 i, hxDst i]
    have hline := line_eq_C_add_C_mul_X (T.x₀ i) (T.x i)
    exact congrArg (truncSeries K) hline.symm
  have hc3_6 : evalColSeries fLift ctx 3 K s6.2.1 = truncSeries K P.a := by
    rw [hml6.2.2 3 (by unfold numSlots; omega) (by decide), hrs5, hrs4,
      hoth3 3 (by unfold numSlots; omega) (by decide), hoth2 3 (by unfold numSlots; omega) (by decide), hrd1, hmPa]
  have hc4_6 : evalColSeries fLift ctx 4 K s6.2.1 = truncSeries K P.r := by
    rw [hml6.2.2 4 (by unfold numSlots; omega) (by decide), hrs5, hrs4,
      hoth3 4 (by unfold numSlots; omega) (by decide), hrd2, hm1, hmPr]
  have hc5_6 : evalColSeries fLift ctx 5 K s6.2.1 = truncSeries K P.s := by
    rw [hml6.2.2 5 (by unfold numSlots; omega) (by decide), hrs5, hrs4, hrd3, hm2, hm1, hmPs]
  rcases e7 : doAoS (seriesMulFn 7 4 6 15) ((b, i.val), s6) with ⟨x7, s7⟩
  obtain ⟨rfl, hv7, hm7, hc7, haos7⟩ := step_doAoS_59 (aos59_seriesMul 7 4 6 15) hv6 |> fun h => by rw [e7] at h; exact h
  obtain ⟨_, _, _, hval7, hne7⟩ := step_seriesMul hv6.1 haos7.symm
  have hc7_7 : evalColSeries fLift ctx 7 K s7.2.1 = truncSeries K (P.r * P.ξ i) := by
    rw [hval7, hc4_6, hc6_6]
    exact seriesMul_agrees P.r (P.ξ i)
  rcases e8 : doAoS (runScanFn 3 0 7 3) ((b, i.val), s7) with ⟨x8, s8⟩
  obtain ⟨rfl, hv8, hm8, hc8, haos8⟩ := step_doAoS_59 (aos59_runScan 3 0 7 3) hv7 |> fun h => by rw [e8] at h; exact h
  obtain ⟨_, _, _, hne8⟩ := step_runScan_pure hv7.1 haos8.symm (by omega) (by omega)
  have hc0_8 : evalColSeries fLift ctx 0 K s8.2.1 = truncSeries K (T.L i : PowerSeries (AdjoinRoot fPres)) := by
    have h := evalColSeries_runScan_add hv7.1 (a := 0) (b := 7) (c := 3) (by unfold numSlots; omega)
    rw [haos8.symm] at h
    rw [h, hc7_7, hne7 3 (by unfold numSlots; omega) (by decide) (by decide), hc3_6]
    exact (seriesAdd_agrees (P.r * P.ξ i) P.a).trans (congrArg (truncSeries K) hTL_eq.symm)
  rcases e9 : doAoS (seriesMulFn 7 6 6 15) ((b, i.val), s8) with ⟨x9, s9⟩
  obtain ⟨rfl, hv9, hm9, hc9, haos9⟩ := step_doAoS_59 (aos59_seriesMul 7 6 6 15) hv8 |> fun h => by rw [e9] at h; exact h
  obtain ⟨_, _, _, hval9, hne9⟩ := step_seriesMul hv8.1 haos9.symm
  have hc6_8 : evalColSeries fLift ctx 6 K s8.2.1 = truncSeries K (P.ξ i) := by
    rw [hne8 6 (by unfold numSlots; omega) (by decide), hne7 6 (by unfold numSlots; omega) (by decide) (by decide), hc6_6]
  have hc7_9 : evalColSeries fLift ctx 7 K s9.2.1 = truncSeries K (P.ξ i ^ 2) := by
    rw [hval9, hc6_8]
    exact (seriesMul_agrees (P.ξ i) (P.ξ i)).trans (congrArg (truncSeries K) (sq (P.ξ i)).symm)
  rcases e10 : doAoS (seriesMulFn 8 7 6 15) ((b, i.val), s9) with ⟨x10, s10⟩
  obtain ⟨rfl, hv10, hm10, hc10, haos10⟩ := step_doAoS_59 (aos59_seriesMul 8 7 6 15) hv9 |> fun h => by rw [e10] at h; exact h
  obtain ⟨_, _, _, hval10, hne10⟩ := step_seriesMul hv9.1 haos10.symm
  have hc8_10 : evalColSeries fLift ctx 8 K s10.2.1 = truncSeries K (P.ξ i ^ 3) := by
    rw [hval10, hc7_9, hne9 6 (by unfold numSlots; omega) (by decide) (by decide), hc6_8]
    exact (seriesMul_agrees (P.ξ i ^ 2) (P.ξ i)).trans (congrArg (truncSeries K) (pow_succ (P.ξ i) 2).symm)
  rcases e11 : doAoS (seriesMulFn 9 5 7 15) ((b, i.val), s10) with ⟨x11, s11⟩
  obtain ⟨rfl, hv11, hm11, hc11, haos11⟩ := step_doAoS_59 (aos59_seriesMul 9 5 7 15) hv10 |> fun h => by rw [e11] at h; exact h
  obtain ⟨_, _, _, hval11, hne11⟩ := step_seriesMul hv10.1 haos11.symm
  have hc9_11 : evalColSeries fLift ctx 9 K s11.2.1 = truncSeries K (P.s * P.ξ i ^ 2) := by
    rw [hval11,
      hne10 5 (by unfold numSlots; omega) (by decide) (by decide),
      hne9 5 (by unfold numSlots; omega) (by decide) (by decide),
      hne8 5 (by unfold numSlots; omega) (by decide),
      hne7 5 (by unfold numSlots; omega) (by decide) (by decide), hc5_6,
      hne10 7 (by unfold numSlots; omega) (by decide) (by decide), hc7_9]
    exact seriesMul_agrees P.s (P.ξ i ^ 2)
  rcases e12 : doAoS (runScanFn 3 1 8 9) ((b, i.val), s11) with ⟨x12, s12⟩
  obtain ⟨rfl, hv12, hm12, hc12, haos12⟩ := step_doAoS_59 (aos59_runScan 3 1 8 9) hv11 |> fun h => by rw [e12] at h; exact h
  obtain ⟨_, _, _, hne12⟩ := step_runScan_pure hv11.1 haos12.symm (by omega) (by omega)
  have hc1_12 : evalColSeries fLift ctx 1 K s12.2.1 = truncSeries K (T.N i : PowerSeries (AdjoinRoot fPres)) := by
    have h := evalColSeries_runScan_add hv11.1 (a := 1) (b := 8) (c := 9) (by unfold numSlots; omega)
    rw [haos12.symm] at h
    rw [h, hne11 8 (by unfold numSlots; omega) (by decide) (by decide), hc8_10, hc9_11]
    exact (seriesAdd_agrees (P.ξ i ^ 3) (P.s * P.ξ i ^ 2)).trans (congrArg (truncSeries K) hTN_eq.symm)
  have hc0_12 : evalColSeries fLift ctx 0 K s12.2.1 = truncSeries K (T.L i : PowerSeries (AdjoinRoot fPres)) := by
    rw [hne12 0 (by unfold numSlots; omega) (by decide),
      hne11 0 (by unfold numSlots; omega) (by decide) (by decide),
      hne10 0 (by unfold numSlots; omega) (by decide) (by decide),
      hne9 0 (by unfold numSlots; omega) (by decide) (by decide), hc0_8]
  -- Steps 13..16: quadHensel for true branch → col 3 = T.Y i true
  rcases e13 : setSR 4 (fun q : ColLoopSmall => q.1.ordT.getD q.2 []) ((b, i.val), s12) with ⟨x13, s13⟩
  obtain ⟨rfl, hv13, hrs13, hm13, hc13, hsr13_4, _⟩ :=
    step_setSR (k := 4) (f := fun q : ColLoopSmall => q.1.ordT.getD q.2 []) hv12 (by unfold numSRegs; omega) hv_oT
    |> fun h => by rw [e13] at h; exact h
  rcases e14 : setSR 5 (fun q : ColLoopSmall => q.1.ordU0T.getD q.2 []) ((b, i.val), s13) with ⟨x14, s14⟩
  obtain ⟨rfl, hv14, hrs14, hm14, hc14, hsr14_5, hsr14_o⟩ :=
    step_setSR (k := 5) (f := fun q : ColLoopSmall => q.1.ordU0T.getD q.2 []) hv13 (by unfold numSRegs; omega) hv_uT
    |> fun h => by rw [e14] at h; exact h
  rcases e15 : doAoS quadHenselFn ((b, i.val), s14) with ⟨x15, s15⟩
  obtain ⟨rfl, hv15, hm15, hc15, haos15⟩ := step_doAoS_59 aos59_quadHensel hv14 |> fun h => by rw [e15] at h; exact h
  have hqh15 := quadHenselFn_agrees hv14.1
  rw [← haos15] at hqh15
  have hc2_15 : evalColSeries fLift ctx 2 K s15.2.1 = truncSeries K (T.Y i true) := by
    rw [hqh15.2.2.2, hrs14, hrs13, hc0_12, hc1_12,
      hsr14_o 4 (by unfold numSRegs; omega) (by decide), hsr13_4, hsr14_5, hoT_ev i, hu0T_ev i]
    exact quadHensel_eq rfl (T.branch_equation i true)
      (by change (2 * oT + PowerSeries.constantCoeff (T.L i : PowerSeries _)) *
            (2 * oT + (Chart.r₀ (T.z T.o) * T.x₀ i + Chart.a₀ (T.z T.o)))⁻¹ = 1
          rw [hL0_eq]; exact mul_inv_cancel₀ h2oT_ne)
  rcases e16 : doAoS (runScanFn 1 3 2 0) ((b, i.val), s15) with ⟨x16, s16⟩
  obtain ⟨rfl, hv16, hm16, hc16, haos16⟩ := step_doAoS_59 (aos59_runScan 1 3 2 0) hv15 |> fun h => by rw [e16] at h; exact h
  obtain ⟨_, _, _, hne16⟩ := step_runScan_pure hv15.1 haos16.symm (by omega) (by omega)
  have hc3_16 : evalColSeries fLift ctx 3 K s16.2.1 = truncSeries K (T.Y i true) := by
    have h := evalColSeries_runScan_copy hv15.1 (a := 3) (b := 2) (c := 0) (by unfold numSlots; omega)
    rw [haos16.symm] at h; rw [h, hc2_15]
  have hc0_16 : evalColSeries fLift ctx 0 K s16.2.1 = truncSeries K (T.L i : PowerSeries (AdjoinRoot fPres)) := by
    rw [hne16 0 (by unfold numSlots; omega) (by decide), hqh15.2.1, hrs14, hrs13, hc0_12]
  have hc1_16 : evalColSeries fLift ctx 1 K s16.2.1 = truncSeries K (T.N i : PowerSeries (AdjoinRoot fPres)) := by
    rw [hne16 1 (by unfold numSlots; omega) (by decide), hqh15.2.2.1, hrs14, hrs13, hc1_12]
  -- Steps 17..20: quadHensel for false branch → col 4 = T.Y i false (preserving col 3)
  rcases e17 : setSR 4 (fun q : ColLoopSmall => q.1.ordF.getD q.2 []) ((b, i.val), s16) with ⟨x17, s17⟩
  obtain ⟨rfl, hv17, hrs17, hm17, hc17, hsr17_4, _⟩ :=
    step_setSR (k := 4) (f := fun q : ColLoopSmall => q.1.ordF.getD q.2 []) hv16 (by unfold numSRegs; omega) hv_oF
    |> fun h => by rw [e17] at h; exact h
  rcases e18 : setSR 5 (fun q : ColLoopSmall => q.1.ordU0F.getD q.2 []) ((b, i.val), s17) with ⟨x18, s18⟩
  obtain ⟨rfl, hv18, hrs18, hm18, hc18, hsr18_5, hsr18_o⟩ :=
    step_setSR (k := 5) (f := fun q : ColLoopSmall => q.1.ordU0F.getD q.2 []) hv17 (by unfold numSRegs; omega) hv_uF
    |> fun h => by rw [e18] at h; exact h
  rcases e19 : doAoS quadHenselFn ((b, i.val), s18) with ⟨x19, s19⟩
  obtain ⟨rfl, hv19, hm19, hc19, haos19⟩ := step_doAoS_59 aos59_quadHensel hv18 |> fun h => by rw [e19] at h; exact h
  have hqh19 := quadHenselFn_agrees hv18.1
  rw [← haos19] at hqh19
  have hc2_19 : evalColSeries fLift ctx 2 K s19.2.1 = truncSeries K (T.Y i false) := by
    rw [hqh19.2.2.2, hrs18, hrs17, hc0_16, hc1_16,
      hsr18_o 4 (by unfold numSRegs; omega) (by decide), hsr17_4, hsr18_5, hoF_ev i, hu0F_ev i]
    exact quadHensel_eq rfl (T.branch_equation i false)
      (by change (2 * oF + PowerSeries.constantCoeff (T.L i : PowerSeries _)) *
            (2 * oF + (Chart.r₀ (T.z T.o) * T.x₀ i + Chart.a₀ (T.z T.o)))⁻¹ = 1
          rw [hL0_eq]; exact mul_inv_cancel₀ h2oF_ne)
  have hc3_19 : evalColSeries fLift ctx 3 K s19.2.1 = truncSeries K (T.Y i true) := by
    rw [show s19.2.1 = (quadHenselFn (s18.1, s18.2.1)).2 from congrArg Prod.snd haos19,
      quadHenselFn_col3 hv18.1, hrs18, hrs17, hc3_16]
  rcases e20 : doAoS (runScanFn 1 4 2 0) ((b, i.val), s19) with ⟨x20, s20⟩
  obtain ⟨rfl, hv20, hm20, hc20, haos20⟩ := step_doAoS_59 (aos59_runScan 1 4 2 0) hv19 |> fun h => by rw [e20] at h; exact h
  obtain ⟨_, _, _, hne20⟩ := step_runScan_pure hv19.1 haos20.symm (by omega) (by omega)
  have hc4_20 : evalColSeries fLift ctx 4 K s20.2.1 = truncSeries K (T.Y i false) := by
    have h := evalColSeries_runScan_copy hv19.1 (a := 4) (b := 2) (c := 0) (by unfold numSlots; omega)
    rw [haos20.symm] at h; rw [h, hc2_19]
  have hc3_20 : evalColSeries fLift ctx 3 K s20.2.1 = truncSeries K (T.Y i true) := by
    rw [hne20 3 (by unfold numSlots; omega) (by decide), hc3_19]
  -- Steps 21..22: load C (T.y₀ i) into col 5
  rcases e21 : setSR 2 (fun q : ColLoopSmall => q.1.yDst.getD q.2 []) ((b, i.val), s20) with ⟨x21, s21⟩
  obtain ⟨rfl, hv21, hrs21, hm21, hc21, hsr21_2, _⟩ :=
    step_setSR (k := 2) (f := fun q : ColLoopSmall => q.1.yDst.getD q.2 []) hv20 (by unfold numSRegs; omega) hv_yD
    |> fun h => by rw [e21] at h; exact h
  rcases e22 : doAoS (runScanFn 2 5 2 0) ((b, i.val), s21) with ⟨x22, s22⟩
  obtain ⟨rfl, hv22, hm22, hc22, haos22⟩ := step_doAoS_59 (aos59_runScan 2 5 2 0) hv21 |> fun h => by rw [e22] at h; exact h
  obtain ⟨_, _, _, hne22⟩ := step_runScan_pure hv21.1 haos22.symm (by omega) (by omega)
  have hc5_22 : evalColSeries fLift ctx 5 K s22.2.1 = truncSeries K (PowerSeries.C (T.y₀ i)) := by
    have h := evalColSeries_runScan_constSReg hv21.1 (a := 5) (b := 2) (c := 0) (by unfold numSlots; omega)
    rw [haos22.symm] at h; rw [h, hsr21_2, hyDst i]; exact seriesConst_eq_truncSeries_C K _
  have hc3_22 : evalColSeries fLift ctx 3 K s22.2.1 = truncSeries K (T.Y i true) := by
    rw [hne22 3 (by unfold numSlots; omega) (by decide), hrs21, hc3_20]
  have hc4_22 : evalColSeries fLift ctx 4 K s22.2.1 = truncSeries K (T.Y i false) := by
    rw [hne22 4 (by unfold numSlots; omega) (by decide), hrs21, hc4_20]
  -- Step 23: branchWeightsFn → col 6 = truncSeries K (Project.basis T.y₀ T.Y i (ε i))
  let brWtStep : ColLoopSmall × MemState → ColLoopSmall × MemState := fun p =>
    if p.1.1.epsBits.getD p.1.2 false then
      let c := p.2.1; let M₀ := modSafe c.1.1; let m := c.1.2.length
      let diff := rSub M₀ (rClamp c.1.1 m (p.1.1.ordT.getD p.1.2 [])) (rClamp c.1.1 m (p.1.1.ordF.getD p.1.2 []))
      let inv0 := rHenselInv p.1.1.p c.1.1 c.1.2 diff
      doAoS (branchWeightsFn 6 5 3 4 7 8 9 15 2) (p.1, (setSReg c 2 inv0, p.2.2.1, p.2.2.2))
    else
      let c := p.2.1; let M₀ := modSafe c.1.1; let m := c.1.2.length
      let diff := rSub M₀ (rClamp c.1.1 m (p.1.1.ordF.getD p.1.2 [])) (rClamp c.1.1 m (p.1.1.ordT.getD p.1.2 []))
      let inv0 := rHenselInv p.1.1.p c.1.1 c.1.2 diff
      doAoS (branchWeightsFn 6 5 4 3 7 8 9 15 2) (p.1, (setSReg c 2 inv0, p.2.2.1, p.2.2.2))
  rcases e23 : brWtStep ((b, i.val), s22) with ⟨x23, s23⟩
  have h23 : x23 = (b, i.val) ∧ ValidMemState ctx (K + 1) B Mlen s23 ∧ s23.2.2 = s22.2.2 ∧
      ctrlMemCap s23.1 = ctrlMemCap s22.1 ∧
      evalColSeries fLift ctx 6 K s23.2.1 = truncSeries K (Project.basis T.y₀ T.Y i (ε i)) := by
    have hepsi : b.epsBits.getD i.val false = ε i := heps i
    have hbw_eval : ∀ (yCur yOpp : ℕ) (YCur YOpp Ginv : PowerSeries (AdjoinRoot fPres)) (inv0 : AdjoinRoot fPres)
        (c0 : Ctrl),
        yCur < numSlots → yOpp < numSlots → yCur ≠ 7 → yOpp ≠ 7 →
        ValidMemState ctx (K + 1) B Mlen (c0, s22.2.1, s22.2.2) →
        evalColSeries fLift ctx yCur K s22.2.1 = truncSeries K YCur →
        evalColSeries fLift ctx yOpp K s22.2.1 = truncSeries K YOpp →
        evalElem fLift (getSReg c0 2) = inv0 →
        (YCur - YOpp) * Ginv = 1 →
        PowerSeries.constantCoeff (YCur - YOpp) * inv0 = 1 →
        evalColSeries fLift ctx 6 K (branchWeightsFn 6 5 yCur yOpp 7 8 9 15 2 (c0, s22.2.1)).2 =
          truncSeries K ((PowerSeries.C (T.y₀ i) - YOpp) * Ginv) := by
      intro yCur yOpp YCur YOpp Ginv inv0 c0 hyC hyO hC7 hO7 hv0 hYC hYO hs2 hFG h0
      unfold branchWeightsFn; dsimp only [Function.comp_apply]
      rcases ba : runScanFn 4 7 5 yOpp (c0, s22.2.1) with ⟨ca, rsa⟩
      obtain ⟨hva, _, hsra, hnea⟩ := step_runScan_pure hv0.1 ba (by omega) (by omega)
      have h7a : evalColSeries fLift ctx 7 K rsa = truncSeries K (PowerSeries.C (T.y₀ i) - YOpp) := by
        have h := evalColSeries_runScan_sub hv0.1 (a := 7) (b := 5) (c := yOpp) (by unfold numSlots; omega)
        rw [ba] at h; rw [h, hc5_22, hYO]; exact seriesSub_agrees (PowerSeries.C (T.y₀ i)) YOpp
      rcases bb : runScanFn 4 8 yCur yOpp (ca, rsa) with ⟨cb, rsb⟩
      obtain ⟨hvb, _, hsrb, hneb⟩ := step_runScan_pure hva bb (by omega) (by omega)
      have h8b : evalColSeries fLift ctx 8 K rsb = truncSeries K (YCur - YOpp) := by
        have h := evalColSeries_runScan_sub hva (a := 8) (b := yCur) (c := yOpp) (by unfold numSlots; omega)
        rw [bb] at h; rw [h, hnea yCur hyC hC7, hnea yOpp hyO hO7, hYC, hYO]; exact seriesSub_agrees YCur YOpp
      rcases bc : seriesInvFn 9 8 15 2 (cb, rsb) with ⟨cc, rsc⟩
      obtain ⟨hvc, _, _, hvalc, hnec⟩ := step_seriesInv hvb bc
      have h9c : evalColSeries fLift ctx 9 K rsc = truncSeries K Ginv := by
        rw [hvalc, h8b, hsrb 2, hsra 2, hs2]
        exact seriesInv_agrees_of_mul_eq_one hFG h0
      rcases bd : seriesMulFn 6 7 9 15 (cc, rsc) with ⟨cd, rsd⟩
      obtain ⟨_, _, _, hvald, _⟩ := step_seriesMul hvc bd
      rw [hvald, hnec 7 (by unfold numSlots; omega) (by decide) (by decide),
        hneb 7 (by unfold numSlots; omega) (by decide), h7a, h9c]
      exact seriesMul_agrees (PowerSeries.C (T.y₀ i) - YOpp) Ginv
    dsimp only [brWtStep] at e23
    rw [hepsi] at e23
    cases hεi : ε i
    · simp only [hεi, Bool.false_eq_true, ↓reduceIte] at e23
      set diff := rSub (modSafe s22.1.1.1) (rClamp s22.1.1.1 s22.1.1.2.length (b.ordF.getD i.val []))
        (rClamp s22.1.1.1 s22.1.1.2.length (b.ordT.getD i.val []))
      have hdiff_eq : diff = rSub ctx.1 (b.ordF.getD i.val []) (b.ordT.getD i.val []) := by
        dsimp only [diff]; rw [hv22.1.1.1, modSafe_eq hM, rClamp_eq_of_valid hM hv_oF, rClamp_eq_of_valid hM hv_oT]
      have hdiff_val : ValidElem ctx diff := by rw [hdiff_eq]; exact rSub_valid hM hv_oF.1
      have hdiff_eval : evalElem fLift diff = oF - oT := by
        rw [hdiff_eq, evalElem_rSub hM fLift (by rw [hv_oF.1, hv_oT.1]), hoF_ev i, hoT_ev i]; rfl
      set inv0 := rHenselInv b.p s22.1.1.1 s22.1.1.2 diff
      have hinv0_v : ValidElem ctx inv0 := by dsimp only [inv0]; rw [hv22.1.1.1]; exact rHenselInv_valid hM b.p diff
      have hinv0_eval : evalElem fLift inv0 = (oF - oT)⁻¹ := by
        dsimp only [inv0]; rw [hv22.1.1.1]
        have hlen : diff.length = (fRemOfPres V.presentation).length := hdiff_val.1
        have hne : evalElem (ctxPoly V.presentation.p (fRemOfPres V.presentation)) diff ≠ 0 := by
          change evalElem fLift diff ≠ 0; rw [hdiff_eval]; exact hoF_ne_oT
        exact (evalElem_rHenselInv_field V.presentation hlen hne).trans (congrArg Inv.inv hdiff_eval)
      set c22' := setSReg s22.1 2 inv0
      have hv22' : ValidMemState ctx (K + 1) B Mlen (c22', s22.2.1, s22.2.2) :=
        ⟨⟨validCtrl_setSReg (k := 2) hv22.1.1 hinv0_v, hv22.1.2⟩, hv22.2.1, hv22.2.2.1, hv22.2.2.2⟩
      obtain ⟨hx23, hv23, hm23, hc23, haos23⟩ :=
        step_doAoS_59 (aos59_branchWeights 6 5 4 3 7 8 9 15 2) hv22' |> fun hh => by rw [e23] at hh; exact hh
      have hcol6 := hbw_eval 4 3 (T.Y i false) (T.Y i true) (-(T.Y i true - T.Y i false)⁻¹) (oF - oT)⁻¹ c22'
        (by unfold numSlots; omega) (by unfold numSlots; omega) (by decide) (by decide) hv22' hc4_22 hc3_22
        (by dsimp only [c22']; rw [getSReg_set_eq hv22.1.1.2.2.2.2.2.2.1 (by unfold numSRegs; omega), hinv0_eval])
        (by rw [mul_neg, ← neg_mul, neg_sub]; exact T.valid.cancel i)
        (by rw [map_sub]; exact mul_inv_cancel₀ hoF_ne_oT)
      refine ⟨hx23, hv23, hm23, hc23, ?_⟩
      have hbas : (PowerSeries.C (T.y₀ i) - T.Y i true) * -(T.Y i true - T.Y i false)⁻¹ =
          Project.basis T.y₀ T.Y i false := by
        unfold Project.basis; simp only [Bool.false_eq_true, ↓reduceIte]; ring
      rw [show s23.2.1 = (branchWeightsFn 6 5 4 3 7 8 9 15 2 (c22', s22.2.1)).2 from congrArg Prod.snd haos23, hcol6]
      exact congrArg (truncSeries K) hbas
    · simp only [hεi, ↓reduceIte] at e23
      set diff := rSub (modSafe s22.1.1.1) (rClamp s22.1.1.1 s22.1.1.2.length (b.ordT.getD i.val []))
        (rClamp s22.1.1.1 s22.1.1.2.length (b.ordF.getD i.val []))
      have hdiff_eq : diff = rSub ctx.1 (b.ordT.getD i.val []) (b.ordF.getD i.val []) := by
        dsimp only [diff]; rw [hv22.1.1.1, modSafe_eq hM, rClamp_eq_of_valid hM hv_oT, rClamp_eq_of_valid hM hv_oF]
      have hdiff_val : ValidElem ctx diff := by rw [hdiff_eq]; exact rSub_valid hM hv_oT.1
      have hdiff_eval : evalElem fLift diff = oT - oF := by
        rw [hdiff_eq, evalElem_rSub hM fLift (by rw [hv_oT.1, hv_oF.1]), hoT_ev i, hoF_ev i]; rfl
      set inv0 := rHenselInv b.p s22.1.1.1 s22.1.1.2 diff
      have hinv0_v : ValidElem ctx inv0 := by dsimp only [inv0]; rw [hv22.1.1.1]; exact rHenselInv_valid hM b.p diff
      have hinv0_eval : evalElem fLift inv0 = (oT - oF)⁻¹ := by
        dsimp only [inv0]; rw [hv22.1.1.1]
        have hlen : diff.length = (fRemOfPres V.presentation).length := hdiff_val.1
        have hne : evalElem (ctxPoly V.presentation.p (fRemOfPres V.presentation)) diff ≠ 0 := by
          change evalElem fLift diff ≠ 0; rw [hdiff_eval]; exact hoT_ne_oF
        exact (evalElem_rHenselInv_field V.presentation hlen hne).trans (congrArg Inv.inv hdiff_eval)
      set c22' := setSReg s22.1 2 inv0
      have hv22' : ValidMemState ctx (K + 1) B Mlen (c22', s22.2.1, s22.2.2) :=
        ⟨⟨validCtrl_setSReg (k := 2) hv22.1.1 hinv0_v, hv22.1.2⟩, hv22.2.1, hv22.2.2.1, hv22.2.2.2⟩
      obtain ⟨hx23, hv23, hm23, hc23, haos23⟩ :=
        step_doAoS_59 (aos59_branchWeights 6 5 3 4 7 8 9 15 2) hv22' |> fun hh => by rw [e23] at hh; exact hh
      have hcol6 := hbw_eval 3 4 (T.Y i true) (T.Y i false) (T.Y i true - T.Y i false)⁻¹ (oT - oF)⁻¹ c22'
        (by unfold numSlots; omega) (by unfold numSlots; omega) (by decide) (by decide) hv22' hc3_22 hc4_22
        (by dsimp only [c22']; rw [getSReg_set_eq hv22.1.1.2.2.2.2.2.2.1 (by unfold numSRegs; omega), hinv0_eval])
        (T.valid.cancel i)
        (by rw [map_sub]; exact mul_inv_cancel₀ hoT_ne_oF)
      refine ⟨hx23, hv23, hm23, hc23, ?_⟩
      have hbas : (PowerSeries.C (T.y₀ i) - T.Y i false) * (T.Y i true - T.Y i false)⁻¹ =
          Project.basis T.y₀ T.Y i true := by
        unfold Project.basis; simp only [↓reduceIte]
      rw [show s23.2.1 = (branchWeightsFn 6 5 3 4 7 8 9 15 2 (c22', s22.2.1)).2 from congrArg Prod.snd haos23, hcol6]
      exact congrArg (truncSeries K) hbas
  obtain ⟨rfl, hv23, hm23, hc23, hc6_23⟩ := h23
  have hcap23 : ctrlMemCap s23.1 = ctrlMemCap st.1 := by
    rw [hc23, hc22, hc21, hc20, hc19, hc18, hc17, hc16, hc15, hc14, hc13, hc12, hc11, hc10, hc9, hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1]
  have hmem23 : s23.2.2 = st.2.2 := by
    rw [hm23, hm22, hm21, hm20, hm19, hm18, hm17, hm16, hm15, hm14, hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
  -- Steps 24..26: load bwWeight → 7, mul 8 := 7 * 6, store 8 → bwWeight
  rcases e24 : loadMemToColFn 7 (fun _ : ColLoopSmall => bwWeight) ((b, i.val), s23) with ⟨x24, s24⟩
  obtain ⟨rfl, hv24, hm24, hc24, hrd24, hoth24⟩ :=
    step_loadCol (col := 7) (slotFn := fun _ : ColLoopSmall => bwWeight) hv23 (by unfold numSlots; omega) hwt_b
      (by rw [hcap23]; exact hwt_c) |> fun h => by rw [e24] at h; exact h
  rcases e25 : doAoS (seriesMulFn 8 7 6 15) ((b, i.val), s24) with ⟨x25, s25⟩
  obtain ⟨rfl, hv25, hm25, hc25, haos25⟩ := step_doAoS_59 (aos59_seriesMul 8 7 6 15) hv24 |> fun h => by rw [e25] at h; exact h
  obtain ⟨_, _, _, hval25, _⟩ := step_seriesMul hv24.1 haos25.symm
  rcases e26 : storeColToMemFn 8 (fun _ : ColLoopSmall => bwWeight) ((b, i.val), s25) with ⟨x26, s26⟩
  obtain ⟨rfl, hv26, _, hc26, hmem26, hpres26⟩ :=
    step_storeCol (col := 8) (slotFn := fun _ : ColLoopSmall => bwWeight) hv25 hwt_b
      (by rw [hc25, hc24, hcap23]; exact hwt_c) |> fun h => by rw [e26] at h; exact h
  have hres : res = ((b, i.val), s26) := by
    dsimp only [res, colWeightPartFn]
    simp only [runMemSteps_cons, runMemSteps_nil]
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10,
      e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22]
    change storeColToMemFn 8 (fun _ : ColLoopSmall => bwWeight)
      (doAoS (seriesMulFn 8 7 6 15) (loadMemToColFn 7 (fun _ : ColLoopSmall => bwWeight) (brWtStep ((b, i.val), s22)))) = _
    rw [e23, e24, e25, e26]
  rw [hres]
  refine ⟨rfl, hv26, by rw [hc26, hc25, hc24, hcap23], ?_,
    fun sl hsl hne => by rw [hpres26 sl hne ((slot_mul_le_work hsl).trans hMlen), hm25, hm24, hmem23]⟩
  rw [hmem26, hval25, hrd24, hmem23, hoth24 6 (by unfold numSlots; omega) (by decide), hc6_23]

private lemma colLoopStepFn_unfold (q : ColLoopSmall) (st : MemState)
    (pt : ColLoopSmall × MemState) (hpt : colPointPartFn (q, st) = pt) :
    colLoopStepFn (q, st) =
      let p2 := if 0 < pt.1.2 then colWeightPartFn pt else pt
      ((p2.1.1, min (p2.1.2 + 1) p2.1.1.s), p2.2) := by
  subst hpt; rfl

set_option maxHeartbeats 800000 in
/-- **Exact algebraic agreement of `colLoopFn`** starting from any `anchorPrepFn` post-state. -/
theorem colLoopFn_agrees (D : BigInput) (εIdx : ℕ)
    {z₂ : Fin 2 → (Primary.projected D.val.val).1.K} (hz₂ : Chart.Seeds z₂ 0)
    {K B Mlen : ℕ} {st : MemState}
    (hK : 0 < K)
    (hv : ValidMemState ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) (K + 1) B Mlen st)
    (hMlen : branchWorkSlots (mkBranchScalarInput D εIdx).s * (K + 1) ≤ Mlen)
    (hCap : branchWorkSlots (mkBranchScalarInput D εIdx).s * (K + 1) ≤ ctrlMemCap st.1)
    (hmTS : memSeriesTrunc ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) K bwTS st.2.2 =
      truncSeries K ((bigSphereFamily D hz₂ |>.path (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx)).main
        ((bigSphereFamily D hz₂).seed (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx))).t)
    (hmWt0 : memSeriesTrunc ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) K bwWeight st.2.2 =
      truncSeries K (Project.basis (bigSphereFamily D hz₂).y₀ (bigSphereFamily D hz₂).Y
        (bigSphereFamily D hz₂).o (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx (bigSphereFamily D hz₂).o)))
    (hmSt : memSeriesTrunc ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) K bwSt st.2.2 =
      seriesRev (truncSeries K ((bigSphereFamily D hz₂ |>.path (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx)).main
        ((bigSphereFamily D hz₂).seed (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx))).t)
        (PowerSeries.coeff 1 ((bigSphereFamily D hz₂ |>.path (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx)).main
          ((bigSphereFamily D hz₂).seed (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx))).t)⁻¹)
    (hmGm : memSeriesTrunc ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) K bwGamma st.2.2 =
      truncSeries K ((bigSphereFamily D hz₂ |>.path (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx)).main
        ((bigSphereFamily D hz₂).seed (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx))).γ.val)
    (hmRH : memSeriesTrunc ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) K bwRHom st.2.2 =
      truncSeries K (PowerSeries.C (nodalX ((bigSphereFamily D hz₂).z (bigSphereFamily D hz₂).o)) -
        ((bigSphereFamily D hz₂ |>.path (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx)).main
          ((bigSphereFamily D hz₂).seed (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx))).γ.val ^ 2 *
        ((bigSphereFamily D hz₂ |>.path (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx)).main
          ((bigSphereFamily D hz₂).seed (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx))).home))
    (hmPa : memSeriesTrunc ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) K bwPa st.2.2 =
      truncSeries K (bigSphereFamily D hz₂ |>.path (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx)).a)
    (hmPr : memSeriesTrunc ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) K bwPr st.2.2 =
      truncSeries K (bigSphereFamily D hz₂ |>.path (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx)).r)
    (hmPs : memSeriesTrunc ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) K bwPs st.2.2 =
      truncSeries K (bigSphereFamily D hz₂ |>.path (decodeEpsFn (mkBranchScalarInput D εIdx).s εIdx)).s) :
    let b := mkBranchScalarInput D εIdx
    let ctx : RingCtx := (b.p, b.fRem)
    let T := bigSphereFamily D hz₂
    let ε := decodeEpsFn b.s εIdx
    let P := T.path ε
    let hs := T.seed ε
    let M := P.main hs
    let S_tr := seriesRev (truncSeries K M.t) (PowerSeries.coeff 1 M.t)⁻¹
    let res := colLoopFn (b, st)
    res.1 = b ∧
    ValidMemState ctx (K + 1) B Mlen res.2 ∧
    ctrlMemCap res.2.1 = ctrlMemCap st.1 ∧
    memSeriesTrunc ctx K bwWeight res.2.2.2 = truncSeries K (Project.weight T.y₀ T.Y ε) ∧
    (∀ i : Fin b.s,
      memSeriesTrunc ctx K (bwU i.val) res.2.2.2 = truncSeries K (P.arg hs i).val ∧
      memSeriesTrunc ctx K (bwUInv b.s i.val) res.2.2.2 = truncSeries K (P.arg hs i)⁻¹.val ∧
      memSeriesTrunc ctx K (bwRevU b.s i.val) res.2.2.2 = seriesComp (truncSeries K (P.arg hs i).val) S_tr ∧
      memSeriesTrunc ctx K (bwRevAx b.s i.val) res.2.2.2 = seriesComp (truncSeries K (P.single hs i).val) S_tr) ∧
    (∀ sl < branchWorkSlots b.s, (sl < 11 ∧ sl ≠ bwWeight) ∨ 11 + 4 * b.s ≤ sl →
      memSeriesTrunc ctx K sl res.2.2.2 = memSeriesTrunc ctx K sl st.2.2) := by
  intro b ctx T ε P hs M S_tr res
  have hs_pos : 0 < b.s := (mkBranchScalarInput_valid D εIdx).2.2.2.1
  -- Loop invariant for `k = 0 .. b.s`:
  let V := (Primary.projected D.val.val).1
  let partialWt : ℕ → PowerSeries (AdjoinRoot (ctxPoly V.presentation.p (fRemOfPres V.presentation))) := fun k =>
    if k = 0 then Project.basis T.y₀ T.Y T.o (ε T.o)
    else ∏ j ∈ Finset.univ.filter (fun j : Fin b.s => j.val < k), Project.basis T.y₀ T.Y j (ε j)
  have hinv : ∀ k ≤ b.s,
      let st_k := colLoopStepFn^[k] ((b, 0), st)
      st_k.1 = (b, k) ∧
      ValidMemState ctx (K + 1) B Mlen st_k.2 ∧
      ctrlMemCap st_k.2.1 = ctrlMemCap st.1 ∧
      memSeriesTrunc ctx K bwWeight st_k.2.2.2 = truncSeries K (partialWt k) ∧
      (∀ i : Fin b.s, i.val < k →
        memSeriesTrunc ctx K (bwU i.val) st_k.2.2.2 = truncSeries K (P.arg hs i).val ∧
        memSeriesTrunc ctx K (bwUInv b.s i.val) st_k.2.2.2 = truncSeries K (P.arg hs i)⁻¹.val ∧
        memSeriesTrunc ctx K (bwRevU b.s i.val) st_k.2.2.2 = seriesComp (truncSeries K (P.arg hs i).val) S_tr ∧
        memSeriesTrunc ctx K (bwRevAx b.s i.val) st_k.2.2.2 = seriesComp (truncSeries K (P.single hs i).val) S_tr) ∧
      (∀ sl < branchWorkSlots b.s, (sl < 11 ∧ sl ≠ bwWeight) ∨ 11 + 4 * b.s ≤ sl →
        memSeriesTrunc ctx K sl st_k.2.2.2 = memSeriesTrunc ctx K sl st.2.2) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨rfl, hv, rfl, by simpa [partialWt] using hmWt0, fun _ hi => by omega, fun _ _ _ => rfl⟩
    | succ k ih =>
      obtain ⟨hfst_k, hv_k, hcap_k, hwt_k, hcols_k, hpres_k⟩ := ih (Nat.le_of_succ_le hk)
      rw [Function.iterate_succ_apply']
      rcases heqk : colLoopStepFn^[k] ((b, 0), st) with ⟨qk, stk⟩
      rw [heqk] at hfst_k hv_k hcap_k hwt_k hcols_k hpres_k
      dsimp only at hfst_k hv_k hcap_k hwt_k hcols_k hpres_k
      subst hfst_k
      let ik : Fin b.s := ⟨k, hk⟩
      have hts_k : memSeriesTrunc ctx K bwTS stk.2.2 = truncSeries K M.t :=
        (hpres_k bwTS (bw_lt_work _ (by decide)) (Or.inl ⟨by decide, by decide⟩)).trans hmTS
      have hgm_k : memSeriesTrunc ctx K bwGamma stk.2.2 = truncSeries K M.γ.val :=
        (hpres_k bwGamma (bw_lt_work _ (by decide)) (Or.inl ⟨by decide, by decide⟩)).trans hmGm
      have hrh_k : memSeriesTrunc ctx K bwRHom stk.2.2 =
          truncSeries K (PowerSeries.C (nodalX (T.z T.o)) - M.γ.val ^ 2 * M.home) :=
        (hpres_k bwRHom (bw_lt_work _ (by decide)) (Or.inl ⟨by decide, by decide⟩)).trans hmRH
      have hst_k : memSeriesTrunc ctx K bwSt stk.2.2 = S_tr :=
        (hpres_k bwSt (bw_lt_work _ (by decide)) (Or.inl ⟨by decide, by decide⟩)).trans hmSt
      have hpt := colPointPartFn_agrees D εIdx hz₂ ik hK hv_k hMlen (by rw [hcap_k]; exact hCap)
        hts_k hgm_k hrh_k hst_k
      dsimp only at hpt
      have hstep0 := colLoopStepFn_unfold (b, k) stk _
        (congrArg colPointPartFn (show ((b, k), stk) = ((mkBranchScalarInput D εIdx, ik.val), stk) from rfl))
      rw [hstep0]
      generalize colPointPartFn ((mkBranchScalarInput D εIdx, ik.val), stk) = resPt at hpt ⊢
      obtain ⟨hfst_pt, hv_pt, hcap_pt, hu_pt, hui_pt, hru_pt, hra_pt, hpres_pt⟩ := hpt
      rcases resPt with ⟨xpt, spt⟩
      dsimp only at hfst_pt hv_pt hcap_pt hu_pt hui_pt hru_pt hra_pt hpres_pt ⊢
      subst hfst_pt
      have hwt_pt : memSeriesTrunc ctx K bwWeight spt.2.2 = truncSeries K (partialWt k) :=
        (hpres_pt bwWeight (bw_lt_work _ (by decide)) (by unfold bwWeight bwU; omega)
          (by unfold bwWeight bwUInv; omega) (by unfold bwWeight bwRevU; omega)
          (by unfold bwWeight bwRevAx; omega)).trans hwt_k
      have hpa_pt : memSeriesTrunc ctx K bwPa spt.2.2 = truncSeries K P.a :=
        (hpres_pt bwPa (bw_lt_work _ (by decide)) (by unfold bwPa bwU; omega)
          (by unfold bwPa bwUInv; omega) (by unfold bwPa bwRevU; omega)
          (by unfold bwPa bwRevAx; omega)).trans
          ((hpres_k bwPa (bw_lt_work _ (by decide)) (Or.inl ⟨by decide, by decide⟩)).trans hmPa)
      have hpr_pt : memSeriesTrunc ctx K bwPr spt.2.2 = truncSeries K P.r :=
        (hpres_pt bwPr (bw_lt_work _ (by decide)) (by unfold bwPr bwU; omega)
          (by unfold bwPr bwUInv; omega) (by unfold bwPr bwRevU; omega)
          (by unfold bwPr bwRevAx; omega)).trans
          ((hpres_k bwPr (bw_lt_work _ (by decide)) (Or.inl ⟨by decide, by decide⟩)).trans hmPr)
      have hps_pt : memSeriesTrunc ctx K bwPs spt.2.2 = truncSeries K P.s :=
        (hpres_pt bwPs (bw_lt_work _ (by decide)) (by unfold bwPs bwU; omega)
          (by unfold bwPs bwUInv; omega) (by unfold bwPs bwRevU; omega)
          (by unfold bwPs bwRevAx; omega)).trans
          ((hpres_k bwPs (bw_lt_work _ (by decide)) (Or.inl ⟨by decide, by decide⟩)).trans hmPs)
      have hp2 :
          let p2 := if 0 < k then colWeightPartFn ((b, k), spt) else ((b, k), spt)
          p2.1 = (b, k) ∧
          ValidMemState ctx (K + 1) B Mlen p2.2 ∧
          ctrlMemCap p2.2.1 = ctrlMemCap spt.1 ∧
          memSeriesTrunc ctx K bwWeight p2.2.2.2 = truncSeries K (partialWt (k + 1)) ∧
          (∀ sl < branchWorkSlots b.s, sl ≠ bwWeight →
            memSeriesTrunc ctx K sl p2.2.2.2 = memSeriesTrunc ctx K sl spt.2.2) := by
        by_cases hk0 : 0 < k
        · simp only [hk0, ↓reduceIte]
          have hcw := colWeightPartFn_agrees D εIdx hz₂ ik hk0 hK hv_pt hMlen
            (by rw [hcap_pt, hcap_k]; exact hCap) hpa_pt hpr_pt hps_pt
          have hcw_eq : colWeightPartFn ((b, k), spt) = colWeightPartFn ((mkBranchScalarInput D εIdx, ik.val), spt) :=
            congrArg colWeightPartFn rfl
          rw [hcw_eq]
          dsimp only at hcw
          generalize colWeightPartFn ((mkBranchScalarInput D εIdx, ik.val), spt) = resW at hcw ⊢
          refine ⟨hcw.1, hcw.2.1, hcw.2.2.1, ?_, hcw.2.2.2.2⟩
          rw [hcw.2.2.2.1, hwt_pt]
          refine (seriesMul_agrees (partialWt k) (Project.basis T.y₀ T.Y ik (ε ik))).trans (congrArg (truncSeries K) ?_)
          dsimp only [partialWt]
          rw [if_neg (by omega), if_neg (by omega)]
          have hfilt : Finset.univ.filter (fun j : Fin b.s => j.val < k + 1) =
              insert ik (Finset.univ.filter (fun j : Fin b.s => j.val < k)) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, ik]; omega
          rw [hfilt, Finset.prod_insert (by simp [ik]), mul_comm]
        · have hk_eq : k = 0 := by omega
          subst hk_eq
          simp only [lt_irrefl, ↓reduceIte]
          refine ⟨trivial, hv_pt, trivial, ?_, fun _ _ _ => trivial⟩
          rw [hwt_pt]; congr 1
          dsimp only [partialWt]
          rw [if_pos rfl, if_neg (by omega)]
          have hfilt : Finset.univ.filter (fun j : Fin b.s => j.val < 1) = {T.o} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hmem : j ∈ ({T.o} : Finset (Fin b.s)) ↔ j = T.o := Finset.mem_singleton
            erw [hmem, Fin.ext_iff]
            change j.val < 1 ↔ j.val = 0; omega
          rw [hfilt]; exact (Finset.prod_singleton (fun j : Fin b.s => Project.basis T.y₀ T.Y j (ε j)) T.o).symm
      dsimp only at hp2 ⊢
      rw [hp2.1]
      refine ⟨by simp [Nat.min_eq_left hk], hp2.2.1, hp2.2.2.1.trans (hcap_pt.trans hcap_k),
        hp2.2.2.2.1, ?_, ?_⟩
      · intro i hi
        by_cases hik : i.val = k
        · have hieq : i = ik := Fin.ext hik
          subst hieq
          refine ⟨(hp2.2.2.2.2 _ (bwU_lt_work ik.isLt) (by unfold bwU bwWeight; omega)).trans hu_pt,
            (hp2.2.2.2.2 _ (bwUInv_lt_work ik.isLt) (by unfold bwUInv bwWeight; omega)).trans hui_pt,
            (hp2.2.2.2.2 _ (bwRevU_lt_work ik.isLt) (by unfold bwRevU bwWeight; omega)).trans hru_pt,
            (hp2.2.2.2.2 _ (bwRevAx_lt_work ik.isLt) (by unfold bwRevAx bwWeight; omega)).trans hra_pt⟩
        · have hlt : i.val < k := by omega
          have hprev := hcols_k i hlt
          have hikv : ik.val = k := rfl
          have h_s : (mkBranchScalarInput D εIdx).s = b.s := rfl
          rw [hikv, h_s] at hpres_pt
          refine ⟨(hp2.2.2.2.2 _ (bwU_lt_work i.isLt) (by unfold bwU bwWeight; omega)).trans
              ((hpres_pt _ (bwU_lt_work i.isLt) (by unfold bwU; omega) (by unfold bwU bwUInv; omega)
                (by unfold bwU bwRevU; omega) (by unfold bwU bwRevAx; omega)).trans hprev.1),
            (hp2.2.2.2.2 _ (bwUInv_lt_work i.isLt) (by unfold bwUInv bwWeight; omega)).trans
              ((hpres_pt _ (bwUInv_lt_work i.isLt) (by unfold bwUInv bwU; omega) (by unfold bwUInv; omega)
                (by unfold bwUInv bwRevU; omega) (by unfold bwUInv bwRevAx; omega)).trans hprev.2.1),
            (hp2.2.2.2.2 _ (bwRevU_lt_work i.isLt) (by unfold bwRevU bwWeight; omega)).trans
              ((hpres_pt _ (bwRevU_lt_work i.isLt) (by unfold bwRevU bwU; omega) (by unfold bwRevU bwUInv; omega)
                (by unfold bwRevU; omega) (by unfold bwRevU bwRevAx; omega)).trans hprev.2.2.1),
            (hp2.2.2.2.2 _ (bwRevAx_lt_work i.isLt) (by unfold bwRevAx bwWeight; omega)).trans
              ((hpres_pt _ (bwRevAx_lt_work i.isLt) (by unfold bwRevAx bwU; omega) (by unfold bwRevAx bwUInv; omega)
                (by unfold bwRevAx bwRevU; omega) (by unfold bwRevAx; omega)).trans hprev.2.2.2)⟩
      · intro sl hsl hor
        have hne_wt : sl ≠ bwWeight := by
          rcases hor with ⟨_, h⟩ | h
          · exact h
          · unfold bwWeight; omega
        have hikv : ik.val = k := rfl
        have h_s : (mkBranchScalarInput D εIdx).s = b.s := rfl
        rw [hikv, h_s] at hpres_pt
        have hne_cols : sl ≠ bwU k ∧ sl ≠ bwUInv b.s k ∧ sl ≠ bwRevU b.s k ∧ sl ≠ bwRevAx b.s k := by
          unfold bwU bwUInv bwRevU bwRevAx
          rcases hor with ⟨h, _⟩ | h <;> omega
        exact (hp2.2.2.2.2 sl hsl hne_wt).trans
          ((hpres_pt sl hsl hne_cols.1 hne_cols.2.1 hne_cols.2.2.1 hne_cols.2.2.2).trans (hpres_k sl hsl hor))
  obtain ⟨hfst, hvF, hcapF, hwtF, hcolsF, hpresF⟩ := hinv b.s le_rfl
  have hres_eq : res = (b, (colLoopStepFn^[b.s] ((b, 0), st)).2) := by
    dsimp only [res, colLoopFn]; rw [hfst]
  rw [hres_eq]
  refine ⟨rfl, hvF, hcapF, ?_, fun i => hcolsF i i.isLt, hpresF⟩
  rw [hwtF]; congr 1
  dsimp only [partialWt]
  rw [if_neg (by omega)]
  have hall : Finset.univ.filter (fun j : Fin b.s => j.val < b.s) = Finset.univ := by
    ext j; simp
  rw [hall]; rfl

/-- **Master Stage-A1 Agreement Theorem (`anchorAndColFn_agrees`)**:
For any `D : BigInput`, `εIdx : ℕ`, anchor seeds `hz₂`, and valid initial `MemState` with `0 < K`,
`branchWorkSlots b.s * (K + 1) ≤ Mlen`, and `branchWorkSlots b.s * (K + 1) ≤ ctrlMemCap st.1`,
`anchorAndColFn (mkBranchScalarInput D εIdx, st)` produces exact agreement on EVERY anchor and
column slot (`bwTS`, `bwWeight`, `bwRevG`, `bwRevLam`, `bwSt`, `bwGamma`, `bwRHom`, `bwPa`, `bwPr`,
`bwPs`, `bwU i`, `bwUInv s i`, `bwRevU s i`, `bwRevAx s i`) with `OuterFieldBridge.bigSphereFamily D hz₂`
and `ECSolve.Expand.pathBases`, while preserving `bwD0Pow` and all pair slots `bwRevAy s i j`! -/
theorem anchorAndColFn_agrees (D : BigInput) (εIdx : ℕ)
    {z₂ : Fin 2 → (Primary.projected D.val.val).1.K} (hz₂ : Chart.Seeds z₂ 0)
    {K B Mlen : ℕ} {st : MemState}
    (hK : 0 < K)
    (hv : ValidMemState ((mkBranchScalarInput D εIdx).p, (mkBranchScalarInput D εIdx).fRem) (K + 1) B Mlen st)
    (hMlen : branchWorkSlots (mkBranchScalarInput D εIdx).s * (K + 1) ≤ Mlen)
    (hCap : branchWorkSlots (mkBranchScalarInput D εIdx).s * (K + 1) ≤ ctrlMemCap st.1) :
    let b := mkBranchScalarInput D εIdx
    let ctx : RingCtx := (b.p, b.fRem)
    let T := bigSphereFamily D hz₂
    let ε := decodeEpsFn b.s εIdx
    let P := T.path ε
    let hs := T.seed ε
    let M := P.main hs
    let pb := ECSolve.Expand.pathBases P hs (fun i : Fin 0 => i.elim0)
    let S_tr := seriesRev (truncSeries K M.t) (PowerSeries.coeff 1 M.t)⁻¹
    let res := anchorAndColFn (b, st)
    res.1 = b ∧
    ValidMemState ctx (K + 1) B Mlen res.2 ∧
    ctrlMemCap res.2.1 = ctrlMemCap st.1 ∧
    memSeriesTrunc ctx K bwTS res.2.2.2 = truncSeries K M.t ∧
    memSeriesTrunc ctx K bwWeight res.2.2.2 = truncSeries K (Project.weight T.y₀ T.Y ε) ∧
    memSeriesTrunc ctx K bwRevG res.2.2.2 = seriesComp (truncSeries K pb.g.val) S_tr ∧
    memSeriesTrunc ctx K bwRevLam res.2.2.2 = seriesComp (truncSeries K pb.lam.val) S_tr ∧
    memSeriesTrunc ctx K bwSt res.2.2.2 = S_tr ∧
    memSeriesTrunc ctx K bwGamma res.2.2.2 = truncSeries K M.γ.val ∧
    memSeriesTrunc ctx K bwRHom res.2.2.2 =
      truncSeries K (PowerSeries.C (nodalX (T.z T.o)) - M.γ.val ^ 2 * M.home) ∧
    memSeriesTrunc ctx K bwPa res.2.2.2 = truncSeries K P.a ∧
    memSeriesTrunc ctx K bwPr res.2.2.2 = truncSeries K P.r ∧
    memSeriesTrunc ctx K bwPs res.2.2.2 = truncSeries K P.s ∧
    (∀ i : Fin b.s,
      memSeriesTrunc ctx K (bwU i.val) res.2.2.2 = truncSeries K (pb.U i).val ∧
      memSeriesTrunc ctx K (bwUInv b.s i.val) res.2.2.2 = truncSeries K (pb.U i)⁻¹.val ∧
      memSeriesTrunc ctx K (bwRevU b.s i.val) res.2.2.2 = seriesComp (truncSeries K (pb.U i).val) S_tr ∧
      memSeriesTrunc ctx K (bwRevAx b.s i.val) res.2.2.2 = seriesComp (truncSeries K (pb.x i).val) S_tr) ∧
    (∀ sl < branchWorkSlots b.s, sl = bwD0Pow ∨ 11 + 4 * b.s ≤ sl →
      memSeriesTrunc ctx K sl res.2.2.2 = memSeriesTrunc ctx K sl st.2.2) := by
  intro b ctx T ε P hs M pb S_tr res
  rcases ea : anchorPrepFn (b, st) with ⟨xa, sa⟩
  have ha := anchorPrepFn_agrees D εIdx hz₂ hK hv hMlen hCap
  dsimp only at ha; rw [show anchorPrepFn (mkBranchScalarInput D εIdx, st) = (xa, sa) from ea] at ha
  obtain ⟨rfl, hva, hca, hts, hwt0, hrg, hrl, hst, hgm, hrh, hpa, hpr, hps, hpresa⟩ := ha
  have hc := colLoopFn_agrees D εIdx hz₂ hK hva hMlen (by rw [hca]; exact hCap)
    hts hwt0 hst hgm hrh hpa hpr hps
  have hres : res = colLoopFn (b, sa) := by dsimp only [res, anchorAndColFn]; rw [ea]
  rw [hres]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  refine ⟨h1, h2, h3.trans hca,
    (h6 bwTS (bw_lt_work _ (by decide)) (Or.inl ⟨by decide, by decide⟩)).trans hts,
    h4,
    (h6 bwRevG (bw_lt_work _ (by decide)) (Or.inl ⟨by decide, by decide⟩)).trans hrg,
    (h6 bwRevLam (bw_lt_work _ (by decide)) (Or.inl ⟨by decide, by decide⟩)).trans hrl,
    (h6 bwSt (bw_lt_work _ (by decide)) (Or.inl ⟨by decide, by decide⟩)).trans hst,
    (h6 bwGamma (bw_lt_work _ (by decide)) (Or.inl ⟨by decide, by decide⟩)).trans hgm,
    (h6 bwRHom (bw_lt_work _ (by decide)) (Or.inl ⟨by decide, by decide⟩)).trans hrh,
    (h6 bwPa (bw_lt_work _ (by decide)) (Or.inl ⟨by decide, by decide⟩)).trans hpa,
    (h6 bwPr (bw_lt_work _ (by decide)) (Or.inl ⟨by decide, by decide⟩)).trans hpr,
    (h6 bwPs (bw_lt_work _ (by decide)) (Or.inl ⟨by decide, by decide⟩)).trans hps,
    h5,
    fun sl hsl hor => by
      have hor_c : (sl < 11 ∧ sl ≠ bwWeight) ∨ 11 + 4 * b.s ≤ sl := by
        rcases hor with rfl | hge
        · exact Or.inl ⟨by decide, by decide⟩
        · exact Or.inr hge
      have hor_a : sl = bwD0Pow ∨ 11 ≤ sl := by
        rcases hor with rfl | hge
        · exact Or.inl rfl
        · exact Or.inr (by omega)
      exact (h6 sl hsl hor_c).trans (hpresa sl hsl hor_a)⟩

end ColLoopAgrees

end Sqrt12.OuterBranchVMAgrees

#print axioms Sqrt12.OuterBranchVMAgrees.evalElem_rHenselInv_field
#print axioms Sqrt12.OuterBranchVMAgrees.anchorPrepFn_agrees
#print axioms Sqrt12.OuterBranchVMAgrees.colLoopFn_agrees
#print axioms Sqrt12.OuterBranchVMAgrees.anchorAndColFn_agrees

