import Sqrt12.ArrayScanVM
import Sqrt12.SeriesOps

/-!
# Space-Bounded Outer-Stage `StackVM` Machines (Lemma 10.1)

This module builds on `Sqrt12.ArrayScanVM` to construct explicit space-bounded `StackVM.Machine`
implementations for the outer-stage series recursions of Lemma 10.1 (`cost.tex`, `tate.tex`) over
the concrete modular lifted ring `R = (ℤ / M₀ ℤ)[X] / (f̃)`:

1. **Section 1 (`TateRecurseVM`)**:
   - `tateInitA4A6Fn` (`O((K+1)² · poly(D_R + log B))` steps): computes `A₄(t)` and `A₆(t)` mod
     `t^(K+1)` via divisor-accumulation scans (`op = 17`) without integer factoring.
   - `tateResidualAtMFn` (`O((K+1)³ · poly(D_R + log B))` steps): evaluates the 5 Tate equations
     (`b₁, b₂, b₃, b₄, b₆`) using `2` `seriesCompFn` + `19` `seriesMulFn` + linear scans.
   - `tateJacobianSolveCtrlFn` (`O(poly(D_R + log B))` steps): exact 5×5 upper-triangular
     back-substitution in `BinaryPT.P`.
   - `tateRecurseFn` (`O((K+1)⁴ · poly(D_R + log B))` steps,
     `O((K+1)·D_R + poly(D_R + log B))` space): exact agreement with `SeriesOps.tateRecurse` and
     `ECIdentity.TateChange.parameters` modulo `S^(K+1)`.

2. **Section 2 (`PointBranchVM`)**:
   - `targetAbscissaFn` (`O((K+1)² · poly(D_R + log B))` steps): computes `X_tgt = γ⁻² (x - r)`.
   - `tateTailTruncFn` (`O((K+1)³ · poly(D_R + log B))` steps): computes the truncated Tate
     abscissa tail `X_tail(U, t)` mod `S^(K+1)` agreeing with `SeriesOps.tateTailTrunc`.
   - `pointBranchRecurseFn` (`O((K+1)⁴ · poly(D_R + log B))` steps,
     `O((K+1)·D_R + poly(D_R + log B))` space): exact agreement with `SeriesOps.pointBranchRecurse`
     and `ECIdentity.TateParameter.exists_unique_parameter` modulo `S^(K+1)`.

3. **Section 3 (`Lemma101VM`)**:
   - Explicit `SpaceRuns` specifications for every outer-stage VM routine (`seriesMulVM`,
     `seriesInvVM`, `seriesCompVM`, `hornerEvalVM`, `lateDivVM`, `lagrangePolyVM`,
     `tateRecurseVM`, `pointBranchRecurseVM`) and unified Lemma 10.1 complexity summary.
-/

namespace Sqrt12.OuterArrayVM

open ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT ECSolve.TraceCRT.BinaryPT.StackVM
open Sqrt12.TwoZoneTape Sqrt12.TwoZoneDSL Sqrt12.PTKit Sqrt12.PadicLift Sqrt12.SeriesOps
open Sqrt12.ArrayScanVM

/-!
## 0. Column-Level Helpers for AoS Scans and Series Operations
-/

section ColumnHelpers

lemma evalColSeries_runScan_ne {op a b c : ℕ} {ctx : RingCtx} {K B : ℕ} {ctrl : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B ctrl rs) {s : ℕ} (hs : s < numSlots)
    (hne : s ≠ a) (hne17 : op = 17 → s ≠ b) :
    evalColSeries (ctxPoly ctx.1 ctx.2) ctx s K (runScanFn op a b c (ctrl, rs)).2 =
      evalColSeries (ctxPoly ctx.1 ctx.2) ctx s K rs := by
  funext ⟨j, hj⟩
  simp only [evalColSeries, runScanFn_readEntry_ne hv hj hs hne hne17]

lemma evalColSeries_runScan_zero {a b c : ℕ} {ctx : RingCtx} {K B : ℕ} {ctrl : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B ctrl rs) (ha : a < numSlots) :
    evalColSeries (ctxPoly ctx.1 ctx.2) ctx a K (runScanFn 0 a b c (ctrl, rs)).2 = seriesZero := by
  funext ⟨j, hj⟩
  simp only [evalColSeries, seriesZero, runScanFn_readEntry_zero hv hj ha, evalElem_rZero]

lemma evalColSeries_runScan_copy {a b c : ℕ} {ctx : RingCtx} {K B : ℕ} {ctrl : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B ctrl rs) (ha : a < numSlots) :
    evalColSeries (ctxPoly ctx.1 ctx.2) ctx a K (runScanFn 1 a b c (ctrl, rs)).2 =
      evalColSeries (ctxPoly ctx.1 ctx.2) ctx b K rs := by
  funext ⟨j, hj⟩
  simp only [evalColSeries, runScanFn_readEntry_copy hv hj ha]

lemma evalColSeries_runScan_constSReg {a b c : ℕ} {ctx : RingCtx} {K B : ℕ} {ctrl : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B ctrl rs) (ha : a < numSlots) :
    evalColSeries (ctxPoly ctx.1 ctx.2) ctx a K (runScanFn 2 a b c (ctrl, rs)).2 =
      seriesConst (evalElem (ctxPoly ctx.1 ctx.2) (getSReg ctrl b)) := by
  funext ⟨j, hj⟩
  simp only [evalColSeries, seriesConst, runScanFn_readEntry_constSReg hv hj ha]
  split_ifs
  · rfl
  · exact evalElem_rZero _ _

lemma evalColSeries_runScan_constNat {a b c : ℕ} {ctx : RingCtx} {K B : ℕ} {ctrl : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B ctrl rs) (ha : a < numSlots) (hm : 0 < ctx.2.length) :
    evalColSeries (ctxPoly ctx.1 ctx.2) ctx a K (runScanFn 18 a b c (ctrl, rs)).2 =
      seriesConst (b : AdjoinRoot (ctxPoly ctx.1 ctx.2)) := by
  funext ⟨j, hj⟩
  simp only [evalColSeries, seriesConst, runScanFn_readEntry_constNat hv hj ha]
  split_ifs
  · exact evalElem_rConst _ hm b
  · exact evalElem_rZero _ _

lemma evalColSeries_runScan_add {a b c : ℕ} {ctx : RingCtx} {K B : ℕ} {ctrl : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B ctrl rs) (ha : a < numSlots) :
    evalColSeries (ctxPoly ctx.1 ctx.2) ctx a K (runScanFn 3 a b c (ctrl, rs)).2 =
      seriesAdd (evalColSeries (ctxPoly ctx.1 ctx.2) ctx b K rs)
                (evalColSeries (ctxPoly ctx.1 ctx.2) ctx c K rs) := by
  funext ⟨j, hj⟩
  simp only [evalColSeries, seriesAdd, runScanFn_readEntry_add hv hj ha]
  exact evalElem_rAdd _ (by rw [(readEntry_valid hv hj b).1, (readEntry_valid hv hj c).1])

lemma evalColSeries_runScan_sub {a b c : ℕ} {ctx : RingCtx} {K B : ℕ} {ctrl : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B ctrl rs) (ha : a < numSlots) :
    evalColSeries (ctxPoly ctx.1 ctx.2) ctx a K (runScanFn 4 a b c (ctrl, rs)).2 =
      seriesSub (evalColSeries (ctxPoly ctx.1 ctx.2) ctx b K rs)
                (evalColSeries (ctxPoly ctx.1 ctx.2) ctx c K rs) := by
  funext ⟨j, hj⟩
  simp only [evalColSeries, seriesSub, runScanFn_readEntry_sub hv hj ha]
  exact evalElem_rSub hv.1.2.1.1 _ (by rw [(readEntry_valid hv hj b).1, (readEntry_valid hv hj c).1])

lemma evalColSeries_runScan_scaleNat {a b c : ℕ} {ctx : RingCtx} {K B : ℕ} {ctrl : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B ctrl rs) (ha : a < numSlots) :
    evalColSeries (ctxPoly ctx.1 ctx.2) ctx a K (runScanFn 7 a b c (ctrl, rs)).2 =
      seriesScale (b : AdjoinRoot (ctxPoly ctx.1 ctx.2))
                  (evalColSeries (ctxPoly ctx.1 ctx.2) ctx c K rs) := by
  funext ⟨j, hj⟩
  simp only [evalColSeries, seriesScale, runScanFn_readEntry_scaleNat hv hj ha]
  exact evalElem_rScalar _ b _

lemma evalColSeries_runScan_scaleIReg {a b c : ℕ} {ctx : RingCtx} {K B : ℕ} {ctrl : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B ctrl rs) (ha : a < numSlots) (hb : b < numIRegs) (hb0 : b ≠ 0) :
    evalColSeries (ctxPoly ctx.1 ctx.2) ctx a K (runScanFn 8 a b c (ctrl, rs)).2 =
      seriesScale ((getIReg ctrl b : ℕ) : AdjoinRoot (ctxPoly ctx.1 ctx.2))
                  (evalColSeries (ctxPoly ctx.1 ctx.2) ctx c K rs) := by
  funext ⟨j, hj⟩
  simp only [evalColSeries, seriesScale, runScanFn_readEntry_scaleIReg hv hj ha hb hb0]
  exact evalElem_rScalar _ _ _

lemma evalColSeries_runScan_writeAddAt {a b c : ℕ} {ctx : RingCtx} {K B : ℕ} {ctrl : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B ctrl rs) (ha : a < numSlots) (hb : b < numIRegs) (hb0 : b ≠ 0) :
    evalColSeries (ctxPoly ctx.1 ctx.2) ctx a K (runScanFn 12 a b c (ctrl, rs)).2 =
      seriesUpdateAdd (evalColSeries (ctxPoly ctx.1 ctx.2) ctx a K rs)
        (getIReg ctrl b) (evalElem (ctxPoly ctx.1 ctx.2) (getSReg ctrl c)) := by
  funext ⟨j, hj⟩
  simp only [evalColSeries, seriesUpdateAdd, runScanFn_readEntry_writeAddAt hv hj ha hb hb0]
  split_ifs with h
  · exact evalElem_rAdd _ (by rw [(readEntry_valid hv hj a).1, (getSReg_valid hv.1 c).1])
  · rfl

lemma evalColSeries_seriesMul_ne {dst a b scratch K B : ℕ} {ctx : RingCtx} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs)
    (hdst : dst < numSlots) (ha : a < numSlots) (hb : b < numSlots) (hscr : scratch < numSlots)
    (hda : dst ≠ a) (hdb : dst ≠ b) (hds : dst ≠ scratch)
    (hsa : scratch ≠ a) (hsb : scratch ≠ b)
    {s : ℕ} (hs : s < numSlots) (hsd : s ≠ dst) (hss : s ≠ scratch) :
    evalColSeries (ctxPoly ctx.1 ctx.2) ctx s K (seriesMulFn dst a b scratch (c, rs)).2 =
      evalColSeries (ctxPoly ctx.1 ctx.2) ctx s K rs := by
  have h := (seriesMulFn_agrees hv hdst ha hb hscr hda hdb hds hsa hsb).2 s hs hsd hss
  funext ⟨j, hj⟩
  simp only [evalColSeries, h j hj]

lemma evalColSeries_seriesInv_ne {dst src revScratch inv0Reg K B : ℕ}
    {ctx : RingCtx} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs)
    (hdst : dst < numSlots) (hsrc : src < numSlots) (hrev : revScratch < numSlots)
    (hds : dst ≠ src) (hdr : dst ≠ revScratch) (hsr : revScratch ≠ src)
    (hinv_lt : inv0Reg < numSRegs) (hinv0 : inv0Reg ≠ 0) (hinv1 : inv0Reg ≠ 1)
    {s : ℕ} (hs : s < numSlots) (hsd : s ≠ dst) (hsr' : s ≠ revScratch) :
    evalColSeries (ctxPoly ctx.1 ctx.2) ctx s K (seriesInvFn dst src revScratch inv0Reg (c, rs)).2 =
      evalColSeries (ctxPoly ctx.1 ctx.2) ctx s K rs := by
  have h := (seriesInvFn_agrees hv hdst hsrc hrev hds hdr hsr hinv_lt hinv0 hinv1).2.1 s hs hsd hsr'
  funext ⟨j, hj⟩
  simp only [evalColSeries, h j hj]

lemma evalColSeries_seriesComp_ne {dst f g tmp mulScratch K B : ℕ}
    {ctx : RingCtx} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs)
    (hdst : dst < numSlots) (hf : f < numSlots) (hg : g < numSlots)
    (htmp : tmp < numSlots) (hmul : mulScratch < numSlots)
    (hdf : dst ≠ f) (hdg : dst ≠ g) (hdt : dst ≠ tmp) (hdm : dst ≠ mulScratch)
    (htf : tmp ≠ f) (htg : tmp ≠ g) (htm : tmp ≠ mulScratch)
    (hmf : mulScratch ≠ f) (hmg : mulScratch ≠ g)
    {s : ℕ} (hs : s < numSlots) (hsd : s ≠ dst) (hst : s ≠ tmp) (hsm : s ≠ mulScratch) :
    evalColSeries (ctxPoly ctx.1 ctx.2) ctx s K (seriesCompFn dst f g tmp mulScratch (c, rs)).2 =
      evalColSeries (ctxPoly ctx.1 ctx.2) ctx s K rs := by
  have h := (seriesCompFn_agrees hv hdst hf hg htmp hmul hdf hdg hdt hdm htf htg htm hmf hmg).2.1
    s hs hsd hst hsm
  funext ⟨j, hj⟩
  simp only [evalColSeries, h j hj]

/-- Helper for composing `Realizes` with the right-hand function first (matching `F₂ ∘ F₁`). -/
lemma Realizes.compR {F₁ F₂ : Ctrl × List Row → Ctrl × List Row} {d₁ d₂ d : ℕ}
    (h₂ : Realizes F₂ d₂) (h₁ : Realizes F₁ d₁) (hp₁ : ValidPres F₁)
    (hd₁ : d₁ ≤ d) (hd₂ : d₂ ≤ d) : Realizes (F₂ ∘ F₁) d :=
  (h₁.seq hp₁ h₂).mono_deg (max_le hd₁ hd₂)

/-- Helper for composing `getIReg` preservation along `F₂ ∘ F₁` in O(1) proof size. -/
lemma keep_ireg_comp {F₁ F₂ : Ctrl × List Row → Ctrl × List Row} {ctx : RingCtx} {L B r : ℕ}
    (hp₁ : ValidPres F₁)
    (h₂ : ∀ c rs, ValidState ctx L B c rs → getIReg (F₂ (c, rs)).1 r = getIReg c r)
    (h₁ : ∀ c rs, ValidState ctx L B c rs → getIReg (F₁ (c, rs)).1 r = getIReg c r) :
    ∀ c rs, ValidState ctx L B c rs → getIReg ((F₂ ∘ F₁) (c, rs)).1 r = getIReg c r :=
  fun c rs hv => by
    dsimp only [Function.comp_apply]
    rw [h₂ _ _ (hp₁ ctx L B c rs hv), h₁ c rs hv]

/-- Transfer `ValidState` along an explicit equation `F (c, rs) = (c', rs')` without unfolding `F`. -/
lemma validPres_of_eq {F : Ctrl × List Row → Ctrl × List Row} (hp : ValidPres F)
    {ctx : RingCtx} {L B : ℕ} {c c' : Ctrl} {rs rs' : List Row}
    (hv : ValidState ctx L B c rs) (heq : F (c, rs) = (c', rs')) :
    ValidState ctx L B c' rs' := by
  have h := hp ctx L B c rs hv; rw [heq] at h; exact h

/-- Bundled step lemma for `seriesMulFn` given an explicit pair equation `seriesMulFn ... = (c', rs')`. -/
lemma step_seriesMul {dst a b scr K B : ℕ} {ctx : RingCtx} {c c' : Ctrl} {rs rs' : List Row}
    (hv : ValidState ctx (K + 1) B c rs)
    (heq : seriesMulFn dst a b scr (c, rs) = (c', rs'))
    (hdst : dst < numSlots := by unfold numSlots; omega)
    (ha : a < numSlots := by unfold numSlots; omega)
    (hb : b < numSlots := by unfold numSlots; omega)
    (hscr : scr < numSlots := by unfold numSlots; omega)
    (hda : dst ≠ a := by decide) (hdb : dst ≠ b := by decide) (hds : dst ≠ scr := by decide)
    (hsa : scr ≠ a := by decide) (hsb : scr ≠ b := by decide) :
    ValidState ctx (K + 1) B c' rs' ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → getIReg c' k = getIReg c k) ∧
    (∀ sr < numSRegs, sr ≠ 0 → sr ≠ 1 → getSReg c' sr = getSReg c sr) ∧
    evalColSeries (ctxPoly ctx.1 ctx.2) ctx dst K rs' =
      seriesMul (evalColSeries (ctxPoly ctx.1 ctx.2) ctx a K rs)
                (evalColSeries (ctxPoly ctx.1 ctx.2) ctx b K rs) ∧
    (∀ s < numSlots, s ≠ dst → s ≠ scr →
      evalColSeries (ctxPoly ctx.1 ctx.2) ctx s K rs' =
        evalColSeries (ctxPoly ctx.1 ctx.2) ctx s K rs) := by
  have hv' := validPres_of_eq (validPres_seriesMul dst a b scr) hv heq
  have hag := seriesMulFn_agrees (dst := dst) (a := a) (b := b) (scratch := scr) hv hdst ha hb hscr hda hdb hds hsa hsb
  refine ⟨hv',
    fun k hk h0 h1 => by have h := seriesMulFn_getIReg_ne (dst := dst) (a := a) (b := b) (scratch := scr) hv hk h0 h1; rwa [heq] at h,
    fun sr hsr h0 h1 => by have h := seriesMulFn_getSReg_ne (dst := dst) (a := a) (b := b) (scratch := scr) hv hsr h0 h1; rwa [heq] at h,
    by have h := hag.1; rwa [heq] at h,
    fun s hs hsd hss => by
      have h := evalColSeries_seriesMul_ne (dst := dst) (a := a) (b := b) (scratch := scr) hv hdst ha hb hscr hda hdb hds hsa hsb hs hsd hss
      rwa [heq] at h⟩

/-- Bundled step lemma for `seriesCompFn` given an explicit pair equation `seriesCompFn ... = (c', rs')`. -/
lemma step_seriesComp {dst f g tmp ms K B : ℕ} {ctx : RingCtx} {c c' : Ctrl} {rs rs' : List Row}
    (hv : ValidState ctx (K + 1) B c rs)
    (heq : seriesCompFn dst f g tmp ms (c, rs) = (c', rs'))
    (hdst : dst < numSlots := by unfold numSlots; omega)
    (hf : f < numSlots := by unfold numSlots; omega)
    (hg : g < numSlots := by unfold numSlots; omega)
    (htmp : tmp < numSlots := by unfold numSlots; omega)
    (hms : ms < numSlots := by unfold numSlots; omega)
    (hdf : dst ≠ f := by decide) (hdg : dst ≠ g := by decide) (hdt : dst ≠ tmp := by decide) (hdm : dst ≠ ms := by decide)
    (htf : tmp ≠ f := by decide) (htg : tmp ≠ g := by decide) (htm : tmp ≠ ms := by decide)
    (hmf : ms ≠ f := by decide) (hmg : ms ≠ g := by decide) :
    ValidState ctx (K + 1) B c' rs' ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 8 → getIReg c' k = getIReg c k) ∧
    (∀ sr < numSRegs, sr ≠ 0 → sr ≠ 1 → getSReg c' sr = getSReg c sr) ∧
    evalColSeries (ctxPoly ctx.1 ctx.2) ctx dst K rs' =
      seriesComp (evalColSeries (ctxPoly ctx.1 ctx.2) ctx f K rs)
                 (evalColSeries (ctxPoly ctx.1 ctx.2) ctx g K rs) ∧
    (∀ s < numSlots, s ≠ dst → s ≠ tmp → s ≠ ms →
      evalColSeries (ctxPoly ctx.1 ctx.2) ctx s K rs' =
        evalColSeries (ctxPoly ctx.1 ctx.2) ctx s K rs) := by
  have hv' := validPres_of_eq (validPres_seriesComp dst f g tmp ms) hv heq
  have hag := seriesCompFn_agrees (dst := dst) (f := f) (g := g) (tmp := tmp) (mulScratch := ms)
    hv hdst hf hg htmp hms hdf hdg hdt hdm htf htg htm hmf hmg
  refine ⟨hv',
    fun k hk h0 h1 h2 h8 => by have h := hag.2.2.1 k hk h0 h1 h2 h8; rwa [heq] at h,
    fun sr hsr h0 h1 => by have h := hag.2.2.2 sr hsr h0 h1; rwa [heq] at h,
    by have h := hag.1; rwa [heq] at h,
    fun s hs hsd hst hsm => by
      have h := evalColSeries_seriesComp_ne (dst := dst) (f := f) (g := g) (tmp := tmp) (mulScratch := ms)
        hv hdst hf hg htmp hms hdf hdg hdt hdm htf htg htm hmf hmg hs hsd hst hsm
      rwa [heq] at h⟩

/-- Bundled step lemma for `seriesInvFn` given an explicit pair equation `seriesInvFn ... = (c', rs')`. -/
lemma step_seriesInv {dst src rev inv0 K B : ℕ} {ctx : RingCtx} {c c' : Ctrl} {rs rs' : List Row}
    (hv : ValidState ctx (K + 1) B c rs)
    (heq : seriesInvFn dst src rev inv0 (c, rs) = (c', rs'))
    (hdst : dst < numSlots := by unfold numSlots; omega)
    (hsrc : src < numSlots := by unfold numSlots; omega)
    (hrev : rev < numSlots := by unfold numSlots; omega)
    (hds : dst ≠ src := by decide) (hdr : dst ≠ rev := by decide) (hsr : rev ≠ src := by decide)
    (hinv_lt : inv0 < numSRegs := by unfold numSRegs; omega)
    (hinv0 : inv0 ≠ 0 := by decide) (hinv1 : inv0 ≠ 1 := by decide) :
    ValidState ctx (K + 1) B c' rs' ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 8 → getIReg c' k = getIReg c k) ∧
    (∀ sr < numSRegs, sr ≠ 0 → sr ≠ 1 → getSReg c' sr = getSReg c sr) ∧
    evalColSeries (ctxPoly ctx.1 ctx.2) ctx dst K rs' =
      seriesInv (evalColSeries (ctxPoly ctx.1 ctx.2) ctx src K rs)
                (evalElem (ctxPoly ctx.1 ctx.2) (getSReg c inv0)) ∧
    (∀ s < numSlots, s ≠ dst → s ≠ rev →
      evalColSeries (ctxPoly ctx.1 ctx.2) ctx s K rs' =
        evalColSeries (ctxPoly ctx.1 ctx.2) ctx s K rs) := by
  have hv' := validPres_of_eq (validPres_seriesInv dst src rev inv0) hv heq
  have hag := seriesInvFn_agrees (dst := dst) (src := src) (revScratch := rev) (inv0Reg := inv0)
    hv hdst hsrc hrev hds hdr hsr hinv_lt hinv0 hinv1
  refine ⟨hv',
    fun k hk h0 h1 h8 => by have h := hag.2.2.1 k hk h0 h1 h8; rwa [heq] at h,
    fun sr hsr h0 h1 => by have h := hag.2.2.2 sr hsr h0 h1; rwa [heq] at h,
    by have h := hag.1; rwa [heq] at h,
    fun s hs hsd hsr' => by
      have h := evalColSeries_seriesInv_ne (dst := dst) (src := src) (revScratch := rev) (inv0Reg := inv0)
        hv hdst hsrc hrev hds hdr hsr hinv_lt hinv0 hinv1 hs hsd hsr'
      rwa [heq] at h⟩

/-- Bundled step lemma for a pure `runScanFn` (`op ≠ 17`, does not write scalar registers). -/
lemma step_runScan_pure {op a b d K B : ℕ} {ctx : RingCtx} {c c' : Ctrl} {rs rs' : List Row}
    (hv : ValidState ctx (K + 1) B c rs)
    (heq : runScanFn op a b d (c, rs) = (c', rs'))
    (hpure : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 7 ∨
             op = 8 ∨ op = 11 ∨ op = 12 ∨ op = 16 ∨ op = 17 ∨ op = 18 ∨ op = 19)
    (hne17 : op ≠ 17) :
    ValidState ctx (K + 1) B c' rs' ∧
    (∀ k < numIRegs, k ≠ 0 → getIReg c' k = getIReg c k) ∧
    (∀ sr, getSReg c' sr = getSReg c sr) ∧
    (∀ s < numSlots, s ≠ a →
      evalColSeries (ctxPoly ctx.1 ctx.2) ctx s K rs' =
        evalColSeries (ctxPoly ctx.1 ctx.2) ctx s K rs) := by
  have hv' := validPres_of_eq (ValidPres.runScan op a b d) hv heq
  refine ⟨hv',
    fun k hk h0 => by have h := runScanFn_getIReg_ne op a b d hv hk h0; rwa [heq] at h,
    fun sr => by have h := runScanFn_getSReg_of_pure (op := op) (a := a) (b := b) (c := d) (ctrl := c) (rs := rs) (sr := sr) hpure; rwa [heq] at h,
    fun s hs hsa => by have h := evalColSeries_runScan_ne (op := op) (a := a) (b := b) (c := d) hv hs hsa (fun h17 => absurd h17 hne17); rwa [heq] at h⟩

/-- Bundled step lemma for `runScanFn 10 slot idxReg dstSReg`. -/
lemma step_runScan_readAt {slot idxReg dstSReg K B : ℕ} {ctx : RingCtx} {c c' : Ctrl} {rs rs' : List Row}
    (hv : ValidState ctx (K + 1) B c rs)
    (heq : runScanFn 10 slot idxReg dstSReg (c, rs) = (c', rs'))
    (hi : idxReg < numIRegs := by unfold numIRegs; omega) (hi0 : idxReg ≠ 0 := by decide)
    (hd : dstSReg < numSRegs := by unfold numSRegs; omega)
    (hidx : getIReg c idxReg < K + 1) :
    ValidState ctx (K + 1) B c' rs' ∧
    rs' = rs ∧
    (∀ k < numIRegs, k ≠ 0 → getIReg c' k = getIReg c k) ∧
    (∀ sr < numSRegs, sr ≠ dstSReg → getSReg c' sr = getSReg c sr) ∧
    getSReg c' dstSReg = readEntry ctx rs (getIReg c idxReg) slot := by
  have hv' := validPres_of_eq (ValidPres.runScan 10 slot idxReg dstSReg) hv heq
  have hrows : rs' = rs := by
    have h := runScanFn_rows_eq (op := 10) (a := slot) (b := idxReg) (c := dstSReg) (Or.inl rfl) c rs
    rwa [heq] at h
  have hread : getSReg c' dstSReg = readEntry ctx rs (getIReg c idxReg) slot := by
    have h := runScanFn_readAt (a := slot) (b := idxReg) (c := dstSReg) hv hi hi0 hd hidx
    rwa [heq] at h
  refine ⟨hv', hrows,
    fun k hk h0 => by have h := runScanFn_getIReg_ne 10 slot idxReg dstSReg hv hk h0; rwa [heq] at h,
    fun sr hsr hne => by
      have h := runScanFn_getSReg_ne (op := 10) (a := slot) (b := idxReg) (c := dstSReg) hv hsr
        ⟨fun h => by omega, fun _ => hne, fun h => by omega, fun h => by omega, fun h => by omega⟩
      rwa [heq] at h,
    hread⟩

/-- Copy scalar register `src` into scalar register `dst`. -/
def copySRegFn (dst src : ℕ) (c : Ctrl) : Ctrl := setSReg c dst (getSReg c src)

lemma validPres_copySReg (dst src : ℕ) : ValidPres (fun st => (copySRegFn dst src st.1, st.2)) :=
  fun _ _ _ _ _ hv => ⟨validCtrl_setSReg hv.1 (getSReg_valid hv.1 src), hv.2⟩

lemma realizes_copySReg (dst src : ℕ) : Realizes (fun st => (copySRegFn dst src st.1, st.2)) 0 :=
  Realizes.of_ctrl (P_setSReg P_self dst (P_getSReg P_self src))

end ColumnHelpers

/-!
## 1. Space-Bounded Tate 5-Equation Recursion (`tateRecurseVM`)

Slot allocation (`22 < 24 = numSlots`):
- Family inputs (read-only): `a1 = 0, a2 = 1, a3 = 2, a4 = 3, a6 = 4`
- State `(γ, w, r, z, t)`: `γ = 5, w = 6, r = 7, z = 8, t = 9`
- Precomputed Tate invariants: `A4 = 10, A6 = 11`
- Shared per-step temps: `twoW = 12, r2 = 13, γ2 = 14, γ4 = 15`
- Working temps: `acc = 16, t1 = 17, t2 = 18, t3 = 19, compTmp = 20, mulScr = 21`
- Loop register: `ireg 3 = m ∈ {1, ..., K}` (with `ireg 2` used by `seriesComp`, `ireg 1` by `seriesMul`)
- Residual/correction scalar registers: `sregs 3, 4, 5, 6, 7` (untouched by `seriesMul` and `seriesComp`!)
-/

section TateRecurseVM

/-- Extract `TruncFamily` from AoS slots `0, 1, 2, 3, 4`. -/
noncomputable def evalTateFamily (ctx : RingCtx) (K : ℕ) (rs : List Row) :
    TruncFamily (AdjoinRoot (ctxPoly ctx.1 ctx.2)) K where
  a1 := evalColSeries (ctxPoly ctx.1 ctx.2) ctx 0 K rs
  a2 := evalColSeries (ctxPoly ctx.1 ctx.2) ctx 1 K rs
  a3 := evalColSeries (ctxPoly ctx.1 ctx.2) ctx 2 K rs
  a4 := evalColSeries (ctxPoly ctx.1 ctx.2) ctx 3 K rs
  a6 := evalColSeries (ctxPoly ctx.1 ctx.2) ctx 4 K rs

/-- Extract `TateState` `(γ, w, r, z, t)` from AoS slots `5, 6, 7, 8, 9`. -/
noncomputable def evalTateState (ctx : RingCtx) (K : ℕ) (rs : List Row) :
    TateState (AdjoinRoot (ctxPoly ctx.1 ctx.2)) K where
  γ := evalColSeries (ctxPoly ctx.1 ctx.2) ctx 5 K rs
  w := evalColSeries (ctxPoly ctx.1 ctx.2) ctx 6 K rs
  r := evalColSeries (ctxPoly ctx.1 ctx.2) ctx 7 K rs
  z := evalColSeries (ctxPoly ctx.1 ctx.2) ctx 8 K rs
  t := evalColSeries (ctxPoly ctx.1 ctx.2) ctx 9 K rs

private lemma evalTateFamily_eq_of {ctx : RingCtx} {K : ℕ} {rs1 rs2 : List Row}
    (h : ∀ s < 5, evalColSeries (ctxPoly ctx.1 ctx.2) ctx s K rs1 =
      evalColSeries (ctxPoly ctx.1 ctx.2) ctx s K rs2) :
    evalTateFamily ctx K rs1 = evalTateFamily ctx K rs2 := by
  unfold evalTateFamily
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega)]

private lemma evalTateState_eq_of {ctx : RingCtx} {K : ℕ} {rs1 rs2 : List Row}
    (h : ∀ s, 5 ≤ s → s < 10 → evalColSeries (ctxPoly ctx.1 ctx.2) ctx s K rs1 =
      evalColSeries (ctxPoly ctx.1 ctx.2) ctx s K rs2) :
    evalTateState ctx K rs1 = evalTateState ctx K rs2 := by
  unfold evalTateState
  rw [h 5 (by omega) (by omega), h 6 (by omega) (by omega), h 7 (by omega) (by omega),
      h 8 (by omega) (by omega), h 9 (by omega) (by omega)]

/-! ### 1.1 Precomputing Universal Tate Invariants `A₄(t)` and `A₆(t)` without Factoring -/

/-- Initialize `slot 10 := tateA4Trunc K` and `slot 11 := tateA6Trunc K` in `O((K+1)^2)` scans. -/
def tateInitA4A6Fn : Ctrl × List Row → Ctrl × List Row :=
  (forReg1UpFn 3 (runScanFn 17 10 11 3)) ∘ (runScanFn 0 11 0 0) ∘ (runScanFn 0 10 0 0)

theorem validPres_tateInitA4A6 : ValidPres tateInitA4A6Fn :=
  (ValidPres.forReg1Up (by decide) (ValidPres.runScan 17 10 11 3)).compR
    ((ValidPres.runScan 0 11 0 0).compR (ValidPres.runScan 0 10 0 0))

theorem realizes_tateInitA4A6 : Realizes tateInitA4A6Fn 2 := by
  unfold tateInitA4A6Fn
  have hloop : Realizes (forReg1UpFn 3 (runScanFn 17 10 11 3)) 2 :=
    Realizes.forReg1Up (by unfold numIRegs; omega) (by decide)
      (Realizes.runScan 17 10 11 3) (ValidPres.runScan 17 10 11 3)
      (fun _ _ _ _ _ hv => runScanFn_getIReg_ne 17 10 11 3 hv (by unfold numIRegs; omega) (by decide))
  exact Realizes.compR hloop
    (Realizes.compR (Realizes.runScan 0 11 0 0) (Realizes.runScan 0 10 0 0)
      (ValidPres.runScan 0 10 0 0) le_rfl le_rfl)
    ((ValidPres.runScan 0 11 0 0).compR (ValidPres.runScan 0 10 0 0))
    (by omega) le_rfl

/-- Exact elementwise spec for opcode `17` on slots `10` and `11`. -/
private lemma runScanFn_op17_eval {ctx : RingCtx} {K B : ℕ} {ctrl : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B ctrl rs) (hm : 0 < ctx.2.length) {j : ℕ} (hj : j < K + 1) :
    let d := getIReg ctrl 3
    let fLift := ctxPoly ctx.1 ctx.2
    let rs' := (runScanFn 17 10 11 3 (ctrl, rs)).2
    evalElem fLift (readEntry ctx rs' j 10) =
      evalElem fLift (readEntry ctx rs j 10) -
        (if 0 < j ∧ 0 < d ∧ j % d = 0 then ((5 * (d * d * d) : ℕ) : AdjoinRoot fLift) else 0) ∧
    evalElem fLift (readEntry ctx rs' j 11) =
      evalElem fLift (readEntry ctx rs j 11) -
        (if 0 < j ∧ 0 < d ∧ j % d = 0 then (((d * d * d) * (5 + 7 * (d * d)) / 12 : ℕ) : AdjoinRoot fLift) else 0) := by
  dsimp only
  set d := getIReg ctrl 3
  set fLift := ctxPoly ctx.1 ctx.2
  have hjr : j < rs.length := by rw [hv.2.1]; exact hj
  have hjout : j < (runScanFn 17 10 11 3 (ctrl, rs)).2.length := by
    rw [runScanFn, scanList_length]; exact hjr
  have hpre := scanList_runScan_prefix (op := 17) (a := 10) (b := 11) (c := 3) hv j (Nat.le_of_lt hj)
  have hrj := hv.2.2 _ (List.getElem_mem hjr)
  have h10len : 10 < (rs[j]'hjr).length := by rw [hrj.1]; unfold numSlots; omega
  have h11len : 11 < (rs[j]'hjr).length := by rw [hrj.1]; unfold numSlots; omega
  have hrow_eq : (runScanFn 17 10 11 3 (ctrl, rs)).2[j]'hjout =
      (scanStepFn 17 10 11 3 ((scanList (scanStepFn 17 10 11 3) (zeroIRegFn 0 ctrl) (rs.take j)).1,
        rs[j]'hjr)).2 := scanList_getElem _ _ rs hjr
  have hread10 : readEntry ctx rs j 10 = getSlot ctx (rs[j]'hjr) 10 := by
    unfold readEntry; rw [List.getD_eq_getElem _ _ hjr]
  have hread11 : readEntry ctx rs j 11 = getSlot ctx (rs[j]'hjr) 11 := by
    unfold readEntry; rw [List.getD_eq_getElem _ _ hjr]
  have hread10' : readEntry ctx (runScanFn 17 10 11 3 (ctrl, rs)).2 j 10 =
      getSlot ctx ((runScanFn 17 10 11 3 (ctrl, rs)).2[j]'hjout) 10 := by
    unfold readEntry; rw [List.getD_eq_getElem _ _ hjout]
  have hread11' : readEntry ctx (runScanFn 17 10 11 3 (ctrl, rs)).2 j 11 =
      getSlot ctx ((runScanFn 17 10 11 3 (ctrl, rs)).2[j]'hjout) 11 := by
    unfold readEntry; rw [List.getD_eq_getElem _ _ hjout]
  rw [hread10', hread11', hread10, hread11, hrow_eq]
  simp only [scanStepFn, hpre.2.1, hpre.2.2 3 (by unfold numIRegs; omega) (by decide),
    hpre.1.1, modSafe_eq hv.1.2.1.1]
  split_ifs with hcond
  · have h10len1 : 10 < (setSlot (rs[j]'hjr) 10
        (rSub ctx.1 (getSlot ctx (rs[j]'hjr) 10)
          (rConst ctx.1 ctx.2.length (5 * (d * d * d))))).length := by
      simp [setSlot, h10len]
    have h11len1 : 11 < (setSlot (rs[j]'hjr) 10
        (rSub ctx.1 (getSlot ctx (rs[j]'hjr) 10)
          (rConst ctx.1 ctx.2.length (5 * (d * d * d))))).length := by
      simp [setSlot, h11len]
    constructor
    · rw [getSlot_setSlot_ne h10len1 (by decide), getSlot_setSlot_same h10len]
      have hl1 : (getSlot ctx (rs[j]'hjr) 10).length = ctx.2.length :=
        (getSlot_valid hv.1.2.1.1 hrj 10).1
      have hl2 : (rConst ctx.1 ctx.2.length (5 * (d * d * d))).length = ctx.2.length :=
        (rConst_valid hv.1.2.1.1 _).1
      rw [evalElem_rSub hv.1.2.1.1 fLift (by rw [hl1, hl2]), evalElem_rConst fLift hm]
    · rw [getSlot_setSlot_same h11len1, getSlot_setSlot_ne h11len (by decide)]
      have hl1 : (getSlot ctx (rs[j]'hjr) 11).length = ctx.2.length :=
        (getSlot_valid hv.1.2.1.1 hrj 11).1
      have hl2 : (rConst ctx.1 ctx.2.length ((d * d * d) * (5 + 7 * (d * d)) / 12)).length =
          ctx.2.length := (rConst_valid hv.1.2.1.1 _).1
      rw [evalElem_rSub hv.1.2.1.1 fLift (by rw [hl1, hl2]), evalElem_rConst fLift hm]
  · simp

/-- Exact agreement of `tateInitA4A6Fn` with `SeriesOps.tateA4Trunc` and `SeriesOps.tateA6Trunc`,
preserving all slots `s ∉ {10, 11}`. -/
theorem tateInitA4A6Fn_agrees {ctx : RingCtx} {K B : ℕ} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs) (hm : 0 < ctx.2.length) :
    evalColSeries (ctxPoly ctx.1 ctx.2) ctx 10 K (tateInitA4A6Fn (c, rs)).2 = tateA4Trunc K ∧
    evalColSeries (ctxPoly ctx.1 ctx.2) ctx 11 K (tateInitA4A6Fn (c, rs)).2 = tateA6Trunc K ∧
    (∀ s < numSlots, s ≠ 10 → s ≠ 11 →
      evalColSeries (ctxPoly ctx.1 ctx.2) ctx s K (tateInitA4A6Fn (c, rs)).2 =
        evalColSeries (ctxPoly ctx.1 ctx.2) ctx s K rs) := by
  set fLift := ctxPoly ctx.1 ctx.2
  have hv1 := ValidPres.runScan 0 10 0 0 ctx (K + 1) B c rs hv
  have hv2 := ValidPres.runScan 0 11 0 0 ctx (K + 1) B _ _ hv1
  let step : Ctrl × List Row → Ctrl × List Row := fun s =>
    let s' := runScanFn 17 10 11 3 s; (incIRegFn 3 s'.1, s'.2)
  let initSt : Ctrl × List Row :=
    (oneIRegFn 3 (runScanFn 0 11 0 0 (runScanFn 0 10 0 0 (c, rs))).1,
      (runScanFn 0 11 0 0 (runScanFn 0 10 0 0 (c, rs))).2)
  have hL4 : getIReg (runScanFn 0 11 0 0 (runScanFn 0 10 0 0 (c, rs))).1 4 = K + 1 :=
    hv2.1.2.2.2.2.2.1
  have hinv : ∀ n ≤ K,
      let st := step^[n] initSt
      ValidState ctx (K + 1) B st.1 st.2 ∧
      getIReg st.1 3 = n + 1 ∧
      (∀ s < numSlots, s ≠ 10 → s ≠ 11 →
        evalColSeries fLift ctx s K st.2 = evalColSeries fLift ctx s K rs) ∧
      (∀ j < K + 1,
        evalElem fLift (readEntry ctx st.2 j 10) =
          -(∑ d ∈ j.divisors.filter (· ≤ n), ((5 * (d * d * d) : ℕ) : AdjoinRoot fLift)) ∧
        evalElem fLift (readEntry ctx st.2 j 11) =
          -(∑ d ∈ j.divisors.filter (· ≤ n),
            (((d * d * d) * (5 + 7 * (d * d)) / 12 : ℕ) : AdjoinRoot fLift))) := by
    intro n hn
    induction n with
    | zero =>
      dsimp only [Function.iterate_zero_apply]
      have h3l : 3 < (runScanFn 0 11 0 0 (runScanFn 0 10 0 0 (c, rs))).1.2.1.length := by
        rw [hv2.1.2.2.2.1]; unfold numIRegs; omega
      refine ⟨⟨validCtrl_oneIRegFn hv2.1 (by decide), hv2.2⟩,
        by dsimp only [initSt, oneIRegFn]; rw [getIReg_setIReg_same h3l, hL4, if_pos (Nat.succ_pos K)],
        ?_, ?_⟩
      · intro s hs h10 h11
        dsimp only [initSt]
        rw [evalColSeries_runScan_ne hv1 hs h11 (by omega),
          evalColSeries_runScan_ne hv hs h10 (by omega)]
      · intro j hj
        have hfilt0 : j.divisors.filter (· ≤ 0) = ∅ := by
          ext d
          simp only [Finset.mem_filter, Nat.mem_divisors, Finset.notMem_empty, iff_false, not_and]
          intro hd hle
          have hd0 : d = 0 := Nat.eq_zero_of_le_zero hle
          subst hd0
          exact hd.2 (zero_dvd_iff.mp hd.1)
        dsimp only [initSt]
        simp only [hfilt0, Finset.sum_empty, neg_zero]
        constructor
        · rw [runScanFn_readEntry_ne hv1 hj (by unfold numSlots; omega) (by decide) (by omega),
            runScanFn_readEntry_zero hv hj (by unfold numSlots; omega), evalElem_rZero]
        · rw [runScanFn_readEntry_zero hv1 hj (by unfold numSlots; omega), evalElem_rZero]
    | succ n ih =>
      obtain ⟨hvn, hr3, hfrn, hvals⟩ := ih (Nat.le_of_succ_le hn)
      set st := step^[n] initSt
      have hsucc : step^[n + 1] initSt = step st := Function.iterate_succ_apply' step n initSt
      set s1 := runScanFn 17 10 11 3 st
      have hv_s1 : ValidState ctx (K + 1) B s1.1 s1.2 :=
        ValidPres.runScan 17 10 11 3 ctx (K + 1) B st.1 st.2 hvn
      have h3l : 3 < s1.1.2.1.length := by rw [hv_s1.1.2.2.2.1]; unfold numIRegs; omega
      have h4s1 : getIReg s1.1 4 = K + 1 := hv_s1.1.2.2.2.2.2.1
      rw [hsucc]
      change ValidState ctx (K + 1) B (incIRegFn 3 s1.1) s1.2 ∧
        getIReg (incIRegFn 3 s1.1) 3 = n + 2 ∧
        (∀ s < numSlots, s ≠ 10 → s ≠ 11 →
          evalColSeries fLift ctx s K s1.2 = evalColSeries fLift ctx s K rs) ∧ _
      refine ⟨⟨validCtrl_incIRegFn hv_s1.1 (by decide), hv_s1.2⟩,
        by
          rw [incIRegFn, getIReg_setIReg_same h3l, h4s1,
            runScanFn_getIReg_ne 17 10 11 3 hvn (by unfold numIRegs; omega) (by decide),
            hr3, if_pos (by omega)],
        fun s hs h10 h11 => by
          rw [evalColSeries_runScan_ne hvn hs h10 (fun _ => h11), hfrn s hs h10 h11],
        ?_⟩
      intro j hj
      have hop := runScanFn_op17_eval hvn hm hj
      dsimp only at hop
      rw [hr3] at hop
      obtain ⟨h10_prev, h11_prev⟩ := hvals j hj
      have hcond_iff : (0 < j ∧ 0 < n + 1 ∧ j % (n + 1) = 0) ↔ (n + 1) ∈ j.divisors := by
        rw [Nat.mem_divisors]
        constructor
        · rintro ⟨hj0, _, hmod⟩
          exact ⟨Nat.dvd_of_mod_eq_zero hmod, by omega⟩
        · rintro ⟨hdvd, hjne⟩
          exact ⟨by omega, Nat.succ_pos n, Nat.mod_eq_zero_of_dvd hdvd⟩
      by_cases hmem : n + 1 ∈ j.divisors
      · have hcond : 0 < j ∧ 0 < n + 1 ∧ j % (n + 1) = 0 := hcond_iff.mpr hmem
        have hfilt : j.divisors.filter (· ≤ n + 1) = insert (n + 1) (j.divisors.filter (· ≤ n)) := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hd, hle⟩
            rcases Nat.eq_or_lt_of_le hle with rfl | hlt
            · left; rfl
            · right; exact ⟨hd, by omega⟩
          · rintro (rfl | ⟨hd, hle⟩)
            · exact ⟨hmem, le_rfl⟩
            · exact ⟨hd, by omega⟩
        have hnotmem : n + 1 ∉ j.divisors.filter (· ≤ n) := by simp
        rw [hop.1, hop.2, if_pos hcond, if_pos hcond, h10_prev, h11_prev,
          hfilt, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
        exact ⟨by ring, by ring⟩
      · have hcond : ¬(0 < j ∧ 0 < n + 1 ∧ j % (n + 1) = 0) := fun h => hmem (hcond_iff.mp h)
        have hfilt : j.divisors.filter (· ≤ n + 1) = j.divisors.filter (· ≤ n) := by
          ext d
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hd, hle⟩
            rcases Nat.eq_or_lt_of_le hle with rfl | hlt
            · exact absurd hd hmem
            · exact ⟨hd, by omega⟩
          · rintro ⟨hd, hle⟩
            exact ⟨hd, by omega⟩
        rw [hop.1, hop.2, if_neg hcond, if_neg hcond, h10_prev, h11_prev, hfilt, sub_zero, sub_zero]
        exact ⟨rfl, rfl⟩
  have hfin := hinv K le_rfl
  unfold tateInitA4A6Fn forReg1UpFn
  dsimp only [Function.comp_apply]
  change evalColSeries fLift ctx 10 K (step^[getIReg (runScanFn 0 11 0 0 (runScanFn 0 10 0 0 (c, rs))).1 4 - 1] initSt).2 = _ ∧
    evalColSeries fLift ctx 11 K (step^[getIReg (runScanFn 0 11 0 0 (runScanFn 0 10 0 0 (c, rs))).1 4 - 1] initSt).2 = _ ∧ _
  rw [hL4, Nat.add_sub_cancel]
  refine ⟨?_, ?_, hfin.2.2.1⟩
  · funext ⟨j, hj⟩
    simp only [evalColSeries, tateA4Trunc, ECIdentity.TateChange.sigma]
    rw [(hfin.2.2.2 j hj).1]
    have hfilt : j.divisors.filter (· ≤ K) = j.divisors := by
      rw [Finset.filter_eq_self]
      intro d hd
      rw [Nat.mem_divisors] at hd
      exact (Nat.le_of_dvd (by omega) hd.1).trans (by omega)
    rw [hfilt, Nat.cast_sum, Finset.mul_sum]
    simp only [neg_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    push_cast; ring
  · funext ⟨j, hj⟩
    simp only [evalColSeries, tateA6Trunc, ECIdentity.TateChange.sixth]
    rw [(hfin.2.2.2 j hj).2]
    have hfilt : j.divisors.filter (· ≤ K) = j.divisors := by
      rw [Finset.filter_eq_self]
      intro d hd
      rw [Nat.mem_divisors] at hd
      exact (Nat.le_of_dvd (by omega) hd.1).trans (by omega)
    rw [hfilt, Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    have hpow3 : d ^ 3 = d * d * d := by ring
    have hpow2 : d ^ 2 = d * d := by ring
    rw [hpow3, hpow2]

/-! ### 1.2 Shared Residual Temps and 5-Equation Residual Evaluation at Degree `m = ireg 3` -/

/-- Compute shared residual temporaries: `twoW (12) := 2*w`, `r2 (13) := r*r`,
`γ2 (14) := γ*γ`, `γ4 (15) := γ2*γ2`. -/
def tateSharedFn : Ctrl × List Row → Ctrl × List Row :=
  (seriesMulFn 15 14 14 21) ∘
  (seriesMulFn 14 5 5 21) ∘
  (seriesMulFn 13 7 7 21) ∘
  (runScanFn 7 12 2 6)

theorem validPres_tateShared : ValidPres tateSharedFn :=
  (validPres_seriesMul 15 14 14 21).compR
    ((validPres_seriesMul 14 5 5 21).compR
      ((validPres_seriesMul 13 7 7 21).compR (ValidPres.runScan 7 12 2 6)))

theorem realizes_tateShared : Realizes tateSharedFn 2 :=
  Realizes.compR (realizes_seriesMul 15 14 14 21)
    (Realizes.compR (realizes_seriesMul 14 5 5 21)
      (Realizes.compR (realizes_seriesMul 13 7 7 21) (Realizes.runScan 7 12 2 6)
        (ValidPres.runScan 7 12 2 6) (by omega) le_rfl)
      ((validPres_seriesMul 13 7 7 21).compR (ValidPres.runScan 7 12 2 6)) le_rfl le_rfl)
    ((validPres_seriesMul 14 5 5 21).compR
      ((validPres_seriesMul 13 7 7 21).compR (ValidPres.runScan 7 12 2 6))) le_rfl le_rfl

lemma tateSharedFn_spec {ctx : RingCtx} {K B : ℕ} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs) :
    let st := tateSharedFn (c, rs)
    let fLift := ctxPoly ctx.1 ctx.2
    let γ := evalColSeries fLift ctx 5 K rs
    let w := evalColSeries fLift ctx 6 K rs
    let r := evalColSeries fLift ctx 7 K rs
    ValidState ctx (K + 1) B st.1 st.2 ∧
    getIReg st.1 3 = getIReg c 3 ∧
    (∀ s < 12, evalColSeries fLift ctx s K st.2 = evalColSeries fLift ctx s K rs) ∧
    evalColSeries fLift ctx 12 K st.2 = seriesScale (2 : AdjoinRoot fLift) w ∧
    evalColSeries fLift ctx 13 K st.2 = seriesMul r r ∧
    evalColSeries fLift ctx 14 K st.2 = seriesMul γ γ ∧
    evalColSeries fLift ctx 15 K st.2 = seriesMul (seriesMul γ γ) (seriesMul γ γ) := by
  dsimp only [tateSharedFn, Function.comp_apply]
  set fLift := ctxPoly ctx.1 ctx.2
  rcases hs1 : runScanFn 7 12 2 6 (c, rs) with ⟨c1, rs1⟩
  rcases hs2 : seriesMulFn 13 7 7 21 (c1, rs1) with ⟨c2, rs2⟩
  rcases hs3 : seriesMulFn 14 5 5 21 (c2, rs2) with ⟨c3, rs3⟩
  rcases hs4 : seriesMulFn 15 14 14 21 (c3, rs3) with ⟨c4, rs4⟩
  have hv1 := validPres_of_eq (ValidPres.runScan 7 12 2 6) hv hs1
  have hv2 := validPres_of_eq (validPres_seriesMul 13 7 7 21) hv1 hs2
  have hv3 := validPres_of_eq (validPres_seriesMul 14 5 5 21) hv2 hs3
  have hv4 := validPres_of_eq (validPres_seriesMul 15 14 14 21) hv3 hs4
  have hne1 : ∀ s < numSlots, s ≠ 12 → evalColSeries fLift ctx s K rs1 = evalColSeries fLift ctx s K rs :=
    fun s hs h12 => by
      have h := evalColSeries_runScan_ne (op := 7) (a := 12) (b := 2) (c := 6) hv hs h12 (by omega)
      rwa [hs1] at h
  have hne2 : ∀ s < numSlots, s ≠ 13 → s ≠ 21 → evalColSeries fLift ctx s K rs2 = evalColSeries fLift ctx s K rs1 :=
    fun s hs h13 h21 => by
      have h := evalColSeries_seriesMul_ne (dst := 13) (a := 7) (b := 7) (scratch := 21) hv1
        (by unfold numSlots; omega) (by unfold numSlots; omega) (by unfold numSlots; omega)
        (by unfold numSlots; omega) (by decide) (by decide) (by decide) (by decide) (by decide) hs h13 h21
      rwa [hs2] at h
  have hne3 : ∀ s < numSlots, s ≠ 14 → s ≠ 21 → evalColSeries fLift ctx s K rs3 = evalColSeries fLift ctx s K rs2 :=
    fun s hs h14 h21 => by
      have h := evalColSeries_seriesMul_ne (dst := 14) (a := 5) (b := 5) (scratch := 21) hv2
        (by unfold numSlots; omega) (by unfold numSlots; omega) (by unfold numSlots; omega)
        (by unfold numSlots; omega) (by decide) (by decide) (by decide) (by decide) (by decide) hs h14 h21
      rwa [hs3] at h
  have hne4 : ∀ s < numSlots, s ≠ 15 → s ≠ 21 → evalColSeries fLift ctx s K rs4 = evalColSeries fLift ctx s K rs3 :=
    fun s hs h15 h21 => by
      have h := evalColSeries_seriesMul_ne (dst := 15) (a := 14) (b := 14) (scratch := 21) hv3
        (by unfold numSlots; omega) (by unfold numSlots; omega) (by unfold numSlots; omega)
        (by unfold numSlots; omega) (by decide) (by decide) (by decide) (by decide) (by decide) hs h15 h21
      rwa [hs4] at h
  have h12_s1 : evalColSeries fLift ctx 12 K rs1 = seriesScale (2 : AdjoinRoot fLift) (evalColSeries fLift ctx 6 K rs) := by
    have h := evalColSeries_runScan_scaleNat hv (a := 12) (b := 2) (c := 6) (by unfold numSlots; omega)
    simpa only [hs1, fLift, Nat.cast_ofNat] using h
  have h13_s2 : evalColSeries fLift ctx 13 K rs2 =
      seriesMul (evalColSeries fLift ctx 7 K rs) (evalColSeries fLift ctx 7 K rs) := by
    have h := (seriesMulFn_agrees (dst := 13) (a := 7) (b := 7) (scratch := 21) hv1
      (by unfold numSlots; omega) (by unfold numSlots; omega) (by unfold numSlots; omega)
      (by unfold numSlots; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).1
    rw [hs2] at h; rw [h, hne1 7 (by unfold numSlots; omega) (by decide)]
  have h14_s3 : evalColSeries fLift ctx 14 K rs3 =
      seriesMul (evalColSeries fLift ctx 5 K rs) (evalColSeries fLift ctx 5 K rs) := by
    have h := (seriesMulFn_agrees (dst := 14) (a := 5) (b := 5) (scratch := 21) hv2
      (by unfold numSlots; omega) (by unfold numSlots; omega) (by unfold numSlots; omega)
      (by unfold numSlots; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).1
    rw [hs3] at h
    rw [h, hne2 5 (by unfold numSlots; omega) (by decide) (by decide),
      hne1 5 (by unfold numSlots; omega) (by decide)]
  have h15_s4 : evalColSeries fLift ctx 15 K rs4 =
      seriesMul (seriesMul (evalColSeries fLift ctx 5 K rs) (evalColSeries fLift ctx 5 K rs))
                (seriesMul (evalColSeries fLift ctx 5 K rs) (evalColSeries fLift ctx 5 K rs)) := by
    have h := (seriesMulFn_agrees (dst := 15) (a := 14) (b := 14) (scratch := 21) hv3
      (by unfold numSlots; omega) (by unfold numSlots; omega) (by unfold numSlots; omega)
      (by unfold numSlots; omega) (by decide) (by decide) (by decide) (by decide) (by decide)).1
    rw [hs4] at h; rw [h, h14_s3]
  have hr1 : getIReg c1 3 = getIReg c 3 := by
    have h := runScanFn_getIReg_ne 7 12 2 6 hv (k := 3) (by unfold numIRegs; omega) (by decide); rwa [hs1] at h
  have hr2 : getIReg c2 3 = getIReg c1 3 := by
    have h := seriesMulFn_getIReg_ne (dst := 13) (a := 7) (b := 7) (scratch := 21) hv1
      (k := 3) (by unfold numIRegs; omega) (by decide) (by decide); rwa [hs2] at h
  have hr3 : getIReg c3 3 = getIReg c2 3 := by
    have h := seriesMulFn_getIReg_ne (dst := 14) (a := 5) (b := 5) (scratch := 21) hv2
      (k := 3) (by unfold numIRegs; omega) (by decide) (by decide); rwa [hs3] at h
  have hr4 : getIReg c4 3 = getIReg c3 3 := by
    have h := seriesMulFn_getIReg_ne (dst := 15) (a := 14) (b := 14) (scratch := 21) hv3
      (k := 3) (by unfold numIRegs; omega) (by decide) (by decide); rwa [hs4] at h
  refine ⟨hv4, by rw [hr4, hr3, hr2, hr1], ?_, ?_, ?_, ?_, h15_s4⟩
  · intro s hs12
    have hs : s < numSlots := by unfold numSlots; omega
    rw [hne4 s hs (by omega) (by omega), hne3 s hs (by omega) (by omega),
      hne2 s hs (by omega) (by omega), hne1 s hs (by omega)]
  · rw [hne4 12 (by unfold numSlots; omega) (by decide) (by decide),
      hne3 12 (by unfold numSlots; omega) (by decide) (by decide),
      hne2 12 (by unfold numSlots; omega) (by decide) (by decide), h12_s1]
  · rw [hne4 13 (by unfold numSlots; omega) (by decide) (by decide),
      hne3 13 (by unfold numSlots; omega) (by decide) (by decide), h13_s2]
  · rw [hne4 14 (by unfold numSlots; omega) (by decide) (by decide), h14_s3]

/-- Evaluate `b1 = (a1 + twoW) - γ` into `slot 16`, then read `b1[ireg 3]` into `sreg 3`. -/
def tateB1AtMFn : Ctrl × List Row → Ctrl × List Row :=
  (runScanFn 10 16 3 3) ∘ (runScanFn 4 16 16 5) ∘ (runScanFn 3 16 0 12)

/-- Evaluate `b2 = ((a2 - w*a1) + 3*r) - w*w` into `slot 16`, then read `b2[ireg 3]` into `sreg 4`. -/
def tateB2AtMFn : Ctrl × List Row → Ctrl × List Row :=
  (runScanFn 10 16 3 4) ∘
  (runScanFn 4 16 16 17) ∘ (seriesMulFn 17 6 6 21) ∘
  (runScanFn 3 16 16 17) ∘ (runScanFn 7 17 3 7) ∘
  (runScanFn 4 16 1 17) ∘ (seriesMulFn 17 6 0 21)

/-- Evaluate `b3 = (a3 + r*a1) + 2*z` into `slot 16`, then read `b3[ireg 3]` into `sreg 5`. -/
def tateB3AtMFn : Ctrl × List Row → Ctrl × List Row :=
  (runScanFn 10 16 3 5) ∘
  (runScanFn 3 16 16 17) ∘ (runScanFn 7 17 2 8) ∘
  (runScanFn 3 16 2 17) ∘ (seriesMulFn 17 7 0 21)

/-- Evaluate `b4` into `slot 16`, then read `b4[ireg 3]` into `sreg 6`. -/
def tateB4AtMFn : Ctrl × List Row → Ctrl × List Row :=
  (runScanFn 10 16 3 6) ∘
  (runScanFn 4 16 16 17) ∘ (seriesMulFn 17 15 18 21) ∘ (seriesCompFn 18 10 9 20 21) ∘
  (runScanFn 4 16 16 17) ∘ (seriesMulFn 17 12 8 21) ∘
  (runScanFn 3 16 16 17) ∘ (runScanFn 7 17 3 13) ∘
  (runScanFn 4 16 16 17) ∘ (seriesMulFn 17 18 0 21) ∘ (runScanFn 3 18 8 17) ∘ (seriesMulFn 17 7 6 21) ∘
  (runScanFn 3 16 16 17) ∘ (seriesMulFn 17 18 1 21) ∘ (runScanFn 7 18 2 7) ∘
  (runScanFn 4 16 3 17) ∘ (seriesMulFn 17 6 2 21)

/-- Evaluate `b6` into `slot 16`, then read `b6[ireg 3]` into `sreg 7`. -/
def tateB6AtMFn : Ctrl × List Row → Ctrl × List Row :=
  (runScanFn 10 16 3 7) ∘
  (runScanFn 4 16 16 17) ∘ (seriesMulFn 17 19 18 21) ∘ (seriesCompFn 18 11 9 20 21) ∘
  (seriesMulFn 19 15 14 21) ∘
  (runScanFn 4 16 16 17) ∘ (seriesMulFn 17 8 8 21) ∘
  (runScanFn 4 16 16 17) ∘ (seriesMulFn 17 18 0 21) ∘ (seriesMulFn 18 7 8 21) ∘
  (runScanFn 4 16 16 17) ∘ (seriesMulFn 17 8 2 21) ∘
  (runScanFn 3 16 16 17) ∘ (seriesMulFn 17 13 7 21) ∘
  (runScanFn 3 16 16 17) ∘ (seriesMulFn 17 13 1 21) ∘
  (runScanFn 3 16 4 17) ∘ (seriesMulFn 17 7 3 21)

theorem validPres_tateB1AtM : ValidPres tateB1AtMFn :=
  (ValidPres.runScan 10 16 3 3).compR
    ((ValidPres.runScan 4 16 16 5).compR (ValidPres.runScan 3 16 0 12))

theorem validPres_tateB2AtM : ValidPres tateB2AtMFn :=
  (ValidPres.runScan 10 16 3 4).compR
    ((ValidPres.runScan 4 16 16 17).compR
      ((validPres_seriesMul 17 6 6 21).compR
        ((ValidPres.runScan 3 16 16 17).compR
          ((ValidPres.runScan 7 17 3 7).compR
            ((ValidPres.runScan 4 16 1 17).compR (validPres_seriesMul 17 6 0 21))))))

theorem validPres_tateB3AtM : ValidPres tateB3AtMFn :=
  (ValidPres.runScan 10 16 3 5).compR
    ((ValidPres.runScan 3 16 16 17).compR
      ((ValidPres.runScan 7 17 2 8).compR
        ((ValidPres.runScan 3 16 2 17).compR (validPres_seriesMul 17 7 0 21))))

theorem validPres_tateB4AtM : ValidPres tateB4AtMFn :=
  (ValidPres.runScan 10 16 3 6).compR
    ((ValidPres.runScan 4 16 16 17).compR
      ((validPres_seriesMul 17 15 18 21).compR
        ((validPres_seriesComp 18 10 9 20 21).compR
          ((ValidPres.runScan 4 16 16 17).compR
            ((validPres_seriesMul 17 12 8 21).compR
              ((ValidPres.runScan 3 16 16 17).compR
                ((ValidPres.runScan 7 17 3 13).compR
                  ((ValidPres.runScan 4 16 16 17).compR
                    ((validPres_seriesMul 17 18 0 21).compR
                      ((ValidPres.runScan 3 18 8 17).compR
                        ((validPres_seriesMul 17 7 6 21).compR
                          ((ValidPres.runScan 3 16 16 17).compR
                            ((validPres_seriesMul 17 18 1 21).compR
                              ((ValidPres.runScan 7 18 2 7).compR
                                ((ValidPres.runScan 4 16 3 17).compR
                                  (validPres_seriesMul 17 6 2 21))))))))))))))))

theorem validPres_tateB6AtM : ValidPres tateB6AtMFn :=
  (ValidPres.runScan 10 16 3 7).compR
    ((ValidPres.runScan 4 16 16 17).compR
      ((validPres_seriesMul 17 19 18 21).compR
        ((validPres_seriesComp 18 11 9 20 21).compR
          ((validPres_seriesMul 19 15 14 21).compR
            ((ValidPres.runScan 4 16 16 17).compR
              ((validPres_seriesMul 17 8 8 21).compR
                ((ValidPres.runScan 4 16 16 17).compR
                  ((validPres_seriesMul 17 18 0 21).compR
                    ((validPres_seriesMul 18 7 8 21).compR
                      ((ValidPres.runScan 4 16 16 17).compR
                        ((validPres_seriesMul 17 8 2 21).compR
                          ((ValidPres.runScan 3 16 16 17).compR
                            ((validPres_seriesMul 17 13 7 21).compR
                              ((ValidPres.runScan 3 16 16 17).compR
                                ((validPres_seriesMul 17 13 1 21).compR
                                  ((ValidPres.runScan 3 16 4 17).compR
                                    (validPres_seriesMul 17 7 3 21)))))))))))))))))

/-- Helper: compose a `Realizes` chain cleanly without manual associativity rewriting. -/
private lemma rSeq {F₁ F₂ : Ctrl × List Row → Ctrl × List Row} {d₁ d₂ d : ℕ}
    (h₂ : Realizes F₂ d₂) (h₁ : Realizes F₁ d₁) (hp₁ : ValidPres F₁)
    (hd₁ : d₁ ≤ d := by omega) (hd₂ : d₂ ≤ d := by omega) :
    Realizes (F₂ ∘ F₁) d :=
  Realizes.compR h₂ h₁ hp₁ hd₁ hd₂

theorem realizes_tateB1AtM : Realizes tateB1AtMFn 1 := by
  unfold tateB1AtMFn
  refine rSeq (d := 1) (Realizes.runScan 10 16 3 3)
    (rSeq (d := 1) (Realizes.runScan 4 16 16 5) (Realizes.runScan 3 16 0 12) (ValidPres.runScan 3 16 0 12))
    ((ValidPres.runScan 4 16 16 5).compR (ValidPres.runScan 3 16 0 12))

theorem realizes_tateB2AtM : Realizes tateB2AtMFn 2 := by
  unfold tateB2AtMFn
  have h1 := rSeq (d := 2) (Realizes.runScan 4 16 1 17) (realizes_seriesMul 17 6 0 21)
    (validPres_seriesMul 17 6 0 21)
  have hp1 := (ValidPres.runScan 4 16 1 17).compR (validPres_seriesMul 17 6 0 21)
  have h2 := rSeq (d := 2) (Realizes.runScan 7 17 3 7) h1 hp1
  have hp2 := (ValidPres.runScan 7 17 3 7).compR hp1
  have h3 := rSeq (d := 2) (Realizes.runScan 3 16 16 17) h2 hp2
  have hp3 := (ValidPres.runScan 3 16 16 17).compR hp2
  have h4 := rSeq (d := 2) (realizes_seriesMul 17 6 6 21) h3 hp3
  have hp4 := (validPres_seriesMul 17 6 6 21).compR hp3
  have h5 := rSeq (d := 2) (Realizes.runScan 4 16 16 17) h4 hp4
  have hp5 := (ValidPres.runScan 4 16 16 17).compR hp4
  simpa only [Function.comp_assoc] using rSeq (d := 2) (Realizes.runScan 10 16 3 4) h5 hp5

theorem realizes_tateB3AtM : Realizes tateB3AtMFn 2 := by
  unfold tateB3AtMFn
  have h1 := rSeq (d := 2) (Realizes.runScan 3 16 2 17) (realizes_seriesMul 17 7 0 21)
    (validPres_seriesMul 17 7 0 21)
  have hp1 := (ValidPres.runScan 3 16 2 17).compR (validPres_seriesMul 17 7 0 21)
  have h2 := rSeq (d := 2) (Realizes.runScan 7 17 2 8) h1 hp1
  have hp2 := (ValidPres.runScan 7 17 2 8).compR hp1
  have h3 := rSeq (d := 2) (Realizes.runScan 3 16 16 17) h2 hp2
  have hp3 := (ValidPres.runScan 3 16 16 17).compR hp2
  simpa only [Function.comp_assoc] using rSeq (d := 2) (Realizes.runScan 10 16 3 5) h3 hp3

theorem realizes_tateB4AtM : Realizes tateB4AtMFn 3 := by
  unfold tateB4AtMFn
  have h1 := rSeq (d := 3) (Realizes.runScan 4 16 3 17) (realizes_seriesMul 17 6 2 21) (validPres_seriesMul 17 6 2 21)
  have hp1 := (ValidPres.runScan 4 16 3 17).compR (validPres_seriesMul 17 6 2 21)
  have h2 := rSeq (d := 3) (Realizes.runScan 7 18 2 7) h1 hp1
  have hp2 := (ValidPres.runScan 7 18 2 7).compR hp1
  have h3 := rSeq (d := 3) (realizes_seriesMul 17 18 1 21) h2 hp2
  have hp3 := (validPres_seriesMul 17 18 1 21).compR hp2
  have h4 := rSeq (d := 3) (Realizes.runScan 3 16 16 17) h3 hp3
  have hp4 := (ValidPres.runScan 3 16 16 17).compR hp3
  have h5 := rSeq (d := 3) (realizes_seriesMul 17 7 6 21) h4 hp4
  have hp5 := (validPres_seriesMul 17 7 6 21).compR hp4
  have h6 := rSeq (d := 3) (Realizes.runScan 3 18 8 17) h5 hp5
  have hp6 := (ValidPres.runScan 3 18 8 17).compR hp5
  have h7 := rSeq (d := 3) (realizes_seriesMul 17 18 0 21) h6 hp6
  have hp7 := (validPres_seriesMul 17 18 0 21).compR hp6
  have h8 := rSeq (d := 3) (Realizes.runScan 4 16 16 17) h7 hp7
  have hp8 := (ValidPres.runScan 4 16 16 17).compR hp7
  have h9 := rSeq (d := 3) (Realizes.runScan 7 17 3 13) h8 hp8
  have hp9 := (ValidPres.runScan 7 17 3 13).compR hp8
  have h10 := rSeq (d := 3) (Realizes.runScan 3 16 16 17) h9 hp9
  have hp10 := (ValidPres.runScan 3 16 16 17).compR hp9
  have h11 := rSeq (d := 3) (realizes_seriesMul 17 12 8 21) h10 hp10
  have hp11 := (validPres_seriesMul 17 12 8 21).compR hp10
  have h12 := rSeq (d := 3) (Realizes.runScan 4 16 16 17) h11 hp11
  have hp12 := (ValidPres.runScan 4 16 16 17).compR hp11
  have h13 := rSeq (d := 3) (realizes_seriesComp 18 10 9 20 21) h12 hp12
  have hp13 := (validPres_seriesComp 18 10 9 20 21).compR hp12
  have h14 := rSeq (d := 3) (realizes_seriesMul 17 15 18 21) h13 hp13
  have hp14 := (validPres_seriesMul 17 15 18 21).compR hp13
  have h15 := rSeq (d := 3) (Realizes.runScan 4 16 16 17) h14 hp14
  have hp15 := (ValidPres.runScan 4 16 16 17).compR hp14
  simpa only [Function.comp_assoc] using rSeq (d := 3) (Realizes.runScan 10 16 3 6) h15 hp15

theorem realizes_tateB6AtM : Realizes tateB6AtMFn 3 := by
  unfold tateB6AtMFn
  have h1 := rSeq (d := 3) (Realizes.runScan 3 16 4 17) (realizes_seriesMul 17 7 3 21) (validPres_seriesMul 17 7 3 21)
  have hp1 := (ValidPres.runScan 3 16 4 17).compR (validPres_seriesMul 17 7 3 21)
  have h2 := rSeq (d := 3) (realizes_seriesMul 17 13 1 21) h1 hp1
  have hp2 := (validPres_seriesMul 17 13 1 21).compR hp1
  have h3 := rSeq (d := 3) (Realizes.runScan 3 16 16 17) h2 hp2
  have hp3 := (ValidPres.runScan 3 16 16 17).compR hp2
  have h4 := rSeq (d := 3) (realizes_seriesMul 17 13 7 21) h3 hp3
  have hp4 := (validPres_seriesMul 17 13 7 21).compR hp3
  have h5 := rSeq (d := 3) (Realizes.runScan 3 16 16 17) h4 hp4
  have hp5 := (ValidPres.runScan 3 16 16 17).compR hp4
  have h6 := rSeq (d := 3) (realizes_seriesMul 17 8 2 21) h5 hp5
  have hp6 := (validPres_seriesMul 17 8 2 21).compR hp5
  have h7 := rSeq (d := 3) (Realizes.runScan 4 16 16 17) h6 hp6
  have hp7 := (ValidPres.runScan 4 16 16 17).compR hp6
  have h8 := rSeq (d := 3) (realizes_seriesMul 18 7 8 21) h7 hp7
  have hp8 := (validPres_seriesMul 18 7 8 21).compR hp7
  have h9 := rSeq (d := 3) (realizes_seriesMul 17 18 0 21) h8 hp8
  have hp9 := (validPres_seriesMul 17 18 0 21).compR hp8
  have h10 := rSeq (d := 3) (Realizes.runScan 4 16 16 17) h9 hp9
  have hp10 := (ValidPres.runScan 4 16 16 17).compR hp9
  have h11 := rSeq (d := 3) (realizes_seriesMul 17 8 8 21) h10 hp10
  have hp11 := (validPres_seriesMul 17 8 8 21).compR hp10
  have h12 := rSeq (d := 3) (Realizes.runScan 4 16 16 17) h11 hp11
  have hp12 := (ValidPres.runScan 4 16 16 17).compR hp11
  have h13 := rSeq (d := 3) (realizes_seriesMul 19 15 14 21) h12 hp12
  have hp13 := (validPres_seriesMul 19 15 14 21).compR hp12
  have h14 := rSeq (d := 3) (realizes_seriesComp 18 11 9 20 21) h13 hp13
  have hp14 := (validPres_seriesComp 18 11 9 20 21).compR hp13
  have h15 := rSeq (d := 3) (realizes_seriesMul 17 19 18 21) h14 hp14
  have hp15 := (validPres_seriesMul 17 19 18 21).compR hp14
  have h16 := rSeq (d := 3) (Realizes.runScan 4 16 16 17) h15 hp15
  have hp16 := (ValidPres.runScan 4 16 16 17).compR hp15
  simpa only [Function.comp_assoc] using rSeq (d := 3) (Realizes.runScan 10 16 3 7) h16 hp16

/-! #### Exact Algebraic Specs for `tateB1AtMFn` .. `tateB6AtMFn` -/

lemma tateB1AtMFn_spec {ctx : RingCtx} {K B : ℕ} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs) (hm : getIReg c 3 < K + 1)
    (htwoW : evalColSeries (ctxPoly ctx.1 ctx.2) ctx 12 K rs =
      seriesScale 2 (evalTateState ctx K rs).w) :
    let st := tateB1AtMFn (c, rs)
    let fLift := ctxPoly ctx.1 ctx.2
    ValidState ctx (K + 1) B st.1 st.2 ∧
    getIReg st.1 3 = getIReg c 3 ∧
    (∀ s < 16, evalColSeries fLift ctx s K st.2 = evalColSeries fLift ctx s K rs) ∧
    evalElem fLift (getSReg st.1 3) =
      (tateResidual (evalTateFamily ctx K rs) (evalTateState ctx K rs)).γ ⟨getIReg c 3, hm⟩ := by
  dsimp only [tateB1AtMFn, Function.comp_apply]
  set fLift := ctxPoly ctx.1 ctx.2
  set s1 := runScanFn 3 16 0 12 (c, rs)
  set s2 := runScanFn 4 16 16 5 s1
  set s3 := runScanFn 10 16 3 3 s2
  have hv1 : ValidState ctx (K + 1) B s1.1 s1.2 := ValidPres.runScan 3 16 0 12 ctx (K + 1) B c rs hv
  have hv2 : ValidState ctx (K + 1) B s2.1 s2.2 := ValidPres.runScan 4 16 16 5 ctx (K + 1) B s1.1 s1.2 hv1
  have hv3 : ValidState ctx (K + 1) B s3.1 s3.2 := ValidPres.runScan 10 16 3 3 ctx (K + 1) B s2.1 s2.2 hv2
  have hr3_s1 : getIReg s1.1 3 = getIReg c 3 := runScanFn_getIReg_ne 3 16 0 12 hv (by unfold numIRegs; omega) (by decide)
  have hr3_s2 : getIReg s2.1 3 = getIReg c 3 := by
    rw [runScanFn_getIReg_ne 4 16 16 5 hv1 (by unfold numIRegs; omega) (by decide), hr3_s1]
  have hs3_rows : s3.2 = s2.2 := runScanFn_rows_eq (Or.inl rfl) _ _
  have hcol16 : evalColSeries fLift ctx 16 K s2.2 =
      (tateResidual (evalTateFamily ctx K rs) (evalTateState ctx K rs)).γ := by
    rw [evalColSeries_runScan_sub hv1 (by unfold numSlots; omega),
      evalColSeries_runScan_add hv (by unfold numSlots; omega),
      evalColSeries_runScan_ne hv (by unfold numSlots; omega) (by decide) (by omega), htwoW]
    rfl
  refine ⟨hv3, by rw [runScanFn_getIReg_ne 10 16 3 3 hv2 (by unfold numIRegs; omega) (by decide), hr3_s2],
    fun s hs => by
      have hsl : s < numSlots := by unfold numSlots; omega
      change evalColSeries fLift ctx s K s3.2 = _
      rw [hs3_rows, evalColSeries_runScan_ne hv1 hsl (by omega) (by omega),
        evalColSeries_runScan_ne hv hsl (by omega) (by omega)],
    ?_⟩
  change evalElem fLift (getSReg s3.1 3) = _
  rw [runScanFn_readAt hv2 (by unfold numIRegs; omega) (by decide) (by unfold numSRegs; omega) (by omega),
    hr3_s2]
  exact congrFun hcol16 ⟨getIReg c 3, hm⟩

lemma tateB2AtMFn_spec {ctx : RingCtx} {K B : ℕ} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs) (hm : getIReg c 3 < K + 1) :
    let st := tateB2AtMFn (c, rs)
    let fLift := ctxPoly ctx.1 ctx.2
    ValidState ctx (K + 1) B st.1 st.2 ∧
    getIReg st.1 3 = getIReg c 3 ∧
    getSReg st.1 3 = getSReg c 3 ∧
    (∀ s < 16, evalColSeries fLift ctx s K st.2 = evalColSeries fLift ctx s K rs) ∧
    evalElem fLift (getSReg st.1 4) =
      (tateResidual (evalTateFamily ctx K rs) (evalTateState ctx K rs)).w ⟨getIReg c 3, hm⟩ := by
  dsimp only [tateB2AtMFn, Function.comp_apply]
  set fLift := ctxPoly ctx.1 ctx.2
  rcases hs1 : seriesMulFn 17 6 0 21 (c, rs) with ⟨c1, rs1⟩
  rcases hs2 : runScanFn 4 16 1 17 (c1, rs1) with ⟨c2, rs2⟩
  rcases hs3 : runScanFn 7 17 3 7 (c2, rs2) with ⟨c3, rs3⟩
  rcases hs4 : runScanFn 3 16 16 17 (c3, rs3) with ⟨c4, rs4⟩
  rcases hs5 : seriesMulFn 17 6 6 21 (c4, rs4) with ⟨c5, rs5⟩
  rcases hs6 : runScanFn 4 16 16 17 (c5, rs5) with ⟨c6, rs6⟩
  rcases hs7 : runScanFn 10 16 3 4 (c6, rs6) with ⟨c7, rs7⟩
  obtain ⟨hv1, hr1, hsr1, h17_1, hne1⟩ := step_seriesMul hv hs1
  obtain ⟨hv2, hr2, hsr2, hne2⟩ := step_runScan_pure hv1 hs2 (by omega) (by omega)
  obtain ⟨hv3, hr3, hsr3, hne3⟩ := step_runScan_pure hv2 hs3 (by omega) (by omega)
  obtain ⟨hv4, hr4, hsr4, hne4⟩ := step_runScan_pure hv3 hs4 (by omega) (by omega)
  obtain ⟨hv5, hr5, hsr5, h17_5, hne5⟩ := step_seriesMul hv4 hs5
  obtain ⟨hv6, hr6, hsr6, hne6⟩ := step_runScan_pure hv5 hs6 (by omega) (by omega)
  have hfr1 : ∀ s < 16, evalColSeries fLift ctx s K rs1 = evalColSeries fLift ctx s K rs :=
    fun s hs => hne1 s (by unfold numSlots; omega) (by omega) (by omega)
  have hfr2 : ∀ s < 16, evalColSeries fLift ctx s K rs2 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [hne2 s (by unfold numSlots; omega) (by omega), hfr1 s hs]
  have hfr3 : ∀ s < 16, evalColSeries fLift ctx s K rs3 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [hne3 s (by unfold numSlots; omega) (by omega), hfr2 s hs]
  have hfr4 : ∀ s < 16, evalColSeries fLift ctx s K rs4 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [hne4 s (by unfold numSlots; omega) (by omega), hfr3 s hs]
  have hfr5 : ∀ s < 16, evalColSeries fLift ctx s K rs5 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [hne5 s (by unfold numSlots; omega) (by omega) (by omega), hfr4 s hs]
  have hfr6 : ∀ s < 16, evalColSeries fLift ctx s K rs6 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [hne6 s (by unfold numSlots; omega) (by omega), hfr5 s hs]
  have hr3_6 : getIReg c6 3 = getIReg c 3 := by
    rw [hr6 3 (by unfold numIRegs; omega) (by decide), hr5 3 (by unfold numIRegs; omega) (by decide) (by decide),
      hr4 3 (by unfold numIRegs; omega) (by decide), hr3 3 (by unfold numIRegs; omega) (by decide),
      hr2 3 (by unfold numIRegs; omega) (by decide), hr1 3 (by unfold numIRegs; omega) (by decide) (by decide)]
  obtain ⟨hv7, hrows7, hr7, hsr7, hread7⟩ := step_runScan_readAt hv6 hs7 (hidx := by rw [hr3_6]; exact hm)
  have h16_2 : evalColSeries fLift ctx 16 K rs2 =
      seriesSub (evalColSeries fLift ctx 1 K rs)
        (seriesMul (evalColSeries fLift ctx 6 K rs) (evalColSeries fLift ctx 0 K rs)) := by
    have h := evalColSeries_runScan_sub hv1 (a := 16) (b := 1) (c := 17) (by unfold numSlots; omega)
    rw [hs2] at h; rw [h, hfr1 1 (by omega), h17_1]
  have h17_3 : evalColSeries fLift ctx 17 K rs3 =
      seriesScale (3 : AdjoinRoot fLift) (evalColSeries fLift ctx 7 K rs) := by
    have h := evalColSeries_runScan_scaleNat hv2 (a := 17) (b := 3) (c := 7) (by unfold numSlots; omega)
    rw [hs3] at h; rw [h, hfr2 7 (by omega)]; simp
  have h16_4 : evalColSeries fLift ctx 16 K rs4 =
      seriesAdd (evalColSeries fLift ctx 16 K rs2)
        (seriesScale (3 : AdjoinRoot fLift) (evalColSeries fLift ctx 7 K rs)) := by
    have h := evalColSeries_runScan_add hv3 (a := 16) (b := 16) (c := 17) (by unfold numSlots; omega)
    rw [hs4] at h; rw [h, hne3 16 (by unfold numSlots; omega) (by decide), h17_3]
  have hcol16 : evalColSeries fLift ctx 16 K rs6 =
      (tateResidual (evalTateFamily ctx K rs) (evalTateState ctx K rs)).w := by
    have h := evalColSeries_runScan_sub hv5 (a := 16) (b := 16) (c := 17) (by unfold numSlots; omega)
    rw [hs6] at h
    rw [h, hne5 16 (by unfold numSlots; omega) (by decide) (by decide),
      h16_4, h16_2, h17_5, hfr4 6 (by omega)]
    rfl
  refine ⟨hv7,
    by rw [hr7 3 (by unfold numIRegs; omega) (by decide), hr3_6],
    by rw [hsr7 3 (by unfold numSRegs; omega) (by decide), hsr6,
      hsr5 3 (by unfold numSRegs; omega) (by decide) (by decide), hsr4, hsr3, hsr2,
      hsr1 3 (by unfold numSRegs; omega) (by decide) (by decide)],
    fun s hs => by rw [hrows7, hfr6 s hs], ?_⟩
  rw [hread7, hr3_6]
  exact congrFun hcol16 ⟨getIReg c 3, hm⟩

lemma tateB3AtMFn_spec {ctx : RingCtx} {K B : ℕ} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs) (hm : getIReg c 3 < K + 1) :
    let st := tateB3AtMFn (c, rs)
    let fLift := ctxPoly ctx.1 ctx.2
    ValidState ctx (K + 1) B st.1 st.2 ∧
    getIReg st.1 3 = getIReg c 3 ∧
    getSReg st.1 3 = getSReg c 3 ∧
    getSReg st.1 4 = getSReg c 4 ∧
    (∀ s < 16, evalColSeries fLift ctx s K st.2 = evalColSeries fLift ctx s K rs) ∧
    evalElem fLift (getSReg st.1 5) =
      (tateResidual (evalTateFamily ctx K rs) (evalTateState ctx K rs)).r ⟨getIReg c 3, hm⟩ := by
  dsimp only [tateB3AtMFn, Function.comp_apply]
  set fLift := ctxPoly ctx.1 ctx.2
  rcases hs1 : seriesMulFn 17 7 0 21 (c, rs) with ⟨c1, rs1⟩
  rcases hs2 : runScanFn 3 16 2 17 (c1, rs1) with ⟨c2, rs2⟩
  rcases hs3 : runScanFn 7 17 2 8 (c2, rs2) with ⟨c3, rs3⟩
  rcases hs4 : runScanFn 3 16 16 17 (c3, rs3) with ⟨c4, rs4⟩
  rcases hs5 : runScanFn 10 16 3 5 (c4, rs4) with ⟨c5, rs5⟩
  obtain ⟨hv1, hr1, hsr1, h17_1, hne1⟩ := step_seriesMul hv hs1
  obtain ⟨hv2, hr2, hsr2, hne2⟩ := step_runScan_pure hv1 hs2 (by omega) (by omega)
  obtain ⟨hv3, hr3, hsr3, hne3⟩ := step_runScan_pure hv2 hs3 (by omega) (by omega)
  obtain ⟨hv4, hr4, hsr4, hne4⟩ := step_runScan_pure hv3 hs4 (by omega) (by omega)
  have hfr1 : ∀ s < 16, evalColSeries fLift ctx s K rs1 = evalColSeries fLift ctx s K rs :=
    fun s hs => hne1 s (by unfold numSlots; omega) (by omega) (by omega)
  have hfr2 : ∀ s < 16, evalColSeries fLift ctx s K rs2 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [hne2 s (by unfold numSlots; omega) (by omega), hfr1 s hs]
  have hfr3 : ∀ s < 16, evalColSeries fLift ctx s K rs3 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [hne3 s (by unfold numSlots; omega) (by omega), hfr2 s hs]
  have hfr4 : ∀ s < 16, evalColSeries fLift ctx s K rs4 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [hne4 s (by unfold numSlots; omega) (by omega), hfr3 s hs]
  have hr3_4 : getIReg c4 3 = getIReg c 3 := by
    rw [hr4 3 (by unfold numIRegs; omega) (by decide), hr3 3 (by unfold numIRegs; omega) (by decide),
      hr2 3 (by unfold numIRegs; omega) (by decide), hr1 3 (by unfold numIRegs; omega) (by decide) (by decide)]
  obtain ⟨hv5, hrows5, hr5, hsr5, hread5⟩ := step_runScan_readAt hv4 hs5 (hidx := by rw [hr3_4]; exact hm)
  have hsr_keep : ∀ sr < numSRegs, sr ≠ 0 → sr ≠ 1 → sr ≠ 5 → getSReg c5 sr = getSReg c sr :=
    fun sr hsr h0 h1 h5 => by rw [hsr5 sr hsr h5, hsr4, hsr3, hsr2, hsr1 sr hsr h0 h1]
  have h16_2 : evalColSeries fLift ctx 16 K rs2 =
      seriesAdd (evalColSeries fLift ctx 2 K rs)
        (seriesMul (evalColSeries fLift ctx 7 K rs) (evalColSeries fLift ctx 0 K rs)) := by
    have h := evalColSeries_runScan_add hv1 (a := 16) (b := 2) (c := 17) (by unfold numSlots; omega)
    rw [hs2] at h; rw [h, hfr1 2 (by omega), h17_1]
  have h17_3 : evalColSeries fLift ctx 17 K rs3 =
      seriesScale (2 : AdjoinRoot fLift) (evalColSeries fLift ctx 8 K rs) := by
    have h := evalColSeries_runScan_scaleNat hv2 (a := 17) (b := 2) (c := 8) (by unfold numSlots; omega)
    rw [hs3] at h; rw [h, hfr2 8 (by omega)]; simp
  have hcol16 : evalColSeries fLift ctx 16 K rs4 =
      (tateResidual (evalTateFamily ctx K rs) (evalTateState ctx K rs)).r := by
    have h := evalColSeries_runScan_add hv3 (a := 16) (b := 16) (c := 17) (by unfold numSlots; omega)
    rw [hs4] at h; rw [h, hne3 16 (by unfold numSlots; omega) (by decide), h16_2, h17_3]; rfl
  refine ⟨hv5,
    by rw [hr5 3 (by unfold numIRegs; omega) (by decide), hr3_4],
    hsr_keep 3 (by unfold numSRegs; omega) (by decide) (by decide) (by decide),
    hsr_keep 4 (by unfold numSRegs; omega) (by decide) (by decide) (by decide),
    fun s hs => by rw [hrows5, hfr4 s hs], ?_⟩
  rw [hread5, hr3_4]
  exact congrFun hcol16 ⟨getIReg c 3, hm⟩

lemma tateB4AtMFn_spec {ctx : RingCtx} {K B : ℕ} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs) (hm : getIReg c 3 < K + 1)
    (hA4 : evalColSeries (ctxPoly ctx.1 ctx.2) ctx 10 K rs = tateA4Trunc K)
    (htwoW : evalColSeries (ctxPoly ctx.1 ctx.2) ctx 12 K rs =
      seriesScale 2 (evalTateState ctx K rs).w)
    (hr2 : evalColSeries (ctxPoly ctx.1 ctx.2) ctx 13 K rs =
      seriesMul (evalTateState ctx K rs).r (evalTateState ctx K rs).r)
    (hγ4 : evalColSeries (ctxPoly ctx.1 ctx.2) ctx 15 K rs =
      seriesMul (seriesMul (evalTateState ctx K rs).γ (evalTateState ctx K rs).γ)
                (seriesMul (evalTateState ctx K rs).γ (evalTateState ctx K rs).γ)) :
    let st := tateB4AtMFn (c, rs)
    let fLift := ctxPoly ctx.1 ctx.2
    ValidState ctx (K + 1) B st.1 st.2 ∧
    getIReg st.1 3 = getIReg c 3 ∧
    getSReg st.1 3 = getSReg c 3 ∧
    getSReg st.1 4 = getSReg c 4 ∧
    getSReg st.1 5 = getSReg c 5 ∧
    (∀ s < 16, evalColSeries fLift ctx s K st.2 = evalColSeries fLift ctx s K rs) ∧
    evalElem fLift (getSReg st.1 6) =
      (tateResidual (evalTateFamily ctx K rs) (evalTateState ctx K rs)).z ⟨getIReg c 3, hm⟩ := by
  dsimp only [tateB4AtMFn, Function.comp_apply]
  set fLift := ctxPoly ctx.1 ctx.2
  rcases hs1 : seriesMulFn 17 6 2 21 (c, rs) with ⟨c1, rs1⟩
  rcases hs2 : runScanFn 4 16 3 17 (c1, rs1) with ⟨c2, rs2⟩
  rcases hs3 : runScanFn 7 18 2 7 (c2, rs2) with ⟨c3, rs3⟩
  rcases hs4 : seriesMulFn 17 18 1 21 (c3, rs3) with ⟨c4, rs4⟩
  rcases hs5 : runScanFn 3 16 16 17 (c4, rs4) with ⟨c5, rs5⟩
  rcases hs6 : seriesMulFn 17 7 6 21 (c5, rs5) with ⟨c6, rs6⟩
  rcases hs7 : runScanFn 3 18 8 17 (c6, rs6) with ⟨c7, rs7⟩
  rcases hs8 : seriesMulFn 17 18 0 21 (c7, rs7) with ⟨c8, rs8⟩
  rcases hs9 : runScanFn 4 16 16 17 (c8, rs8) with ⟨c9, rs9⟩
  rcases hs10 : runScanFn 7 17 3 13 (c9, rs9) with ⟨c10, rs10⟩
  rcases hs11 : runScanFn 3 16 16 17 (c10, rs10) with ⟨c11, rs11⟩
  rcases hs12 : seriesMulFn 17 12 8 21 (c11, rs11) with ⟨c12, rs12⟩
  rcases hs13 : runScanFn 4 16 16 17 (c12, rs12) with ⟨c13, rs13⟩
  rcases hs14 : seriesCompFn 18 10 9 20 21 (c13, rs13) with ⟨c14, rs14⟩
  rcases hs15 : seriesMulFn 17 15 18 21 (c14, rs14) with ⟨c15, rs15⟩
  rcases hs16 : runScanFn 4 16 16 17 (c15, rs15) with ⟨c16, rs16⟩
  rcases hs17 : runScanFn 10 16 3 6 (c16, rs16) with ⟨c17, rs17⟩
  obtain ⟨hv1, hr1, hsr1, hval1, hne1⟩ := step_seriesMul hv hs1
  obtain ⟨hv2, hr2', hsr2, hne2⟩ := step_runScan_pure hv1 hs2 (by omega) (by omega)
  obtain ⟨hv3, hr3, hsr3, hne3⟩ := step_runScan_pure hv2 hs3 (by omega) (by omega)
  obtain ⟨hv4, hr4, hsr4, hval4, hne4⟩ := step_seriesMul hv3 hs4
  obtain ⟨hv5, hr5, hsr5, hne5⟩ := step_runScan_pure hv4 hs5 (by omega) (by omega)
  obtain ⟨hv6, hr6, hsr6, hval6, hne6⟩ := step_seriesMul hv5 hs6
  obtain ⟨hv7, hr7, hsr7, hne7⟩ := step_runScan_pure hv6 hs7 (by omega) (by omega)
  obtain ⟨hv8, hr8, hsr8, hval8, hne8⟩ := step_seriesMul hv7 hs8
  obtain ⟨hv9, hr9, hsr9, hne9⟩ := step_runScan_pure hv8 hs9 (by omega) (by omega)
  obtain ⟨hv10, hr10, hsr10, hne10⟩ := step_runScan_pure hv9 hs10 (by omega) (by omega)
  obtain ⟨hv11, hr11, hsr11, hne11⟩ := step_runScan_pure hv10 hs11 (by omega) (by omega)
  obtain ⟨hv12, hr12, hsr12, hval12, hne12⟩ := step_seriesMul hv11 hs12
  obtain ⟨hv13, hr13, hsr13, hne13⟩ := step_runScan_pure hv12 hs13 (by omega) (by omega)
  obtain ⟨hv14, hr14, hsr14, hval14, hne14⟩ := step_seriesComp hv13 hs14
  obtain ⟨hv15, hr15, hsr15, hval15, hne15⟩ := step_seriesMul hv14 hs15
  obtain ⟨hv16, hr16, hsr16, hne16⟩ := step_runScan_pure hv15 hs16 (by omega) (by omega)
  -- Frame for slots < 16
  have hfr1 : ∀ s < 16, evalColSeries fLift ctx s K rs1 = evalColSeries fLift ctx s K rs :=
    fun s hs => hne1 s (by unfold numSlots; omega) (by omega) (by omega)
  have hfr2 : ∀ s < 16, evalColSeries fLift ctx s K rs2 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [hne2 s (by unfold numSlots; omega) (by omega), hfr1 s hs]
  have hfr3 : ∀ s < 16, evalColSeries fLift ctx s K rs3 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [hne3 s (by unfold numSlots; omega) (by omega), hfr2 s hs]
  have hfr4 : ∀ s < 16, evalColSeries fLift ctx s K rs4 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [hne4 s (by unfold numSlots; omega) (by omega) (by omega), hfr3 s hs]
  have hfr5 : ∀ s < 16, evalColSeries fLift ctx s K rs5 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [hne5 s (by unfold numSlots; omega) (by omega), hfr4 s hs]
  have hfr6 : ∀ s < 16, evalColSeries fLift ctx s K rs6 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [hne6 s (by unfold numSlots; omega) (by omega) (by omega), hfr5 s hs]
  have hfr7 : ∀ s < 16, evalColSeries fLift ctx s K rs7 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [hne7 s (by unfold numSlots; omega) (by omega), hfr6 s hs]
  have hfr8 : ∀ s < 16, evalColSeries fLift ctx s K rs8 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [hne8 s (by unfold numSlots; omega) (by omega) (by omega), hfr7 s hs]
  have hfr9 : ∀ s < 16, evalColSeries fLift ctx s K rs9 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [hne9 s (by unfold numSlots; omega) (by omega), hfr8 s hs]
  have hfr10 : ∀ s < 16, evalColSeries fLift ctx s K rs10 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [hne10 s (by unfold numSlots; omega) (by omega), hfr9 s hs]
  have hfr11 : ∀ s < 16, evalColSeries fLift ctx s K rs11 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [hne11 s (by unfold numSlots; omega) (by omega), hfr10 s hs]
  have hfr12 : ∀ s < 16, evalColSeries fLift ctx s K rs12 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [hne12 s (by unfold numSlots; omega) (by omega) (by omega), hfr11 s hs]
  have hfr13 : ∀ s < 16, evalColSeries fLift ctx s K rs13 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [hne13 s (by unfold numSlots; omega) (by omega), hfr12 s hs]
  have hfr14 : ∀ s < 16, evalColSeries fLift ctx s K rs14 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [hne14 s (by unfold numSlots; omega) (by omega) (by omega) (by omega), hfr13 s hs]
  have hfr15 : ∀ s < 16, evalColSeries fLift ctx s K rs15 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [hne15 s (by unfold numSlots; omega) (by omega) (by omega), hfr14 s hs]
  have hfr16 : ∀ s < 16, evalColSeries fLift ctx s K rs16 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [hne16 s (by unfold numSlots; omega) (by omega), hfr15 s hs]
  -- Preservation of ireg 3
  have hr3_16 : getIReg c16 3 = getIReg c 3 := by
    rw [hr16 3 (by unfold numIRegs; omega) (by decide), hr15 3 (by unfold numIRegs; omega) (by decide) (by decide),
      hr14 3 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide),
      hr13 3 (by unfold numIRegs; omega) (by decide), hr12 3 (by unfold numIRegs; omega) (by decide) (by decide),
      hr11 3 (by unfold numIRegs; omega) (by decide), hr10 3 (by unfold numIRegs; omega) (by decide),
      hr9 3 (by unfold numIRegs; omega) (by decide), hr8 3 (by unfold numIRegs; omega) (by decide) (by decide),
      hr7 3 (by unfold numIRegs; omega) (by decide), hr6 3 (by unfold numIRegs; omega) (by decide) (by decide),
      hr5 3 (by unfold numIRegs; omega) (by decide), hr4 3 (by unfold numIRegs; omega) (by decide) (by decide),
      hr3 3 (by unfold numIRegs; omega) (by decide), hr2' 3 (by unfold numIRegs; omega) (by decide),
      hr1 3 (by unfold numIRegs; omega) (by decide) (by decide)]
  obtain ⟨hv17, hrows17, hr17, hsr17, hread17⟩ := step_runScan_readAt hv16 hs17 (hidx := by rw [hr3_16]; exact hm)
  have hsr_keep : ∀ sr < numSRegs, sr ≠ 0 → sr ≠ 1 → sr ≠ 6 → getSReg c17 sr = getSReg c sr :=
    fun sr hsr h0 h1 h6 => by
      rw [hsr17 sr hsr h6, hsr16, hsr15 sr hsr h0 h1, hsr14 sr hsr h0 h1, hsr13,
        hsr12 sr hsr h0 h1, hsr11, hsr10, hsr9, hsr8 sr hsr h0 h1, hsr7,
        hsr6 sr hsr h0 h1, hsr5, hsr4 sr hsr h0 h1, hsr3, hsr2, hsr1 sr hsr h0 h1]
  -- Track accumulator slot 16 through b4_1 .. b4
  have hb4_1 : evalColSeries fLift ctx 16 K rs2 =
      seriesSub (evalColSeries fLift ctx 3 K rs)
        (seriesMul (evalColSeries fLift ctx 6 K rs) (evalColSeries fLift ctx 2 K rs)) := by
    have h := evalColSeries_runScan_sub hv1 (a := 16) (b := 3) (c := 17) (by unfold numSlots; omega)
    rw [hs2] at h; rw [h, hfr1 3 (by omega), hval1]
  have hb4_2 : evalColSeries fLift ctx 16 K rs5 =
      seriesAdd (evalColSeries fLift ctx 16 K rs2)
        (seriesMul (seriesScale (2 : AdjoinRoot fLift) (evalColSeries fLift ctx 7 K rs))
          (evalColSeries fLift ctx 1 K rs)) := by
    have h18_3 : evalColSeries fLift ctx 18 K rs3 =
        seriesScale (2 : AdjoinRoot fLift) (evalColSeries fLift ctx 7 K rs) := by
      have h := evalColSeries_runScan_scaleNat hv2 (a := 18) (b := 2) (c := 7) (by unfold numSlots; omega)
      rw [hs3] at h; rw [h, hfr2 7 (by omega)]; simp
    have h := evalColSeries_runScan_add hv4 (a := 16) (b := 16) (c := 17) (by unfold numSlots; omega)
    rw [hs5] at h
    rw [h, hne4 16 (by unfold numSlots; omega) (by decide) (by decide),
      hne3 16 (by unfold numSlots; omega) (by decide), hval4, h18_3, hfr3 1 (by omega)]
  have hb4_3 : evalColSeries fLift ctx 16 K rs9 =
      seriesSub (evalColSeries fLift ctx 16 K rs5)
        (seriesMul (seriesAdd (evalColSeries fLift ctx 8 K rs)
            (seriesMul (evalColSeries fLift ctx 7 K rs) (evalColSeries fLift ctx 6 K rs)))
          (evalColSeries fLift ctx 0 K rs)) := by
    have h18_7 : evalColSeries fLift ctx 18 K rs7 =
        seriesAdd (evalColSeries fLift ctx 8 K rs)
          (seriesMul (evalColSeries fLift ctx 7 K rs) (evalColSeries fLift ctx 6 K rs)) := by
      have h := evalColSeries_runScan_add hv6 (a := 18) (b := 8) (c := 17) (by unfold numSlots; omega)
      rw [hs7] at h; rw [h, hfr6 8 (by omega), hval6, hfr5 7 (by omega), hfr5 6 (by omega)]
    have h := evalColSeries_runScan_sub hv8 (a := 16) (b := 16) (c := 17) (by unfold numSlots; omega)
    rw [hs9] at h
    rw [h, hne8 16 (by unfold numSlots; omega) (by decide) (by decide),
      hne7 16 (by unfold numSlots; omega) (by decide),
      hne6 16 (by unfold numSlots; omega) (by decide) (by decide), hval8, h18_7, hfr7 0 (by omega)]
  have hb4_4 : evalColSeries fLift ctx 16 K rs11 =
      seriesAdd (evalColSeries fLift ctx 16 K rs9)
        (seriesScale (3 : AdjoinRoot fLift) (evalColSeries fLift ctx 13 K rs)) := by
    have h17_10 : evalColSeries fLift ctx 17 K rs10 =
        seriesScale (3 : AdjoinRoot fLift) (evalColSeries fLift ctx 13 K rs) := by
      have h := evalColSeries_runScan_scaleNat hv9 (a := 17) (b := 3) (c := 13) (by unfold numSlots; omega)
      rw [hs10] at h; rw [h, hfr9 13 (by omega)]; simp
    have h := evalColSeries_runScan_add hv10 (a := 16) (b := 16) (c := 17) (by unfold numSlots; omega)
    rw [hs11] at h; rw [h, hne10 16 (by unfold numSlots; omega) (by decide), h17_10]
  have hb4_5 : evalColSeries fLift ctx 16 K rs13 =
      seriesSub (evalColSeries fLift ctx 16 K rs11)
        (seriesMul (evalColSeries fLift ctx 12 K rs) (evalColSeries fLift ctx 8 K rs)) := by
    have h := evalColSeries_runScan_sub hv12 (a := 16) (b := 16) (c := 17) (by unfold numSlots; omega)
    rw [hs13] at h
    rw [h, hne12 16 (by unfold numSlots; omega) (by decide) (by decide),
      hval12, hfr11 12 (by omega), hfr11 8 (by omega)]
  have hb4 : evalColSeries fLift ctx 16 K rs16 =
      (tateResidual (evalTateFamily ctx K rs) (evalTateState ctx K rs)).z := by
    have h := evalColSeries_runScan_sub hv15 (a := 16) (b := 16) (c := 17) (by unfold numSlots; omega)
    rw [hs16] at h
    rw [h, hne15 16 (by unfold numSlots; omega) (by decide) (by decide),
      hne14 16 (by unfold numSlots; omega) (by decide) (by decide) (by decide),
      hval15, hfr14 15 (by omega), hval14, hfr13 10 (by omega), hfr13 9 (by omega), hA4,
      hb4_5, hb4_4, hb4_3, hb4_2, hb4_1, htwoW, hr2, hγ4]
    rfl
  refine ⟨hv17,
    by rw [hr17 3 (by unfold numIRegs; omega) (by decide), hr3_16],
    hsr_keep 3 (by unfold numSRegs; omega) (by decide) (by decide) (by decide),
    hsr_keep 4 (by unfold numSRegs; omega) (by decide) (by decide) (by decide),
    hsr_keep 5 (by unfold numSRegs; omega) (by decide) (by decide) (by decide),
    fun s hs => by rw [hrows17, hfr16 s hs], ?_⟩
  rw [hread17, hr3_16]
  exact congrFun hb4 ⟨getIReg c 3, hm⟩

lemma tateB6AtMFn_spec {ctx : RingCtx} {K B : ℕ} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs) (hm : getIReg c 3 < K + 1)
    (hA6 : evalColSeries (ctxPoly ctx.1 ctx.2) ctx 11 K rs = tateA6Trunc K)
    (hr2 : evalColSeries (ctxPoly ctx.1 ctx.2) ctx 13 K rs =
      seriesMul (evalTateState ctx K rs).r (evalTateState ctx K rs).r)
    (hγ2 : evalColSeries (ctxPoly ctx.1 ctx.2) ctx 14 K rs =
      seriesMul (evalTateState ctx K rs).γ (evalTateState ctx K rs).γ)
    (hγ4 : evalColSeries (ctxPoly ctx.1 ctx.2) ctx 15 K rs =
      seriesMul (seriesMul (evalTateState ctx K rs).γ (evalTateState ctx K rs).γ)
                (seriesMul (evalTateState ctx K rs).γ (evalTateState ctx K rs).γ)) :
    let st := tateB6AtMFn (c, rs)
    let fLift := ctxPoly ctx.1 ctx.2
    ValidState ctx (K + 1) B st.1 st.2 ∧
    getIReg st.1 3 = getIReg c 3 ∧
    getSReg st.1 3 = getSReg c 3 ∧
    getSReg st.1 4 = getSReg c 4 ∧
    getSReg st.1 5 = getSReg c 5 ∧
    getSReg st.1 6 = getSReg c 6 ∧
    (∀ s < 16, evalColSeries fLift ctx s K st.2 = evalColSeries fLift ctx s K rs) ∧
    evalElem fLift (getSReg st.1 7) =
      (tateResidual (evalTateFamily ctx K rs) (evalTateState ctx K rs)).t ⟨getIReg c 3, hm⟩ := by
  dsimp only [tateB6AtMFn, Function.comp_apply]
  set fLift := ctxPoly ctx.1 ctx.2
  rcases hs1 : seriesMulFn 17 7 3 21 (c, rs) with ⟨c1, rs1⟩
  rcases hs2 : runScanFn 3 16 4 17 (c1, rs1) with ⟨c2, rs2⟩
  rcases hs3 : seriesMulFn 17 13 1 21 (c2, rs2) with ⟨c3, rs3⟩
  rcases hs4 : runScanFn 3 16 16 17 (c3, rs3) with ⟨c4, rs4⟩
  rcases hs5 : seriesMulFn 17 13 7 21 (c4, rs4) with ⟨c5, rs5⟩
  rcases hs6 : runScanFn 3 16 16 17 (c5, rs5) with ⟨c6, rs6⟩
  rcases hs7 : seriesMulFn 17 8 2 21 (c6, rs6) with ⟨c7, rs7⟩
  rcases hs8 : runScanFn 4 16 16 17 (c7, rs7) with ⟨c8, rs8⟩
  rcases hs9 : seriesMulFn 18 7 8 21 (c8, rs8) with ⟨c9, rs9⟩
  rcases hs10 : seriesMulFn 17 18 0 21 (c9, rs9) with ⟨c10, rs10⟩
  rcases hs11 : runScanFn 4 16 16 17 (c10, rs10) with ⟨c11, rs11⟩
  rcases hs12 : seriesMulFn 17 8 8 21 (c11, rs11) with ⟨c12, rs12⟩
  rcases hs13 : runScanFn 4 16 16 17 (c12, rs12) with ⟨c13, rs13⟩
  rcases hs14 : seriesMulFn 19 15 14 21 (c13, rs13) with ⟨c14, rs14⟩
  rcases hs15 : seriesCompFn 18 11 9 20 21 (c14, rs14) with ⟨c15, rs15⟩
  rcases hs16 : seriesMulFn 17 19 18 21 (c15, rs15) with ⟨c16, rs16⟩
  rcases hs17 : runScanFn 4 16 16 17 (c16, rs16) with ⟨c17, rs17⟩
  rcases hs18 : runScanFn 10 16 3 7 (c17, rs17) with ⟨c18, rs18⟩
  obtain ⟨hv1, hr1, hsr1, hval1, hne1⟩ := step_seriesMul hv hs1
  obtain ⟨hv2, hr2', hsr2, hne2⟩ := step_runScan_pure hv1 hs2 (by omega) (by omega)
  obtain ⟨hv3, hr3, hsr3, hval3, hne3⟩ := step_seriesMul hv2 hs3
  obtain ⟨hv4, hr4, hsr4, hne4⟩ := step_runScan_pure hv3 hs4 (by omega) (by omega)
  obtain ⟨hv5, hr5, hsr5, hval5, hne5⟩ := step_seriesMul hv4 hs5
  obtain ⟨hv6, hr6, hsr6, hne6⟩ := step_runScan_pure hv5 hs6 (by omega) (by omega)
  obtain ⟨hv7, hr7, hsr7, hval7, hne7⟩ := step_seriesMul hv6 hs7
  obtain ⟨hv8, hr8, hsr8, hne8⟩ := step_runScan_pure hv7 hs8 (by omega) (by omega)
  obtain ⟨hv9, hr9, hsr9, hval9, hne9⟩ := step_seriesMul hv8 hs9
  obtain ⟨hv10, hr10, hsr10, hval10, hne10⟩ := step_seriesMul hv9 hs10
  obtain ⟨hv11, hr11, hsr11, hne11⟩ := step_runScan_pure hv10 hs11 (by omega) (by omega)
  obtain ⟨hv12, hr12, hsr12, hval12, hne12⟩ := step_seriesMul hv11 hs12
  obtain ⟨hv13, hr13, hsr13, hne13⟩ := step_runScan_pure hv12 hs13 (by omega) (by omega)
  obtain ⟨hv14, hr14, hsr14, hval14, hne14⟩ := step_seriesMul hv13 hs14
  obtain ⟨hv15, hr15, hsr15, hval15, hne15⟩ := step_seriesComp hv14 hs15
  obtain ⟨hv16, hr16, hsr16, hval16, hne16⟩ := step_seriesMul hv15 hs16
  obtain ⟨hv17, hr17, hsr17, hne17⟩ := step_runScan_pure hv16 hs17 (by omega) (by omega)
  -- Frame for slots < 16
  have hfr1 : ∀ s < 16, evalColSeries fLift ctx s K rs1 = evalColSeries fLift ctx s K rs :=
    fun s hs => hne1 s (by unfold numSlots; omega) (by omega) (by omega)
  have hfr2 : ∀ s < 16, evalColSeries fLift ctx s K rs2 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [hne2 s (by unfold numSlots; omega) (by omega), hfr1 s hs]
  have hfr3 : ∀ s < 16, evalColSeries fLift ctx s K rs3 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [hne3 s (by unfold numSlots; omega) (by omega) (by omega), hfr2 s hs]
  have hfr4 : ∀ s < 16, evalColSeries fLift ctx s K rs4 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [hne4 s (by unfold numSlots; omega) (by omega), hfr3 s hs]
  have hfr5 : ∀ s < 16, evalColSeries fLift ctx s K rs5 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [hne5 s (by unfold numSlots; omega) (by omega) (by omega), hfr4 s hs]
  have hfr6 : ∀ s < 16, evalColSeries fLift ctx s K rs6 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [hne6 s (by unfold numSlots; omega) (by omega), hfr5 s hs]
  have hfr7 : ∀ s < 16, evalColSeries fLift ctx s K rs7 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [hne7 s (by unfold numSlots; omega) (by omega) (by omega), hfr6 s hs]
  have hfr8 : ∀ s < 16, evalColSeries fLift ctx s K rs8 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [hne8 s (by unfold numSlots; omega) (by omega), hfr7 s hs]
  have hfr9 : ∀ s < 16, evalColSeries fLift ctx s K rs9 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [hne9 s (by unfold numSlots; omega) (by omega) (by omega), hfr8 s hs]
  have hfr10 : ∀ s < 16, evalColSeries fLift ctx s K rs10 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [hne10 s (by unfold numSlots; omega) (by omega) (by omega), hfr9 s hs]
  have hfr11 : ∀ s < 16, evalColSeries fLift ctx s K rs11 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [hne11 s (by unfold numSlots; omega) (by omega), hfr10 s hs]
  have hfr12 : ∀ s < 16, evalColSeries fLift ctx s K rs12 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [hne12 s (by unfold numSlots; omega) (by omega) (by omega), hfr11 s hs]
  have hfr13 : ∀ s < 16, evalColSeries fLift ctx s K rs13 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [hne13 s (by unfold numSlots; omega) (by omega), hfr12 s hs]
  have hfr14 : ∀ s < 16, evalColSeries fLift ctx s K rs14 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [hne14 s (by unfold numSlots; omega) (by omega) (by omega), hfr13 s hs]
  have hfr15 : ∀ s < 16, evalColSeries fLift ctx s K rs15 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [hne15 s (by unfold numSlots; omega) (by omega) (by omega) (by omega), hfr14 s hs]
  have hfr16 : ∀ s < 16, evalColSeries fLift ctx s K rs16 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [hne16 s (by unfold numSlots; omega) (by omega) (by omega), hfr15 s hs]
  have hfr17 : ∀ s < 16, evalColSeries fLift ctx s K rs17 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [hne17 s (by unfold numSlots; omega) (by omega), hfr16 s hs]
  -- Preservation of ireg 3
  have hr3_17 : getIReg c17 3 = getIReg c 3 := by
    rw [hr17 3 (by unfold numIRegs; omega) (by decide), hr16 3 (by unfold numIRegs; omega) (by decide) (by decide),
      hr15 3 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide),
      hr14 3 (by unfold numIRegs; omega) (by decide) (by decide), hr13 3 (by unfold numIRegs; omega) (by decide),
      hr12 3 (by unfold numIRegs; omega) (by decide) (by decide), hr11 3 (by unfold numIRegs; omega) (by decide),
      hr10 3 (by unfold numIRegs; omega) (by decide) (by decide), hr9 3 (by unfold numIRegs; omega) (by decide) (by decide),
      hr8 3 (by unfold numIRegs; omega) (by decide), hr7 3 (by unfold numIRegs; omega) (by decide) (by decide),
      hr6 3 (by unfold numIRegs; omega) (by decide), hr5 3 (by unfold numIRegs; omega) (by decide) (by decide),
      hr4 3 (by unfold numIRegs; omega) (by decide), hr3 3 (by unfold numIRegs; omega) (by decide) (by decide),
      hr2' 3 (by unfold numIRegs; omega) (by decide), hr1 3 (by unfold numIRegs; omega) (by decide) (by decide)]
  obtain ⟨hv18, hrows18, hr18, hsr18, hread18⟩ := step_runScan_readAt hv17 hs18 (hidx := by rw [hr3_17]; exact hm)
  have hsr_keep : ∀ sr < numSRegs, sr ≠ 0 → sr ≠ 1 → sr ≠ 7 → getSReg c18 sr = getSReg c sr :=
    fun sr hsr h0 h1 h7 => by
      rw [hsr18 sr hsr h7, hsr17, hsr16 sr hsr h0 h1, hsr15 sr hsr h0 h1,
        hsr14 sr hsr h0 h1, hsr13, hsr12 sr hsr h0 h1, hsr11,
        hsr10 sr hsr h0 h1, hsr9 sr hsr h0 h1, hsr8, hsr7 sr hsr h0 h1,
        hsr6, hsr5 sr hsr h0 h1, hsr4, hsr3 sr hsr h0 h1, hsr2, hsr1 sr hsr h0 h1]
  -- Track accumulator slot 16 through b6_1 .. b6
  have hb6_1 : evalColSeries fLift ctx 16 K rs2 =
      seriesAdd (evalColSeries fLift ctx 4 K rs)
        (seriesMul (evalColSeries fLift ctx 7 K rs) (evalColSeries fLift ctx 3 K rs)) := by
    have h := evalColSeries_runScan_add hv1 (a := 16) (b := 4) (c := 17) (by unfold numSlots; omega)
    rw [hs2] at h; rw [h, hfr1 4 (by omega), hval1]
  have hb6_2 : evalColSeries fLift ctx 16 K rs4 =
      seriesAdd (evalColSeries fLift ctx 16 K rs2)
        (seriesMul (evalColSeries fLift ctx 13 K rs) (evalColSeries fLift ctx 1 K rs)) := by
    have h := evalColSeries_runScan_add hv3 (a := 16) (b := 16) (c := 17) (by unfold numSlots; omega)
    rw [hs4] at h
    rw [h, hne3 16 (by unfold numSlots; omega) (by decide) (by decide),
      hval3, hfr2 13 (by omega), hfr2 1 (by omega)]
  have hb6_3 : evalColSeries fLift ctx 16 K rs6 =
      seriesAdd (evalColSeries fLift ctx 16 K rs4)
        (seriesMul (evalColSeries fLift ctx 13 K rs) (evalColSeries fLift ctx 7 K rs)) := by
    have h := evalColSeries_runScan_add hv5 (a := 16) (b := 16) (c := 17) (by unfold numSlots; omega)
    rw [hs6] at h
    rw [h, hne5 16 (by unfold numSlots; omega) (by decide) (by decide),
      hval5, hfr4 13 (by omega), hfr4 7 (by omega)]
  have hb6_4 : evalColSeries fLift ctx 16 K rs8 =
      seriesSub (evalColSeries fLift ctx 16 K rs6)
        (seriesMul (evalColSeries fLift ctx 8 K rs) (evalColSeries fLift ctx 2 K rs)) := by
    have h := evalColSeries_runScan_sub hv7 (a := 16) (b := 16) (c := 17) (by unfold numSlots; omega)
    rw [hs8] at h
    rw [h, hne7 16 (by unfold numSlots; omega) (by decide) (by decide),
      hval7, hfr6 8 (by omega), hfr6 2 (by omega)]
  have hb6_5 : evalColSeries fLift ctx 16 K rs11 =
      seriesSub (evalColSeries fLift ctx 16 K rs8)
        (seriesMul (seriesMul (evalColSeries fLift ctx 7 K rs) (evalColSeries fLift ctx 8 K rs))
          (evalColSeries fLift ctx 0 K rs)) := by
    have h := evalColSeries_runScan_sub hv10 (a := 16) (b := 16) (c := 17) (by unfold numSlots; omega)
    rw [hs11] at h
    rw [h, hne10 16 (by unfold numSlots; omega) (by decide) (by decide),
      hne9 16 (by unfold numSlots; omega) (by decide) (by decide),
      hval10, hval9, hfr8 7 (by omega), hfr8 8 (by omega), hfr9 0 (by omega)]
  have hb6_6 : evalColSeries fLift ctx 16 K rs13 =
      seriesSub (evalColSeries fLift ctx 16 K rs11)
        (seriesMul (evalColSeries fLift ctx 8 K rs) (evalColSeries fLift ctx 8 K rs)) := by
    have h := evalColSeries_runScan_sub hv12 (a := 16) (b := 16) (c := 17) (by unfold numSlots; omega)
    rw [hs13] at h
    rw [h, hne12 16 (by unfold numSlots; omega) (by decide) (by decide), hval12, hfr11 8 (by omega)]
  have hb6 : evalColSeries fLift ctx 16 K rs17 =
      (tateResidual (evalTateFamily ctx K rs) (evalTateState ctx K rs)).t := by
    have h := evalColSeries_runScan_sub hv16 (a := 16) (b := 16) (c := 17) (by unfold numSlots; omega)
    rw [hs17] at h
    rw [h, hne16 16 (by unfold numSlots; omega) (by decide) (by decide),
      hne15 16 (by unfold numSlots; omega) (by decide) (by decide) (by decide),
      hne14 16 (by unfold numSlots; omega) (by decide) (by decide),
      hval16, hne15 19 (by unfold numSlots; omega) (by decide) (by decide) (by decide),
      hval14, hfr13 15 (by omega), hfr13 14 (by omega),
      hval15, hfr14 11 (by omega), hfr14 9 (by omega), hA6,
      hb6_6, hb6_5, hb6_4, hb6_3, hb6_2, hb6_1, hr2, hγ2, hγ4]
    rfl
  refine ⟨hv18,
    by rw [hr18 3 (by unfold numIRegs; omega) (by decide), hr3_17],
    hsr_keep 3 (by unfold numSRegs; omega) (by decide) (by decide) (by decide),
    hsr_keep 4 (by unfold numSRegs; omega) (by decide) (by decide) (by decide),
    hsr_keep 5 (by unfold numSRegs; omega) (by decide) (by decide) (by decide),
    hsr_keep 6 (by unfold numSRegs; omega) (by decide) (by decide) (by decide),
    fun s hs => by rw [hrows18, hfr17 s hs], ?_⟩
  rw [hread18, hr3_17]
  exact congrFun hb6 ⟨getIReg c 3, hm⟩

/-! ### 1.3 Pure `BinaryPT.P` 5×5 Tate Jacobian Back-Substitution -/

/-- Negate `sregs 3..7` (the residual at degree `m`) and solve `J · d = -res` by upper-triangular
back-substitution into `sregs 3..7` (`dγ, dw, dr, dz, dt`). -/
def tateJacobianSolveCtrlFn (c : Ctrl) : Ctrl :=
  let M₀ := modSafe c.1.1
  let b0 := rNeg M₀ (getSReg c 3)
  let b1 := rNeg M₀ (getSReg c 4)
  let b2 := rNeg M₀ (getSReg c 5)
  let b3 := rNeg M₀ (getSReg c 6)
  let b4 := rNeg M₀ (getSReg c 7)
  let dt := b4
  let dz := rSub M₀ (rScalar M₀ 5 dt) b3
  let dr := rSub M₀ b2 (rScalar M₀ 2 dz)
  let dw := rSub M₀ (rScalar M₀ 3 dr) b1
  let dγ := rSub M₀ (rScalar M₀ 2 dw) b0
  setSReg (setSReg (setSReg (setSReg (setSReg c 3 dγ) 4 dw) 5 dr) 6 dz) 7 dt

lemma validPres_tateJacobianSolveCtrl :
    ValidPres (fun st => (tateJacobianSolveCtrlFn st.1, st.2)) := by
  intro ctx L B c rs hv
  have hM := hv.1.2.1.1
  have hMs : modSafe c.1.1 = ctx.1 := by rw [hv.1.1, modSafe_eq hM]
  unfold tateJacobianSolveCtrlFn
  dsimp only
  rw [hMs]
  have hb0 : ValidElem ctx (rNeg ctx.1 (getSReg c 3)) := rNeg_valid hM (getSReg_valid hv.1 3).1
  have hb1 : ValidElem ctx (rNeg ctx.1 (getSReg c 4)) := rNeg_valid hM (getSReg_valid hv.1 4).1
  have hb2 : ValidElem ctx (rNeg ctx.1 (getSReg c 5)) := rNeg_valid hM (getSReg_valid hv.1 5).1
  have hb3 : ValidElem ctx (rNeg ctx.1 (getSReg c 6)) := rNeg_valid hM (getSReg_valid hv.1 6).1
  have hb4 : ValidElem ctx (rNeg ctx.1 (getSReg c 7)) := rNeg_valid hM (getSReg_valid hv.1 7).1
  have hdz : ValidElem ctx (rSub ctx.1 (rScalar ctx.1 5 (rNeg ctx.1 (getSReg c 7))) (rNeg ctx.1 (getSReg c 6))) :=
    rSub_valid hM (rScalar_valid hM 5 hb4.1).1
  have hdr : ValidElem ctx (rSub ctx.1 (rNeg ctx.1 (getSReg c 5))
      (rScalar ctx.1 2 (rSub ctx.1 (rScalar ctx.1 5 (rNeg ctx.1 (getSReg c 7))) (rNeg ctx.1 (getSReg c 6))))) :=
    rSub_valid hM hb2.1
  have hdw : ValidElem ctx (rSub ctx.1 (rScalar ctx.1 3 _) (rNeg ctx.1 (getSReg c 4))) :=
    rSub_valid hM (rScalar_valid hM 3 hdr.1).1
  have hdγ : ValidElem ctx (rSub ctx.1 (rScalar ctx.1 2 _) (rNeg ctx.1 (getSReg c 3))) :=
    rSub_valid hM (rScalar_valid hM 2 hdw.1).1
  exact ⟨validCtrl_setSReg (validCtrl_setSReg (validCtrl_setSReg (validCtrl_setSReg
    (validCtrl_setSReg hv.1 hdγ) hdw) hdr) hdz) hb4, hv.2⟩

lemma realizes_tateJacobianSolveCtrl :
    Realizes (fun st => (tateJacobianSolveCtrlFn st.1, st.2)) 0 := by
  refine Realizes.of_ctrl ?_
  have hM := P_modSafe (P_self (A := Ctrl)).fst.fst
  have hb0 := P_rNeg hM (P_getSReg P_self 3)
  have hb1 := P_rNeg hM (P_getSReg P_self 4)
  have hb2 := P_rNeg hM (P_getSReg P_self 5)
  have hb3 := P_rNeg hM (P_getSReg P_self 6)
  have hb4 := P_rNeg hM (P_getSReg P_self 7)
  have hdz := PTKit.P.rSub hM (PTKit.P.rScalar hM (P.const _ 5) hb4) hb3
  have hdr := PTKit.P.rSub hM hb2 (PTKit.P.rScalar hM (P.const _ 2) hdz)
  have hdw := PTKit.P.rSub hM (PTKit.P.rScalar hM (P.const _ 3) hdr) hb1
  have hdγ := PTKit.P.rSub hM (PTKit.P.rScalar hM (P.const _ 2) hdw) hb0
  exact P_setSReg (P_setSReg (P_setSReg (P_setSReg (P_setSReg P_self 3 hdγ) 4 hdw) 5 hdr) 6 hdz) 7 hb4

lemma tateJacobianSolveCtrlFn_eval {ctx : RingCtx} {L B : ℕ} {c : Ctrl}
    (hc : ValidCtrl ctx L B c) :
    let c' := tateJacobianSolveCtrlFn c
    let fLift := ctxPoly ctx.1 ctx.2
    let negRes : Fin 5 → AdjoinRoot fLift :=
      ![-evalElem fLift (getSReg c 3), -evalElem fLift (getSReg c 4),
        -evalElem fLift (getSReg c 5), -evalElem fLift (getSReg c 6),
        -evalElem fLift (getSReg c 7)]
    evalElem fLift (getSReg c' 3) = tateJacobianSolve negRes 0 ∧
    evalElem fLift (getSReg c' 4) = tateJacobianSolve negRes 1 ∧
    evalElem fLift (getSReg c' 5) = tateJacobianSolve negRes 2 ∧
    evalElem fLift (getSReg c' 6) = tateJacobianSolve negRes 3 ∧
    evalElem fLift (getSReg c' 7) = tateJacobianSolve negRes 4 := by
  have hM := hc.2.1.1
  have hMs : modSafe c.1.1 = ctx.1 := by rw [hc.1, modSafe_eq hM]
  have hlen : c.2.2.length = numSRegs := hc.2.2.2.2.2.2.1
  have hlen_set : ∀ (c0 : Ctrl) (k : ℕ) (v : RingElem), (setSReg c0 k v).2.2.length = c0.2.2.length := by
    intro c0 k v; simp [setSReg, listSet_length]
  set fLift := ctxPoly ctx.1 ctx.2
  have hb0v := rNeg_valid (ctx := ctx) hM (getSReg_valid hc 3).1
  have hb1v := rNeg_valid (ctx := ctx) hM (getSReg_valid hc 4).1
  have hb2v := rNeg_valid (ctx := ctx) hM (getSReg_valid hc 5).1
  have hb3v := rNeg_valid (ctx := ctx) hM (getSReg_valid hc 6).1
  have hb4v := rNeg_valid (ctx := ctx) hM (getSReg_valid hc 7).1
  set b0 := rNeg ctx.1 (getSReg c 3)
  set b1 := rNeg ctx.1 (getSReg c 4)
  set b2 := rNeg ctx.1 (getSReg c 5)
  set b3 := rNeg ctx.1 (getSReg c 6)
  set b4 := rNeg ctx.1 (getSReg c 7)
  set dz := rSub ctx.1 (rScalar ctx.1 5 b4) b3
  set dr := rSub ctx.1 b2 (rScalar ctx.1 2 dz)
  set dw := rSub ctx.1 (rScalar ctx.1 3 dr) b1
  set dγ := rSub ctx.1 (rScalar ctx.1 2 dw) b0
  have hdz_v : ValidElem ctx dz := rSub_valid hM (rScalar_valid hM 5 hb4v.1).1
  have hdr_v : ValidElem ctx dr := rSub_valid hM hb2v.1
  have hdw_v : ValidElem ctx dw := rSub_valid hM (rScalar_valid hM 3 hdr_v.1).1
  have hdt_e : evalElem fLift b4 = -evalElem fLift (getSReg c 7) :=
    evalElem_rNeg hM fLift (getSReg c 7)
  have hdz_e : evalElem fLift dz = 5 * (-evalElem fLift (getSReg c 7)) - (-evalElem fLift (getSReg c 6)) := by
    rw [evalElem_rSub hM fLift (by rw [(rScalar_valid hM 5 hb4v.1).1, hb3v.1]),
      evalElem_rScalar, hdt_e, evalElem_rNeg hM fLift (getSReg c 6)]; simp
  have hdr_e : evalElem fLift dr = (-evalElem fLift (getSReg c 5)) - 2 * evalElem fLift dz := by
    rw [evalElem_rSub hM fLift (by rw [hb2v.1, (rScalar_valid hM 2 hdz_v.1).1]),
      evalElem_rScalar, evalElem_rNeg hM fLift (getSReg c 5)]; simp
  have hdw_e : evalElem fLift dw = 3 * evalElem fLift dr - (-evalElem fLift (getSReg c 4)) := by
    rw [evalElem_rSub hM fLift (by rw [(rScalar_valid hM 3 hdr_v.1).1, hb1v.1]),
      evalElem_rScalar, evalElem_rNeg hM fLift (getSReg c 4)]; simp
  have hdγ_e : evalElem fLift dγ = 2 * evalElem fLift dw - (-evalElem fLift (getSReg c 3)) := by
    rw [evalElem_rSub hM fLift (by rw [(rScalar_valid hM 2 hdw_v.1).1, hb0v.1]),
      evalElem_rScalar, evalElem_rNeg hM fLift (getSReg c 3)]; simp
  have hget3 : getSReg (tateJacobianSolveCtrlFn c) 3 = dγ := by
    unfold tateJacobianSolveCtrlFn; dsimp only; rw [hMs]
    rw [getSReg_setSReg_ne (by simp [hlen_set, hlen]; unfold numSRegs; omega) (by decide),
      getSReg_setSReg_ne (by simp [hlen_set, hlen]; unfold numSRegs; omega) (by decide),
      getSReg_setSReg_ne (by simp [hlen_set, hlen]; unfold numSRegs; omega) (by decide),
      getSReg_setSReg_ne (by simp [hlen_set, hlen]; unfold numSRegs; omega) (by decide),
      getSReg_setSReg_same (by rw [hlen]; unfold numSRegs; omega)]
  have hget4 : getSReg (tateJacobianSolveCtrlFn c) 4 = dw := by
    unfold tateJacobianSolveCtrlFn; dsimp only; rw [hMs]
    rw [getSReg_setSReg_ne (by simp [hlen_set, hlen]; unfold numSRegs; omega) (by decide),
      getSReg_setSReg_ne (by simp [hlen_set, hlen]; unfold numSRegs; omega) (by decide),
      getSReg_setSReg_ne (by simp [hlen_set, hlen]; unfold numSRegs; omega) (by decide),
      getSReg_setSReg_same (by simp [hlen_set, hlen]; unfold numSRegs; omega)]
  have hget5 : getSReg (tateJacobianSolveCtrlFn c) 5 = dr := by
    unfold tateJacobianSolveCtrlFn; dsimp only; rw [hMs]
    rw [getSReg_setSReg_ne (by simp [hlen_set, hlen]; unfold numSRegs; omega) (by decide),
      getSReg_setSReg_ne (by simp [hlen_set, hlen]; unfold numSRegs; omega) (by decide),
      getSReg_setSReg_same (by simp [hlen_set, hlen]; unfold numSRegs; omega)]
  have hget6 : getSReg (tateJacobianSolveCtrlFn c) 6 = dz := by
    unfold tateJacobianSolveCtrlFn; dsimp only; rw [hMs]
    rw [getSReg_setSReg_ne (by simp [hlen_set, hlen]; unfold numSRegs; omega) (by decide),
      getSReg_setSReg_same (by simp [hlen_set, hlen]; unfold numSRegs; omega)]
  have hget7 : getSReg (tateJacobianSolveCtrlFn c) 7 = b4 := by
    unfold tateJacobianSolveCtrlFn; dsimp only; rw [hMs]
    rw [getSReg_setSReg_same (by simp [hlen_set, hlen]; unfold numSRegs; omega)]
  dsimp only
  rw [hget3, hget4, hget5, hget6, hget7]
  simp only [tateJacobianSolve, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hdγ_e, hdw_e, hdr_e, hdz_e, hdt_e]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ### 1.4 Full `tateRecurseFn` and `Realizes tateRecurseFn 4` -/

/-- One degree-`m` (`m = ireg 3`) step of the Tate 5-equation recursion. -/
def tateStepFn : Ctrl × List Row → Ctrl × List Row :=
  (runScanFn 12 9 3 7) ∘ (runScanFn 12 8 3 6) ∘ (runScanFn 12 7 3 5) ∘
  (runScanFn 12 6 3 4) ∘ (runScanFn 12 5 3 3) ∘
  (fun st => (tateJacobianSolveCtrlFn st.1, st.2)) ∘
  tateB6AtMFn ∘ tateB4AtMFn ∘ tateB3AtMFn ∘ tateB2AtMFn ∘ tateB1AtMFn ∘ tateSharedFn

/-- Full AoS Tate 5-equation recursion computing `(γ, w, r, z, t)` in slots `5..9`
from Weierstrass family `(a1, a2, a3, a4, a6)` in slots `0..4`. -/
def tateRecurseFn : Ctrl × List Row → Ctrl × List Row :=
  (forReg1UpFn 3 tateStepFn) ∘
  (runScanFn 0 9 0 0) ∘ (runScanFn 0 8 0 0) ∘ (runScanFn 0 7 0 0) ∘
  (runScanFn 0 6 0 0) ∘ (runScanFn 18 5 1 0) ∘
  tateInitA4A6Fn

theorem validPres_tateStep : ValidPres tateStepFn :=
  (ValidPres.runScan 12 9 3 7).compR
    ((ValidPres.runScan 12 8 3 6).compR
      ((ValidPres.runScan 12 7 3 5).compR
        ((ValidPres.runScan 12 6 3 4).compR
          ((ValidPres.runScan 12 5 3 3).compR
            (validPres_tateJacobianSolveCtrl.compR
              (validPres_tateB6AtM.compR
                (validPres_tateB4AtM.compR
                  (validPres_tateB3AtM.compR
                    (validPres_tateB2AtM.compR
                      (validPres_tateB1AtM.compR validPres_tateShared))))))))))

theorem validPres_tateRecurse : ValidPres tateRecurseFn :=
  (ValidPres.forReg1Up (by decide) validPres_tateStep).compR
    ((ValidPres.runScan 0 9 0 0).compR
      ((ValidPres.runScan 0 8 0 0).compR
        ((ValidPres.runScan 0 7 0 0).compR
          ((ValidPres.runScan 0 6 0 0).compR
            ((ValidPres.runScan 18 5 1 0).compR validPres_tateInitA4A6)))))

theorem realizes_tateStep : Realizes tateStepFn 3 := by
  unfold tateStepFn
  have h1 := rSeq (d := 3) realizes_tateB1AtM realizes_tateShared validPres_tateShared
  have hp1 := validPres_tateB1AtM.compR validPres_tateShared
  have h2 := rSeq (d := 3) realizes_tateB2AtM h1 hp1
  have hp2 := validPres_tateB2AtM.compR hp1
  have h3 := rSeq (d := 3) realizes_tateB3AtM h2 hp2
  have hp3 := validPres_tateB3AtM.compR hp2
  have h4 := rSeq (d := 3) realizes_tateB4AtM h3 hp3
  have hp4 := validPres_tateB4AtM.compR hp3
  have h5 := rSeq (d := 3) realizes_tateB6AtM h4 hp4
  have hp5 := validPres_tateB6AtM.compR hp4
  have h6 := rSeq (d := 3) realizes_tateJacobianSolveCtrl h5 hp5
  have hp6 := validPres_tateJacobianSolveCtrl.compR hp5
  have h7 := rSeq (d := 3) (Realizes.runScan 12 5 3 3) h6 hp6
  have hp7 := (ValidPres.runScan 12 5 3 3).compR hp6
  have h8 := rSeq (d := 3) (Realizes.runScan 12 6 3 4) h7 hp7
  have hp8 := (ValidPres.runScan 12 6 3 4).compR hp7
  have h9 := rSeq (d := 3) (Realizes.runScan 12 7 3 5) h8 hp8
  have hp9 := (ValidPres.runScan 12 7 3 5).compR hp8
  have h10 := rSeq (d := 3) (Realizes.runScan 12 8 3 6) h9 hp9
  have hp10 := (ValidPres.runScan 12 8 3 6).compR hp9
  simpa only [Function.comp_assoc] using rSeq (d := 3) (Realizes.runScan 12 9 3 7) h10 hp10

private lemma seriesCompFn_keep_ireg3 {dst f g tmp ms : ℕ} {ctx : RingCtx} {L B : ℕ}
    {c0 : Ctrl} {rs0 : List Row} (h0 : ValidState ctx L B c0 rs0) :
    getIReg (seriesCompFn dst f g tmp ms (c0, rs0)).1 3 = getIReg c0 3 := by
  unfold seriesCompFn forRegDownFn
  dsimp only [Function.comp_apply]
  set p1 : Ctrl × List Row := (lastIRegFn 8 c0, rs0)
  set p2 := runScanFn 10 f 8 0 p1
  set p3 := runScanFn 2 dst 0 0 p2
  set initSt : Ctrl × List Row := (lastIRegFn 2 p3.1, p3.2)
  have hv_i1 : ValidState ctx L B p1.1 p1.2 := ⟨validCtrl_lastIRegFn h0.1 (by decide), h0.2⟩
  have hv_i2 : ValidState ctx L B p2.1 p2.2 := ValidPres.runScan 10 f 8 0 ctx L B p1.1 p1.2 hv_i1
  have hv_i3 : ValidState ctx L B p3.1 p3.2 := ValidPres.runScan 2 dst 0 0 ctx L B p2.1 p2.2 hv_i2
  have hinit_3 : getIReg initSt.1 3 = getIReg c0 3 := by
    have h3l3 : 3 < p3.1.2.1.length := by rw [hv_i3.1.2.2.2.1]; unfold numIRegs; omega
    have h3l0 : 3 < c0.2.1.length := by rw [h0.1.2.2.2.1]; unfold numIRegs; omega
    dsimp only [initSt]
    rw [lastIRegFn, getIReg_setIReg_ne h3l3 (by decide),
      runScanFn_getIReg_ne 2 dst 0 0 hv_i2 (by unfold numIRegs; omega) (by decide),
      runScanFn_getIReg_ne 10 f 8 0 hv_i1 (by unfold numIRegs; omega) (by decide)]
    dsimp only [p1]
    rw [lastIRegFn, getIReg_setIReg_ne h3l0 (by decide)]
  set step : Ctrl × List Row → Ctrl × List Row := fun s =>
    ((runScanFn 19 dst 0 0) ∘ (runScanFn 10 f 2 0) ∘ (runScanFn 1 dst tmp 0) ∘
      (seriesMulFn tmp dst g ms)) (decIRegFn 2 s.1, s.2)
  have haux : ∀ n, ValidState ctx L B (step^[n] initSt).1 (step^[n] initSt).2 ∧
      getIReg (step^[n] initSt).1 3 = getIReg c0 3 := by
    intro n
    induction n with
    | zero => exact ⟨⟨validCtrl_lastIRegFn hv_i3.1 (by decide), hv_i3.2⟩, hinit_3⟩
    | succ n ih =>
      obtain ⟨hvn, hr3n⟩ := ih
      rw [Function.iterate_succ_apply']
      set sn := step^[n] initSt
      dsimp only [step, Function.comp_apply]
      set q0 : Ctrl × List Row := (decIRegFn 2 sn.1, sn.2)
      set q1 := seriesMulFn tmp dst g ms q0
      set q2 := runScanFn 1 dst tmp 0 q1
      set q3 := runScanFn 10 f 2 0 q2
      set q4 := runScanFn 19 dst 0 0 q3
      have hvd : ValidState ctx L B q0.1 q0.2 := ⟨validCtrl_decIRegFn hvn.1 (by decide), hvn.2⟩
      have hs1 : ValidState ctx L B q1.1 q1.2 := validPres_seriesMul tmp dst g ms ctx L B q0.1 q0.2 hvd
      have hs2 : ValidState ctx L B q2.1 q2.2 := ValidPres.runScan 1 dst tmp 0 ctx L B q1.1 q1.2 hs1
      have hs3 : ValidState ctx L B q3.1 q3.2 := ValidPres.runScan 10 f 2 0 ctx L B q2.1 q2.2 hs2
      have hs4 : ValidState ctx L B q4.1 q4.2 := ValidPres.runScan 19 dst 0 0 ctx L B q3.1 q3.2 hs3
      have h3l : 3 < sn.1.2.1.length := by rw [hvn.1.2.2.2.1]; unfold numIRegs; omega
      refine ⟨hs4, ?_⟩
      rw [runScanFn_getIReg_ne 19 dst 0 0 hs3 (by unfold numIRegs; omega) (by decide),
        runScanFn_getIReg_ne 10 f 2 0 hs2 (by unfold numIRegs; omega) (by decide),
        runScanFn_getIReg_ne 1 dst tmp 0 hs1 (by unfold numIRegs; omega) (by decide),
        seriesMulFn_getIReg_ne hvd (by unfold numIRegs; omega) (by decide) (by decide)]
      dsimp only [q0]
      rw [decIRegFn, getIReg_setIReg_ne h3l (by decide), hr3n]
  exact (haux (getIReg p3.1 4 - 1)).2

private lemma tateStepFn_keep_ireg3 {ctx : RingCtx} {L B : ℕ} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx L B c rs) :
    getIReg (tateStepFn (c, rs)).1 3 = getIReg c 3 := by
  have hsc : ∀ op a b d, ∀ c0 rs0, ValidState ctx L B c0 rs0 →
      getIReg (runScanFn op a b d (c0, rs0)).1 3 = getIReg c0 3 :=
    fun op a b d _ _ h0 => runScanFn_getIReg_ne op a b d h0 (by unfold numIRegs; omega) (by decide)
  have hmul : ∀ dst a b scr, ∀ c0 rs0, ValidState ctx L B c0 rs0 →
      getIReg (seriesMulFn dst a b scr (c0, rs0)).1 3 = getIReg c0 3 :=
    fun _ _ _ _ _ _ h0 => seriesMulFn_getIReg_ne h0 (by unfold numIRegs; omega) (by decide) (by decide)
  have hcomp : ∀ dst f g tmp ms, ∀ c0 rs0, ValidState ctx L B c0 rs0 →
      getIReg (seriesCompFn dst f g tmp ms (c0, rs0)).1 3 = getIReg c0 3 :=
    fun _ _ _ _ _ _ _ h0 => seriesCompFn_keep_ireg3 h0
  have h_sh : ∀ c0 rs0, ValidState ctx L B c0 rs0 → getIReg (tateSharedFn (c0, rs0)).1 3 = getIReg c0 3 := by
    unfold tateSharedFn
    refine keep_ireg_comp ((validPres_seriesMul 14 5 5 21).compR ((validPres_seriesMul 13 7 7 21).compR (ValidPres.runScan 7 12 2 6))) (hmul _ _ _ _)
      (keep_ireg_comp ((validPres_seriesMul 13 7 7 21).compR (ValidPres.runScan 7 12 2 6)) (hmul _ _ _ _)
        (keep_ireg_comp (ValidPres.runScan 7 12 2 6) (hmul _ _ _ _) (hsc _ _ _ _)))
  have h_b1 : ∀ c0 rs0, ValidState ctx L B c0 rs0 → getIReg (tateB1AtMFn (c0, rs0)).1 3 = getIReg c0 3 := by
    unfold tateB1AtMFn
    refine keep_ireg_comp ((ValidPres.runScan 4 16 16 5).compR (ValidPres.runScan 3 16 0 12)) (hsc _ _ _ _)
      (keep_ireg_comp (ValidPres.runScan 3 16 0 12) (hsc _ _ _ _) (hsc _ _ _ _))
  have h_b2 : ∀ c0 rs0, ValidState ctx L B c0 rs0 → getIReg (tateB2AtMFn (c0, rs0)).1 3 = getIReg c0 3 := by
    unfold tateB2AtMFn
    have p1 := validPres_seriesMul 17 6 0 21
    have p2 := (ValidPres.runScan 4 16 1 17).compR p1
    have p3 := (ValidPres.runScan 7 17 3 7).compR p2
    have p4 := (ValidPres.runScan 3 16 16 17).compR p3
    have p5 := (validPres_seriesMul 17 6 6 21).compR p4
    have p6 := (ValidPres.runScan 4 16 16 17).compR p5
    exact keep_ireg_comp p6 (hsc _ _ _ _) (keep_ireg_comp p5 (hsc _ _ _ _)
      (keep_ireg_comp p4 (hmul _ _ _ _) (keep_ireg_comp p3 (hsc _ _ _ _)
        (keep_ireg_comp p2 (hsc _ _ _ _) (keep_ireg_comp p1 (hsc _ _ _ _) (hmul _ _ _ _))))))
  have h_b3 : ∀ c0 rs0, ValidState ctx L B c0 rs0 → getIReg (tateB3AtMFn (c0, rs0)).1 3 = getIReg c0 3 := by
    unfold tateB3AtMFn
    have p1 := validPres_seriesMul 17 7 0 21
    have p2 := (ValidPres.runScan 3 16 2 17).compR p1
    have p3 := (ValidPres.runScan 7 17 2 8).compR p2
    have p4 := (ValidPres.runScan 3 16 16 17).compR p3
    exact keep_ireg_comp p4 (hsc _ _ _ _) (keep_ireg_comp p3 (hsc _ _ _ _)
      (keep_ireg_comp p2 (hsc _ _ _ _) (keep_ireg_comp p1 (hsc _ _ _ _) (hmul _ _ _ _))))
  have h_b4 : ∀ c0 rs0, ValidState ctx L B c0 rs0 → getIReg (tateB4AtMFn (c0, rs0)).1 3 = getIReg c0 3 := by
    unfold tateB4AtMFn
    have p1 := validPres_seriesMul 17 6 2 21
    have p2 := (ValidPres.runScan 4 16 3 17).compR p1
    have p3 := (ValidPres.runScan 7 18 2 7).compR p2
    have p4 := (validPres_seriesMul 17 18 1 21).compR p3
    have p5 := (ValidPres.runScan 3 16 16 17).compR p4
    have p6 := (validPres_seriesMul 17 7 6 21).compR p5
    have p7 := (ValidPres.runScan 3 18 8 17).compR p6
    have p8 := (validPres_seriesMul 17 18 0 21).compR p7
    have p9 := (ValidPres.runScan 4 16 16 17).compR p8
    have p10 := (ValidPres.runScan 7 17 3 13).compR p9
    have p11 := (ValidPres.runScan 3 16 16 17).compR p10
    have p12 := (validPres_seriesMul 17 12 8 21).compR p11
    have p13 := (ValidPres.runScan 4 16 16 17).compR p12
    have p14 := (validPres_seriesComp 18 10 9 20 21).compR p13
    have p15 := (validPres_seriesMul 17 15 18 21).compR p14
    have p16 := (ValidPres.runScan 4 16 16 17).compR p15
    exact keep_ireg_comp p16 (hsc _ _ _ _) (keep_ireg_comp p15 (hsc _ _ _ _)
      (keep_ireg_comp p14 (hmul _ _ _ _) (keep_ireg_comp p13 (hcomp _ _ _ _ _)
        (keep_ireg_comp p12 (hsc _ _ _ _) (keep_ireg_comp p11 (hmul _ _ _ _)
          (keep_ireg_comp p10 (hsc _ _ _ _) (keep_ireg_comp p9 (hsc _ _ _ _)
            (keep_ireg_comp p8 (hsc _ _ _ _) (keep_ireg_comp p7 (hmul _ _ _ _)
              (keep_ireg_comp p6 (hsc _ _ _ _) (keep_ireg_comp p5 (hmul _ _ _ _)
                (keep_ireg_comp p4 (hsc _ _ _ _) (keep_ireg_comp p3 (hmul _ _ _ _)
                  (keep_ireg_comp p2 (hsc _ _ _ _) (keep_ireg_comp p1 (hsc _ _ _ _) (hmul _ _ _ _))))))))))))))))
  have h_b6 : ∀ c0 rs0, ValidState ctx L B c0 rs0 → getIReg (tateB6AtMFn (c0, rs0)).1 3 = getIReg c0 3 := by
    unfold tateB6AtMFn
    have p1 := validPres_seriesMul 17 7 3 21
    have p2 := (ValidPres.runScan 3 16 4 17).compR p1
    have p3 := (validPres_seriesMul 17 13 1 21).compR p2
    have p4 := (ValidPres.runScan 3 16 16 17).compR p3
    have p5 := (validPres_seriesMul 17 13 7 21).compR p4
    have p6 := (ValidPres.runScan 3 16 16 17).compR p5
    have p7 := (validPres_seriesMul 17 8 2 21).compR p6
    have p8 := (ValidPres.runScan 4 16 16 17).compR p7
    have p9 := (validPres_seriesMul 18 7 8 21).compR p8
    have p10 := (validPres_seriesMul 17 18 0 21).compR p9
    have p11 := (ValidPres.runScan 4 16 16 17).compR p10
    have p12 := (validPres_seriesMul 17 8 8 21).compR p11
    have p13 := (ValidPres.runScan 4 16 16 17).compR p12
    have p14 := (validPres_seriesMul 19 15 14 21).compR p13
    have p15 := (validPres_seriesComp 18 11 9 20 21).compR p14
    have p16 := (validPres_seriesMul 17 19 18 21).compR p15
    have p17 := (ValidPres.runScan 4 16 16 17).compR p16
    exact keep_ireg_comp p17 (hsc _ _ _ _) (keep_ireg_comp p16 (hsc _ _ _ _)
      (keep_ireg_comp p15 (hmul _ _ _ _) (keep_ireg_comp p14 (hcomp _ _ _ _ _)
        (keep_ireg_comp p13 (hmul _ _ _ _) (keep_ireg_comp p12 (hsc _ _ _ _)
          (keep_ireg_comp p11 (hmul _ _ _ _) (keep_ireg_comp p10 (hsc _ _ _ _)
            (keep_ireg_comp p9 (hmul _ _ _ _) (keep_ireg_comp p8 (hmul _ _ _ _)
              (keep_ireg_comp p7 (hsc _ _ _ _) (keep_ireg_comp p6 (hmul _ _ _ _)
                (keep_ireg_comp p5 (hsc _ _ _ _) (keep_ireg_comp p4 (hmul _ _ _ _)
                  (keep_ireg_comp p3 (hsc _ _ _ _) (keep_ireg_comp p2 (hmul _ _ _ _)
                    (keep_ireg_comp p1 (hsc _ _ _ _) (hmul _ _ _ _)))))))))))))))))
  have h_jac : ∀ c0 rs0, ValidState ctx L B c0 rs0 →
      getIReg (tateJacobianSolveCtrlFn c0, rs0).1 3 = getIReg c0 3 := fun _ _ _ => rfl
  have p1 := validPres_tateShared
  have p2 := validPres_tateB1AtM.compR p1
  have p3 := validPres_tateB2AtM.compR p2
  have p4 := validPres_tateB3AtM.compR p3
  have p5 := validPres_tateB4AtM.compR p4
  have p6 := validPres_tateB6AtM.compR p5
  have p7 := validPres_tateJacobianSolveCtrl.compR p6
  have p8 := (ValidPres.runScan 12 5 3 3).compR p7
  have p9 := (ValidPres.runScan 12 6 3 4).compR p8
  have p10 := (ValidPres.runScan 12 7 3 5).compR p9
  have p11 := (ValidPres.runScan 12 8 3 6).compR p10
  unfold tateStepFn
  exact (keep_ireg_comp p11 (hsc 12 9 3 7) (keep_ireg_comp p10 (hsc _ _ _ _)
    (keep_ireg_comp p9 (hsc _ _ _ _) (keep_ireg_comp p8 (hsc _ _ _ _)
      (keep_ireg_comp p7 (hsc _ _ _ _) (keep_ireg_comp p6 h_jac
        (keep_ireg_comp p5 h_b6 (keep_ireg_comp p4 h_b4
          (keep_ireg_comp p3 h_b3 (keep_ireg_comp p2 h_b2
            (keep_ireg_comp p1 h_b1 h_sh))))))))))) c rs hv

/-- **`tateRecurseVM` realizes `tateRecurseFn` in `O((K+1)^4 · poly(D_R + log B))` steps
and `O((K+1) · D_R + max s.length u.length + poly(D_R + log B))` space!** -/
theorem realizes_tateRecurse : Realizes tateRecurseFn 4 := by
  unfold tateRecurseFn
  have hloop : Realizes (forReg1UpFn 3 tateStepFn) 4 :=
    Realizes.forReg1Up (by unfold numIRegs; omega) (by decide)
      realizes_tateStep validPres_tateStep (fun _ _ _ _ _ hv => tateStepFn_keep_ireg3 hv)
  have h1 := rSeq (d := 4) (Realizes.runScan 18 5 1 0) realizes_tateInitA4A6 validPres_tateInitA4A6
  have hp1 := (ValidPres.runScan 18 5 1 0).compR validPres_tateInitA4A6
  have h2 := rSeq (d := 4) (Realizes.runScan 0 6 0 0) h1 hp1
  have hp2 := (ValidPres.runScan 0 6 0 0).compR hp1
  have h3 := rSeq (d := 4) (Realizes.runScan 0 7 0 0) h2 hp2
  have hp3 := (ValidPres.runScan 0 7 0 0).compR hp2
  have h4 := rSeq (d := 4) (Realizes.runScan 0 8 0 0) h3 hp3
  have hp4 := (ValidPres.runScan 0 8 0 0).compR hp3
  have h5 := rSeq (d := 4) (Realizes.runScan 0 9 0 0) h4 hp4
  have hp5 := (ValidPres.runScan 0 9 0 0).compR hp4
  simpa only [Function.comp_assoc] using rSeq (d := 4) hloop h5 hp5

/-- Exact single-step agreement of `tateStepFn` with `SeriesOps.tateStepCosted`. -/
private lemma tateStepFn_agrees {ctx : RingCtx} {K B : ℕ} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs) {m : ℕ} (hm : m ≤ K) (hr3 : getIReg c 3 = m)
    (hA4 : evalColSeries (ctxPoly ctx.1 ctx.2) ctx 10 K rs = tateA4Trunc K)
    (hA6 : evalColSeries (ctxPoly ctx.1 ctx.2) ctx 11 K rs = tateA6Trunc K) :
    let st := tateStepFn (c, rs)
    let fLift := ctxPoly ctx.1 ctx.2
    ValidState ctx (K + 1) B st.1 st.2 ∧
    getIReg st.1 3 = m ∧
    evalTateFamily ctx K st.2 = evalTateFamily ctx K rs ∧
    evalColSeries fLift ctx 10 K st.2 = tateA4Trunc K ∧
    evalColSeries fLift ctx 11 K st.2 = tateA6Trunc K ∧
    evalTateState ctx K st.2 = (tateStepCosted (evalTateFamily ctx K rs) (evalTateState ctx K rs) m hm).val := by
  dsimp only [tateStepFn, Function.comp_apply]
  set fLift := ctxPoly ctx.1 ctx.2
  have hm_lt : m < K + 1 := Nat.lt_succ_of_le hm
  rcases hs0 : tateSharedFn (c, rs) with ⟨c0, rs0⟩
  rcases hs1 : tateB1AtMFn (c0, rs0) with ⟨c1, rs1⟩
  rcases hs2 : tateB2AtMFn (c1, rs1) with ⟨c2, rs2⟩
  rcases hs3 : tateB3AtMFn (c2, rs2) with ⟨c3, rs3⟩
  rcases hs4 : tateB4AtMFn (c3, rs3) with ⟨c4, rs4⟩
  rcases hs5 : tateB6AtMFn (c4, rs4) with ⟨c5, rs5⟩
  rcases hs7 : runScanFn 12 5 3 3 (tateJacobianSolveCtrlFn c5, rs5) with ⟨c7, rs7⟩
  rcases hs8 : runScanFn 12 6 3 4 (c7, rs7) with ⟨c8, rs8⟩
  rcases hs9 : runScanFn 12 7 3 5 (c8, rs8) with ⟨c9, rs9⟩
  rcases hs10 : runScanFn 12 8 3 6 (c9, rs9) with ⟨c10, rs10⟩
  rcases hs11 : runScanFn 12 9 3 7 (c10, rs10) with ⟨c11, rs11⟩
  have hsh := tateSharedFn_spec hv; dsimp only at hsh; rw [hs0] at hsh
  have hfam0 : evalTateFamily ctx K rs0 = evalTateFamily ctx K rs :=
    evalTateFamily_eq_of fun s hs => hsh.2.2.1 s (by omega)
  have hst0 : evalTateState ctx K rs0 = evalTateState ctx K rs :=
    evalTateState_eq_of fun s _ hs => hsh.2.2.1 s (by omega)
  have hb1 := tateB1AtMFn_spec hsh.1 (by rw [hsh.2.1, hr3]; exact hm_lt)
    (by rw [hst0]; exact hsh.2.2.2.1)
  dsimp only at hb1; rw [hs1] at hb1
  have hfam1 : evalTateFamily ctx K rs1 = evalTateFamily ctx K rs :=
    evalTateFamily_eq_of fun s hs => by rw [hb1.2.2.1 s (by omega), hsh.2.2.1 s (by omega)]
  have hst1 : evalTateState ctx K rs1 = evalTateState ctx K rs :=
    evalTateState_eq_of fun s _ hs => by rw [hb1.2.2.1 s (by omega), hsh.2.2.1 s (by omega)]
  have hb2 := tateB2AtMFn_spec hb1.1 (by rw [hb1.2.1, hsh.2.1, hr3]; exact hm_lt)
  dsimp only at hb2; rw [hs2] at hb2
  have hfam2 : evalTateFamily ctx K rs2 = evalTateFamily ctx K rs :=
    evalTateFamily_eq_of fun s hs => by rw [hb2.2.2.2.1 s (by omega), hb1.2.2.1 s (by omega), hsh.2.2.1 s (by omega)]
  have hst2 : evalTateState ctx K rs2 = evalTateState ctx K rs :=
    evalTateState_eq_of fun s _ hs => by rw [hb2.2.2.2.1 s (by omega), hb1.2.2.1 s (by omega), hsh.2.2.1 s (by omega)]
  have hb3 := tateB3AtMFn_spec hb2.1 (by rw [hb2.2.1, hb1.2.1, hsh.2.1, hr3]; exact hm_lt)
  dsimp only at hb3; rw [hs3] at hb3
  have hfam3 : evalTateFamily ctx K rs3 = evalTateFamily ctx K rs :=
    evalTateFamily_eq_of fun s hs => by
      rw [hb3.2.2.2.2.1 s (by omega), hb2.2.2.2.1 s (by omega), hb1.2.2.1 s (by omega), hsh.2.2.1 s (by omega)]
  have hst3 : evalTateState ctx K rs3 = evalTateState ctx K rs :=
    evalTateState_eq_of fun s _ hs => by
      rw [hb3.2.2.2.2.1 s (by omega), hb2.2.2.2.1 s (by omega), hb1.2.2.1 s (by omega), hsh.2.2.1 s (by omega)]
  have hfr03 : ∀ s < 16, evalColSeries fLift ctx s K rs3 = evalColSeries fLift ctx s K rs0 :=
    fun s hs => by rw [hb3.2.2.2.2.1 s hs, hb2.2.2.2.1 s hs, hb1.2.2.1 s hs]
  have hb4 := tateB4AtMFn_spec hb3.1 (by rw [hb3.2.1, hb2.2.1, hb1.2.1, hsh.2.1, hr3]; exact hm_lt)
    (by rw [hfr03 10 (by omega), hsh.2.2.1 10 (by omega), hA4])
    (by rw [hfr03 12 (by omega), hst3]; exact hsh.2.2.2.1)
    (by rw [hfr03 13 (by omega), hst3]; exact hsh.2.2.2.2.1)
    (by rw [hfr03 15 (by omega), hst3]; exact hsh.2.2.2.2.2.2)
  dsimp only at hb4; rw [hs4] at hb4
  have hfr04 : ∀ s < 16, evalColSeries fLift ctx s K rs4 = evalColSeries fLift ctx s K rs0 :=
    fun s hs => by rw [hb4.2.2.2.2.2.1 s hs, hfr03 s hs]
  have hfam4 : evalTateFamily ctx K rs4 = evalTateFamily ctx K rs :=
    evalTateFamily_eq_of fun s hs => by rw [hfr04 s (by omega), hsh.2.2.1 s (by omega)]
  have hst4 : evalTateState ctx K rs4 = evalTateState ctx K rs :=
    evalTateState_eq_of fun s _ hs => by rw [hfr04 s (by omega), hsh.2.2.1 s (by omega)]
  have hb6 := tateB6AtMFn_spec hb4.1 (by rw [hb4.2.1, hb3.2.1, hb2.2.1, hb1.2.1, hsh.2.1, hr3]; exact hm_lt)
    (by rw [hfr04 11 (by omega), hsh.2.2.1 11 (by omega), hA6])
    (by rw [hfr04 13 (by omega), hst4]; exact hsh.2.2.2.2.1)
    (by rw [hfr04 14 (by omega), hst4]; exact hsh.2.2.2.2.2.1)
    (by rw [hfr04 15 (by omega), hst4]; exact hsh.2.2.2.2.2.2)
  dsimp only at hb6; rw [hs5] at hb6
  have hfr_res : ∀ s < 12, evalColSeries fLift ctx s K rs5 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [hb6.2.2.2.2.2.2.1 s (by omega), hfr04 s (by omega), hsh.2.2.1 s hs]
  have hr3_5 : getIReg c5 3 = m := by
    rw [hb6.2.1, hb4.2.1, hb3.2.1, hb2.2.1, hb1.2.1, hsh.2.1, hr3]
  set res := tateResidual (evalTateFamily ctx K rs) (evalTateState ctx K rs)
  have hsreg3_5 : evalElem fLift (getSReg c5 3) = res.γ ⟨m, hm_lt⟩ := by
    rw [hb6.2.2.1, hb4.2.2.1, hb3.2.2.1, hb2.2.2.1, hb1.2.2.2]
    simp only [res, hfam0, hst0, hsh.2.1, hr3]
  have hsreg4_5 : evalElem fLift (getSReg c5 4) = res.w ⟨m, hm_lt⟩ := by
    rw [hb6.2.2.2.1, hb4.2.2.2.1, hb3.2.2.2.1, hb2.2.2.2.2]
    simp only [res, hfam1, hst1, hb1.2.1, hsh.2.1, hr3]
  have hsreg5_5 : evalElem fLift (getSReg c5 5) = res.r ⟨m, hm_lt⟩ := by
    rw [hb6.2.2.2.2.1, hb4.2.2.2.2.1, hb3.2.2.2.2.2]
    simp only [res, hfam2, hst2, hb2.2.1, hb1.2.1, hsh.2.1, hr3]
  have hsreg6_5 : evalElem fLift (getSReg c5 6) = res.z ⟨m, hm_lt⟩ := by
    rw [hb6.2.2.2.2.2.1, hb4.2.2.2.2.2.2]
    simp only [res, hfam3, hst3, hb3.2.1, hb2.2.1, hb1.2.1, hsh.2.1, hr3]
  have hsreg7_5 : evalElem fLift (getSReg c5 7) = res.t ⟨m, hm_lt⟩ := by
    rw [hb6.2.2.2.2.2.2.2]
    simp only [res, hfam4, hst4, hb4.2.1, hb3.2.1, hb2.2.1, hb1.2.1, hsh.2.1, hr3]
  have hv6 : ValidState ctx (K + 1) B (tateJacobianSolveCtrlFn c5) rs5 :=
    validPres_tateJacobianSolveCtrl ctx (K + 1) B c5 rs5 hb6.1
  obtain ⟨hv7, hr7, hsr7, hne7⟩ := step_runScan_pure hv6 hs7 (by omega) (by omega)
  obtain ⟨hv8, hr8, hsr8, hne8⟩ := step_runScan_pure hv7 hs8 (by omega) (by omega)
  obtain ⟨hv9, hr9, hsr9, hne9⟩ := step_runScan_pure hv8 hs9 (by omega) (by omega)
  obtain ⟨hv10, hr10, hsr10, hne10⟩ := step_runScan_pure hv9 hs10 (by omega) (by omega)
  obtain ⟨hv11, hr11, hsr11, hne11⟩ := step_runScan_pure hv10 hs11 (by omega) (by omega)
  have hjac := tateJacobianSolveCtrlFn_eval hb6.1.1
  dsimp only at hjac
  rw [hsreg3_5, hsreg4_5, hsreg5_5, hsreg6_5, hsreg7_5] at hjac
  have hr3_6 : getIReg (tateJacobianSolveCtrlFn c5) 3 = m := hr3_5
  have hr3_7 : getIReg c7 3 = m := by rw [hr7 3 (by unfold numIRegs; omega) (by decide), hr3_6]
  have hr3_8 : getIReg c8 3 = m := by rw [hr8 3 (by unfold numIRegs; omega) (by decide), hr3_7]
  have hr3_9 : getIReg c9 3 = m := by rw [hr9 3 (by unfold numIRegs; omega) (by decide), hr3_8]
  have hr3_10 : getIReg c10 3 = m := by rw [hr10 3 (by unfold numIRegs; omega) (by decide), hr3_9]
  have hr3_11 : getIReg c11 3 = m := by rw [hr11 3 (by unfold numIRegs; omega) (by decide), hr3_10]
  have hkeep_upd : ∀ s < numSlots, s ≠ 5 → s ≠ 6 → s ≠ 7 → s ≠ 8 → s ≠ 9 →
      evalColSeries fLift ctx s K rs11 = evalColSeries fLift ctx s K rs5 := by
    intro s hs h5 h6 h7 h8 h9
    rw [hne11 s hs h9, hne10 s hs h8, hne9 s hs h7, hne8 s hs h6, hne7 s hs h5]
  refine ⟨hv11, hr3_11, ?_, ?_, ?_, ?_⟩
  · exact evalTateFamily_eq_of fun s hs => by
      rw [hkeep_upd s (by unfold numSlots; omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hfr_res s (by omega)]
  · rw [hkeep_upd 10 (by unfold numSlots; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
      hfr_res 10 (by omega), hA4]
  · rw [hkeep_upd 11 (by unfold numSlots; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
      hfr_res 11 (by omega), hA6]
  · unfold evalTateState tateStepCosted tateJacobianSolveCosted
    dsimp only
    rw [tateResidualCosted_val]
    have hγ : evalColSeries fLift ctx 5 K rs11 = seriesUpdateAdd (evalTateState ctx K rs).γ m (tateJacobianSolve ![-(res.γ ⟨m, hm_lt⟩), -(res.w ⟨m, hm_lt⟩), -(res.r ⟨m, hm_lt⟩), -(res.z ⟨m, hm_lt⟩), -(res.t ⟨m, hm_lt⟩)] 0) := by
      have hw := evalColSeries_runScan_writeAddAt (a := 5) (b := 3) (c := 3) hv6
        (by unfold numSlots; omega) (by unfold numIRegs; omega) (by decide)
      rw [hs7] at hw
      rw [hne11 5 (by unfold numSlots; omega) (by decide), hne10 5 (by unfold numSlots; omega) (by decide),
        hne9 5 (by unfold numSlots; omega) (by decide), hne8 5 (by unfold numSlots; omega) (by decide),
        hw, hr3_6, hjac.1, hfr_res 5 (by omega)]; rfl
    have hw_eq : evalColSeries fLift ctx 6 K rs11 = seriesUpdateAdd (evalTateState ctx K rs).w m (tateJacobianSolve ![-(res.γ ⟨m, hm_lt⟩), -(res.w ⟨m, hm_lt⟩), -(res.r ⟨m, hm_lt⟩), -(res.z ⟨m, hm_lt⟩), -(res.t ⟨m, hm_lt⟩)] 1) := by
      have hw := evalColSeries_runScan_writeAddAt (a := 6) (b := 3) (c := 4) hv7
        (by unfold numSlots; omega) (by unfold numIRegs; omega) (by decide)
      rw [hs8] at hw
      rw [hne11 6 (by unfold numSlots; omega) (by decide), hne10 6 (by unfold numSlots; omega) (by decide),
        hne9 6 (by unfold numSlots; omega) (by decide), hw, hne7 6 (by unfold numSlots; omega) (by decide),
        hr3_7, hsr7, hjac.2.1, hfr_res 6 (by omega)]; rfl
    have hr_eq : evalColSeries fLift ctx 7 K rs11 = seriesUpdateAdd (evalTateState ctx K rs).r m (tateJacobianSolve ![-(res.γ ⟨m, hm_lt⟩), -(res.w ⟨m, hm_lt⟩), -(res.r ⟨m, hm_lt⟩), -(res.z ⟨m, hm_lt⟩), -(res.t ⟨m, hm_lt⟩)] 2) := by
      have hw := evalColSeries_runScan_writeAddAt (a := 7) (b := 3) (c := 5) hv8
        (by unfold numSlots; omega) (by unfold numIRegs; omega) (by decide)
      rw [hs9] at hw
      rw [hne11 7 (by unfold numSlots; omega) (by decide), hne10 7 (by unfold numSlots; omega) (by decide),
        hw, hne8 7 (by unfold numSlots; omega) (by decide), hne7 7 (by unfold numSlots; omega) (by decide),
        hr3_8, hsr8, hsr7, hjac.2.2.1, hfr_res 7 (by omega)]; rfl
    have hz_eq : evalColSeries fLift ctx 8 K rs11 = seriesUpdateAdd (evalTateState ctx K rs).z m (tateJacobianSolve ![-(res.γ ⟨m, hm_lt⟩), -(res.w ⟨m, hm_lt⟩), -(res.r ⟨m, hm_lt⟩), -(res.z ⟨m, hm_lt⟩), -(res.t ⟨m, hm_lt⟩)] 3) := by
      have hw := evalColSeries_runScan_writeAddAt (a := 8) (b := 3) (c := 6) hv9
        (by unfold numSlots; omega) (by unfold numIRegs; omega) (by decide)
      rw [hs10] at hw
      rw [hne11 8 (by unfold numSlots; omega) (by decide), hw, hne9 8 (by unfold numSlots; omega) (by decide),
        hne8 8 (by unfold numSlots; omega) (by decide), hne7 8 (by unfold numSlots; omega) (by decide),
        hr3_9, hsr9, hsr8, hsr7, hjac.2.2.2.1, hfr_res 8 (by omega)]; rfl
    have ht_eq : evalColSeries fLift ctx 9 K rs11 = seriesUpdateAdd (evalTateState ctx K rs).t m (tateJacobianSolve ![-(res.γ ⟨m, hm_lt⟩), -(res.w ⟨m, hm_lt⟩), -(res.r ⟨m, hm_lt⟩), -(res.z ⟨m, hm_lt⟩), -(res.t ⟨m, hm_lt⟩)] 4) := by
      have hw := evalColSeries_runScan_writeAddAt (a := 9) (b := 3) (c := 7) hv10
        (by unfold numSlots; omega) (by unfold numIRegs; omega) (by decide)
      rw [hs11] at hw
      rw [hw, hne10 9 (by unfold numSlots; omega) (by decide), hne9 9 (by unfold numSlots; omega) (by decide),
        hne8 9 (by unfold numSlots; omega) (by decide), hne7 9 (by unfold numSlots; omega) (by decide),
        hr3_10, hsr10, hsr9, hsr8, hsr7, hjac.2.2.2.2, hfr_res 9 (by omega)]; rfl
    rw [hγ, hw_eq, hr_eq, hz_eq, ht_eq]
    rfl

/-- **Exact agreement of `tateRecurseFn` with `SeriesOps.tateRecurse`**! -/
theorem tateRecurseFn_agrees {ctx : RingCtx} {K B : ℕ} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs) (hm : 0 < ctx.2.length) :
    evalTateState ctx K (tateRecurseFn (c, rs)).2 =
      tateRecurse (evalTateFamily ctx K rs) := by
  unfold tateRecurseFn forReg1UpFn tateRecurse tateRecurseCosted
  dsimp only [Function.comp_apply]
  set fLift := ctxPoly ctx.1 ctx.2
  rcases hsA : tateInitA4A6Fn (c, rs) with ⟨cA, rsA⟩
  rcases hs0 : runScanFn 18 5 1 0 (cA, rsA) with ⟨c0, rs0⟩
  rcases hs1 : runScanFn 0 6 0 0 (c0, rs0) with ⟨c1, rs1⟩
  rcases hs2 : runScanFn 0 7 0 0 (c1, rs1) with ⟨c2, rs2⟩
  rcases hs3 : runScanFn 0 8 0 0 (c2, rs2) with ⟨c3, rs3⟩
  rcases hs4 : runScanFn 0 9 0 0 (c3, rs3) with ⟨c4, rs4⟩
  have hA := tateInitA4A6Fn_agrees hv hm; rw [hsA] at hA
  have hvA := validPres_of_eq validPres_tateInitA4A6 hv hsA
  obtain ⟨hv0, _, _, hne0⟩ := step_runScan_pure hvA hs0 (by omega) (by omega)
  obtain ⟨hv1, _, _, hne1⟩ := step_runScan_pure hv0 hs1 (by omega) (by omega)
  obtain ⟨hv2, _, _, hne2⟩ := step_runScan_pure hv1 hs2 (by omega) (by omega)
  obtain ⟨hv3, _, _, hne3⟩ := step_runScan_pure hv2 hs3 (by omega) (by omega)
  obtain ⟨hv4, _, _, hne4⟩ := step_runScan_pure hv3 hs4 (by omega) (by omega)
  have hL4 : getIReg c4 4 = K + 1 := hv4.1.2.2.2.2.2.1
  set step : Ctrl × List Row → Ctrl × List Row := fun s =>
    let s' := tateStepFn s; (incIRegFn 3 s'.1, s'.2)
  set initSt : Ctrl × List Row := (oneIRegFn 3 c4, rs4)
  have hinv : ∀ (n : ℕ) (hn : n ≤ K),
      let st := step^[n] initSt
      ValidState ctx (K + 1) B st.1 st.2 ∧
      getIReg st.1 3 = n + 1 ∧
      evalTateFamily ctx K st.2 = evalTateFamily ctx K rs ∧
      evalColSeries fLift ctx 10 K st.2 = tateA4Trunc K ∧
      evalColSeries fLift ctx 11 K st.2 = tateA6Trunc K ∧
      evalTateState ctx K st.2 = (tateRecurseAux (evalTateFamily ctx K rs) n hn).val := by
    intro n hn
    induction n with
    | zero =>
      dsimp only [Function.iterate_zero_apply]
      have h3l : 3 < c4.2.1.length := by rw [hv4.1.2.2.2.1]; unfold numIRegs; omega
      have hkeep_init : ∀ s < numSlots, s ≠ 5 → s ≠ 6 → s ≠ 7 → s ≠ 8 → s ≠ 9 →
          evalColSeries fLift ctx s K rs4 = evalColSeries fLift ctx s K rsA :=
        fun s hs h5 h6 h7 h8 h9 => by rw [hne4 s hs h9, hne3 s hs h8, hne2 s hs h7, hne1 s hs h6, hne0 s hs h5]
      refine ⟨⟨validCtrl_oneIRegFn hv4.1 (by decide), hv4.2⟩,
        by dsimp only [initSt, oneIRegFn]; rw [getIReg_setIReg_same h3l, hL4, if_pos (Nat.succ_pos K)],
        ?_, ?_, ?_, ?_⟩
      · exact evalTateFamily_eq_of fun s hs => by
          rw [hkeep_init s (by unfold numSlots; omega) (by omega) (by omega) (by omega) (by omega) (by omega),
            hA.2.2 s (by unfold numSlots; omega) (by omega) (by omega)]
      · rw [hkeep_init 10 (by unfold numSlots; omega) (by decide) (by decide) (by decide) (by decide) (by decide), hA.1]
      · rw [hkeep_init 11 (by unfold numSlots; omega) (by decide) (by decide) (by decide) (by decide) (by decide), hA.2.1]
      · unfold evalTateState tateRecurseAux tateInitState
        dsimp only [initSt]
        have h5_eq : evalColSeries fLift ctx 5 K rs4 = seriesOne := by
          have h5 := evalColSeries_runScan_constNat hvA (a := 5) (b := 1) (c := 0) (by unfold numSlots; omega) hm
          rw [hs0] at h5
          rw [hne4 5 (by unfold numSlots; omega) (by decide), hne3 5 (by unfold numSlots; omega) (by decide),
            hne2 5 (by unfold numSlots; omega) (by decide), hne1 5 (by unfold numSlots; omega) (by decide), h5]
          simp [seriesOne]
        have h6_eq : evalColSeries fLift ctx 6 K rs4 = seriesZero := by
          have h6 := evalColSeries_runScan_zero hv0 (a := 6) (b := 0) (c := 0) (by unfold numSlots; omega)
          rw [hs1] at h6
          rw [hne4 6 (by unfold numSlots; omega) (by decide), hne3 6 (by unfold numSlots; omega) (by decide),
            hne2 6 (by unfold numSlots; omega) (by decide), h6]
        have h7_eq : evalColSeries fLift ctx 7 K rs4 = seriesZero := by
          have h7 := evalColSeries_runScan_zero hv1 (a := 7) (b := 0) (c := 0) (by unfold numSlots; omega)
          rw [hs2] at h7
          rw [hne4 7 (by unfold numSlots; omega) (by decide), hne3 7 (by unfold numSlots; omega) (by decide), h7]
        have h8_eq : evalColSeries fLift ctx 8 K rs4 = seriesZero := by
          have h8 := evalColSeries_runScan_zero hv2 (a := 8) (b := 0) (c := 0) (by unfold numSlots; omega)
          rw [hs3] at h8
          rw [hne4 8 (by unfold numSlots; omega) (by decide), h8]
        have h9_eq : evalColSeries fLift ctx 9 K rs4 = seriesZero := by
          have h9 := evalColSeries_runScan_zero hv3 (a := 9) (b := 0) (c := 0) (by unfold numSlots; omega)
          rwa [hs4] at h9
        rw [h5_eq, h6_eq, h7_eq, h8_eq, h9_eq]
    | succ n ih =>
      obtain ⟨hvn, hr3, hfamn, hA4n, hA6n, hstn⟩ := ih (Nat.le_of_succ_le hn)
      rw [Function.iterate_succ_apply']
      rcases hst_eq : step^[n] initSt with ⟨cn, rsn⟩
      rw [hst_eq] at hvn hr3 hfamn hA4n hA6n hstn
      dsimp only [step]
      rcases hst'_eq : tateStepFn (cn, rsn) with ⟨cn', rsn'⟩
      have hstep := tateStepFn_agrees hvn hn hr3 hA4n hA6n
      dsimp only at hstep; rw [hst'_eq] at hstep
      have h3l : 3 < cn'.2.1.length := by rw [hstep.1.1.2.2.2.1]; unfold numIRegs; omega
      have h4st' : getIReg cn' 4 = K + 1 := hstep.1.1.2.2.2.2.2.1
      refine ⟨⟨validCtrl_incIRegFn hstep.1.1 (by decide), hstep.1.2⟩,
        by rw [incIRegFn, getIReg_setIReg_same h3l, h4st', hstep.2.1, if_pos (by omega)],
        hstep.2.2.1.trans hfamn, hstep.2.2.2.1, hstep.2.2.2.2.1, ?_⟩
      unfold tateRecurseAux
      dsimp only
      rw [hstep.2.2.2.2.2, hfamn, hstn]
  have hfin := hinv K le_rfl
  rw [hL4, Nat.add_sub_cancel]
  exact hfin.2.2.2.2.2

/-- **Corollary: `tateRecurseFn` agrees identically with `ECIdentity.TateChange.parameters`**
modulo `S^(K+1)`! -/
theorem tateRecurseFn_agrees_with_parameters {ctx : RingCtx} {K B : ℕ} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs) (hm : 0 < ctx.2.length)
    (a : ECIdentity.TateChange.Family (AdjoinRoot (ctxPoly ctx.1 ctx.2)))
    (hfam : evalTateFamily ctx K rs = truncFamily K a) :
    evalTateState ctx K (tateRecurseFn (c, rs)).2 =
      truncFive K (ECIdentity.TateChange.parameters a) := by
  rw [tateRecurseFn_agrees hv hm, hfam, tateRecurse_agrees_with_parameters]

end TateRecurseVM

/-!
## 2. Space-Bounded Scalar Point-Branch Recursion (`pointBranchRecurseVM`)

Slot allocation (`19 < 24 = numSlots`):
- Read-only inputs: `t = 0, γ = 1, r = 2, x = 3`
- Target & branch state: `X_tgt = 4, U = 5, Uinv = 6, tail = 7`
- Working / `tateTailTrunc` temps: `tk = 8, Uk = 9, Uinvk = 10, oneSubTk = 11, inv1SubTk = 12,
  tGeom = 13, uTmp = 14, uTmp2 = 15, prod = 16, scr = 17, one = 18`
- Scalar registers:
  - Inputs: `sreg 5 = u`, `sreg 6 = uInv`, `sreg 7 = oneAddUInv`
  - Computed once: `sreg 4 = j0Inv = (1 - u) * oneAddUInv`
  - Per-step: `sreg 3 = d = j0Inv * (-res[m])`, `sreg 2 = inv0` for `seriesInv`, `sreg 0, 1` scratch.
-/

section PointBranchVM

/-- Control helper computing `sreg 4 := (1 - sreg 5) * sreg 7` (`j0Inv = (1 - u) * oneAddUInv`). -/
def initJ0InvCtrlFn (c : Ctrl) : Ctrl :=
  let M₀ := modSafe c.1.1
  let m := c.1.2.length
  let oneSubU := rSub M₀ (rOne M₀ m) (getSReg c 5)
  setSReg c 4 (rMulSafe M₀ c.1.2 oneSubU (getSReg c 7))

lemma validPres_initJ0InvCtrl : ValidPres (fun st => (initJ0InvCtrlFn st.1, st.2)) := by
  intro ctx L B c rs hv
  exact ⟨validCtrl_setSReg hv.1 (by
    rw [hv.1.1, modSafe_eq hv.1.2.1.1]
    exact rMulSafe_valid hv.1.2.1.1 _ _), hv.2⟩

lemma realizes_initJ0InvCtrl : Realizes (fun st => (initJ0InvCtrlFn st.1, st.2)) 0 := by
  refine Realizes.of_ctrl ?_
  have hM := P_modSafe (P_self (A := Ctrl)).fst.fst
  have hrem := (P_self (A := Ctrl)).fst.snd
  have h1 := P_rOne hM hrem.length hrem.length_small
  have h1sub := PTKit.P.rSub hM h1 (P_getSReg P_self 5)
  exact P_setSReg P_self 4 (P_rMulSafe hM hrem h1sub (P_getSReg P_self 7))

/-! ### 2.1 `targetAbscissaFn`: Computing `X_tgt = γ⁻² (x - r)` in Slot `4` -/

/-- Compute `slot 4 := (γ⁻¹)^2 * (x - r)` from `γ (1), r (2), x (3)`. -/
def targetAbscissaFn : Ctrl × List Row → Ctrl × List Row :=
  (seriesMulFn 4 9 10 17) ∘
  (runScanFn 4 10 3 2) ∘
  (seriesMulFn 9 8 8 17) ∘
  (seriesInvFn 8 1 17 2) ∘
  (fun st => (oneSRegFn 2 st.1, st.2))

theorem validPres_targetAbscissa : ValidPres targetAbscissaFn :=
  (validPres_seriesMul 4 9 10 17).compR
    ((ValidPres.runScan 4 10 3 2).compR
      ((validPres_seriesMul 9 8 8 17).compR
        ((validPres_seriesInv 8 1 17 2).compR (validPres_oneSReg 2))))

theorem realizes_targetAbscissa : Realizes targetAbscissaFn 2 := by
  unfold targetAbscissaFn
  have h1 := rSeq (d := 2) (realizes_seriesInv 8 1 17 2) (realizes_oneSReg 2) (validPres_oneSReg 2)
  have hp1 := (validPres_seriesInv 8 1 17 2).compR (validPres_oneSReg 2)
  have h2 := rSeq (d := 2) (realizes_seriesMul 9 8 8 17) h1 hp1
  have hp2 := (validPres_seriesMul 9 8 8 17).compR hp1
  have h3 := rSeq (d := 2) (Realizes.runScan 4 10 3 2) h2 hp2
  have hp3 := (ValidPres.runScan 4 10 3 2).compR hp2
  simpa only [Function.comp_assoc] using rSeq (d := 2) (realizes_seriesMul 4 9 10 17) h3 hp3

theorem targetAbscissaFn_agrees {ctx : RingCtx} {K B : ℕ} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs) (hm : 0 < ctx.2.length) :
    let st := targetAbscissaFn (c, rs)
    let fLift := ctxPoly ctx.1 ctx.2
    ValidState ctx (K + 1) B st.1 st.2 ∧
    evalColSeries fLift ctx 4 K st.2 =
      (targetAbscissaCosted (evalColSeries fLift ctx 1 K rs)
        (evalColSeries fLift ctx 2 K rs) (evalColSeries fLift ctx 3 K rs)).val ∧
    (∀ s < 4, evalColSeries fLift ctx s K st.2 = evalColSeries fLift ctx s K rs) ∧
    (∀ sr < numSRegs, 3 ≤ sr → getSReg st.1 sr = getSReg c sr) := by
  dsimp only [targetAbscissaFn, Function.comp_apply]
  set fLift := ctxPoly ctx.1 ctx.2
  have hv0 : ValidState ctx (K + 1) B (oneSRegFn 2 c) rs := validPres_oneSReg 2 ctx (K + 1) B c rs hv
  rcases hs1 : seriesInvFn 8 1 17 2 (oneSRegFn 2 c, rs) with ⟨c1, rs1⟩
  rcases hs2 : seriesMulFn 9 8 8 17 (c1, rs1) with ⟨c2, rs2⟩
  rcases hs3 : runScanFn 4 10 3 2 (c2, rs2) with ⟨c3, rs3⟩
  rcases hs4 : seriesMulFn 4 9 10 17 (c3, rs3) with ⟨c4, rs4⟩
  obtain ⟨hv1, _, hsr1, hval1, hne1⟩ := step_seriesInv hv0 hs1
  obtain ⟨hv2, _, hsr2, hval2, hne2⟩ := step_seriesMul hv1 hs2
  obtain ⟨hv3, _, hsr3, hne3⟩ := step_runScan_pure hv2 hs3 (by omega) (by omega)
  obtain ⟨hv4, _, hsr4, hval4, hne4⟩ := step_seriesMul hv3 hs4
  have h1_one : evalElem fLift (getSReg (oneSRegFn 2 c) 2) = 1 := by
    have h2l : 2 < c.2.2.length := by rw [hv.1.2.2.2.2.2.2.1]; unfold numSRegs; omega
    rw [oneSRegFn, getSReg_setSReg_same h2l, hv.1.1, modSafe_eq hv.1.2.1.1]
    exact evalElem_rOne fLift hm
  have hfr1 : ∀ s < 4, evalColSeries fLift ctx s K rs1 = evalColSeries fLift ctx s K rs :=
    fun s hs => hne1 s (by unfold numSlots; omega) (by omega) (by omega)
  have hfr2 : ∀ s < 4, evalColSeries fLift ctx s K rs2 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [hne2 s (by unfold numSlots; omega) (by omega) (by omega), hfr1 s hs]
  have hfr3 : ∀ s < 4, evalColSeries fLift ctx s K rs3 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [hne3 s (by unfold numSlots; omega) (by omega), hfr2 s hs]
  refine ⟨hv4, ?_, ?_, ?_⟩
  · unfold targetAbscissaCosted
    dsimp only [seriesSubCosted]
    rw [seriesInvCosted_val, seriesMulCosted_val, seriesMulCosted_val]
    have h10_3 : evalColSeries fLift ctx 10 K rs3 =
        seriesSub (evalColSeries fLift ctx 3 K rs) (evalColSeries fLift ctx 2 K rs) := by
      have h := evalColSeries_runScan_sub hv2 (a := 10) (b := 3) (c := 2) (by unfold numSlots; omega)
      rw [hs3] at h; rw [h, hfr2 3 (by omega), hfr2 2 (by omega)]
    rw [hval4, hne3 9 (by unfold numSlots; omega) (by decide), hval2, hval1, h1_one, h10_3]
  · intro s hs
    rw [hne4 s (by unfold numSlots; omega) (by omega) (by omega), hfr3 s hs]
  · intro sr hsr h3
    have hsrl : sr < c.2.2.length := by rw [hv.1.2.2.2.2.2.2.1]; exact hsr
    rw [hsr4 sr hsr (by omega) (by omega), hsr3, hsr2 sr hsr (by omega) (by omega),
      hsr1 sr hsr (by omega) (by omega), oneSRegFn, getSReg_setSReg_ne hsrl (by omega)]

/-! ### 2.2 `tateTailTruncFn`: Computing `X_tail(U, t)` in Slot `7` -/

/-- One iteration (`k = ireg 2 ∈ {1..K}`) of `tateTailTruncFn`. -/
def tateTailStepFn : Ctrl × List Row → Ctrl × List Row :=
  (runScanFn 3 7 7 16) ∘
  (seriesMulFn 16 13 15 17) ∘
  (runScanFn 8 15 2 14) ∘
  (runScanFn 4 14 14 15) ∘
  (runScanFn 18 15 2 0) ∘
  (runScanFn 3 14 9 10) ∘
  (seriesMulFn 13 8 12 17) ∘
  (seriesInvFn 12 11 17 2) ∘
  (fun st => (oneSRegFn 2 st.1, st.2)) ∘
  (runScanFn 4 11 18 8) ∘
  (runScanFn 1 10 16 0) ∘ (seriesMulFn 16 10 6 17) ∘
  (runScanFn 1 9 16 0) ∘ (seriesMulFn 16 9 5 17) ∘
  (runScanFn 1 8 16 0) ∘ (seriesMulFn 16 8 0 17)

/-- Compute `slot 7 := tateTailTrunc t U Uinv` from `t (0), U (5), Uinv (6)`. -/
def tateTailTruncFn : Ctrl × List Row → Ctrl × List Row :=
  (forReg1UpFn 2 tateTailStepFn) ∘
  (runScanFn 18 18 1 0) ∘
  (runScanFn 0 7 0 0) ∘
  (runScanFn 18 10 1 0) ∘
  (runScanFn 18 9 1 0) ∘
  (runScanFn 18 8 1 0)

theorem validPres_tateTailStep : ValidPres tateTailStepFn :=
  (ValidPres.runScan 3 7 7 16).compR
    ((validPres_seriesMul 16 13 15 17).compR
      ((ValidPres.runScan 8 15 2 14).compR
        ((ValidPres.runScan 4 14 14 15).compR
          ((ValidPres.runScan 18 15 2 0).compR
            ((ValidPres.runScan 3 14 9 10).compR
              ((validPres_seriesMul 13 8 12 17).compR
                ((validPres_seriesInv 12 11 17 2).compR
                  ((validPres_oneSReg 2).compR
                    ((ValidPres.runScan 4 11 18 8).compR
                      ((ValidPres.runScan 1 10 16 0).compR
                        ((validPres_seriesMul 16 10 6 17).compR
                          ((ValidPres.runScan 1 9 16 0).compR
                            ((validPres_seriesMul 16 9 5 17).compR
                              ((ValidPres.runScan 1 8 16 0).compR
                                (validPres_seriesMul 16 8 0 17)))))))))))))))

theorem validPres_tateTailTrunc : ValidPres tateTailTruncFn :=
  (ValidPres.forReg1Up (by decide) validPres_tateTailStep).compR
    ((ValidPres.runScan 18 18 1 0).compR
      ((ValidPres.runScan 0 7 0 0).compR
        ((ValidPres.runScan 18 10 1 0).compR
          ((ValidPres.runScan 18 9 1 0).compR (ValidPres.runScan 18 8 1 0)))))

theorem realizes_tateTailStep : Realizes tateTailStepFn 2 := by
  unfold tateTailStepFn
  have h1 := rSeq (d := 2) (Realizes.runScan 1 8 16 0) (realizes_seriesMul 16 8 0 17) (validPres_seriesMul 16 8 0 17)
  have hp1 := (ValidPres.runScan 1 8 16 0).compR (validPres_seriesMul 16 8 0 17)
  have h2 := rSeq (d := 2) (realizes_seriesMul 16 9 5 17) h1 hp1
  have hp2 := (validPres_seriesMul 16 9 5 17).compR hp1
  have h3 := rSeq (d := 2) (Realizes.runScan 1 9 16 0) h2 hp2
  have hp3 := (ValidPres.runScan 1 9 16 0).compR hp2
  have h4 := rSeq (d := 2) (realizes_seriesMul 16 10 6 17) h3 hp3
  have hp4 := (validPres_seriesMul 16 10 6 17).compR hp3
  have h5 := rSeq (d := 2) (Realizes.runScan 1 10 16 0) h4 hp4
  have hp5 := (ValidPres.runScan 1 10 16 0).compR hp4
  have h6 := rSeq (d := 2) (Realizes.runScan 4 11 18 8) h5 hp5
  have hp6 := (ValidPres.runScan 4 11 18 8).compR hp5
  have h7 := rSeq (d := 2) (realizes_oneSReg 2) h6 hp6
  have hp7 := (validPres_oneSReg 2).compR hp6
  have h8 := rSeq (d := 2) (realizes_seriesInv 12 11 17 2) h7 hp7
  have hp8 := (validPres_seriesInv 12 11 17 2).compR hp7
  have h9 := rSeq (d := 2) (realizes_seriesMul 13 8 12 17) h8 hp8
  have hp9 := (validPres_seriesMul 13 8 12 17).compR hp8
  have h10 := rSeq (d := 2) (Realizes.runScan 3 14 9 10) h9 hp9
  have hp10 := (ValidPres.runScan 3 14 9 10).compR hp9
  have h11 := rSeq (d := 2) (Realizes.runScan 18 15 2 0) h10 hp10
  have hp11 := (ValidPres.runScan 18 15 2 0).compR hp10
  have h12 := rSeq (d := 2) (Realizes.runScan 4 14 14 15) h11 hp11
  have hp12 := (ValidPres.runScan 4 14 14 15).compR hp11
  have h13 := rSeq (d := 2) (Realizes.runScan 8 15 2 14) h12 hp12
  have hp13 := (ValidPres.runScan 8 15 2 14).compR hp12
  have h14 := rSeq (d := 2) (realizes_seriesMul 16 13 15 17) h13 hp13
  have hp14 := (validPres_seriesMul 16 13 15 17).compR hp13
  simpa only [Function.comp_assoc] using rSeq (d := 2) (Realizes.runScan 3 7 7 16) h14 hp14

/-- Helper: `seriesInvFn` preserves `ireg k` for `k ∉ {0, 1, 8}` (for arbitrary `L`, including `L = 0`). -/
private lemma seriesInvFn_getIReg_ne_any {dst src rev inv0 : ℕ} {ctx : RingCtx} {L B : ℕ}
    {c : Ctrl} {rs : List Row} (hv : ValidState ctx L B c rs)
    {k : ℕ} (hk : k < numIRegs) (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hk8 : k ≠ 8) :
    getIReg (seriesInvFn dst src rev inv0 (c, rs)).1 k = getIReg c k := by
  unfold seriesInvFn forReg1UpFn
  dsimp only [Function.comp_apply]
  set p1 := runScanFn 2 dst inv0 0 (c, rs)
  set p2 := runScanFn 2 rev inv0 0 p1
  set p3 : Ctrl × List Row := (zeroSRegFn 1 p2.1, p2.2)
  set p4 := runScanFn 9 rev 1 0 p3
  set initSt : Ctrl × List Row := (oneIRegFn 1 p4.1, p4.2)
  have hv_i1 : ValidState ctx L B p1.1 p1.2 := ValidPres.runScan 2 dst inv0 0 ctx L B c rs hv
  have hv_i2 : ValidState ctx L B p2.1 p2.2 := ValidPres.runScan 2 rev inv0 0 ctx L B p1.1 p1.2 hv_i1
  have hv_i3 : ValidState ctx L B p3.1 p3.2 := validPres_zeroSReg 1 ctx L B p2.1 p2.2 hv_i2
  have hv_i4 : ValidState ctx L B p4.1 p4.2 := ValidPres.runScan 9 rev 1 0 ctx L B p3.1 p3.2 hv_i3
  have hinit_k : getIReg initSt.1 k = getIReg c k := by
    have hkl : k < p4.1.2.1.length := by rw [hv_i4.1.2.2.2.1]; exact hk
    dsimp only [initSt]
    rw [oneIRegFn, getIReg_setIReg_ne hkl hk1, runScanFn_getIReg_ne 9 rev 1 0 hv_i3 hk hk0]
    change getIReg p2.1 k = getIReg c k
    rw [runScanFn_getIReg_ne 2 rev inv0 0 hv_i1 hk hk0, runScanFn_getIReg_ne 2 dst inv0 0 hv hk hk0]
  set step : Ctrl × List Row → Ctrl × List Row := fun s =>
    let s' := ((runScanFn 9 rev 1 0) ∘ (fun st => (zeroSRegFn 1 st.1, st.2)) ∘
      (runScanFn 11 rev 8 1) ∘ (fun st => (zeroIRegFn 8 st.1, st.2)) ∘
      (runScanFn 11 dst 1 1) ∘ (fun st => (negMulSRegFn 1 inv0 0 st.1, st.2)) ∘
      (runScanFn 13 src rev 0) ∘ (fun st => (zeroSRegFn 0 st.1, st.2))) s
    (incIRegFn 1 s'.1, s'.2)
  have haux : ∀ n, ValidState ctx L B (step^[n] initSt).1 (step^[n] initSt).2 ∧
      getIReg (step^[n] initSt).1 k = getIReg c k := by
    intro n
    induction n with
    | zero => exact ⟨⟨validCtrl_oneIRegFn hv_i4.1 (by decide), hv_i4.2⟩, hinit_k⟩
    | succ n ih =>
      obtain ⟨hvn, hkn⟩ := ih
      rw [Function.iterate_succ_apply']
      set sn := step^[n] initSt
      dsimp only [step, Function.comp_apply]
      set t1 : Ctrl × List Row := (zeroSRegFn 0 sn.1, sn.2)
      set t2 := runScanFn 13 src rev 0 t1
      set t3 : Ctrl × List Row := (negMulSRegFn 1 inv0 0 t2.1, t2.2)
      set t4 := runScanFn 11 dst 1 1 t3
      set t5 : Ctrl × List Row := (zeroIRegFn 8 t4.1, t4.2)
      set t6 := runScanFn 11 rev 8 1 t5
      set t7 : Ctrl × List Row := (zeroSRegFn 1 t6.1, t6.2)
      set t8 := runScanFn 9 rev 1 0 t7
      have ht1 : ValidState ctx L B t1.1 t1.2 := validPres_zeroSReg 0 ctx L B sn.1 sn.2 hvn
      have ht2 : ValidState ctx L B t2.1 t2.2 := ValidPres.runScan 13 src rev 0 ctx L B t1.1 t1.2 ht1
      have ht3 : ValidState ctx L B t3.1 t3.2 := validPres_negMulSReg 1 inv0 0 ctx L B t2.1 t2.2 ht2
      have ht4 : ValidState ctx L B t4.1 t4.2 := ValidPres.runScan 11 dst 1 1 ctx L B t3.1 t3.2 ht3
      have ht5 : ValidState ctx L B t5.1 t5.2 := ⟨validCtrl_zeroIRegFn ht4.1 (by decide), ht4.2⟩
      have ht6 : ValidState ctx L B t6.1 t6.2 := ValidPres.runScan 11 rev 8 1 ctx L B t5.1 t5.2 ht5
      have ht7 : ValidState ctx L B t7.1 t7.2 := validPres_zeroSReg 1 ctx L B t6.1 t6.2 ht6
      have ht8 : ValidState ctx L B t8.1 t8.2 := ValidPres.runScan 9 rev 1 0 ctx L B t7.1 t7.2 ht7
      have hkl8 : k < t8.1.2.1.length := by rw [ht8.1.2.2.2.1]; exact hk
      have hkl4 : k < t4.1.2.1.length := by rw [ht4.1.2.2.2.1]; exact hk
      refine ⟨⟨validCtrl_incIRegFn ht8.1 (by decide), ht8.2⟩, ?_⟩
      rw [incIRegFn, getIReg_setIReg_ne hkl8 hk1, runScanFn_getIReg_ne 9 rev 1 0 ht7 hk hk0]
      change getIReg t6.1 k = getIReg c k
      rw [runScanFn_getIReg_ne 11 rev 8 1 ht5 hk hk0,
        show getIReg t5.1 k = getIReg t4.1 k from getIReg_setIReg_ne hkl4 hk8,
        runScanFn_getIReg_ne 11 dst 1 1 ht3 hk hk0]
      change getIReg t2.1 k = getIReg c k
      rw [runScanFn_getIReg_ne 13 src rev 0 ht1 hk hk0]
      exact hkn
  exact (haux (getIReg p4.1 4 - 1)).2

private lemma tateTailStepFn_keep_ireg {ctx : RingCtx} {L B : ℕ} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx L B c rs) {k : ℕ} (hk : k < numIRegs) (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hk8 : k ≠ 8) :
    getIReg (tateTailStepFn (c, rs)).1 k = getIReg c k := by
  have hsc : ∀ op a b d, ∀ c0 rs0, ValidState ctx L B c0 rs0 →
      getIReg (runScanFn op a b d (c0, rs0)).1 k = getIReg c0 k :=
    fun op a b d _ _ h0 => runScanFn_getIReg_ne op a b d h0 hk hk0
  have hmul : ∀ dst a b scr, ∀ c0 rs0, ValidState ctx L B c0 rs0 →
      getIReg (seriesMulFn dst a b scr (c0, rs0)).1 k = getIReg c0 k :=
    fun _ _ _ _ _ _ h0 => seriesMulFn_getIReg_ne h0 hk hk0 hk1
  have hinv : ∀ dst src rev inv0, ∀ c0 rs0, ValidState ctx L B c0 rs0 →
      getIReg (seriesInvFn dst src rev inv0 (c0, rs0)).1 k = getIReg c0 k :=
    fun _ _ _ _ _ _ h0 => seriesInvFn_getIReg_ne_any h0 hk hk0 hk1 hk8
  have hone : ∀ c0 rs0, ValidState ctx L B c0 rs0 →
      getIReg (oneSRegFn 2 c0, rs0).1 k = getIReg c0 k := fun _ _ _ => rfl
  have p1 := validPres_seriesMul 16 8 0 17
  have p2 := (ValidPres.runScan 1 8 16 0).compR p1
  have p3 := (validPres_seriesMul 16 9 5 17).compR p2
  have p4 := (ValidPres.runScan 1 9 16 0).compR p3
  have p5 := (validPres_seriesMul 16 10 6 17).compR p4
  have p6 := (ValidPres.runScan 1 10 16 0).compR p5
  have p7 := (ValidPres.runScan 4 11 18 8).compR p6
  have p8 := (validPres_oneSReg 2).compR p7
  have p9 := (validPres_seriesInv 12 11 17 2).compR p8
  have p10 := (validPres_seriesMul 13 8 12 17).compR p9
  have p11 := (ValidPres.runScan 3 14 9 10).compR p10
  have p12 := (ValidPres.runScan 18 15 2 0).compR p11
  have p13 := (ValidPres.runScan 4 14 14 15).compR p12
  have p14 := (ValidPres.runScan 8 15 2 14).compR p13
  have p15 := (validPres_seriesMul 16 13 15 17).compR p14
  unfold tateTailStepFn
  exact (keep_ireg_comp p15 (hsc 3 7 7 16) (keep_ireg_comp p14 (hmul _ _ _ _)
    (keep_ireg_comp p13 (hsc _ _ _ _) (keep_ireg_comp p12 (hsc _ _ _ _)
      (keep_ireg_comp p11 (hsc _ _ _ _) (keep_ireg_comp p10 (hsc _ _ _ _)
        (keep_ireg_comp p9 (hmul _ _ _ _) (keep_ireg_comp p8 (hinv _ _ _ _)
          (keep_ireg_comp p7 hone (keep_ireg_comp p6 (hsc _ _ _ _)
            (keep_ireg_comp p5 (hsc _ _ _ _) (keep_ireg_comp p4 (hmul _ _ _ _)
              (keep_ireg_comp p3 (hsc _ _ _ _) (keep_ireg_comp p2 (hmul _ _ _ _)
                (keep_ireg_comp p1 (hsc _ _ _ _) (hmul _ _ _ _)))))))))))))))) c rs hv

theorem realizes_tateTailTrunc : Realizes tateTailTruncFn 3 := by
  unfold tateTailTruncFn
  have hloop : Realizes (forReg1UpFn 2 tateTailStepFn) 3 :=
    Realizes.forReg1Up (by unfold numIRegs; omega) (by decide)
      realizes_tateTailStep validPres_tateTailStep
      (fun _ _ _ _ _ hv => tateTailStepFn_keep_ireg hv (by unfold numIRegs; omega) (by decide) (by decide) (by decide))
  have h1 := rSeq (d := 3) (Realizes.runScan 18 9 1 0) (Realizes.runScan 18 8 1 0) (ValidPres.runScan 18 8 1 0)
  have hp1 := (ValidPres.runScan 18 9 1 0).compR (ValidPres.runScan 18 8 1 0)
  have h2 := rSeq (d := 3) (Realizes.runScan 18 10 1 0) h1 hp1
  have hp2 := (ValidPres.runScan 18 10 1 0).compR hp1
  have h3 := rSeq (d := 3) (Realizes.runScan 0 7 0 0) h2 hp2
  have hp3 := (ValidPres.runScan 0 7 0 0).compR hp2
  have h4 := rSeq (d := 3) (Realizes.runScan 18 18 1 0) h3 hp3
  have hp4 := (ValidPres.runScan 18 18 1 0).compR hp3
  simpa only [Function.comp_assoc] using rSeq (d := 3) hloop h4 hp4

private lemma tateTailTruncFn_keep_ireg3 {ctx : RingCtx} {L B : ℕ} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx L B c rs) :
    getIReg (tateTailTruncFn (c, rs)).1 3 = getIReg c 3 := by
  unfold tateTailTruncFn forReg1UpFn
  dsimp only [Function.comp_apply]
  set p1 := runScanFn 18 8 1 0 (c, rs)
  set p2 := runScanFn 18 9 1 0 p1
  set p3 := runScanFn 18 10 1 0 p2
  set p4 := runScanFn 0 7 0 0 p3
  set p5 := runScanFn 18 18 1 0 p4
  set initSt : Ctrl × List Row := (oneIRegFn 2 p5.1, p5.2)
  have h1 : ValidState ctx L B p1.1 p1.2 := ValidPres.runScan 18 8 1 0 ctx L B c rs hv
  have h2 : ValidState ctx L B p2.1 p2.2 := ValidPres.runScan 18 9 1 0 ctx L B p1.1 p1.2 h1
  have h3 : ValidState ctx L B p3.1 p3.2 := ValidPres.runScan 18 10 1 0 ctx L B p2.1 p2.2 h2
  have h4 : ValidState ctx L B p4.1 p4.2 := ValidPres.runScan 0 7 0 0 ctx L B p3.1 p3.2 h3
  have h5 : ValidState ctx L B p5.1 p5.2 := ValidPres.runScan 18 18 1 0 ctx L B p4.1 p4.2 h4
  have hinit3 : getIReg initSt.1 3 = getIReg c 3 := by
    have h3l : 3 < p5.1.2.1.length := by rw [h5.1.2.2.2.1]; unfold numIRegs; omega
    dsimp only [initSt]
    rw [oneIRegFn, getIReg_setIReg_ne h3l (by decide),
      runScanFn_getIReg_ne 18 18 1 0 h4 (by unfold numIRegs; omega) (by decide),
      runScanFn_getIReg_ne 0 7 0 0 h3 (by unfold numIRegs; omega) (by decide),
      runScanFn_getIReg_ne 18 10 1 0 h2 (by unfold numIRegs; omega) (by decide),
      runScanFn_getIReg_ne 18 9 1 0 h1 (by unfold numIRegs; omega) (by decide),
      runScanFn_getIReg_ne 18 8 1 0 hv (by unfold numIRegs; omega) (by decide)]
  set step : Ctrl × List Row → Ctrl × List Row := fun s => let s' := tateTailStepFn s; (incIRegFn 2 s'.1, s'.2)
  have haux : ∀ n, ValidState ctx L B (step^[n] initSt).1 (step^[n] initSt).2 ∧
      getIReg (step^[n] initSt).1 3 = getIReg c 3 := by
    intro n
    induction n with
    | zero => exact ⟨⟨validCtrl_oneIRegFn h5.1 (by decide), h5.2⟩, hinit3⟩
    | succ n ih =>
      obtain ⟨hvn, hr3n⟩ := ih
      rw [Function.iterate_succ_apply']
      set sn := step^[n] initSt
      dsimp only [step]
      have hv' := validPres_tateTailStep ctx L B sn.1 sn.2 hvn
      have h3l : 3 < (tateTailStepFn sn).1.2.1.length := by rw [hv'.1.2.2.2.1]; unfold numIRegs; omega
      refine ⟨⟨validCtrl_incIRegFn hv'.1 (by decide), hv'.2⟩, ?_⟩
      rw [incIRegFn, getIReg_setIReg_ne h3l (by decide),
        tateTailStepFn_keep_ireg hvn (by unfold numIRegs; omega) (by decide) (by decide) (by decide), hr3n]
  exact (haux (getIReg p5.1 4 - 1)).2

/-- Single-step algebraic spec for `tateTailStepFn`. -/
private lemma tateTailStepFn_spec {ctx : RingCtx} {K B : ℕ} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs) (hm : 0 < ctx.2.length)
    (hone : evalColSeries (ctxPoly ctx.1 ctx.2) ctx 18 K rs = seriesOne) :
    let st := tateTailStepFn (c, rs)
    let fLift := ctxPoly ctx.1 ctx.2
    let t := evalColSeries fLift ctx 0 K rs
    let U := evalColSeries fLift ctx 5 K rs
    let Uinv := evalColSeries fLift ctx 6 K rs
    let tk' := seriesMul (evalColSeries fLift ctx 8 K rs) t
    let Uk' := seriesMul (evalColSeries fLift ctx 9 K rs) U
    let Uinvk' := seriesMul (evalColSeries fLift ctx 10 K rs) Uinv
    ValidState ctx (K + 1) B st.1 st.2 ∧
    getIReg st.1 2 = getIReg c 2 ∧
    getIReg st.1 3 = getIReg c 3 ∧
    (∀ sr < numSRegs, 3 ≤ sr → getSReg st.1 sr = getSReg c sr) ∧
    (∀ s < 7, evalColSeries fLift ctx s K st.2 = evalColSeries fLift ctx s K rs) ∧
    evalColSeries fLift ctx 18 K st.2 = seriesOne ∧
    evalColSeries fLift ctx 8 K st.2 = tk' ∧
    evalColSeries fLift ctx 9 K st.2 = Uk' ∧
    evalColSeries fLift ctx 10 K st.2 = Uinvk' ∧
    evalColSeries fLift ctx 7 K st.2 =
      seriesAdd (evalColSeries fLift ctx 7 K rs)
        (seriesMul (seriesMul tk' (seriesInv (seriesSub seriesOne tk') 1))
          (seriesScale ((getIReg c 2 : ℕ) : AdjoinRoot fLift)
            (seriesSub (seriesAdd Uk' Uinvk') (seriesConst 2)))) := by
  dsimp only [tateTailStepFn, Function.comp_apply]
  set fLift := ctxPoly ctx.1 ctx.2
  rcases hs1 : seriesMulFn 16 8 0 17 (c, rs) with ⟨c1, rs1⟩
  rcases hs2 : runScanFn 1 8 16 0 (c1, rs1) with ⟨c2, rs2⟩
  rcases hs3 : seriesMulFn 16 9 5 17 (c2, rs2) with ⟨c3, rs3⟩
  rcases hs4 : runScanFn 1 9 16 0 (c3, rs3) with ⟨c4, rs4⟩
  rcases hs5 : seriesMulFn 16 10 6 17 (c4, rs4) with ⟨c5, rs5⟩
  rcases hs6 : runScanFn 1 10 16 0 (c5, rs5) with ⟨c6, rs6⟩
  rcases hs7 : runScanFn 4 11 18 8 (c6, rs6) with ⟨c7, rs7⟩
  rcases hs9 : seriesInvFn 12 11 17 2 (oneSRegFn 2 c7, rs7) with ⟨c9, rs9⟩
  rcases hs10 : seriesMulFn 13 8 12 17 (c9, rs9) with ⟨c10, rs10⟩
  rcases hs11 : runScanFn 3 14 9 10 (c10, rs10) with ⟨c11, rs11⟩
  rcases hs12 : runScanFn 18 15 2 0 (c11, rs11) with ⟨c12, rs12⟩
  rcases hs13 : runScanFn 4 14 14 15 (c12, rs12) with ⟨c13, rs13⟩
  rcases hs14 : runScanFn 8 15 2 14 (c13, rs13) with ⟨c14, rs14⟩
  rcases hs15 : seriesMulFn 16 13 15 17 (c14, rs14) with ⟨c15, rs15⟩
  rcases hs16 : runScanFn 3 7 7 16 (c15, rs15) with ⟨c16, rs16⟩
  obtain ⟨hv1, hr1, hsr1, hval1, hne1⟩ := step_seriesMul hv hs1
  obtain ⟨hv2, hr2, hsr2, hne2⟩ := step_runScan_pure hv1 hs2 (by omega) (by omega)
  obtain ⟨hv3, hr3, hsr3, hval3, hne3⟩ := step_seriesMul hv2 hs3
  obtain ⟨hv4, hr4, hsr4, hne4⟩ := step_runScan_pure hv3 hs4 (by omega) (by omega)
  obtain ⟨hv5, hr5, hsr5, hval5, hne5⟩ := step_seriesMul hv4 hs5
  obtain ⟨hv6, hr6, hsr6, hne6⟩ := step_runScan_pure hv5 hs6 (by omega) (by omega)
  obtain ⟨hv7, hr7, hsr7, hne7⟩ := step_runScan_pure hv6 hs7 (by omega) (by omega)
  have hv8 : ValidState ctx (K + 1) B (oneSRegFn 2 c7) rs7 := validPres_oneSReg 2 ctx (K + 1) B c7 rs7 hv7
  obtain ⟨hv9, hr9, hsr9, hval9, hne9⟩ := step_seriesInv hv8 hs9
  obtain ⟨hv10, hr10, hsr10, hval10, hne10⟩ := step_seriesMul hv9 hs10
  obtain ⟨hv11, hr11, hsr11, hne11⟩ := step_runScan_pure hv10 hs11 (by omega) (by omega)
  obtain ⟨hv12, hr12, hsr12, hne12⟩ := step_runScan_pure hv11 hs12 (by omega) (by omega)
  obtain ⟨hv13, hr13, hsr13, hne13⟩ := step_runScan_pure hv12 hs13 (by omega) (by omega)
  obtain ⟨hv14, hr14, hsr14, hne14⟩ := step_runScan_pure hv13 hs14 (by omega) (by omega)
  obtain ⟨hv15, hr15, hsr15, hval15, hne15⟩ := step_seriesMul hv14 hs15
  obtain ⟨hv16, hr16, hsr16, hne16⟩ := step_runScan_pure hv15 hs16 (by omega) (by omega)
  -- Frame for slots outside {8,9,10,16,17} through s1..s6
  have hfr_tail_6 : ∀ s < numSlots, s ≠ 8 → s ≠ 9 → s ≠ 10 → s ≠ 16 → s ≠ 17 →
      evalColSeries fLift ctx s K rs6 = evalColSeries fLift ctx s K rs :=
    fun s hs h8 h9 h10 h16 h17 => by
      rw [hne6 s hs h10, hne5 s hs h16 h17, hne4 s hs h9, hne3 s hs h16 h17, hne2 s hs h8, hne1 s hs h16 h17]
  have hfr_7_15 : ∀ s < numSlots, s ≠ 11 → s ≠ 12 → s ≠ 13 → s ≠ 14 → s ≠ 15 → s ≠ 16 → s ≠ 17 →
      evalColSeries fLift ctx s K rs15 = evalColSeries fLift ctx s K rs6 :=
    fun s hs h11 h12 h13 h14 h15 h16 h17 => by
      rw [hne15 s hs h16 h17, hne14 s hs h15, hne13 s hs h14, hne12 s hs h15, hne11 s hs h14,
        hne10 s hs h13 h17, hne9 s hs h12 h17, hne7 s hs h11]
  -- Values of tk', Uk', Uinvk' in slots 8, 9, 10 at s6
  have h8_s2 : evalColSeries fLift ctx 8 K rs2 =
      seriesMul (evalColSeries fLift ctx 8 K rs) (evalColSeries fLift ctx 0 K rs) := by
    have h := evalColSeries_runScan_copy hv1 (a := 8) (b := 16) (c := 0) (by unfold numSlots; omega)
    rw [hs2] at h; rw [h, hval1]
  have h9_s4 : evalColSeries fLift ctx 9 K rs4 =
      seriesMul (evalColSeries fLift ctx 9 K rs) (evalColSeries fLift ctx 5 K rs) := by
    have h := evalColSeries_runScan_copy hv3 (a := 9) (b := 16) (c := 0) (by unfold numSlots; omega)
    rw [hs4] at h
    rw [h, hval3, hne2 9 (by unfold numSlots; omega) (by decide),
      hne1 9 (by unfold numSlots; omega) (by decide) (by decide),
      hne2 5 (by unfold numSlots; omega) (by decide),
      hne1 5 (by unfold numSlots; omega) (by decide) (by decide)]
  have h10_s6 : evalColSeries fLift ctx 10 K rs6 =
      seriesMul (evalColSeries fLift ctx 10 K rs) (evalColSeries fLift ctx 6 K rs) := by
    have h := evalColSeries_runScan_copy hv5 (a := 10) (b := 16) (c := 0) (by unfold numSlots; omega)
    rw [hs6] at h
    have hpre4 : ∀ s < numSlots, s ≠ 8 → s ≠ 9 → s ≠ 16 → s ≠ 17 →
        evalColSeries fLift ctx s K rs4 = evalColSeries fLift ctx s K rs :=
      fun s hs h8 h9 h16 h17 => by rw [hne4 s hs h9, hne3 s hs h16 h17, hne2 s hs h8, hne1 s hs h16 h17]
    rw [h, hval5, hpre4 10 (by unfold numSlots; omega) (by decide) (by decide) (by decide) (by decide),
      hpre4 6 (by unfold numSlots; omega) (by decide) (by decide) (by decide) (by decide)]
  have h8_s6 : evalColSeries fLift ctx 8 K rs6 =
      seriesMul (evalColSeries fLift ctx 8 K rs) (evalColSeries fLift ctx 0 K rs) := by
    rw [hne6 8 (by unfold numSlots; omega) (by decide), hne5 8 (by unfold numSlots; omega) (by decide) (by decide),
      hne4 8 (by unfold numSlots; omega) (by decide), hne3 8 (by unfold numSlots; omega) (by decide) (by decide), h8_s2]
  have h9_s6 : evalColSeries fLift ctx 9 K rs6 =
      seriesMul (evalColSeries fLift ctx 9 K rs) (evalColSeries fLift ctx 5 K rs) := by
    rw [hne6 9 (by unfold numSlots; omega) (by decide), hne5 9 (by unfold numSlots; omega) (by decide) (by decide), h9_s4]
  -- Track ireg k ∈ {2, 3} preservation
  have hr_keep : ∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 8 → getIReg c13 k = getIReg c k :=
    fun k hk h0 h1 h8 => by
      rw [hr13 k hk h0, hr12 k hk h0, hr11 k hk h0, hr10 k hk h0 h1, hr9 k hk h0 h1 h8]
      change getIReg c7 k = getIReg c k
      rw [hr7 k hk h0, hr6 k hk h0, hr5 k hk h0 h1, hr4 k hk h0, hr3 k hk h0 h1, hr2 k hk h0, hr1 k hk h0 h1]
  have hr_keep16 : ∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ 8 → getIReg c16 k = getIReg c k :=
    fun k hk h0 h1 h8 => by
      rw [hr16 k hk h0, hr15 k hk h0 h1, hr14 k hk h0, hr_keep k hk h0 h1 h8]
  -- Track sreg sr ≥ 3 preservation
  have hsr_keep : ∀ sr < numSRegs, 3 ≤ sr → getSReg c16 sr = getSReg c sr := by
    intro sr hsr h3
    have hsrl7 : sr < c7.2.2.length := by rw [hv7.1.2.2.2.2.2.2.1]; exact hsr
    rw [hsr16, hsr15 sr hsr (by omega) (by omega), hsr14, hsr13, hsr12, hsr11,
      hsr10 sr hsr (by omega) (by omega), hsr9 sr hsr (by omega) (by omega),
      oneSRegFn, getSReg_setSReg_ne hsrl7 (by omega), hsr7, hsr6,
      hsr5 sr hsr (by omega) (by omega), hsr4, hsr3 sr hsr (by omega) (by omega), hsr2,
      hsr1 sr hsr (by omega) (by omega)]
  -- Track slot 13 (tGeom) and slot 15 (k * (Uk' + Uinvk' - 2)) and slot 16 (prod)
  have h11_s7 : evalColSeries fLift ctx 11 K rs7 =
      seriesSub seriesOne (seriesMul (evalColSeries fLift ctx 8 K rs) (evalColSeries fLift ctx 0 K rs)) := by
    have h := evalColSeries_runScan_sub hv6 (a := 11) (b := 18) (c := 8) (by unfold numSlots; omega)
    rw [hs7] at h
    rw [h, hfr_tail_6 18 (by unfold numSlots; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
      hone, h8_s6]
  have h12_s9 : evalColSeries fLift ctx 12 K rs9 =
      seriesInv (seriesSub seriesOne (seriesMul (evalColSeries fLift ctx 8 K rs) (evalColSeries fLift ctx 0 K rs))) 1 := by
    have h2l7 : 2 < c7.2.2.length := by rw [hv7.1.2.2.2.2.2.2.1]; unfold numSRegs; omega
    have h1_one : evalElem fLift (getSReg (oneSRegFn 2 c7) 2) = 1 := by
      rw [oneSRegFn, getSReg_setSReg_same h2l7, hv7.1.1, modSafe_eq hv.1.2.1.1]
      exact evalElem_rOne fLift hm
    rw [hval9, h1_one, h11_s7]
  have h13_s10 : evalColSeries fLift ctx 13 K rs10 =
      seriesMul (seriesMul (evalColSeries fLift ctx 8 K rs) (evalColSeries fLift ctx 0 K rs))
        (seriesInv (seriesSub seriesOne (seriesMul (evalColSeries fLift ctx 8 K rs) (evalColSeries fLift ctx 0 K rs))) 1) := by
    rw [hval10, hne9 8 (by unfold numSlots; omega) (by decide) (by decide),
      hne7 8 (by unfold numSlots; omega) (by decide), h8_s6, h12_s9]
  have h13_s14 : evalColSeries fLift ctx 13 K rs14 = evalColSeries fLift ctx 13 K rs10 := by
    rw [hne14 13 (by unfold numSlots; omega) (by decide), hne13 13 (by unfold numSlots; omega) (by decide),
      hne12 13 (by unfold numSlots; omega) (by decide), hne11 13 (by unfold numSlots; omega) (by decide)]
  have h15_s14 : evalColSeries fLift ctx 15 K rs14 =
      seriesScale ((getIReg c 2 : ℕ) : AdjoinRoot fLift)
        (seriesSub (seriesAdd (seriesMul (evalColSeries fLift ctx 9 K rs) (evalColSeries fLift ctx 5 K rs))
                              (seriesMul (evalColSeries fLift ctx 10 K rs) (evalColSeries fLift ctx 6 K rs)))
                   (seriesConst 2)) := by
    have hfr9_10 : ∀ s < numSlots, s ≠ 11 → s ≠ 12 → s ≠ 13 → s ≠ 17 →
        evalColSeries fLift ctx s K rs10 = evalColSeries fLift ctx s K rs6 :=
      fun s hs h11 h12 h13 h17 => by rw [hne10 s hs h13 h17, hne9 s hs h12 h17, hne7 s hs h11]
    have h14_11 : evalColSeries fLift ctx 14 K rs11 =
        seriesAdd (evalColSeries fLift ctx 9 K rs6) (evalColSeries fLift ctx 10 K rs6) := by
      have h := evalColSeries_runScan_add hv10 (a := 14) (b := 9) (c := 10) (by unfold numSlots; omega)
      rw [hs11] at h
      rw [h, hfr9_10 9 (by unfold numSlots; omega) (by decide) (by decide) (by decide) (by decide),
        hfr9_10 10 (by unfold numSlots; omega) (by decide) (by decide) (by decide) (by decide)]
    have h15_12 : evalColSeries fLift ctx 15 K rs12 = seriesConst (2 : AdjoinRoot fLift) := by
      have h := evalColSeries_runScan_constNat hv11 (a := 15) (b := 2) (c := 0) (by unfold numSlots; omega) hm
      rw [hs12] at h; simpa using h
    have h14_13 : evalColSeries fLift ctx 14 K rs13 =
        seriesSub (seriesAdd (evalColSeries fLift ctx 9 K rs6) (evalColSeries fLift ctx 10 K rs6))
                  (seriesConst 2) := by
      have h := evalColSeries_runScan_sub hv12 (a := 14) (b := 14) (c := 15) (by unfold numSlots; omega)
      rw [hs13] at h
      rw [h, hne12 14 (by unfold numSlots; omega) (by decide), h14_11, h15_12]
    have hsc := evalColSeries_runScan_scaleIReg hv13 (a := 15) (b := 2) (c := 14)
      (by unfold numSlots; omega) (by unfold numIRegs; omega) (by decide)
    rw [hs14] at hsc
    rw [hsc, hr_keep 2 (by unfold numIRegs; omega) (by decide) (by decide) (by decide),
      h14_13, h9_s6, h10_s6]
  refine ⟨hv16,
    hr_keep16 2 (by unfold numIRegs; omega) (by decide) (by decide) (by decide),
    hr_keep16 3 (by unfold numIRegs; omega) (by decide) (by decide) (by decide),
    hsr_keep,
    fun s hs => by
      have hsl : s < numSlots := by unfold numSlots; omega
      rw [hne16 s hsl (by omega),
        hfr_7_15 s hsl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hfr_tail_6 s hsl (by omega) (by omega) (by omega) (by omega) (by omega)],
    by
      rw [hne16 18 (by unfold numSlots; omega) (by decide),
        hfr_7_15 18 (by unfold numSlots; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfr_tail_6 18 (by unfold numSlots; omega) (by decide) (by decide) (by decide) (by decide) (by decide), hone],
    by
      rw [hne16 8 (by unfold numSlots; omega) (by decide),
        hfr_7_15 8 (by unfold numSlots; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h8_s6],
    by
      rw [hne16 9 (by unfold numSlots; omega) (by decide),
        hfr_7_15 9 (by unfold numSlots; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h9_s6],
    by
      rw [hne16 10 (by unfold numSlots; omega) (by decide),
        hfr_7_15 10 (by unfold numSlots; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h10_s6],
    ?_⟩
  have hadd := evalColSeries_runScan_add hv15 (a := 7) (b := 7) (c := 16) (by unfold numSlots; omega)
  rw [hs16] at hadd
  rw [hadd,
    hfr_7_15 7 (by unfold numSlots; omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hfr_tail_6 7 (by unfold numSlots; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
    hval15, h13_s14, h13_s10, h15_s14]

/-- **Exact agreement of `tateTailTruncFn` with `SeriesOps.tateTailTrunc`**! -/
theorem tateTailTruncFn_agrees {ctx : RingCtx} {K B : ℕ} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs) (hm : 0 < ctx.2.length) :
    let st := tateTailTruncFn (c, rs)
    let fLift := ctxPoly ctx.1 ctx.2
    ValidState ctx (K + 1) B st.1 st.2 ∧
    getIReg st.1 3 = getIReg c 3 ∧
    (∀ sr < numSRegs, 3 ≤ sr → getSReg st.1 sr = getSReg c sr) ∧
    (∀ s < 7, evalColSeries fLift ctx s K st.2 = evalColSeries fLift ctx s K rs) ∧
    evalColSeries fLift ctx 7 K st.2 =
      tateTailTrunc (evalColSeries fLift ctx 0 K rs)
        (evalColSeries fLift ctx 5 K rs) (evalColSeries fLift ctx 6 K rs) := by
  unfold tateTailTruncFn forReg1UpFn
  dsimp only [Function.comp_apply]
  set fLift := ctxPoly ctx.1 ctx.2
  set tSer := evalColSeries fLift ctx 0 K rs
  set USer := evalColSeries fLift ctx 5 K rs
  set UinvSer := evalColSeries fLift ctx 6 K rs
  rcases hs0 : runScanFn 18 8 1 0 (c, rs) with ⟨c0, rs0⟩
  rcases hs1 : runScanFn 18 9 1 0 (c0, rs0) with ⟨c1, rs1⟩
  rcases hs2 : runScanFn 18 10 1 0 (c1, rs1) with ⟨c2, rs2⟩
  rcases hs3 : runScanFn 0 7 0 0 (c2, rs2) with ⟨c3, rs3⟩
  rcases hs4 : runScanFn 18 18 1 0 (c3, rs3) with ⟨c4, rs4⟩
  obtain ⟨hv0, hr0, hsr0, hne0⟩ := step_runScan_pure hv hs0 (by omega) (by omega)
  obtain ⟨hv1, hr1, hsr1, hne1⟩ := step_runScan_pure hv0 hs1 (by omega) (by omega)
  obtain ⟨hv2, hr2', hsr2, hne2⟩ := step_runScan_pure hv1 hs2 (by omega) (by omega)
  obtain ⟨hv3, hr3', hsr3, hne3⟩ := step_runScan_pure hv2 hs3 (by omega) (by omega)
  obtain ⟨hv4, hr4, hsr4, hne4⟩ := step_runScan_pure hv3 hs4 (by omega) (by omega)
  have hL4 : getIReg c4 4 = K + 1 := hv4.1.2.2.2.2.2.1
  set step : Ctrl × List Row → Ctrl × List Row := fun s => let s' := tateTailStepFn s; (incIRegFn 2 s'.1, s'.2)
  set initSt : Ctrl × List Row := (oneIRegFn 2 c4, rs4)
  have hloop_congr : ∀ a b, a = b → ∀ tk Uk Uinvk acc,
      (tateTailLoop tSer USer UinvSer a tk Uk Uinvk acc).val =
      (tateTailLoop tSer USer UinvSer b tk Uk Uinvk acc).val := by
    rintro a _ rfl tk Uk Uinvk acc; rfl
  have hinv : ∀ n ≤ K,
      let st := step^[n] initSt
      ValidState ctx (K + 1) B st.1 st.2 ∧
      getIReg st.1 2 = n + 1 ∧
      getIReg st.1 3 = getIReg c 3 ∧
      (∀ sr < numSRegs, 3 ≤ sr → getSReg st.1 sr = getSReg c sr) ∧
      (∀ s < 7, evalColSeries fLift ctx s K st.2 = evalColSeries fLift ctx s K rs) ∧
      evalColSeries fLift ctx 18 K st.2 = seriesOne ∧
      (tateTailLoop tSer USer UinvSer (K - n)
        (evalColSeries fLift ctx 8 K st.2)
        (evalColSeries fLift ctx 9 K st.2)
        (evalColSeries fLift ctx 10 K st.2)
        (evalColSeries fLift ctx 7 K st.2)).val = tateTailTrunc tSer USer UinvSer := by
    intro n hn
    induction n with
    | zero =>
      dsimp only [Function.iterate_zero_apply]
      have h2l : 2 < c4.2.1.length := by rw [hv4.1.2.2.2.1]; unfold numIRegs; omega
      have h3l : 3 < c4.2.1.length := by rw [hv4.1.2.2.2.1]; unfold numIRegs; omega
      have h8_4 : evalColSeries fLift ctx 8 K rs4 = seriesOne := by
        have h := evalColSeries_runScan_constNat hv (a := 8) (b := 1) (c := 0) (by unfold numSlots; omega) hm
        rw [hs0] at h
        rw [hne4 8 (by unfold numSlots; omega) (by decide), hne3 8 (by unfold numSlots; omega) (by decide),
          hne2 8 (by unfold numSlots; omega) (by decide), hne1 8 (by unfold numSlots; omega) (by decide), h]
        simp [seriesOne]
      have h9_4 : evalColSeries fLift ctx 9 K rs4 = seriesOne := by
        have h := evalColSeries_runScan_constNat hv0 (a := 9) (b := 1) (c := 0) (by unfold numSlots; omega) hm
        rw [hs1] at h
        rw [hne4 9 (by unfold numSlots; omega) (by decide), hne3 9 (by unfold numSlots; omega) (by decide),
          hne2 9 (by unfold numSlots; omega) (by decide), h]
        simp [seriesOne]
      have h10_4 : evalColSeries fLift ctx 10 K rs4 = seriesOne := by
        have h := evalColSeries_runScan_constNat hv1 (a := 10) (b := 1) (c := 0) (by unfold numSlots; omega) hm
        rw [hs2] at h
        rw [hne4 10 (by unfold numSlots; omega) (by decide), hne3 10 (by unfold numSlots; omega) (by decide), h]
        simp [seriesOne]
      have h7_4 : evalColSeries fLift ctx 7 K rs4 = seriesZero := by
        have h := evalColSeries_runScan_zero hv2 (a := 7) (b := 0) (c := 0) (by unfold numSlots; omega)
        rw [hs3] at h
        rw [hne4 7 (by unfold numSlots; omega) (by decide), h]
      have h18_4 : evalColSeries fLift ctx 18 K rs4 = seriesOne := by
        have h := evalColSeries_runScan_constNat hv3 (a := 18) (b := 1) (c := 0) (by unfold numSlots; omega) hm
        rw [hs4] at h; simpa [seriesOne] using h
      refine ⟨⟨validCtrl_oneIRegFn hv4.1 (by decide), hv4.2⟩,
        by dsimp only [initSt, oneIRegFn]; rw [getIReg_setIReg_same h2l, hL4, if_pos (Nat.succ_pos K)],
        by
          dsimp only [initSt, oneIRegFn]
          rw [getIReg_setIReg_ne h3l (by decide),
            hr4 3 (by unfold numIRegs; omega) (by decide), hr3' 3 (by unfold numIRegs; omega) (by decide),
            hr2' 3 (by unfold numIRegs; omega) (by decide), hr1 3 (by unfold numIRegs; omega) (by decide),
            hr0 3 (by unfold numIRegs; omega) (by decide)],
        fun sr _ _ => by change getSReg c4 sr = getSReg c sr; rw [hsr4, hsr3, hsr2, hsr1, hsr0],
        fun s hs => by
          have hsl : s < numSlots := by unfold numSlots; omega
          dsimp only [initSt]
          rw [hne4 s hsl (by omega), hne3 s hsl (by omega), hne2 s hsl (by omega),
            hne1 s hsl (by omega), hne0 s hsl (by omega)],
        h18_4,
        by dsimp only [initSt]; rw [h8_4, h9_4, h10_4, h7_4, Nat.sub_zero]; rfl⟩
    | succ n ih =>
      obtain ⟨hvn, hr2, hr3, hsrn, hfrn, honen, hloopn⟩ := ih (Nat.le_of_succ_le hn)
      rw [Function.iterate_succ_apply']
      rcases hst_eq : step^[n] initSt with ⟨cn, rsn⟩
      rw [hst_eq] at hvn hr2 hr3 hsrn hfrn honen hloopn
      dsimp only [step]
      rcases hst'_eq : tateTailStepFn (cn, rsn) with ⟨cn', rsn'⟩
      have hst := tateTailStepFn_spec hvn hm honen
      dsimp only at hst; rw [hst'_eq] at hst
      have h2l : 2 < cn'.2.1.length := by rw [hst.1.1.2.2.2.1]; unfold numIRegs; omega
      have h3l : 3 < cn'.2.1.length := by rw [hst.1.1.2.2.2.1]; unfold numIRegs; omega
      have h4st' : getIReg cn' 4 = K + 1 := hst.1.1.2.2.2.2.2.1
      refine ⟨⟨validCtrl_incIRegFn hst.1.1 (by decide), hst.1.2⟩,
        by rw [incIRegFn, getIReg_setIReg_same h2l, h4st', hst.2.1, hr2, if_pos (by omega)],
        by rw [incIRegFn, getIReg_setIReg_ne h3l (by decide), hst.2.2.1, hr3],
        fun sr hsr h3 => by change getSReg cn' sr = _; rw [hst.2.2.2.1 sr hsr h3, hsrn sr hsr h3],
        fun s hs => by rw [hst.2.2.2.2.1 s hs, hfrn s hs],
        hst.2.2.2.2.2.1,
        ?_⟩
      rw [← hloopn, hloop_congr (K - n) ((K - (n + 1)) + 1) (by omega)]
      simp only [tateTailLoop, seriesMulCosted_val, seriesSubCosted, seriesInvCosted_val,
        seriesAddCosted, seriesScaleCosted]
      have hkval : K - (K - (n + 1)) = n + 1 := by omega
      rw [hkval, hst.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.1,
        hst.2.2.2.2.2.2.2.2.2, hr2, hfrn 0 (by omega), hfrn 5 (by omega), hfrn 6 (by omega)]
  have hfin := hinv K le_rfl
  rw [hL4, Nat.add_sub_cancel]
  refine ⟨hfin.1, hfin.2.2.1, hfin.2.2.2.1, hfin.2.2.2.2.1, ?_⟩
  have h0 := hfin.2.2.2.2.2.2
  simpa [Nat.sub_self, tateTailLoop] using h0

/-! ### 2.3 Full `pointBranchRecurseFn` and `Realizes pointBranchRecurseFn 4` -/

/-- One degree-`m` (`m = ireg 3`) step of the scalar point-branch recursion. -/
def pointBranchStepFn : Ctrl × List Row → Ctrl × List Row :=
  (runScanFn 12 5 3 3) ∘
  (fun st => (negMulSRegFn 3 4 0 st.1, st.2)) ∘
  (runScanFn 10 14 3 0) ∘
  (runScanFn 4 14 5 16) ∘
  (seriesMulFn 16 15 14 17) ∘
  (runScanFn 4 14 4 7) ∘
  (seriesMulFn 15 14 14 17) ∘
  (runScanFn 4 14 18 5) ∘
  (runScanFn 18 18 1 0) ∘
  tateTailTruncFn ∘
  (seriesInvFn 6 5 17 2) ∘
  (fun st => (copySRegFn 2 6 st.1, st.2))

/-- Full AoS scalar point-branch recursion computing `U` in slot `5` from
`t (0), γ (1), r (2), x (3)` and scalar registers `sreg 5 = u`, `sreg 6 = uInv`, `sreg 7 = oneAddUInv`. -/
def pointBranchRecurseFn : Ctrl × List Row → Ctrl × List Row :=
  (forReg1UpFn 3 pointBranchStepFn) ∘
  (runScanFn 2 5 5 0) ∘
  targetAbscissaFn ∘
  (fun st => (initJ0InvCtrlFn st.1, st.2))

theorem validPres_pointBranchStep : ValidPres pointBranchStepFn :=
  (ValidPres.runScan 12 5 3 3).compR
    ((validPres_negMulSReg 3 4 0).compR
      ((ValidPres.runScan 10 14 3 0).compR
        ((ValidPres.runScan 4 14 5 16).compR
          ((validPres_seriesMul 16 15 14 17).compR
            ((ValidPres.runScan 4 14 4 7).compR
              ((validPres_seriesMul 15 14 14 17).compR
                ((ValidPres.runScan 4 14 18 5).compR
                  ((ValidPres.runScan 18 18 1 0).compR
                    (validPres_tateTailTrunc.compR
                      ((validPres_seriesInv 6 5 17 2).compR (validPres_copySReg 2 6)))))))))))

theorem validPres_pointBranchRecurse : ValidPres pointBranchRecurseFn :=
  (ValidPres.forReg1Up (by decide) validPres_pointBranchStep).compR
    ((ValidPres.runScan 2 5 5 0).compR (validPres_targetAbscissa.compR validPres_initJ0InvCtrl))

theorem realizes_pointBranchStep : Realizes pointBranchStepFn 3 := by
  unfold pointBranchStepFn
  have h1 := rSeq (d := 3) (realizes_seriesInv 6 5 17 2) (realizes_copySReg 2 6) (validPres_copySReg 2 6)
  have hp1 := (validPres_seriesInv 6 5 17 2).compR (validPres_copySReg 2 6)
  have h2 := rSeq (d := 3) realizes_tateTailTrunc h1 hp1
  have hp2 := validPres_tateTailTrunc.compR hp1
  have h3 := rSeq (d := 3) (Realizes.runScan 18 18 1 0) h2 hp2
  have hp3 := (ValidPres.runScan 18 18 1 0).compR hp2
  have h4 := rSeq (d := 3) (Realizes.runScan 4 14 18 5) h3 hp3
  have hp4 := (ValidPres.runScan 4 14 18 5).compR hp3
  have h5 := rSeq (d := 3) (realizes_seriesMul 15 14 14 17) h4 hp4
  have hp5 := (validPres_seriesMul 15 14 14 17).compR hp4
  have h6 := rSeq (d := 3) (Realizes.runScan 4 14 4 7) h5 hp5
  have hp6 := (ValidPres.runScan 4 14 4 7).compR hp5
  have h7 := rSeq (d := 3) (realizes_seriesMul 16 15 14 17) h6 hp6
  have hp7 := (validPres_seriesMul 16 15 14 17).compR hp6
  have h8 := rSeq (d := 3) (Realizes.runScan 4 14 5 16) h7 hp7
  have hp8 := (ValidPres.runScan 4 14 5 16).compR hp7
  have h9 := rSeq (d := 3) (Realizes.runScan 10 14 3 0) h8 hp8
  have hp9 := (ValidPres.runScan 10 14 3 0).compR hp8
  have h10 := rSeq (d := 3) (realizes_negMulSReg 3 4 0) h9 hp9
  have hp10 := (validPres_negMulSReg 3 4 0).compR hp9
  simpa only [Function.comp_assoc] using rSeq (d := 3) (Realizes.runScan 12 5 3 3) h10 hp10

private lemma pointBranchStepFn_keep_ireg3 {ctx : RingCtx} {L B : ℕ} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx L B c rs) :
    getIReg (pointBranchStepFn (c, rs)).1 3 = getIReg c 3 := by
  have hsc : ∀ op a b d, ∀ c0 rs0, ValidState ctx L B c0 rs0 →
      getIReg (runScanFn op a b d (c0, rs0)).1 3 = getIReg c0 3 :=
    fun op a b d _ _ h0 => runScanFn_getIReg_ne op a b d h0 (by unfold numIRegs; omega) (by decide)
  have hmul : ∀ dst a b scr, ∀ c0 rs0, ValidState ctx L B c0 rs0 →
      getIReg (seriesMulFn dst a b scr (c0, rs0)).1 3 = getIReg c0 3 :=
    fun _ _ _ _ _ _ h0 => seriesMulFn_getIReg_ne h0 (by unfold numIRegs; omega) (by decide) (by decide)
  have hinv : ∀ dst src rev inv0, ∀ c0 rs0, ValidState ctx L B c0 rs0 →
      getIReg (seriesInvFn dst src rev inv0 (c0, rs0)).1 3 = getIReg c0 3 :=
    fun _ _ _ _ _ _ h0 => seriesInvFn_getIReg_ne_any h0 (by unfold numIRegs; omega) (by decide) (by decide) (by decide)
  have htail : ∀ c0 rs0, ValidState ctx L B c0 rs0 →
      getIReg (tateTailTruncFn (c0, rs0)).1 3 = getIReg c0 3 := fun _ _ h0 => tateTailTruncFn_keep_ireg3 h0
  have hcopy : ∀ c0 rs0, ValidState ctx L B c0 rs0 →
      getIReg (copySRegFn 2 6 c0, rs0).1 3 = getIReg c0 3 := fun _ _ _ => rfl
  have hnegm : ∀ c0 rs0, ValidState ctx L B c0 rs0 →
      getIReg (negMulSRegFn 3 4 0 c0, rs0).1 3 = getIReg c0 3 := fun _ _ _ => rfl
  have p1 := validPres_copySReg 2 6
  have p2 := (validPres_seriesInv 6 5 17 2).compR p1
  have p3 := validPres_tateTailTrunc.compR p2
  have p4 := (ValidPres.runScan 18 18 1 0).compR p3
  have p5 := (ValidPres.runScan 4 14 18 5).compR p4
  have p6 := (validPres_seriesMul 15 14 14 17).compR p5
  have p7 := (ValidPres.runScan 4 14 4 7).compR p6
  have p8 := (validPres_seriesMul 16 15 14 17).compR p7
  have p9 := (ValidPres.runScan 4 14 5 16).compR p8
  have p10 := (ValidPres.runScan 10 14 3 0).compR p9
  have p11 := (validPres_negMulSReg 3 4 0).compR p10
  unfold pointBranchStepFn
  exact (keep_ireg_comp p11 (hsc 12 5 3 3) (keep_ireg_comp p10 hnegm
    (keep_ireg_comp p9 (hsc _ _ _ _) (keep_ireg_comp p8 (hsc _ _ _ _)
      (keep_ireg_comp p7 (hmul _ _ _ _) (keep_ireg_comp p6 (hsc _ _ _ _)
        (keep_ireg_comp p5 (hmul _ _ _ _) (keep_ireg_comp p4 (hsc _ _ _ _)
          (keep_ireg_comp p3 (hsc _ _ _ _) (keep_ireg_comp p2 htail
            (keep_ireg_comp p1 (hinv _ _ _ _) hcopy))))))))))) c rs hv

/-- **`pointBranchRecurseVM` realizes `pointBranchRecurseFn` in `O((K+1)^4 · poly(D_R + log B))`
steps and `O((K+1) · D_R + max s.length u.length + poly(D_R + log B))` space!** -/
theorem realizes_pointBranchRecurse : Realizes pointBranchRecurseFn 4 := by
  unfold pointBranchRecurseFn
  have hloop : Realizes (forReg1UpFn 3 pointBranchStepFn) 4 :=
    Realizes.forReg1Up (by unfold numIRegs; omega) (by decide)
      realizes_pointBranchStep validPres_pointBranchStep
      (fun _ _ _ _ _ hv => pointBranchStepFn_keep_ireg3 hv)
  have h1 := rSeq (d := 4) realizes_targetAbscissa realizes_initJ0InvCtrl validPres_initJ0InvCtrl
  have hp1 := validPres_targetAbscissa.compR validPres_initJ0InvCtrl
  have h2 := rSeq (d := 4) (Realizes.runScan 2 5 5 0) h1 hp1
  have hp2 := (ValidPres.runScan 2 5 5 0).compR hp1
  simpa only [Function.comp_assoc] using rSeq (d := 4) hloop h2 hp2

/-- Single-step algebraic agreement of `pointBranchStepFn` with `SeriesOps.pointBranchStepCosted`. -/
private lemma pointBranchStepFn_agrees {ctx : RingCtx} {K B : ℕ} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs) (hm_len : 0 < ctx.2.length)
    {m : ℕ} (hm : m ≤ K) (hr3 : getIReg c 3 = m) :
    let st := pointBranchStepFn (c, rs)
    let fLift := ctxPoly ctx.1 ctx.2
    ValidState ctx (K + 1) B st.1 st.2 ∧
    getIReg st.1 3 = m ∧
    (∀ sr < numSRegs, 4 ≤ sr → getSReg st.1 sr = getSReg c sr) ∧
    (∀ s < 5, evalColSeries fLift ctx s K st.2 = evalColSeries fLift ctx s K rs) ∧
    evalColSeries fLift ctx 5 K st.2 =
      (pointBranchStepCosted (evalColSeries fLift ctx 0 K rs) (evalColSeries fLift ctx 4 K rs)
        (evalElem fLift (getSReg c 6)) (evalElem fLift (getSReg c 4))
        (evalColSeries fLift ctx 5 K rs) m hm).val := by
  dsimp only [pointBranchStepFn, Function.comp_apply]
  set fLift := ctxPoly ctx.1 ctx.2
  have hv0 : ValidState ctx (K + 1) B (copySRegFn 2 6 c) rs := validPres_copySReg 2 6 ctx (K + 1) B c rs hv
  rcases hs1 : seriesInvFn 6 5 17 2 (copySRegFn 2 6 c, rs) with ⟨c1, rs1⟩
  rcases hs2 : tateTailTruncFn (c1, rs1) with ⟨c2, rs2⟩
  rcases hs3 : runScanFn 18 18 1 0 (c2, rs2) with ⟨c3, rs3⟩
  rcases hs4 : runScanFn 4 14 18 5 (c3, rs3) with ⟨c4, rs4⟩
  rcases hs5 : seriesMulFn 15 14 14 17 (c4, rs4) with ⟨c5, rs5⟩
  rcases hs6 : runScanFn 4 14 4 7 (c5, rs5) with ⟨c6, rs6⟩
  rcases hs7 : seriesMulFn 16 15 14 17 (c6, rs6) with ⟨c7, rs7⟩
  rcases hs8 : runScanFn 4 14 5 16 (c7, rs7) with ⟨c8, rs8⟩
  rcases hs9 : runScanFn 10 14 3 0 (c8, rs8) with ⟨c9, rs9⟩
  rcases hs11 : runScanFn 12 5 3 3 (negMulSRegFn 3 4 0 c9, rs9) with ⟨c11, rs11⟩
  obtain ⟨hv1, hr1, hsr1, hval1, hne1⟩ := step_seriesInv hv0 hs1
  have htail := tateTailTruncFn_agrees hv1 hm_len; dsimp only at htail; rw [hs2] at htail
  have hv2 : ValidState ctx (K + 1) B c2 rs2 := htail.1
  obtain ⟨hv3, hr3', hsr3, hne3⟩ := step_runScan_pure hv2 hs3 (by omega) (by omega)
  obtain ⟨hv4, hr4, hsr4, hne4⟩ := step_runScan_pure hv3 hs4 (by omega) (by omega)
  obtain ⟨hv5, hr5, hsr5, hval5, hne5⟩ := step_seriesMul hv4 hs5
  obtain ⟨hv6, hr6, hsr6, hne6⟩ := step_runScan_pure hv5 hs6 (by omega) (by omega)
  obtain ⟨hv7, hr7, hsr7, hval7, hne7⟩ := step_seriesMul hv6 hs7
  obtain ⟨hv8, hr8, hsr8, hne8⟩ := step_runScan_pure hv7 hs8 (by omega) (by omega)
  have hr3_8 : getIReg c8 3 = m := by
    rw [hr8 3 (by unfold numIRegs; omega) (by decide), hr7 3 (by unfold numIRegs; omega) (by decide) (by decide),
      hr6 3 (by unfold numIRegs; omega) (by decide), hr5 3 (by unfold numIRegs; omega) (by decide) (by decide),
      hr4 3 (by unfold numIRegs; omega) (by decide), hr3' 3 (by unfold numIRegs; omega) (by decide),
      htail.2.1, hr1 3 (by unfold numIRegs; omega) (by decide) (by decide) (by decide)]
    exact hr3
  obtain ⟨hv9, hrows9, hr9, hsr9, hread9⟩ := step_runScan_readAt hv8 hs9 (hidx := by rw [hr3_8]; exact Nat.lt_succ_of_le hm)
  have hv10 : ValidState ctx (K + 1) B (negMulSRegFn 3 4 0 c9) rs9 := validPres_negMulSReg 3 4 0 ctx (K + 1) B c9 rs9 hv9
  obtain ⟨hv11, hr11, hsr11, hne11⟩ := step_runScan_pure hv10 hs11 (by omega) (by omega)
  have h2_uinv : getSReg (copySRegFn 2 6 c) 2 = getSReg c 6 := by
    have h2l : 2 < c.2.2.length := by rw [hv.1.2.2.2.2.2.2.1]; unfold numSRegs; omega
    exact getSReg_setSReg_same h2l
  have hfr_s2 : ∀ s < 6, evalColSeries fLift ctx s K rs2 = evalColSeries fLift ctx s K rs :=
    fun s hs => by rw [htail.2.2.2.1 s (by omega), hne1 s (by unfold numSlots; omega) (by omega) (by omega)]
  have hfr_s8 : ∀ s < 8, evalColSeries fLift ctx s K rs8 = evalColSeries fLift ctx s K rs2 := by
    intro s hs
    have hsl : s < numSlots := by unfold numSlots; omega
    rw [hne8 s hsl (by omega), hne7 s hsl (by omega) (by omega), hne6 s hsl (by omega),
      hne5 s hsl (by omega) (by omega), hne4 s hsl (by omega), hne3 s hsl (by omega)]
  have hr3_10 : getIReg (negMulSRegFn 3 4 0 c9) 3 = m := by
    change getIReg c9 3 = m; rw [hr9 3 (by unfold numIRegs; omega) (by decide), hr3_8]
  have hsr_s9 : ∀ sr < numSRegs, 4 ≤ sr → getSReg c9 sr = getSReg c sr := by
    intro sr hsr h4
    have hsrl : sr < c.2.2.length := by rw [hv.1.2.2.2.2.2.2.1]; exact hsr
    rw [hsr9 sr hsr (by omega), hsr8, hsr7 sr hsr (by omega) (by omega), hsr6,
      hsr5 sr hsr (by omega) (by omega), hsr4, hsr3, htail.2.2.1 sr hsr (by omega),
      hsr1 sr hsr (by omega) (by omega), copySRegFn, getSReg_setSReg_ne hsrl (by omega)]
  have htail_val : evalColSeries fLift ctx 7 K rs2 =
      tateTailTrunc (evalColSeries fLift ctx 0 K rs) (evalColSeries fLift ctx 5 K rs)
        (seriesInv (evalColSeries fLift ctx 5 K rs) (evalElem fLift (getSReg c 6))) := by
    rw [htail.2.2.2.2, hval1, h2_uinv,
      hne1 0 (by unfold numSlots; omega) (by decide) (by decide),
      hne1 5 (by unfold numSlots; omega) (by decide) (by decide)]
  have h14_s4 : evalColSeries fLift ctx 14 K rs4 =
      seriesSub seriesOne (evalColSeries fLift ctx 5 K rs) := by
    have h18_3 := evalColSeries_runScan_constNat hv2 (a := 18) (b := 1) (c := 0) (by unfold numSlots; omega) hm_len
    rw [hs3] at h18_3
    have h := evalColSeries_runScan_sub hv3 (a := 14) (b := 18) (c := 5) (by unfold numSlots; omega)
    rw [hs4] at h
    rw [h, h18_3, hne3 5 (by unfold numSlots; omega) (by decide), hfr_s2 5 (by omega)]
    simp [seriesOne]
  have h14_s6 : evalColSeries fLift ctx 14 K rs6 =
      seriesSub (evalColSeries fLift ctx 4 K rs) (evalColSeries fLift ctx 7 K rs2) := by
    have hfr5 : ∀ s < 8, evalColSeries fLift ctx s K rs5 = evalColSeries fLift ctx s K rs2 := by
      intro s hs
      have hsl : s < numSlots := by unfold numSlots; omega
      rw [hne5 s hsl (by omega) (by omega), hne4 s hsl (by omega), hne3 s hsl (by omega)]
    have h := evalColSeries_runScan_sub hv5 (a := 14) (b := 4) (c := 7) (by unfold numSlots; omega)
    rw [hs6] at h; rw [h, hfr5 4 (by omega), hfr_s2 4 (by omega), hfr5 7 (by omega)]
  have h16_s7 : evalColSeries fLift ctx 16 K rs7 =
      seriesMul (evalColSeries fLift ctx 15 K rs5) (evalColSeries fLift ctx 14 K rs6) := by
    rw [hval7, hne6 15 (by unfold numSlots; omega) (by decide)]
  have h14_s8 : evalColSeries fLift ctx 14 K rs8 =
      seriesSub (evalColSeries fLift ctx 5 K rs) (evalColSeries fLift ctx 16 K rs7) := by
    have hfr7_5 : evalColSeries fLift ctx 5 K rs7 = evalColSeries fLift ctx 5 K rs := by
      rw [hne7 5 (by unfold numSlots; omega) (by decide) (by decide), hne6 5 (by unfold numSlots; omega) (by decide),
        hne5 5 (by unfold numSlots; omega) (by decide) (by decide), hne4 5 (by unfold numSlots; omega) (by decide),
        hne3 5 (by unfold numSlots; omega) (by decide), hfr_s2 5 (by omega)]
    have h := evalColSeries_runScan_sub hv7 (a := 14) (b := 5) (c := 16) (by unfold numSlots; omega)
    rw [hs8] at h; rw [h, hfr7_5]
  have hs0_s9 : evalElem fLift (getSReg c9 0) =
      evalColSeries fLift ctx 14 K rs8 ⟨m, Nat.lt_succ_of_le hm⟩ := by
    rw [hread9, hr3_8]; rfl
  have hs3_s10 : evalElem fLift (getSReg (negMulSRegFn 3 4 0 c9) 3) =
      evalElem fLift (getSReg c 4) * -(evalColSeries fLift ctx 14 K rs8 ⟨m, Nat.lt_succ_of_le hm⟩) := by
    have h3l : 3 < c9.2.2.length := by rw [hv9.1.2.2.2.2.2.2.1]; unfold numSRegs; omega
    unfold negMulSRegFn
    rw [getSReg_setSReg_same h3l, hv9.1.1, modSafe_eq hv.1.2.1.1]
    have hneg_len : (rNeg ctx.1 (getSReg c9 0)).length = ctx.2.length :=
      (rNeg_valid hv.1.2.1.1 (getSReg_valid hv9.1 0).1).1
    rw [evalElem_rMulSafe hv.1.2.1.1 hneg_len, evalElem_rNeg hv.1.2.1.1 fLift (getSReg c9 0),
      hsr_s9 4 (by unfold numSRegs; omega) (by omega), hs0_s9]
  refine ⟨hv11,
    by rw [hr11 3 (by unfold numIRegs; omega) (by decide), hr3_10],
    fun sr hsr h4 => by
      have hsrl9 : sr < c9.2.2.length := by rw [hv9.1.2.2.2.2.2.2.1]; exact hsr
      rw [hsr11, negMulSRegFn, getSReg_setSReg_ne hsrl9 (by omega), hsr_s9 sr hsr h4],
    fun s hs => by
      rw [hne11 s (by unfold numSlots; omega) (by omega), hrows9, hfr_s8 s (by omega), hfr_s2 s (by omega)],
    ?_⟩
  have hw := evalColSeries_runScan_writeAddAt (a := 5) (b := 3) (c := 3) hv10
    (by unfold numSlots; omega) (by unfold numIRegs; omega) (by decide)
  rw [hs11] at hw
  rw [hw, hr3_10, hs3_s10, hrows9, hfr_s8 5 (by omega), hfr_s2 5 (by omega),
    h14_s8, h16_s7, hval5, h14_s4, h14_s6, htail_val]
  unfold pointBranchStepCosted
  dsimp only [seriesSubCosted]
  rw [seriesInvCosted_val, seriesMulCosted_val, seriesMulCosted_val]
  rfl

/-- **Exact agreement of `pointBranchRecurseFn` with `SeriesOps.pointBranchRecurse`**! -/
theorem pointBranchRecurseFn_agrees {ctx : RingCtx} {K B : ℕ} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs) (hm : 0 < ctx.2.length) :
    let fLift := ctxPoly ctx.1 ctx.2
    evalColSeries fLift ctx 5 K (pointBranchRecurseFn (c, rs)).2 =
      pointBranchRecurse
        (evalColSeries fLift ctx 0 K rs)
        (evalColSeries fLift ctx 1 K rs)
        (evalColSeries fLift ctx 2 K rs)
        (evalColSeries fLift ctx 3 K rs)
        (evalElem fLift (getSReg c 5))
        (evalElem fLift (getSReg c 6))
        (evalElem fLift (getSReg c 7)) := by
  unfold pointBranchRecurseFn forReg1UpFn pointBranchRecurse pointBranchRecurseCosted
  dsimp only [Function.comp_apply]
  set fLift := ctxPoly ctx.1 ctx.2
  set tSer := evalColSeries fLift ctx 0 K rs
  set γSer := evalColSeries fLift ctx 1 K rs
  set rSer := evalColSeries fLift ctx 2 K rs
  set xSer := evalColSeries fLift ctx 3 K rs
  set u := evalElem fLift (getSReg c 5)
  set uInv := evalElem fLift (getSReg c 6)
  set oneAddUInv := evalElem fLift (getSReg c 7)
  set j0Inv := (1 - u) * oneAddUInv
  have hv0 : ValidState ctx (K + 1) B (initJ0InvCtrlFn c) rs := validPres_initJ0InvCtrl ctx (K + 1) B c rs hv
  have hs0_j0 : evalElem fLift (getSReg (initJ0InvCtrlFn c) 4) = j0Inv := by
    have h4l : 4 < c.2.2.length := by rw [hv.1.2.2.2.2.2.2.1]; unfold numSRegs; omega
    unfold initJ0InvCtrlFn
    rw [getSReg_setSReg_same h4l, hv.1.1, modSafe_eq hv.1.2.1.1,
      evalElem_rMulSafe hv.1.2.1.1 (getSReg_valid hv.1 7).1,
      evalElem_rSub hv.1.2.1.1 fLift (by rw [(rOne_valid hv.1.2.1.1).1, (getSReg_valid hv.1 5).1]),
      evalElem_rOne fLift hm]
  have hs0_keep : ∀ sr < numSRegs, 5 ≤ sr → getSReg (initJ0InvCtrlFn c) sr = getSReg c sr := by
    intro sr hsr h5
    have hsrl : sr < c.2.2.length := by rw [hv.1.2.2.2.2.2.2.1]; exact hsr
    unfold initJ0InvCtrlFn
    exact getSReg_setSReg_ne hsrl (by omega)
  rcases hs1 : targetAbscissaFn (initJ0InvCtrlFn c, rs) with ⟨c1, rs1⟩
  rcases hs2 : runScanFn 2 5 5 0 (c1, rs1) with ⟨c2, rs2⟩
  have htgt := targetAbscissaFn_agrees hv0 hm; dsimp only at htgt; rw [hs1] at htgt
  obtain ⟨hv2, _, hsr2, hne2⟩ := step_runScan_pure htgt.1 hs2 (by omega) (by omega)
  have hL4 : getIReg c2 4 = K + 1 := hv2.1.2.2.2.2.2.1
  set step : Ctrl × List Row → Ctrl × List Row := fun s =>
    let s' := pointBranchStepFn s; (incIRegFn 3 s'.1, s'.2)
  set initSt : Ctrl × List Row := (oneIRegFn 3 c2, rs2)
  have hinv : ∀ (n : ℕ) (hn : n ≤ K),
      let st := step^[n] initSt
      ValidState ctx (K + 1) B st.1 st.2 ∧
      getIReg st.1 3 = n + 1 ∧
      evalElem fLift (getSReg st.1 4) = j0Inv ∧
      evalElem fLift (getSReg st.1 6) = uInv ∧
      evalColSeries fLift ctx 0 K st.2 = tSer ∧
      evalColSeries fLift ctx 4 K st.2 = (targetAbscissaCosted γSer rSer xSer).val ∧
      evalColSeries fLift ctx 5 K st.2 =
        (pointBranchAux tSer (targetAbscissaCosted γSer rSer xSer).val u uInv j0Inv n hn).val := by
    intro n hn
    induction n with
    | zero =>
      dsimp only [Function.iterate_zero_apply]
      have h3l : 3 < c2.2.1.length := by rw [hv2.1.2.2.2.1]; unfold numIRegs; omega
      refine ⟨⟨validCtrl_oneIRegFn hv2.1 (by decide), hv2.2⟩,
        by dsimp only [initSt, oneIRegFn]; rw [getIReg_setIReg_same h3l, hL4, if_pos (Nat.succ_pos K)],
        by
          change evalElem fLift (getSReg c2 4) = j0Inv
          rw [hsr2, htgt.2.2.2 4 (by unfold numSRegs; omega) (by omega), hs0_j0],
        by
          change evalElem fLift (getSReg c2 6) = uInv
          rw [hsr2, htgt.2.2.2 6 (by unfold numSRegs; omega) (by omega),
            hs0_keep 6 (by unfold numSRegs; omega) (by omega)],
        by dsimp only [initSt]; rw [hne2 0 (by unfold numSlots; omega) (by decide), htgt.2.2.1 0 (by omega)],
        by dsimp only [initSt]; rw [hne2 4 (by unfold numSlots; omega) (by decide), htgt.2.1],
        by
          dsimp only [initSt, pointBranchAux]
          have h5 := evalColSeries_runScan_constSReg htgt.1 (a := 5) (b := 5) (c := 0) (by unfold numSlots; omega)
          rw [hs2] at h5
          rw [h5, htgt.2.2.2 5 (by unfold numSRegs; omega) (by omega),
            hs0_keep 5 (by unfold numSRegs; omega) (by omega)]⟩
    | succ n ih =>
      obtain ⟨hvn, hr3, hj0n, huinvn, htn, htgtn, hUn⟩ := ih (Nat.le_of_succ_le hn)
      rw [Function.iterate_succ_apply']
      rcases hst_eq : step^[n] initSt with ⟨cn, rsn⟩
      rw [hst_eq] at hvn hr3 hj0n huinvn htn htgtn hUn
      dsimp only [step]
      rcases hst'_eq : pointBranchStepFn (cn, rsn) with ⟨cn', rsn'⟩
      have hst := pointBranchStepFn_agrees hvn hm hn hr3
      dsimp only at hst; rw [hst'_eq] at hst
      have h3l : 3 < cn'.2.1.length := by rw [hst.1.1.2.2.2.1]; unfold numIRegs; omega
      have h4st' : getIReg cn' 4 = K + 1 := hst.1.1.2.2.2.2.2.1
      refine ⟨⟨validCtrl_incIRegFn hst.1.1 (by decide), hst.1.2⟩,
        by rw [incIRegFn, getIReg_setIReg_same h3l, h4st', hst.2.1, if_pos (by omega)],
        by change evalElem fLift (getSReg cn' 4) = _; rw [hst.2.2.1 4 (by unfold numSRegs; omega) (by omega), hj0n],
        by change evalElem fLift (getSReg cn' 6) = _; rw [hst.2.2.1 6 (by unfold numSRegs; omega) (by omega), huinvn],
        by rw [hst.2.2.2.1 0 (by omega), htn],
        by rw [hst.2.2.2.1 4 (by omega), htgtn],
        ?_⟩
      unfold pointBranchAux
      dsimp only
      rw [hst.2.2.2.2, htn, htgtn, huinvn, hj0n, hUn]
  have hfin := hinv K le_rfl
  rw [hL4, Nat.add_sub_cancel]
  exact hfin.2.2.2.2.2.2

/-- **Corollary: `pointBranchRecurseFn` produces the unique formal power-series branch `U`**
solving `x(S) = γ^2 X(U, t) + r` with `U(0) = u` modulo `S^(K+1)`! -/
theorem pointBranchRecurseFn_agrees_and_unique {ctx : RingCtx} {K B : ℕ} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs) (hm : 0 < ctx.2.length)
    {t γ r x : PowerSeries (AdjoinRoot (ctxPoly ctx.1 ctx.2))}
    (ht : PowerSeries.constantCoeff t = 0)
    (hγ : PowerSeries.constantCoeff γ = 1)
    (hr : PowerSeries.constantCoeff r = 0)
    (u : (AdjoinRoot (ctxPoly ctx.1 ctx.2))ˣ) {oneSubUInv oneAddUInv : AdjoinRoot (ctxPoly ctx.1 ctx.2)}
    (h1sub : (1 - u.val) * oneSubUInv = 1)
    (h1add : (1 + u.val) * oneAddUInv = 1)
    (hx0 : PowerSeries.constantCoeff x = nodalAbscissa u.val oneSubUInv)
    (ht_col : evalColSeries (ctxPoly ctx.1 ctx.2) ctx 0 K rs = truncSeries K t)
    (hγ_col : evalColSeries (ctxPoly ctx.1 ctx.2) ctx 1 K rs = truncSeries K γ)
    (hr_col : evalColSeries (ctxPoly ctx.1 ctx.2) ctx 2 K rs = truncSeries K r)
    (hx_col : evalColSeries (ctxPoly ctx.1 ctx.2) ctx 3 K rs = truncSeries K x)
    (hu_reg : evalElem (ctxPoly ctx.1 ctx.2) (getSReg c 5) = u.val)
    (huinv_reg : evalElem (ctxPoly ctx.1 ctx.2) (getSReg c 6) = u⁻¹.val)
    (h1add_reg : evalElem (ctxPoly ctx.1 ctx.2) (getSReg c 7) = oneAddUInv) :
    let R := AdjoinRoot (ctxPoly ctx.1 ctx.2)
    let hγu : IsUnit γ := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hγ]; exact isUnit_one)
    let X_tgt : PowerSeries R := ((hγu.unit⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) ^ 2 * (x - r)
    ∃! U_ps : (PowerSeries R)ˣ,
      PowerSeries.constantCoeff U_ps.val = u.val ∧
      ECIdentity.TateAddition.IsSeriesX t U_ps X_tgt ∧
      x = γ ^ 2 * X_tgt + r ∧
      evalColSeries (ctxPoly ctx.1 ctx.2) ctx 5 K (pointBranchRecurseFn (c, rs)).2 =
        truncSeries K U_ps.val := by
  have h := pointBranchRecurse_agrees_and_unique (K := K) ht hγ hr u h1sub h1add hx0
  have hag := pointBranchRecurseFn_agrees hv hm
  dsimp only at hag
  rw [ht_col, hγ_col, hr_col, hx_col, hu_reg, huinv_reg, h1add_reg] at hag
  simpa only [← hag] using h

end PointBranchVM

/-!
## 3. Unified Space-Bounded Lemma 10.1 Outer-Stage VM Theorems
-/

section Lemma101VM

/-- Explicit `SpaceRuns` specification for `seriesMulVM` (`O((L+1)^2 · poly(D_R + log B))` steps,
`O(L · D_R + poly(D_R + log B))` space) with exact agreement with `SeriesOps.seriesMul`. -/
theorem seriesMulVM_spec (dst a b scratch : ℕ) :
    ∃ M : StackVM.Machine, ∃ C k : ℕ,
      (∀ ctx L B c rs s u, ValidState ctx L B c rs →
        SpaceRuns M
          (io ((encode c).bits ++ (arrayBits (rs.map encode) ++ s)) u)
          (io ((encode (seriesMulFn dst a b scratch (c, rs)).1).bits ++
               (arrayBits ((seriesMulFn dst a b scratch (c, rs)).2.map encode) ++ s)) u)
          (C * (L + 1) ^ 2 * (D_unit ctx B) ^ k)
          (arrayWidthBound ctx L + max s.length u.length + C * (D_unit ctx B) ^ k)) ∧
      (∀ ctx K B c rs, ValidState ctx (K + 1) B c rs →
        dst < numSlots → a < numSlots → b < numSlots → scratch < numSlots →
        dst ≠ a → dst ≠ b → dst ≠ scratch → scratch ≠ a → scratch ≠ b →
        evalColSeries (ctxPoly ctx.1 ctx.2) ctx dst K (seriesMulFn dst a b scratch (c, rs)).2 =
          seriesMul (evalColSeries (ctxPoly ctx.1 ctx.2) ctx a K rs)
                    (evalColSeries (ctxPoly ctx.1 ctx.2) ctx b K rs)) := by
  obtain ⟨M, C, k, hM⟩ := realizes_seriesMul dst a b scratch
  exact ⟨M, C, k, hM, fun _ _ _ _ _ hv h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    (seriesMulFn_agrees hv h1 h2 h3 h4 h5 h6 h7 h8 h9).1⟩

/-- Explicit `SpaceRuns` specification for `seriesInvVM` (`O((L+1)^2 · poly(D_R + log B))` steps,
`O(L · D_R + poly(D_R + log B))` space) with exact agreement with `SeriesOps.seriesInv`. -/
theorem seriesInvVM_spec (dst src revScratch inv0Reg : ℕ) :
    ∃ M : StackVM.Machine, ∃ C k : ℕ,
      (∀ ctx L B c rs s u, ValidState ctx L B c rs →
        SpaceRuns M
          (io ((encode c).bits ++ (arrayBits (rs.map encode) ++ s)) u)
          (io ((encode (seriesInvFn dst src revScratch inv0Reg (c, rs)).1).bits ++
               (arrayBits ((seriesInvFn dst src revScratch inv0Reg (c, rs)).2.map encode) ++ s)) u)
          (C * (L + 1) ^ 2 * (D_unit ctx B) ^ k)
          (arrayWidthBound ctx L + max s.length u.length + C * (D_unit ctx B) ^ k)) ∧
      (∀ ctx K B c rs, ValidState ctx (K + 1) B c rs →
        dst < numSlots → src < numSlots → revScratch < numSlots →
        dst ≠ src → dst ≠ revScratch → revScratch ≠ src →
        inv0Reg < numSRegs → inv0Reg ≠ 0 → inv0Reg ≠ 1 →
        evalColSeries (ctxPoly ctx.1 ctx.2) ctx dst K (seriesInvFn dst src revScratch inv0Reg (c, rs)).2 =
          seriesInv (evalColSeries (ctxPoly ctx.1 ctx.2) ctx src K rs)
                    (evalElem (ctxPoly ctx.1 ctx.2) (getSReg c inv0Reg))) := by
  obtain ⟨M, C, k, hM⟩ := realizes_seriesInv dst src revScratch inv0Reg
  exact ⟨M, C, k, hM, fun _ _ _ _ _ hv h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    (seriesInvFn_agrees hv h1 h2 h3 h4 h5 h6 h7 h8 h9).1⟩

/-- Explicit `SpaceRuns` specification for `seriesCompVM` (`O((L+1)^3 · poly(D_R + log B))` steps,
`O(L · D_R + poly(D_R + log B))` space) with exact agreement with `SeriesOps.seriesComp`. -/
theorem seriesCompVM_spec (dst f g tmp mulScratch : ℕ) :
    ∃ M : StackVM.Machine, ∃ C k : ℕ,
      (∀ ctx L B c rs s u, ValidState ctx L B c rs →
        SpaceRuns M
          (io ((encode c).bits ++ (arrayBits (rs.map encode) ++ s)) u)
          (io ((encode (seriesCompFn dst f g tmp mulScratch (c, rs)).1).bits ++
               (arrayBits ((seriesCompFn dst f g tmp mulScratch (c, rs)).2.map encode) ++ s)) u)
          (C * (L + 1) ^ 3 * (D_unit ctx B) ^ k)
          (arrayWidthBound ctx L + max s.length u.length + C * (D_unit ctx B) ^ k)) ∧
      (∀ ctx K B c rs, ValidState ctx (K + 1) B c rs →
        dst < numSlots → f < numSlots → g < numSlots → tmp < numSlots → mulScratch < numSlots →
        dst ≠ f → dst ≠ g → dst ≠ tmp → dst ≠ mulScratch →
        tmp ≠ f → tmp ≠ g → tmp ≠ mulScratch → mulScratch ≠ f → mulScratch ≠ g →
        evalColSeries (ctxPoly ctx.1 ctx.2) ctx dst K (seriesCompFn dst f g tmp mulScratch (c, rs)).2 =
          seriesComp (evalColSeries (ctxPoly ctx.1 ctx.2) ctx f K rs)
                     (evalColSeries (ctxPoly ctx.1 ctx.2) ctx g K rs)) := by
  obtain ⟨M, C, k, hM⟩ := realizes_seriesComp dst f g tmp mulScratch
  exact ⟨M, C, k, hM, fun _ _ _ _ _ hv h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 =>
    (seriesCompFn_agrees hv h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14).1⟩

/-- Explicit `SpaceRuns` specification for `hornerEvalVM` (`O((L+1) · poly(D_R + log B))` steps,
`O(L · D_R + poly(D_R + log B))` space) with exact agreement with `SeriesOps.hornerEval`. -/
theorem hornerEvalVM_spec (src lamReg outReg : ℕ) :
    ∃ M : StackVM.Machine, ∃ C k : ℕ,
      (∀ ctx L B c rs s u, ValidState ctx L B c rs →
        SpaceRuns M
          (io ((encode c).bits ++ (arrayBits (rs.map encode) ++ s)) u)
          (io ((encode (hornerEvalFn src lamReg outReg (c, rs)).1).bits ++
               (arrayBits ((hornerEvalFn src lamReg outReg (c, rs)).2.map encode) ++ s)) u)
          (C * (L + 1) ^ 1 * (D_unit ctx B) ^ k)
          (arrayWidthBound ctx L + max s.length u.length + C * (D_unit ctx B) ^ k)) ∧
      (∀ ctx K B c rs, ValidState ctx (K + 1) B c rs →
        lamReg < numSRegs → outReg < numSRegs → lamReg ≠ outReg →
        evalElem (ctxPoly ctx.1 ctx.2) (getSReg (hornerEvalFn src lamReg outReg (c, rs)).1 outReg) =
          hornerEval (evalColSeries (ctxPoly ctx.1 ctx.2) ctx src K rs)
                     (evalElem (ctxPoly ctx.1 ctx.2) (getSReg c lamReg)) ∧
        (hornerEvalFn src lamReg outReg (c, rs)).2 = rs) := by
  obtain ⟨M, C, k, hM⟩ := realizes_hornerEval src lamReg outReg
  exact ⟨M, C, k, hM, fun _ _ _ _ _ hv h1 h2 h3 => hornerEvalFn_agrees hv h1 h2 h3⟩

/-- Explicit `SpaceRuns` specification for `lateDivVM` (`O((L+1) · poly(D_R + log B))` steps,
`O(L · D_R + poly(D_R + log B))` space) agreeing with `PadicLift.lateDivElem` and
`PadicLift.late_exact_division_poly`. -/
theorem lateDivVM_spec (src : ℕ) :
    ∃ M : StackVM.Machine, ∃ C k : ℕ,
      (∀ ctx L B c rs s u, ValidState ctx L B c rs →
        SpaceRuns M
          (io ((encode c).bits ++ (arrayBits (rs.map encode) ++ s)) u)
          (io ((encode (lateDivFn src (c, rs)).1).bits ++
               (arrayBits ((lateDivFn src (c, rs)).2.map encode) ++ s)) u)
          (C * (L + 1) ^ 1 * (D_unit ctx B) ^ k)
          (arrayWidthBound ctx L + max s.length u.length + C * (D_unit ctx B) ^ k)) ∧
      (∀ (p e D' dInv K B : ℕ) [Fact p.Prime] (rem : RingElem) (c : Ctrl) (rs : List Row),
        ValidState (p ^ (e + 1), rem) (K + 1) B c rs → src < numSlots →
        getIReg c 5 = p → getIReg c 6 = p ^ e → getIReg c 7 = dInv →
        (D' : ZMod p) * (dInv : ZMod p) = 1 →
        ∀ j < K + 1,
          evalElem (ctxPoly p (rModP p rem))
            (readEntry (p ^ (e + 1), rem) (lateDivFn src (c, rs)).2 j src) =
          lateDivElem (ctxPoly_monic (p ^ (e + 1)) rem) (ctxPoly_map_redCoeff p e rem)
            (by
              haveI : Nontrivial (ZMod p) := inferInstance
              simpa [rModP] using ctxPoly_natDegree (M₀ := p) (rModP p rem))
            D' (evalElem (ctxPoly (p ^ (e + 1)) rem) (readEntry (p ^ (e + 1), rem) rs j src))) := by
  obtain ⟨M, C, k, hM⟩ := realizes_lateDiv src
  exact ⟨M, C, k, hM, fun _ _ _ _ _ _ _ _ _ _ hv hsrc hp hpe hd hdInv =>
    lateDivFn_agrees hv hsrc hp hpe hd hdInv⟩

/-- Explicit `SpaceRuns` specification for `lagrangePolyVM` (`O((N+1)^3 · poly(D_R + log B))` steps,
`O(N · D_R + poly(D_R + log B))` space) agreeing with `SeriesOps.lagrangePoly` and
`PadicLift.lagrangeInterpolate`. -/
theorem lagrangePolyVM_spec (lamSlot valSlot dstSlot basisSlot : ℕ) :
    ∃ M : StackVM.Machine, ∃ C k : ℕ,
      (∀ ctx L B c rs s u, ValidState ctx L B c rs →
        SpaceRuns M
          (io ((encode c).bits ++ (arrayBits (rs.map encode) ++ s)) u)
          (io ((encode (lagrangePolyFn lamSlot valSlot dstSlot basisSlot (c, rs)).1).bits ++
               (arrayBits ((lagrangePolyFn lamSlot valSlot dstSlot basisSlot (c, rs)).2.map encode) ++ s)) u)
          (C * (L + 1) ^ 3 * (D_unit ctx B) ^ k)
          (arrayWidthBound ctx L + max s.length u.length + C * (D_unit ctx B) ^ k)) ∧
      (∀ (p e N B : ℕ) [Fact p.Prime] (rem : RingElem) (_ : 0 < rem.length)
         [Fact (Irreducible (ctxPoly p (rModP p rem)))] (c : Ctrl) (rs : List Row),
        ValidState (p ^ (e + 1), rem) N B c rs → getIReg c 5 = p →
        lamSlot < numSlots → valSlot < numSlots → dstSlot < numSlots → basisSlot < numSlots →
        dstSlot ≠ lamSlot → dstSlot ≠ valSlot → dstSlot ≠ basisSlot →
        basisSlot ≠ lamSlot → basisSlot ≠ valSlot →
        Function.Injective (fun i : Fin N =>
          reduce (ctxPoly_map_redCoeff p e rem)
            (evalColVec (ctxPoly (p ^ (e + 1)) rem) (p ^ (e + 1), rem) lamSlot N rs i)) →
        toPolyN (evalColVec (ctxPoly (p ^ (e + 1)) rem) (p ^ (e + 1), rem) dstSlot N
          (lagrangePolyFn lamSlot valSlot dstSlot basisSlot (c, rs)).2) =
        lagrangeInterpolate
          (evalColVec (ctxPoly (p ^ (e + 1)) rem) (p ^ (e + 1), rem) lamSlot N rs)
          (evalColVec (ctxPoly (p ^ (e + 1)) rem) (p ^ (e + 1), rem) valSlot N rs)) := by
  obtain ⟨M, C, k, hM⟩ := realizes_lagrangePoly lamSlot valSlot dstSlot basisSlot
  refine ⟨M, C, k, hM, fun p e N B _ rem hm _ c rs hv hp h1 h2 h3 h4 h5 h6 h7 h8 h9 hinj => ?_⟩
  rw [lagrangePolyFn_agrees hm hv hp h1 h2 h3 h4 h5 h6 h7 h8 h9 hinj, toPolyN_lagrangePoly_eq_padicLift]

/-- Explicit `SpaceRuns` specification for `tateRecurseVM` (`O((K+1)^4 · poly(D_R + log B))` steps,
`O((K+1) · D_R + poly(D_R + log B))` space) with exact agreement with `SeriesOps.tateRecurse`
and `ECIdentity.TateChange.parameters`. -/
theorem tateRecurseVM_spec :
    ∃ M : StackVM.Machine, ∃ C k : ℕ,
      (∀ ctx L B c rs s u, ValidState ctx L B c rs →
        SpaceRuns M
          (io ((encode c).bits ++ (arrayBits (rs.map encode) ++ s)) u)
          (io ((encode (tateRecurseFn (c, rs)).1).bits ++
               (arrayBits ((tateRecurseFn (c, rs)).2.map encode) ++ s)) u)
          (C * (L + 1) ^ 4 * (D_unit ctx B) ^ k)
          (arrayWidthBound ctx L + max s.length u.length + C * (D_unit ctx B) ^ k)) ∧
      (∀ ctx K B c rs, ValidState ctx (K + 1) B c rs → 0 < ctx.2.length →
        evalTateState ctx K (tateRecurseFn (c, rs)).2 =
          tateRecurse (evalTateFamily ctx K rs)) := by
  obtain ⟨M, C, k, hM⟩ := realizes_tateRecurse
  exact ⟨M, C, k, hM, fun _ _ _ _ _ hv hm => tateRecurseFn_agrees hv hm⟩

/-- Explicit `SpaceRuns` specification for `pointBranchRecurseVM`
(`O((K+1)^4 · poly(D_R + log B))` steps, `O((K+1) · D_R + poly(D_R + log B))` space)
with exact agreement with `SeriesOps.pointBranchRecurse`. -/
theorem pointBranchRecurseVM_spec :
    ∃ M : StackVM.Machine, ∃ C k : ℕ,
      (∀ ctx L B c rs s u, ValidState ctx L B c rs →
        SpaceRuns M
          (io ((encode c).bits ++ (arrayBits (rs.map encode) ++ s)) u)
          (io ((encode (pointBranchRecurseFn (c, rs)).1).bits ++
               (arrayBits ((pointBranchRecurseFn (c, rs)).2.map encode) ++ s)) u)
          (C * (L + 1) ^ 4 * (D_unit ctx B) ^ k)
          (arrayWidthBound ctx L + max s.length u.length + C * (D_unit ctx B) ^ k)) ∧
      (∀ ctx K B c rs, ValidState ctx (K + 1) B c rs → 0 < ctx.2.length →
        evalColSeries (ctxPoly ctx.1 ctx.2) ctx 5 K (pointBranchRecurseFn (c, rs)).2 =
          pointBranchRecurse
            (evalColSeries (ctxPoly ctx.1 ctx.2) ctx 0 K rs)
            (evalColSeries (ctxPoly ctx.1 ctx.2) ctx 1 K rs)
            (evalColSeries (ctxPoly ctx.1 ctx.2) ctx 2 K rs)
            (evalColSeries (ctxPoly ctx.1 ctx.2) ctx 3 K rs)
            (evalElem (ctxPoly ctx.1 ctx.2) (getSReg c 5))
            (evalElem (ctxPoly ctx.1 ctx.2) (getSReg c 6))
            (evalElem (ctxPoly ctx.1 ctx.2) (getSReg c 7))) := by
  obtain ⟨M, C, k, hM⟩ := realizes_pointBranchRecurse
  exact ⟨M, C, k, hM, fun _ _ _ _ _ hv hm => pointBranchRecurseFn_agrees hv hm⟩

/-- **Master Lemma 10.1 Outer-Stage VM Theorem**:
All outer-stage algorithms over `R = (ℤ / M₀ ℤ)[X] / (f̃)` are realized by explicit space-bounded
`StackVM.Machine`s matching the exact Lemma 10.1 time and space exponents:
- `tateRecurseFn`: degree `4` (`O((K+1)^4 · poly(D_R + log B))` steps, `O((K+1)·D_R + poly(D_R + log B))` space)
- `pointBranchRecurseFn`: degree `4`
- `seriesCompFn`, `lagrangePolyFn`: degree `3`
- `seriesMulFn`, `seriesInvFn`: degree `2`
- `hornerEvalFn`, `lateDivFn`: degree `1`
together with the `SeriesOps.lemma_10_1_outer_ops_bound` and `SeriesOps.lemma_10_1_space_bound`
asymptotic bounds `O(D^4 Y^8)` operations and `O(D Y^2)` live records. -/
theorem lemma_10_1_outer_vm_summary
    (dstMul aMul bMul scrMul dstInv srcInv revInv inv0Reg
     dstComp fComp gComp tmpComp mulComp
     srcHorn lamHorn outHorn srcLate
     lamLag valLag dstLag basLag : ℕ) :
    Realizes (seriesMulFn dstMul aMul bMul scrMul) 2 ∧
    Realizes (seriesInvFn dstInv srcInv revInv inv0Reg) 2 ∧
    Realizes (seriesCompFn dstComp fComp gComp tmpComp mulComp) 3 ∧
    Realizes (hornerEvalFn srcHorn lamHorn outHorn) 1 ∧
    Realizes (lateDivFn srcLate) 1 ∧
    Realizes (lagrangePolyFn lamLag valLag dstLag basLag) 3 ∧
    Realizes tateRecurseFn 4 ∧
    Realizes pointBranchRecurseFn 4 ∧
    (∀ K N D Y, 1 ≤ D → 1 ≤ Y → K ≤ D * Y ^ 2 → N ≤ D * Y ^ 2 →
      K ^ 4 + N * K + N ^ 3 + K + N ≤ 5 * D ^ 4 * Y ^ 8 ∧
      ∀ C, C * (K + N) ≤ 2 * C * D * Y ^ 2) :=
  ⟨realizes_seriesMul _ _ _ _,
   realizes_seriesInv _ _ _ _,
   realizes_seriesComp _ _ _ _ _,
   realizes_hornerEval _ _ _,
   realizes_lateDiv _,
   realizes_lagrangePoly _ _ _ _,
   realizes_tateRecurse,
   realizes_pointBranchRecurse,
   fun _ _ _ _ hD hY hK hN =>
     ⟨lemma_10_1_outer_ops_bound hD hY hK hN, fun _ => lemma_10_1_space_bound hK hN⟩⟩

end Lemma101VM

end Sqrt12.OuterArrayVM

#print axioms Sqrt12.OuterArrayVM.realizes_tateInitA4A6
#print axioms Sqrt12.OuterArrayVM.tateInitA4A6Fn_agrees
#print axioms Sqrt12.OuterArrayVM.realizes_tateRecurse
#print axioms Sqrt12.OuterArrayVM.tateRecurseFn_agrees
#print axioms Sqrt12.OuterArrayVM.tateRecurseFn_agrees_with_parameters
#print axioms Sqrt12.OuterArrayVM.realizes_targetAbscissa
#print axioms Sqrt12.OuterArrayVM.targetAbscissaFn_agrees
#print axioms Sqrt12.OuterArrayVM.realizes_tateTailTrunc
#print axioms Sqrt12.OuterArrayVM.tateTailTruncFn_agrees
#print axioms Sqrt12.OuterArrayVM.realizes_pointBranchRecurse
#print axioms Sqrt12.OuterArrayVM.pointBranchRecurseFn_agrees
#print axioms Sqrt12.OuterArrayVM.pointBranchRecurseFn_agrees_and_unique
#print axioms Sqrt12.OuterArrayVM.seriesMulVM_spec
#print axioms Sqrt12.OuterArrayVM.seriesInvVM_spec
#print axioms Sqrt12.OuterArrayVM.seriesCompVM_spec
#print axioms Sqrt12.OuterArrayVM.hornerEvalVM_spec
#print axioms Sqrt12.OuterArrayVM.lateDivVM_spec
#print axioms Sqrt12.OuterArrayVM.lagrangePolyVM_spec
#print axioms Sqrt12.OuterArrayVM.tateRecurseVM_spec
#print axioms Sqrt12.OuterArrayVM.pointBranchRecurseVM_spec
#print axioms Sqrt12.OuterArrayVM.lemma_10_1_outer_vm_summary
