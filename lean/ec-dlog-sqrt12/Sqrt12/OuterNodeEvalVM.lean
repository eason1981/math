import Sqrt12.OuterBranchVM2
import Mathlib.Tactic

/-!
# Outer Lifted Unit Preparation & Per-Node Base-Pair Evaluation VM (`OuterNodeEvalVM`)

Provides Stage B of the space-bounded outer machine over the lifted ring
`ctx_w = (p ^ (e_w + 1), fRem)`:

1. **Section 1 — Lifted Ring Bridge & Sharp `NodeMemRealizes` Combinators**:
   - Proves that any `ValidMemState (p, fRem)` is automatically valid over
     `ctx_w = (p ^ (e_w + 1), fRem)`, that `evalElem (ctxPoly (p^(e_w+1)) fRem) a` equals
     `SphereRecovery.liftElem` identically, and that `memSeriesTrunc ctx_w K slot mem` equals
     `truncSeries K (liftUnitSeries ... u).val` identically.
   - Defines `NodeMemRealizes` with sharp time bound
     `C * (Mlen + L + 1) * (L + 1)^2 * (D_unit ctx B + Wx + 2)^k`
     (giving `O(overhead * (K_deg + 1)^3)` per node, hence `O(overhead * Y^8)` across `N` nodes!)
     and strictly linear space
     `arrayWidthBound ctx L + memWidthBound ctx Mlen + s.length + u.length + C * (D_unit ctx B + Wx + 2)^k`,
     together with `NodeMemStep` and the generic bounded loop combinator `NodeMemRealizes.forLoop`.
2. **Section 2 — Group Unit Memory Layout & Stage B1 (`groupUnitsFn`)**:
   - Allocates `groupUnitSlots s := 2 * (2 + 2 * s + s * s)` slots starting at offset
     `branchWorkSlots s` (storing each lifted unit `g_L, lam_L, U_L i, Xr_L i, Yr_L i j`
     and its inverse over `ctx_w`, without overwriting any slot `< branchWorkSlots s`).
   - Proves `groupUnitsFn_nodeMemStep` and exact algebraic agreement `groupUnitsFn_spec`.
3. **Section 3 — Stage B2 (`evalNodeBasesFn`) & `SphereRecovery` Match**:
   - Implements `binPowColFn` (arbitrary-precision binary exponentiation on `SmallMem`,
     requiring no register clamping) and `evalNodeBasesFn` (forming `V_b, V_b⁻¹ mod X^(K+1)`,
     evaluating at `lam_r = nodeDigits p m r` via `hornerEvalFn`, and folding `lam_r^(±cE)`).
   - Proves `evalNodeBasesFn_realizes`, `evalNodeBasesFn_spec`, and
     `evalNodeBasesFn_matches_sphereGroup_nodeValues` (plugging directly into
     `SphereRecovery.sphereGroup_nodeValues_eq_sum_validTaus`).
-/

namespace Sqrt12.OuterNodeEvalVM

open Finset BigOperators Polynomial PowerSeries
open ECSolve ECSolve.Primary ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT ECSolve.TraceCRT.BinaryPT.StackVM
open ECSolve.TraceCRT.BinaryPT.SingleTape
open ECIdentity ECIdentity.Rate ECIdentity.Uniqueness
open SqrtTwelveRate
open Sqrt12.TwoZoneTape Sqrt12.TwoZoneDSL Sqrt12.PTKit Sqrt12.ParamsPT Sqrt12.SeriesOps
open Sqrt12.PadicLift Sqrt12.TateSphereBridge Sqrt12.NodeTypes Sqrt12.QuadFormBuild Sqrt12.GroupLayout Sqrt12.NodeInputBridge
open Sqrt12.SphereGroupExp Sqrt12.SphereRecovery
open Sqrt12.ArrayScanVM Sqrt12.OuterArrayVM Sqrt12.DenomMemoVM
open Sqrt12.OuterParams Sqrt12.OuterBudgets Sqrt12.OuterGroupPT Sqrt12.OuterFieldBridge
open Sqrt12.OuterVMKit Sqrt12.OuterBranchVM1 Sqrt12.OuterBranchVM2

/-! ## Section 1: Lifted Ring Bridge & Sharp `NodeMemRealizes` Combinators -/

section LiftedBridge

lemma rModP_eq_self {p : ℕ} {a : RingElem} (h : ∀ x ∈ a, x < p) : rModP p a = a := by
  unfold rModP
  refine List.ext_getElem (by simp) fun i _ h2 => ?_
  simp only [List.getElem_map]
  exact Nat.mod_eq_of_lt (h _ (List.getElem_mem h2))

lemma ctxPoly_map_redCoeff_of_lt {p e : ℕ} {fRem : RingElem} (hf_lt : ∀ x ∈ fRem, x < p) :
    (ctxPoly (p ^ (e + 1)) fRem).map (redCoeff p e) = ctxPoly p fRem := by
  simpa [rModP_eq_self hf_lt] using ctxPoly_map_redCoeff p e fRem

lemma listToPolyZMod_eq_evalPoly (M₀ : ℕ) (cs : List ℕ) :
    NodeTypes.listToPolyZMod M₀ cs = ArrayScanVM.evalPoly M₀ cs := by
  ext k
  rw [ArrayScanVM.coeff_evalPoly]
  unfold NodeTypes.listToPolyZMod
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k < cs.length
  · rw [dif_pos hk, Finset.sum_eq_single k]
    · simp [List.getElem?_eq_getElem hk]
    · intro b _ hne; simp [Polynomial.coeff_monomial, hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
  · rw [dif_neg hk, Finset.sum_eq_zero]
    intro b hb
    have hlt : b < cs.length := Finset.mem_range.mp hb
    have hne : b ≠ k := by omega
    simp [Polynomial.coeff_monomial, hne]

lemma evalElem_fLiftPoly_eq_toR (M₀ : ℕ) (fRem cs : List ℕ) :
    evalElem (NodeTypes.fLiftPoly M₀ fRem) cs =
      AdjoinRoot.mk (NodeTypes.fLiftPoly M₀ fRem) (NodeTypes.listToPolyZMod M₀ cs) := by
  unfold evalElem
  rw [listToPolyZMod_eq_evalPoly]

lemma validElem_lift {p e : ℕ} {fRem a : RingElem} (ha : ValidElem (p, fRem) a) :
    ValidElem (p ^ (e + 1), fRem) a :=
  ⟨ha.1, fun x hx => (ha.2 x hx).trans_le (Nat.le_self_pow (Nat.succ_ne_zero e) p)⟩

lemma validRingCtx_lift {p e : ℕ} {fRem : RingElem} (hc : ValidRingCtx (p, fRem)) :
    ValidRingCtx (p ^ (e + 1), fRem) :=
  ⟨pow_pos hc.1 (e + 1), fun x hx => (hc.2 x hx).trans_le (Nat.le_self_pow (Nat.succ_ne_zero e) p)⟩

/-- Lift `Ctrl` modulus from `p` to `M₀` without touching any registers or array data. -/
def liftCtxCtrl (M₀ : ℕ) (c : Ctrl) : Ctrl := ((M₀, c.1.2), c.2)

theorem validMemState_liftCtx {p e L B Mlen : ℕ} {fRem : RingElem} {st : MemState}
    (hv : ValidMemState (p, fRem) L B Mlen st) :
    ValidMemState (p ^ (e + 1), fRem) L B Mlen (liftCtxCtrl (p ^ (e + 1)) st.1, st.2.1, st.2.2) := by
  have hc1 := hv.1.1
  have hctx : st.1.1 = (p, fRem) := hc1.1
  refine ⟨⟨⟨by simp [liftCtxCtrl, hctx], validRingCtx_lift hc1.2.1, hc1.2.2.1,
      hc1.2.2.2.1, hc1.2.2.2.2.1, hc1.2.2.2.2.2.1, hc1.2.2.2.2.2.2.1,
      fun a ha => validElem_lift (hc1.2.2.2.2.2.2.2 a ha)⟩,
    hv.1.2.1, fun r hr => ⟨(hv.1.2.2 r hr).1, fun a ha => validElem_lift ((hv.1.2.2 r hr).2 a ha)⟩⟩,
    hv.2.1, fun a ha => validElem_lift (hv.2.2.1 a ha), hv.2.2.2⟩

/-- Any `(p, fRem)`-valid `RingElem` evaluates in `LiftedRing p e (ctxPoly (p^(e+1)) fRem)`
identically to `SphereRecovery.liftElem` of its `AdjoinRoot (ctxPoly p fRem)` value! -/
theorem evalElem_lift_eq_liftElem {p e : ℕ} [Fact p.Prime] {fRem a : RingElem}
    (hf_lt : ∀ x ∈ fRem, x < p) (ha : ValidElem (p, fRem) a) :
    evalElem (ctxPoly (p ^ (e + 1)) fRem) a =
      liftElem (ctxPoly_monic (p ^ (e + 1)) fRem) (ctxPoly_map_redCoeff_of_lt hf_lt)
        (evalElem (ctxPoly p fRem) a) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  haveI : Nontrivial (ZMod p) := inferInstance
  unfold evalElem liftElem
  congr 1
  ext k
  rw [coeff_evalPoly, coeff_canonicalLift, AdjoinRoot.modByMonicHom_mk]
  have hf_mon : (ctxPoly p fRem).Monic := ctxPoly_monic p fRem
  have hdeg : (evalPoly p a).degree < (ctxPoly p fRem).degree := by
    have h1 := evalPoly_degree_lt p a
    rw [ha.1] at h1
    rw [Polynomial.degree_eq_natDegree hf_mon.ne_zero, ctxPoly_natDegree (M₀ := p) fRem]
    exact h1
  rw [(Polynomial.modByMonic_eq_self_iff hf_mon).mpr hdeg, coeff_evalPoly]
  by_cases hk : k < a.length
  · rw [dif_pos hk, dif_pos hk, ZMod.val_natCast_of_lt (ha.2 _ (List.getElem_mem hk))]
  · rw [dif_neg hk, dif_neg hk, ZMod.val_zero, Nat.cast_zero]

/-- Any `(p, fRem)`-valid memory slot storing `truncSeries K u.val` evaluates over
`ctx_w = (p^(e+1), fRem)` identically to `truncSeries K (liftUnitSeries ... u).val`! -/
theorem memSeriesTrunc_lift_eq_liftUnitSeries {p e K slot : ℕ} [Fact p.Prime] {fRem : RingElem}
    [Fact (Irreducible (ctxPoly p fRem))] (hf_lt : ∀ x ∈ fRem, x < p)
    {mem : List RingElem} (hmem : ∀ x ∈ mem, ValidElem (p, fRem) x)
    (u : (PowerSeries (AdjoinRoot (ctxPoly p fRem)))ˣ)
    (hslot : memSeriesTrunc (p, fRem) K slot mem = truncSeries K u.val) :
    memSeriesTrunc (p ^ (e + 1), fRem) K slot mem =
      truncSeries K (liftUnitSeries (K := K) (ctxPoly_monic (p ^ (e + 1)) fRem)
        (ctxPoly_map_redCoeff_of_lt hf_lt) u).val := by
  have hval : (liftUnitSeries (K := K) (ctxPoly_monic (p ^ (e + 1)) fRem)
      (ctxPoly_map_redCoeff_of_lt hf_lt) u).val =
      liftTruncToSeries (ctxPoly_monic (p ^ (e + 1)) fRem)
        (ctxPoly_map_redCoeff_of_lt hf_lt) (truncSeries K u.val) := by
    unfold liftUnitSeries; exact IsUnit.unit_spec _
  rw [hval]
  unfold liftTruncToSeries
  funext k
  have hlt : truncSeries K (ChartSeedLinear.liftTrunc (fun j => liftElem (ctxPoly_monic (p ^ (e + 1)) fRem)
      (ctxPoly_map_redCoeff_of_lt hf_lt) (truncSeries K u.val j))) k =
      liftElem (ctxPoly_monic (p ^ (e + 1)) fRem) (ctxPoly_map_redCoeff_of_lt hf_lt) (truncSeries K u.val k) := by
    simp [truncSeries, ChartSeedLinear.liftTrunc, k.isLt]
  rw [hlt]
  have he_val : ValidElem (p, fRem) (mem.getD (slot * (K + 1) + k.val) (rZero fRem.length)) := by
    by_cases hlt : slot * (K + 1) + k.val < mem.length
    · rw [List.getD_eq_getElem _ _ hlt]; exact hmem _ (List.getElem_mem hlt)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
      exact rZero_valid (Fact.out : p.Prime).pos
  have hk := congrFun hslot k
  have h1 := evalElem_lift_eq_liftElem (e := e) hf_lt he_val
  unfold memSeriesTrunc at hk ⊢
  rw [← hk]; exact h1

lemma unit_zpow_eq_ite_pow {R : Type*} [CommRing R] (u : Rˣ) (e : ℤ) :
    (u ^ e : Rˣ).val = ((if 0 ≤ e then u else u⁻¹) : Rˣ).val ^ e.natAbs ∧
    (u ^ (-e) : Rˣ).val = ((if 0 ≤ e then u⁻¹ else u) : Rˣ).val ^ e.natAbs := by
  by_cases h : 0 ≤ e
  · rw [if_pos h, if_pos h]
    have he : e = (e.natAbs : ℤ) := (Int.natAbs_of_nonneg h).symm
    constructor
    · conv_lhs => rw [he]
      rw [zpow_natCast, Units.val_pow_eq_pow_val]
    · conv_lhs => rw [he]
      rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
  · rw [if_neg h, if_neg h]
    have hneg : 0 ≤ -e := by omega
    have he : -e = (e.natAbs : ℤ) := by
      have h1 := Int.natAbs_of_nonneg hneg
      rw [Int.natAbs_neg] at h1
      exact h1.symm
    constructor
    · have he' : e = -(e.natAbs : ℤ) := by omega
      conv_lhs => rw [he']
      rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    · conv_lhs => rw [he]
      rw [zpow_natCast, Units.val_pow_eq_pow_val]

lemma aos59_hornerEval (src lamReg outReg : ℕ) : AoS59 (hornerEvalFn src lamReg outReg) := by
  unfold hornerEvalFn
  have hrev : AoS59 (fun st : Ctrl × List Row => (st.1, st.2.reverse)) :=
    ⟨fun _ _ _ _ _ hv => ⟨hv.1, by simp [hv.2.1], fun r hr => hv.2.2 r (List.mem_reverse.mp hr)⟩,
     fun _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩
  exact hrev.rcomp ((aos59_runScan 15 src lamReg outReg).rcomp (hrev.rcomp (aos59_zeroSReg outReg)))

lemma hornerEvalFn_getSReg_ne {src lamReg outReg L B : ℕ} {ctx : RingCtx} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx L B c rs) {sr : ℕ} (hsr : sr < numSRegs) (hne : sr ≠ outReg) :
    getSReg (hornerEvalFn src lamReg outReg (c, rs)).1 sr = getSReg c sr := by
  unfold hornerEvalFn
  dsimp only [Function.comp_apply]
  have hv0 := validPres_zeroSReg outReg ctx L B c rs hv
  have hv_rev : ValidState ctx L B (zeroSRegFn outReg c) rs.reverse :=
    ⟨hv0.1, by simp [hv.2.1], fun r hr => hv.2.2 r (List.mem_reverse.mp hr)⟩
  rw [runScanFn_getSReg_ne (op := 15) (a := src) (b := lamReg) (c := outReg) hv_rev hsr
    ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => hne⟩]
  have hlen : sr < c.2.2.length := by rw [hv.1.2.2.2.2.2.2.1]; exact hsr
  exact getSReg_setSReg_ne hlen hne

end LiftedBridge

/-! ### Sharp Degree-`(1, 2)` Realization (`NodeMemRealizes` & `NodeMemStep`) -/

section NodeMemCombinators

/-- Sharp degree-`(1, 2)` space-bounded `StackVM.Machine` realization on `smallMemStore x st s u`:
- Time: `C * (Mlen + L + 1) * (L + 1)^2 * (D_unit ctx B + Wx + 2)^k`
  (gives `O(overhead * (K_deg + 1)^3)` per node, hence `O(overhead * Y^8)` across `N` nodes!)
- Space: `arrayWidthBound ctx L + memWidthBound ctx Mlen + s.length + u.length + C * (D_unit ctx B + Wx + 2)^k` -/
def NodeMemRealizes {α : Type} [Pack α] (F : α × MemState → α × MemState) : Prop :=
  ∃ M : StackVM.Machine, ∃ C k : ℕ,
    ∀ (ctx : RingCtx) (L B Mlen Wx : ℕ) (x : α) (st : MemState) (s u : Word),
      ValidMemState ctx L B Mlen st →
      (encode x).width ≤ Wx →
      let res := F (x, st)
      SpaceRuns M
        (smallMemStore x st s u)
        (smallMemStore res.1 res.2 s u)
        (C * (Mlen + L + 1) * (L + 1) ^ 2 * (D_unit ctx B + Wx + 2) ^ k)
        (arrayWidthBound ctx L + memWidthBound ctx Mlen + s.length + u.length +
          C * (D_unit ctx B + Wx + 2) ^ k)

/-- Bundled validity + sharp `NodeMemRealizes` for flat `let`-chain composition. -/
structure NodeMemStep {α : Type} [Pack α] (F : α × MemState → α × MemState) : Prop where
  vp : SmallMemValidPres F
  rel : NodeMemRealizes F

private lemma node_fac_pos (Mlen L : ℕ) : 1 ≤ (Mlen + L + 1) * (L + 1) ^ 2 :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_pow 2 (L + 1) (Nat.succ_pos L))

private lemma node_dunit_le (ctx : RingCtx) (B Wx : ℕ) :
    D_unit ctx B ≤ D_unit ctx B + Wx + 2 := by omega

theorem NodeMemRealizes.ofPT {α : Type} [Pack α] {f : α × Ctrl → α × Ctrl}
    (hf : P (fun p : α × Ctrl => encode p) f) :
    NodeMemRealizes (fun p : α × MemState =>
      let res := f (p.1, p.2.1)
      (res.1, (res.2, p.2.2.1, p.2.2.2))) := by
  obtain ⟨M, k, hM⟩ := withSmall_PT hf
  refine ⟨M, 10 * 4 ^ k + 4, k + 1, fun ctx L B Mlen Wx x st s u hv hwx => ?_⟩
  have hrun := hM x st s u
  have hw_c : (encode st.1).width ≤ ctrlWidthBound ctx B := width_encode_ctrl_le hv.1.1
  have hcw_le : ctrlWidthBound ctx B ≤ D_unit ctx B := by unfold D_unit; omega
  have hw_p : (encode (x, st.1)).width + 2 ≤ 2 * (D_unit ctx B + Wx + 2) := by
    change (encode x).width + (encode st.1).width + 1 + 2 ≤ _; omega
  have hpow : ((encode (x, st.1)).width + 2) ^ k ≤ 4 ^ k * (D_unit ctx B + Wx + 2) ^ (k + 1) := by
    calc ((encode (x, st.1)).width + 2) ^ k
        ≤ (2 * (D_unit ctx B + Wx + 2)) ^ k := Nat.pow_le_pow_left hw_p k
      _ = 2 ^ k * (D_unit ctx B + Wx + 2) ^ k := mul_pow 2 _ k
      _ ≤ 4 ^ k * (D_unit ctx B + Wx + 2) ^ (k + 1) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) k)
            (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))
  have hbase_le : D_unit ctx B + Wx + 2 ≤ (D_unit ctx B + Wx + 2) ^ (k + 1) :=
    Nat.le_self_pow (Nat.succ_ne_zero k) _
  have hw_rs : (arrayBits (st.2.1.map encode)).length ≤ arrayWidthBound ctx L := by
    have h1 := arrayBits_length_le (st.2.1.map encode) (rowWidthBound ctx) (fun t ht => by
      rw [List.mem_map] at ht; obtain ⟨r, hr, rfl⟩ := ht; exact width_encode_row_le (hv.1.2.2 r hr))
    rw [List.length_map, hv.1.2.1] at h1; exact h1
  have hw_mem : (arrayBits (st.2.2.map encode)).length ≤ memWidthBound ctx Mlen :=
    arrayBits_mem_length_le hv.2.1 hv.2.2.1
  refine hrun.mono ?_ ?_
  · have h1 := node_fac_pos Mlen L
    have h2 : 4 ^ k * (D_unit ctx B + Wx + 2) ^ (k + 1) ≤
        (10 * 4 ^ k + 4) * (Mlen + L + 1) * (L + 1) ^ 2 * (D_unit ctx B + Wx + 2) ^ (k + 1) := by
      have ha : (10 * 4 ^ k + 4) * (Mlen + L + 1) * (L + 1) ^ 2 =
          (10 * 4 ^ k + 4) * ((Mlen + L + 1) * (L + 1) ^ 2) := by ring
      rw [ha]
      calc 4 ^ k * (D_unit ctx B + Wx + 2) ^ (k + 1)
          = (4 ^ k * 1) * (D_unit ctx B + Wx + 2) ^ (k + 1) := by ring
        _ ≤ ((10 * 4 ^ k + 4) * ((Mlen + L + 1) * (L + 1) ^ 2)) * (D_unit ctx B + Wx + 2) ^ (k + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) h1)
    exact hpow.trans h2
  · simp only [List.length_append]
    have ha : 2 * (encode (x, st.1)).width ≤ 4 * (D_unit ctx B + Wx + 2) ^ (k + 1) :=
      (show 2 * (encode (x, st.1)).width ≤ 4 * (D_unit ctx B + Wx + 2) by omega).trans
        (Nat.mul_le_mul_left 4 hbase_le)
    have hb : 2 * ((encode (x, st.1)).width + 2) ^ k ≤ 2 * 4 ^ k * (D_unit ctx B + Wx + 2) ^ (k + 1) := by
      calc 2 * ((encode (x, st.1)).width + 2) ^ k
          ≤ 2 * (4 ^ k * (D_unit ctx B + Wx + 2) ^ (k + 1)) := Nat.mul_le_mul_left 2 hpow
        _ = 2 * 4 ^ k * (D_unit ctx B + Wx + 2) ^ (k + 1) := by ring
    have hc : (10 * 4 ^ k + 4) * (D_unit ctx B + Wx + 2) ^ (k + 1) =
        10 * 4 ^ k * (D_unit ctx B + Wx + 2) ^ (k + 1) + 4 * (D_unit ctx B + Wx + 2) ^ (k + 1) := by ring
    have hd : 2 * 4 ^ k * (D_unit ctx B + Wx + 2) ^ (k + 1) ≤
        10 * 4 ^ k * (D_unit ctx B + Wx + 2) ^ (k + 1) := Nat.mul_le_mul_right _ (by omega)
    omega

theorem NodeMemRealizes.congr {α : Type} [Pack α]
    {f g : α × MemState → α × MemState} (h : NodeMemRealizes f) (heq : ∀ p, f p = g p) :
    NodeMemRealizes g := by
  have : f = g := funext heq; subst this; exact h

private lemma validCtrl_ireg4 {ctx : RingCtx} {L B : ℕ} {c : Ctrl} (h : ValidCtrl ctx L B c) :
    getIReg c 4 = L := h.2.2.2.2.2.1

theorem NodeMemRealizes.ofAoS {α : Type} [Pack α] {F : Ctrl × List Row → Ctrl × List Row} {deg : ℕ}
    (hF : Realizes F deg) (hdeg : deg ≤ 2 := by omega) :
    NodeMemRealizes (fun p : α × MemState => (p.1, liftAoS F p.2)) := by
  obtain ⟨M, C, k, hM⟩ := withSmall_AoS (α := α) hF
  refine ⟨M, C + 40, k + 1, fun ctx L B Mlen Wx x st s u hv hwx => ?_⟩
  have hrun := hM ctx L B x st s u hv.1
  have hbase_pos : 1 ≤ D_unit ctx B + Wx + 2 := by omega
  have hpow_d : D_unit ctx B ^ k ≤ (D_unit ctx B + Wx + 2) ^ (k + 1) :=
    (Nat.pow_le_pow_left (node_dunit_le ctx B Wx) k).trans
      (Nat.pow_le_pow_right hbase_pos (Nat.le_succ k))
  have hbase_le : D_unit ctx B + Wx + 2 ≤ (D_unit ctx B + Wx + 2) ^ (k + 1) :=
    Nat.le_self_pow (Nat.succ_ne_zero k) _
  have hdeg_le : (L + 1) ^ deg ≤ (Mlen + L + 1) * (L + 1) ^ 2 := by
    calc (L + 1) ^ deg ≤ (L + 1) ^ 2 := Nat.pow_le_pow_right (Nat.succ_pos L) hdeg
      _ = 1 * (L + 1) ^ 2 := (one_mul _).symm
      _ ≤ (Mlen + L + 1) * (L + 1) ^ 2 := Nat.mul_le_mul_right _ (Nat.succ_pos _)
  have hfac := node_fac_pos Mlen L
  have hcw_le : ctrlWidthBound ctx B ≤ D_unit ctx B := by unfold D_unit; omega
  have hw_mem : (arrayBits (st.2.2.map encode)).length ≤ memWidthBound ctx Mlen :=
    arrayBits_mem_length_le hv.2.1 hv.2.2.1
  refine hrun.mono ?_ ?_
  · have h1 : C * (L + 1) ^ deg * D_unit ctx B ^ k ≤
        C * (Mlen + L + 1) * (L + 1) ^ 2 * (D_unit ctx B + Wx + 2) ^ (k + 1) := by
      have ha : C * (Mlen + L + 1) * (L + 1) ^ 2 = C * ((Mlen + L + 1) * (L + 1) ^ 2) := by ring
      rw [ha]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left C hdeg_le) hpow_d
    have h2 : 12 * (encode x).width + 8 ≤
        40 * (Mlen + L + 1) * (L + 1) ^ 2 * (D_unit ctx B + Wx + 2) ^ (k + 1) := by
      have ha : 40 * (Mlen + L + 1) * (L + 1) ^ 2 = 40 * ((Mlen + L + 1) * (L + 1) ^ 2) := by ring
      rw [ha]
      calc 12 * (encode x).width + 8 ≤ 40 * (D_unit ctx B + Wx + 2) := by omega
        _ ≤ (40 * 1) * (D_unit ctx B + Wx + 2) ^ (k + 1) := by
            rw [mul_one]; exact Nat.mul_le_mul_left 40 hbase_le
        _ ≤ (40 * ((Mlen + L + 1) * (L + 1) ^ 2)) * (D_unit ctx B + Wx + 2) ^ (k + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 40 hfac)
    have h3 : (C + 40) * (Mlen + L + 1) * (L + 1) ^ 2 * (D_unit ctx B + Wx + 2) ^ (k + 1) =
        C * (Mlen + L + 1) * (L + 1) ^ 2 * (D_unit ctx B + Wx + 2) ^ (k + 1) +
        40 * (Mlen + L + 1) * (L + 1) ^ 2 * (D_unit ctx B + Wx + 2) ^ (k + 1) := by ring
    omega
  · simp only [List.length_append]
    have h1 : C * D_unit ctx B ^ k ≤ C * (D_unit ctx B + Wx + 2) ^ (k + 1) :=
      Nat.mul_le_mul_left C hpow_d
    have h2 : 16 * (encode x).width + 4 * ctrlWidthBound ctx B + 20 ≤
        40 * (D_unit ctx B + Wx + 2) ^ (k + 1) :=
      (show 16 * (encode x).width + 4 * ctrlWidthBound ctx B + 20 ≤
        40 * (D_unit ctx B + Wx + 2) by omega).trans (Nat.mul_le_mul_left 40 hbase_le)
    have h3 : (C + 40) * (D_unit ctx B + Wx + 2) ^ (k + 1) =
        C * (D_unit ctx B + Wx + 2) ^ (k + 1) + 40 * (D_unit ctx B + Wx + 2) ^ (k + 1) := by ring
    omega

theorem NodeMemRealizes.ofMem {α : Type} [Pack α] {G : MemState → MemState} {dM dL : ℕ}
    (hG : MemRealizes G dM dL) (hdM : dM ≤ 1 := by omega) (hdL : dL ≤ 2 := by omega) :
    NodeMemRealizes (fun p : α × MemState => (p.1, G p.2)) := by
  obtain ⟨M, C, k, hM⟩ := withSmall_Mem (α := α) (hG.mono hdM hdL)
  refine ⟨M, C + 40, k + 1, fun ctx L B Mlen Wx x st s u hv hwx => ?_⟩
  have hrun := hM ctx L B Mlen x st s u hv
  have hbase_pos : 1 ≤ D_unit ctx B + Wx + 2 := by omega
  have hpow_d : D_unit ctx B ^ k ≤ (D_unit ctx B + Wx + 2) ^ (k + 1) :=
    (Nat.pow_le_pow_left (node_dunit_le ctx B Wx) k).trans
      (Nat.pow_le_pow_right hbase_pos (Nat.le_succ k))
  have hbase_le : D_unit ctx B + Wx + 2 ≤ (D_unit ctx B + Wx + 2) ^ (k + 1) :=
    Nat.le_self_pow (Nat.succ_ne_zero k) _
  have hfac := node_fac_pos Mlen L
  have hcw_le : ctrlWidthBound ctx B ≤ D_unit ctx B := by unfold D_unit; omega
  refine hrun.mono ?_ ?_
  · simp only [pow_one]
    have h1 : C * (Mlen + L + 1) * (L + 1) ^ 2 * D_unit ctx B ^ k ≤
        C * (Mlen + L + 1) * (L + 1) ^ 2 * (D_unit ctx B + Wx + 2) ^ (k + 1) :=
      Nat.mul_le_mul_left _ hpow_d
    have h2 : 12 * (encode x).width + 8 ≤
        40 * (Mlen + L + 1) * (L + 1) ^ 2 * (D_unit ctx B + Wx + 2) ^ (k + 1) := by
      have ha : 40 * (Mlen + L + 1) * (L + 1) ^ 2 = 40 * ((Mlen + L + 1) * (L + 1) ^ 2) := by ring
      rw [ha]
      calc 12 * (encode x).width + 8 ≤ 40 * (D_unit ctx B + Wx + 2) := by omega
        _ ≤ (40 * 1) * (D_unit ctx B + Wx + 2) ^ (k + 1) := by
            rw [mul_one]; exact Nat.mul_le_mul_left 40 hbase_le
        _ ≤ (40 * ((Mlen + L + 1) * (L + 1) ^ 2)) * (D_unit ctx B + Wx + 2) ^ (k + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 40 hfac)
    have h3 : (C + 40) * (Mlen + L + 1) * (L + 1) ^ 2 * (D_unit ctx B + Wx + 2) ^ (k + 1) =
        C * (Mlen + L + 1) * (L + 1) ^ 2 * (D_unit ctx B + Wx + 2) ^ (k + 1) +
        40 * (Mlen + L + 1) * (L + 1) ^ 2 * (D_unit ctx B + Wx + 2) ^ (k + 1) := by ring
    omega
  · have h1 : C * D_unit ctx B ^ k ≤ C * (D_unit ctx B + Wx + 2) ^ (k + 1) :=
      Nat.mul_le_mul_left C hpow_d
    have h2 : 16 * (encode x).width + 4 * ctrlWidthBound ctx B + 20 ≤
        40 * (D_unit ctx B + Wx + 2) ^ (k + 1) :=
      (show 16 * (encode x).width + 4 * ctrlWidthBound ctx B + 20 ≤
        40 * (D_unit ctx B + Wx + 2) by omega).trans (Nat.mul_le_mul_left 40 hbase_le)
    have h3 : (C + 40) * (D_unit ctx B + Wx + 2) ^ (k + 1) =
        C * (D_unit ctx B + Wx + 2) ^ (k + 1) + 40 * (D_unit ctx B + Wx + 2) ^ (k + 1) := by ring
    omega

theorem NodeMemRealizes.seq {α : Type} [Pack α] {F₁ F₂ : α × MemState → α × MemState}
    (h₁ : NodeMemRealizes F₁) (hp₁ : SmallMemValidPres F₁) (h₂ : NodeMemRealizes F₂) :
    NodeMemRealizes (F₂ ∘ F₁) := by
  obtain ⟨M₁, C₁, k₁, hM₁⟩ := h₁
  obtain ⟨M₂, C₂, k₂, hM₂⟩ := h₂
  refine ⟨M₁.seq M₂, C₁ + C₂, max k₁ k₂, fun ctx L B Mlen Wx x st s u hv hwx => ?_⟩
  have hbase_pos : 1 ≤ D_unit ctx B + Wx + 2 := by omega
  have hk₁ := Nat.pow_le_pow_right hbase_pos (le_max_left k₁ k₂)
  have hk₂ := Nat.pow_le_pow_right hbase_pos (le_max_right k₁ k₂)
  obtain ⟨hv1, hw1⟩ := hp₁ ctx L B Mlen Wx x st hv hwx
  have hr1 := hM₁ ctx L B Mlen Wx x st s u hv hwx
  have hr2 := hM₂ ctx L B Mlen Wx (F₁ (x, st)).1 (F₁ (x, st)).2 s u hv1 hw1
  refine (seq_space hr1 hr2).mono ?_ ?_
  · have h1 := Nat.mul_le_mul_left (C₁ * (Mlen + L + 1) * (L + 1) ^ 2) hk₁
    have h2 := Nat.mul_le_mul_left (C₂ * (Mlen + L + 1) * (L + 1) ^ 2) hk₂
    have hadd : (C₁ + C₂) * (Mlen + L + 1) * (L + 1) ^ 2 * (D_unit ctx B + Wx + 2) ^ max k₁ k₂ =
        C₁ * (Mlen + L + 1) * (L + 1) ^ 2 * (D_unit ctx B + Wx + 2) ^ max k₁ k₂ +
        C₂ * (Mlen + L + 1) * (L + 1) ^ 2 * (D_unit ctx B + Wx + 2) ^ max k₁ k₂ := by ring
    omega
  · have h1 : C₁ * (D_unit ctx B + Wx + 2) ^ k₁ ≤ (C₁ + C₂) * (D_unit ctx B + Wx + 2) ^ max k₁ k₂ :=
      Nat.mul_le_mul (Nat.le_add_right _ _) hk₁
    have h2 : C₂ * (D_unit ctx B + Wx + 2) ^ k₂ ≤ (C₁ + C₂) * (D_unit ctx B + Wx + 2) ^ max k₁ k₂ :=
      Nat.mul_le_mul (Nat.le_add_left _ _) hk₂
    omega

theorem NodeMemRealizes.ifElse {α : Type} [Pack α] {cond : α × Ctrl → Bool}
    {F_T F_F : α × MemState → α × MemState}
    (hcond : P (fun p : α × Ctrl => encode p) cond)
    (hT : NodeMemRealizes F_T) (hF : NodeMemRealizes F_F) :
    NodeMemRealizes (fun p : α × MemState =>
      if cond (p.1, p.2.1) then F_T p else F_F p) := by
  obtain ⟨M_c, k_c, hMc⟩ := P_spaceRuns_tight (X := fun p : α × Ctrl => encode p)
    (f := fun p => (cond p, p)) (hcond.pair (P.input _))
  obtain ⟨M_T, C_T, k_T, hMT⟩ := hT
  obtain ⟨M_F, C_F, k_F, hMF⟩ := hF
  let kMax := max k_c (max k_T k_F) + 1
  refine ⟨ctrlIf M_c M_T M_F, 10 * 4 ^ k_c + C_T + C_F + 20, kMax,
    fun ctx L B Mlen Wx x st s u hv hwx => ?_⟩
  let tail := arrayBits (st.2.1.map encode) ++ (arrayBits (st.2.2.map encode) ++ s)
  have hbase_pos : 1 ≤ D_unit ctx B + Wx + 2 := by omega
  have hbase_le : D_unit ctx B + Wx + 2 ≤ (D_unit ctx B + Wx + 2) ^ kMax :=
    Nat.le_self_pow (by dsimp only [kMax]; omega) _
  have hw_c : (encode st.1).width ≤ ctrlWidthBound ctx B := width_encode_ctrl_le hv.1.1
  have hcw_le : ctrlWidthBound ctx B ≤ D_unit ctx B := by unfold D_unit; omega
  have hw_p : (encode (x, st.1)).width + 2 ≤ 2 * (D_unit ctx B + Wx + 2) := by
    change (encode x).width + (encode st.1).width + 1 + 2 ≤ _; omega
  have hpow_c : ((encode (x, st.1)).width + 2) ^ k_c ≤ 4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax := by
    calc ((encode (x, st.1)).width + 2) ^ k_c
        ≤ (2 * (D_unit ctx B + Wx + 2)) ^ k_c := Nat.pow_le_pow_left hw_p k_c
      _ = 2 ^ k_c * (D_unit ctx B + Wx + 2) ^ k_c := mul_pow 2 _ k_c
      _ ≤ 4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) k_c)
            (Nat.pow_le_pow_right hbase_pos (by dsimp only [kMax]; omega))
  have hw_rs : (arrayBits (st.2.1.map encode)).length ≤ arrayWidthBound ctx L := by
    have h1 := arrayBits_length_le (st.2.1.map encode) (rowWidthBound ctx) (fun t ht => by
      rw [List.mem_map] at ht; obtain ⟨r, hr, rfl⟩ := ht; exact width_encode_row_le (hv.1.2.2 r hr))
    rw [List.length_map, hv.1.2.1] at h1; exact h1
  have hw_mem : (arrayBits (st.2.2.map encode)).length ≤ memWidthBound ctx Mlen :=
    arrayBits_mem_length_le hv.2.1 hv.2.2.1
  let W_big : ℕ := arrayWidthBound ctx L + memWidthBound ctx Mlen + s.length + u.length +
    (10 * 4 ^ k_c + C_T + C_F + 16) * (D_unit ctx B + Wx + 2) ^ kMax
  have hc_run : SpaceRuns M_c (io ((encode (x, st.1)).bits ++ tail) u)
      (io ((encode (cond (x, st.1), (x, st.1))).bits ++ tail) u)
      (4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax) W_big := by
    refine (hMc (x, st.1) tail u).mono hpow_c ?_
    dsimp only [tail, W_big]; simp only [List.length_append]
    have ha : 2 * (encode (x, st.1)).width ≤ 4 * (D_unit ctx B + Wx + 2) ^ kMax :=
      (show 2 * (encode (x, st.1)).width ≤ 4 * (D_unit ctx B + Wx + 2) by omega).trans
        (Nat.mul_le_mul_left 4 hbase_le)
    have hb : 2 * ((encode (x, st.1)).width + 2) ^ k_c ≤ 2 * 4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax := by
      calc 2 * ((encode (x, st.1)).width + 2) ^ k_c
          ≤ 2 * (4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax) := Nat.mul_le_mul_left 2 hpow_c
        _ = 2 * 4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax := by ring
    have hc : (10 * 4 ^ k_c + C_T + C_F + 16) * (D_unit ctx B + Wx + 2) ^ kMax =
        10 * 4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax + (C_T + C_F) * (D_unit ctx B + Wx + 2) ^ kMax +
        16 * (D_unit ctx B + Wx + 2) ^ kMax := by ring
    have hd : 2 * 4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax ≤ 10 * 4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hfac := node_fac_pos Mlen L
  have hW_add : W_big + 4 ≤ arrayWidthBound ctx L + memWidthBound ctx Mlen + s.length + u.length +
      (10 * 4 ^ k_c + C_T + C_F + 20) * (D_unit ctx B + Wx + 2) ^ kMax := by
    dsimp only [W_big]
    have h4 : 4 ≤ 4 * (D_unit ctx B + Wx + 2) ^ kMax := by
      have : 1 ≤ (D_unit ctx B + Wx + 2) ^ kMax := Nat.one_le_pow _ _ hbase_pos; omega
    have heq : (10 * 4 ^ k_c + C_T + C_F + 20) * (D_unit ctx B + Wx + 2) ^ kMax =
        (10 * 4 ^ k_c + C_T + C_F + 16) * (D_unit ctx B + Wx + 2) ^ kMax +
        4 * (D_unit ctx B + Wx + 2) ^ kMax := by ring
    omega
  have hcond_t : 4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax + 6 ≤
      (10 * 4 ^ k_c + 20) * (Mlen + L + 1) * (L + 1) ^ 2 * (D_unit ctx B + Wx + 2) ^ kMax := by
    have h6 : 6 ≤ 20 * (D_unit ctx B + Wx + 2) ^ kMax := by omega
    have ha : 4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax + 6 ≤ (10 * 4 ^ k_c + 20) * (D_unit ctx B + Wx + 2) ^ kMax := by
      have : (10 * 4 ^ k_c + 20) * (D_unit ctx B + Wx + 2) ^ kMax =
          10 * 4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax + 20 * (D_unit ctx B + Wx + 2) ^ kMax := by ring
      have : 4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax ≤ 10 * 4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hrw : (10 * 4 ^ k_c + 20) * (Mlen + L + 1) * (L + 1) ^ 2 =
        (10 * 4 ^ k_c + 20) * ((Mlen + L + 1) * (L + 1) ^ 2) := by ring
    rw [hrw]
    calc 4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax + 6
        ≤ ((10 * 4 ^ k_c + 20) * 1) * (D_unit ctx B + Wx + 2) ^ kMax := by rwa [mul_one]
      _ ≤ ((10 * 4 ^ k_c + 20) * ((Mlen + L + 1) * (L + 1) ^ 2)) * (D_unit ctx B + Wx + 2) ^ kMax :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hfac)
  have hsplit_t : (10 * 4 ^ k_c + C_T + C_F + 20) * (Mlen + L + 1) * (L + 1) ^ 2 * (D_unit ctx B + Wx + 2) ^ kMax =
      (10 * 4 ^ k_c + 20) * (Mlen + L + 1) * (L + 1) ^ 2 * (D_unit ctx B + Wx + 2) ^ kMax +
      C_T * (Mlen + L + 1) * (L + 1) ^ 2 * (D_unit ctx B + Wx + 2) ^ kMax +
      C_F * (Mlen + L + 1) * (L + 1) ^ 2 * (D_unit ctx B + Wx + 2) ^ kMax := by ring
  cases hcond_val : cond (x, st.1)
  · dsimp only; rw [hcond_val]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hpowF := Nat.pow_le_pow_right hbase_pos (show k_F ≤ kMax by dsimp only [kMax]; omega)
    have hFrun : SpaceRuns M_F (io ((encode (x, st.1)).bits ++ tail) u)
        (smallMemStore (F_F (x, st)).1 (F_F (x, st)).2 s u)
        (C_F * (Mlen + L + 1) * (L + 1) ^ 2 * (D_unit ctx B + Wx + 2) ^ kMax) W_big := by
      refine (hMF ctx L B Mlen Wx x st s u hv hwx).mono (Nat.mul_le_mul_left _ hpowF) ?_
      dsimp only [W_big]
      have := Nat.mul_le_mul (show C_F ≤ 10 * 4 ^ k_c + C_T + C_F + 16 by omega) hpowF
      omega
    refine (ctrlIf_false_space M_c M_T M_F cond (x, st.1) tail u _ _ _ W_big hcond_val hc_run hFrun).mono
      (by omega) hW_add
  · dsimp only; rw [hcond_val]; simp only [↓reduceIte]
    have hpowT := Nat.pow_le_pow_right hbase_pos (show k_T ≤ kMax by dsimp only [kMax]; omega)
    have hTrun : SpaceRuns M_T (io ((encode (x, st.1)).bits ++ tail) u)
        (smallMemStore (F_T (x, st)).1 (F_T (x, st)).2 s u)
        (C_T * (Mlen + L + 1) * (L + 1) ^ 2 * (D_unit ctx B + Wx + 2) ^ kMax) W_big := by
      refine (hMT ctx L B Mlen Wx x st s u hv hwx).mono (Nat.mul_le_mul_left _ hpowT) ?_
      dsimp only [W_big]
      have := Nat.mul_le_mul (show C_T ≤ 10 * 4 ^ k_c + C_T + C_F + 16 by omega) hpowT
      omega
    refine (ctrlIf_true_space M_c M_T M_F cond (x, st.1) tail u _ _ _ W_big hcond_val hc_run hTrun).mono
      (by omega) hW_add

/-- Generic bounded `for`-loop realization in `NodeMemRealizes`: handles wrap (`init`),
`ctrlWhile` (`cond`, `step` for `N x` iterations with polynomial loop-state width `Cw * (D+Wx+2)^dw`),
and unwrap (`finish`), preserving sharp degree `(Mlen + L + 1) * (L + 1)^2` and linear space! -/
theorem NodeMemRealizes.forLoop {α β : Type} [Pack α] [Pack β]
    {init : α → β} {cond : β → Bool} {step : β × MemState → β × MemState} {finish : β → α}
    (N : α → ℕ) (Cw dw : ℕ)
    (hinit : P (fun x : α => encode x) init)
    (hcond : P (fun y : β => encode y) cond)
    (hstep : NodeMemRealizes step)
    (hfin : P (fun y : β => encode y) finish)
    (hN_le : ∀ ctx L B Mlen Wx x st, ValidMemState ctx L B Mlen st → (encode x).width ≤ Wx →
      N x ≤ Cw * (D_unit ctx B + Wx + 2) ^ dw)
    (hiter_valid : ∀ ctx L B Mlen Wx x st, ValidMemState ctx L B Mlen st → (encode x).width ≤ Wx →
      ∀ j ≤ N x,
        ValidMemState ctx L B Mlen (step^[j] (init x, st)).2 ∧
        (encode (step^[j] (init x, st)).1).width ≤ Cw * (D_unit ctx B + Wx + 2) ^ dw)
    (hgo : ∀ ctx L B Mlen Wx x st, ValidMemState ctx L B Mlen st → (encode x).width ≤ Wx →
      ∀ j < N x, cond (step^[j] (init x, st)).1 = true)
    (hend : ∀ ctx L B Mlen Wx x st, ValidMemState ctx L B Mlen st → (encode x).width ≤ Wx →
      cond (step^[N x] (init x, st)).1 = false) :
    NodeMemRealizes (fun p : α × MemState =>
      let res := step^[N p.1] (init p.1, p.2)
      (finish res.1, res.2)) := by
  have hwrap_P : P (fun p : α × Ctrl => encode p) (fun p => (init p.1, p.2)) :=
    (hinit.pull (P.input _).fst).pair (P.input _).snd
  have hcond_P : P (fun p : β × Ctrl => encode p) (fun p => (cond p.1, p)) :=
    (hcond.pull (P.input _).fst).pair (P.input _)
  have hfin_P : P (fun p : β × Ctrl => encode p) (fun p => (finish p.1, p.2)) :=
    (hfin.pull (P.input _).fst).pair (P.input _).snd
  obtain ⟨M_w, k_w, hMw⟩ := P_spaceRuns_tight hwrap_P
  obtain ⟨M_c, k_c, hMc⟩ := P_spaceRuns_tight hcond_P
  obtain ⟨M_f, k_f, hMf⟩ := P_spaceRuns_tight hfin_P
  obtain ⟨M_b, C_b, k_b, hMb⟩ := hstep
  let kMax := max (max k_w k_c) (max k_f k_b) + 1
  let d1 := max dw 1
  let A := Cw + 3
  refine ⟨M_w.seq ((ctrlWhile M_c M_b).seq M_f),
    A * (A ^ kMax * C_b + 4 * A ^ kMax + 14), d1 * kMax + d1,
    fun ctx L B Mlen Wx x st s u hv hwx => ?_⟩
  set Xbase := D_unit ctx B + Wx + 2
  have hX2 : 2 ≤ Xbase := by dsimp only [Xbase]; omega
  have hX1 : 1 ≤ Xbase := by omega
  have hXd1 : Xbase ≤ Xbase ^ d1 := Nat.le_self_pow (by dsimp only [d1]; omega) Xbase
  set Wy := Cw * Xbase ^ dw
  have hWy_le : Wy ≤ Cw * Xbase ^ d1 :=
    Nat.mul_le_mul_left Cw (Nat.pow_le_pow_right hX1 (le_max_left dw 1))
  have hcw_le : ctrlWidthBound ctx B ≤ D_unit ctx B := by unfold D_unit; omega
  have hA3 : 3 ≤ A := by dsimp only [A]; omega
  have hA_le_Ak : A ≤ A ^ kMax := Nat.le_self_pow (by dsimp only [kMax]; omega) A
  have hAk_pos : 1 ≤ A ^ kMax := Nat.one_le_pow _ _ (by omega)
  set P0 := Xbase ^ (d1 * kMax)
  have hP0_pos : 1 ≤ P0 := Nat.one_le_pow _ _ hX1
  have hXd1_le_P0 : Xbase ^ d1 ≤ P0 :=
    Nat.pow_le_pow_right hX1 (by
      have : d1 * 1 ≤ d1 * kMax := Nat.mul_le_mul_left d1 (by dsimp only [kMax]; omega)
      omega)
  have hpowA : ∀ {v e : ℕ}, v ≤ A * Xbase ^ d1 → e ≤ kMax → v ^ e ≤ A ^ kMax * P0 := by
    intro v e hv_le he_le
    calc v ^ e ≤ (A * Xbase ^ d1) ^ e := Nat.pow_le_pow_left hv_le e
      _ = A ^ e * (Xbase ^ d1) ^ e := mul_pow A (Xbase ^ d1) e
      _ = A ^ e * Xbase ^ (d1 * e) := by rw [← pow_mul]
      _ ≤ A ^ kMax * P0 :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) he_le)
            (Nat.pow_le_pow_right hX1 (Nat.mul_le_mul_left d1 he_le))
  set F := (Mlen + L + 1) * (L + 1) ^ 2
  have hF_pos : 1 ≤ F := node_fac_pos Mlen L
  let W_big := arrayWidthBound ctx L + memWidthBound ctx Mlen + s.length + u.length +
    (10 * A ^ kMax + A ^ kMax * C_b + 10) * P0
  have hiter := hiter_valid ctx L B Mlen Wx x st hv hwx
  have hN : N x ≤ Wy := hN_le ctx L B Mlen Wx x st hv hwx
  let cs : ℕ → β × Ctrl := fun j => ((step^[j] (init x, st)).1, (step^[j] (init x, st)).2.1)
  let rests : ℕ → Word := fun j =>
    arrayBits ((step^[j] (init x, st)).2.2.1.map encode) ++
      (arrayBits ((step^[j] (init x, st)).2.2.2.map encode) ++ s)
  have hwrap_w : (encode (x, st.1)).width + 2 ≤ A * Xbase ^ d1 := by
    have hwc := width_encode_ctrl_le hv.1.1
    change (encode x).width + (encode st.1).width + 1 + 2 ≤ A * Xbase ^ d1
    have h2X : 2 * Xbase ≤ A * Xbase ^ d1 := Nat.mul_le_mul (by omega) hXd1
    have hwx_X : (encode x).width + (encode st.1).width + 3 ≤ 2 * Xbase := by dsimp only [Xbase]; omega
    omega
  have hWrap : SpaceRuns M_w (smallMemStore x st s u) (io ((encode (cs 0)).bits ++ rests 0) u)
      (A ^ kMax * P0) W_big := by
    have hpow := hpowA (e := k_w) hwrap_w (by dsimp only [kMax]; omega)
    have hw_rs : (arrayBits (st.2.1.map encode)).length ≤ arrayWidthBound ctx L := by
      have h1 := arrayBits_length_le _ (rowWidthBound ctx) (fun t ht => by
        rw [List.mem_map] at ht; obtain ⟨r, hr, rfl⟩ := ht; exact width_encode_row_le (hv.1.2.2 r hr))
      rw [List.length_map, hv.1.2.1] at h1; exact h1
    have hw_mem : (arrayBits (st.2.2.map encode)).length ≤ memWidthBound ctx Mlen :=
      arrayBits_mem_length_le hv.2.1 hv.2.2.1
    refine (hMw (x, st.1) (rests 0) u).mono hpow ?_
    dsimp only [rests, W_big]; simp only [Function.iterate_zero_apply, List.length_append]
    have h1 : 2 * (encode (x, st.1)).width ≤ 2 * A ^ kMax * P0 := by
      calc 2 * (encode (x, st.1)).width ≤ 2 * (A * Xbase ^ d1) := by omega
        _ ≤ 2 * (A ^ kMax * P0) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hA_le_Ak hXd1_le_P0)
        _ = 2 * A ^ kMax * P0 := by ring
    have h2 : 2 * ((encode (x, st.1)).width + 2) ^ k_w ≤ 2 * A ^ kMax * P0 := by
      calc 2 * ((encode (x, st.1)).width + 2) ^ k_w ≤ 2 * (A ^ kMax * P0) := Nat.mul_le_mul_left 2 hpow
        _ = 2 * A ^ kMax * P0 := by ring
    have h24 : 2 * A ^ kMax * P0 + 2 * A ^ kMax * P0 = 4 * A ^ kMax * P0 := by ring
    have h3 : (10 * A ^ kMax + A ^ kMax * C_b + 10) * P0 =
        10 * A ^ kMax * P0 + A ^ kMax * C_b * P0 + 10 * P0 := by ring
    have h4 : 4 * A ^ kMax * P0 ≤ 10 * A ^ kMax * P0 := Nat.mul_le_mul_right _ (by omega)
    omega
  have hcs_w : ∀ j ≤ N x, (encode (cs j)).width + 2 ≤ A * Xbase ^ d1 := fun j hj => by
    obtain ⟨hvj, hwj⟩ := hiter j hj
    change (encode (step^[j] (init x, st)).1).width ≤ Wy at hwj
    have hwc : (encode (cs j).2).width ≤ ctrlWidthBound ctx B := width_encode_ctrl_le hvj.1.1
    change (encode (step^[j] (init x, st)).1).width + (encode (cs j).2).width + 1 + 2 ≤ A * Xbase ^ d1
    have hsplit : A * Xbase ^ d1 = Cw * Xbase ^ d1 + 3 * Xbase ^ d1 := by dsimp only [A]; ring
    have hwc_X : (encode (cs j).2).width + 3 ≤ 3 * Xbase := by dsimp only [Xbase]; omega
    have h3X : 3 * Xbase ≤ 3 * Xbase ^ d1 := Nat.mul_le_mul_left 3 hXd1
    omega
  have hCond : ∀ j ≤ N x, SpaceRuns M_c (io ((encode (cs j)).bits ++ rests j) u)
      (io ((encode (cond (cs j).1, cs j)).bits ++ rests j) u) (A ^ kMax * P0) W_big := fun j hj => by
    obtain ⟨hvj, _⟩ := hiter j hj
    have hpow := hpowA (e := k_c) (hcs_w j hj) (by dsimp only [kMax]; omega)
    have hw_rs : (arrayBits ((step^[j] (init x, st)).2.2.1.map encode)).length ≤ arrayWidthBound ctx L := by
      have h1 := arrayBits_length_le _ (rowWidthBound ctx) (fun t ht => by
        rw [List.mem_map] at ht; obtain ⟨r, hr, rfl⟩ := ht; exact width_encode_row_le (hvj.1.2.2 r hr))
      rw [List.length_map, hvj.1.2.1] at h1; exact h1
    have hw_mem : (arrayBits ((step^[j] (init x, st)).2.2.2.map encode)).length ≤ memWidthBound ctx Mlen :=
      arrayBits_mem_length_le hvj.2.1 hvj.2.2.1
    refine (hMc (cs j) (rests j) u).mono hpow ?_
    dsimp only [rests, W_big]; simp only [List.length_append]
    have h1 : 2 * (encode (cs j)).width ≤ 2 * A ^ kMax * P0 := by
      have hcw := hcs_w j hj
      calc 2 * (encode (cs j)).width ≤ 2 * (A * Xbase ^ d1) := by omega
        _ ≤ 2 * (A ^ kMax * P0) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hA_le_Ak hXd1_le_P0)
        _ = 2 * A ^ kMax * P0 := by ring
    have h2 : 2 * ((encode (cs j)).width + 2) ^ k_c ≤ 2 * A ^ kMax * P0 := by
      calc 2 * ((encode (cs j)).width + 2) ^ k_c ≤ 2 * (A ^ kMax * P0) := Nat.mul_le_mul_left 2 hpow
        _ = 2 * A ^ kMax * P0 := by ring
    have h24 : 2 * A ^ kMax * P0 + 2 * A ^ kMax * P0 = 4 * A ^ kMax * P0 := by ring
    have h3 : (10 * A ^ kMax + A ^ kMax * C_b + 10) * P0 =
        10 * A ^ kMax * P0 + A ^ kMax * C_b * P0 + 10 * P0 := by ring
    have h4 : 4 * A ^ kMax * P0 ≤ 10 * A ^ kMax * P0 := Nat.mul_le_mul_right _ (by omega)
    omega
  have hBody : ∀ j < N x, SpaceRuns M_b (io ((encode (cs j)).bits ++ rests j) u)
      (io ((encode (cs (j + 1))).bits ++ rests (j + 1)) u) (A ^ kMax * C_b * F * P0) W_big := fun j hj => by
    obtain ⟨hvj, hwj⟩ := hiter j hj.le
    have hwy_b : D_unit ctx B + Wy + 2 ≤ A * Xbase ^ d1 := by
      have hsplit : A * Xbase ^ d1 = Cw * Xbase ^ d1 + 3 * Xbase ^ d1 := by dsimp only [A]; ring
      have hD_X : D_unit ctx B + 2 ≤ Xbase := by dsimp only [Xbase]; omega
      omega
    have hpow := hpowA (e := k_b) hwy_b (by dsimp only [kMax]; omega)
    have hr := hMb ctx L B Mlen Wy (step^[j] (init x, st)).1 (step^[j] (init x, st)).2 s u hvj hwj
    have hnext : step ((step^[j] (init x, st)).1, (step^[j] (init x, st)).2) =
        step^[j + 1] (init x, st) := by rw [Function.iterate_succ_apply']
    rw [hnext] at hr
    refine hr.mono ?_ ?_
    · calc C_b * (Mlen + L + 1) * (L + 1) ^ 2 * (D_unit ctx B + Wy + 2) ^ k_b
          = (C_b * F) * (D_unit ctx B + Wy + 2) ^ k_b := by dsimp only [F]; ring
        _ ≤ (C_b * F) * (A ^ kMax * P0) := Nat.mul_le_mul_left _ hpow
        _ = A ^ kMax * C_b * F * P0 := by ring
    · dsimp only [W_big]
      have h1 : C_b * (D_unit ctx B + Wy + 2) ^ k_b ≤ A ^ kMax * C_b * P0 := by
        calc C_b * (D_unit ctx B + Wy + 2) ^ k_b ≤ C_b * (A ^ kMax * P0) := Nat.mul_le_mul_left _ hpow
          _ = A ^ kMax * C_b * P0 := by ring
      have h2 : (10 * A ^ kMax + A ^ kMax * C_b + 10) * P0 =
          10 * A ^ kMax * P0 + A ^ kMax * C_b * P0 + 10 * P0 := by ring
      omega
  have hWhile := ctrlWhile_space M_c M_b (fun p : β × Ctrl => cond p.1) cs rests u (N x) _ _ W_big
    (fun j hj => hgo ctx L B Mlen Wx x st hv hwx j hj)
    (hend ctx L B Mlen Wx x st hv hwx) hCond hBody
  have hUnwrap : SpaceRuns M_f (io ((encode (cs (N x))).bits ++ rests (N x)) u)
      (smallMemStore (finish (step^[N x] (init x, st)).1) (step^[N x] (init x, st)).2 s u)
      (A ^ kMax * P0) W_big := by
    obtain ⟨hvf, _⟩ := hiter (N x) le_rfl
    have hpow := hpowA (e := k_f) (hcs_w (N x) le_rfl) (by dsimp only [kMax]; omega)
    have hw_rs : (arrayBits ((step^[N x] (init x, st)).2.2.1.map encode)).length ≤ arrayWidthBound ctx L := by
      have h1 := arrayBits_length_le _ (rowWidthBound ctx) (fun t ht => by
        rw [List.mem_map] at ht; obtain ⟨r, hr, rfl⟩ := ht; exact width_encode_row_le (hvf.1.2.2 r hr))
      rw [List.length_map, hvf.1.2.1] at h1; exact h1
    have hw_mem : (arrayBits ((step^[N x] (init x, st)).2.2.2.map encode)).length ≤ memWidthBound ctx Mlen :=
      arrayBits_mem_length_le hvf.2.1 hvf.2.2.1
    refine (hMf (cs (N x)) (rests (N x)) u).mono hpow ?_
    dsimp only [rests, W_big]; simp only [List.length_append]
    have h1 : 2 * (encode (cs (N x))).width ≤ 2 * A ^ kMax * P0 := by
      have hcw := hcs_w (N x) le_rfl
      calc 2 * (encode (cs (N x))).width ≤ 2 * (A * Xbase ^ d1) := by omega
        _ ≤ 2 * (A ^ kMax * P0) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hA_le_Ak hXd1_le_P0)
        _ = 2 * A ^ kMax * P0 := by ring
    have h2 : 2 * ((encode (cs (N x))).width + 2) ^ k_f ≤ 2 * A ^ kMax * P0 := by
      calc 2 * ((encode (cs (N x))).width + 2) ^ k_f ≤ 2 * (A ^ kMax * P0) := Nat.mul_le_mul_left 2 hpow
        _ = 2 * A ^ kMax * P0 := by ring
    have h24 : 2 * A ^ kMax * P0 + 2 * A ^ kMax * P0 = 4 * A ^ kMax * P0 := by ring
    have h3 : (10 * A ^ kMax + A ^ kMax * C_b + 10) * P0 =
        10 * A ^ kMax * P0 + A ^ kMax * C_b * P0 + 10 * P0 := by ring
    have h4 : 4 * A ^ kMax * P0 ≤ 10 * A ^ kMax * P0 := Nat.mul_le_mul_right _ (by omega)
    omega
  refine (seq_space hWrap (seq_space hWhile hUnwrap)).mono ?_ ?_
  · have hstep_le : A ^ kMax * C_b * F * P0 + A ^ kMax * P0 + 6 ≤
        (A ^ kMax * C_b + 4 * A ^ kMax + 14) * F * P0 := by
      have h1 : A ^ kMax * P0 + 6 ≤ (4 * A ^ kMax + 14) * F * P0 := by
        have ha : A ^ kMax * P0 + 6 ≤ (4 * A ^ kMax + 14) * P0 := by
          have : (4 * A ^ kMax + 14) * P0 = 4 * (A ^ kMax * P0) + 14 * P0 := by ring
          omega
        calc A ^ kMax * P0 + 6 ≤ ((4 * A ^ kMax + 14) * 1) * P0 := by rwa [mul_one]
          _ ≤ ((4 * A ^ kMax + 14) * F) * P0 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hF_pos)
      have h2 : (A ^ kMax * C_b + 4 * A ^ kMax + 14) * F * P0 =
          A ^ kMax * C_b * F * P0 + (4 * A ^ kMax + 14) * F * P0 := by ring
      omega
    have hrem_le : 3 * (A ^ kMax * P0) + 4 ≤ (A ^ kMax * C_b + 4 * A ^ kMax + 14) * F * P0 := by
      have ha : 3 * (A ^ kMax * P0) + 4 ≤ (A ^ kMax * C_b + 4 * A ^ kMax + 14) * P0 := by
        have : (A ^ kMax * C_b + 4 * A ^ kMax + 14) * P0 =
            A ^ kMax * C_b * P0 + 4 * (A ^ kMax * P0) + 14 * P0 := by ring
        omega
      calc 3 * (A ^ kMax * P0) + 4 ≤ ((A ^ kMax * C_b + 4 * A ^ kMax + 14) * 1) * P0 := by rwa [mul_one]
        _ ≤ ((A ^ kMax * C_b + 4 * A ^ kMax + 14) * F) * P0 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hF_pos)
    have htot : A ^ kMax * P0 + (N x * (A ^ kMax * C_b * F * P0 + A ^ kMax * P0 + 6) +
          A ^ kMax * P0 + 4 + A ^ kMax * P0) ≤
        (N x + 1) * ((A ^ kMax * C_b + 4 * A ^ kMax + 14) * F * P0) := by
      have hm := Nat.mul_le_mul_left (N x) hstep_le
      have hadd : (N x + 1) * ((A ^ kMax * C_b + 4 * A ^ kMax + 14) * F * P0) =
          N x * ((A ^ kMax * C_b + 4 * A ^ kMax + 14) * F * P0) +
          (A ^ kMax * C_b + 4 * A ^ kMax + 14) * F * P0 := by ring
      omega
    have hN1 : N x + 1 ≤ A * Xbase ^ d1 := by
      have hsplit : A * Xbase ^ d1 = Cw * Xbase ^ d1 + 3 * Xbase ^ d1 := by dsimp only [A]; ring
      have : 1 ≤ Xbase ^ d1 := Nat.one_le_pow _ _ hX1
      omega
    calc _ ≤ (A * Xbase ^ d1) * ((A ^ kMax * C_b + 4 * A ^ kMax + 14) * F * P0) :=
            htot.trans (Nat.mul_le_mul_right _ hN1)
      _ = A * (A ^ kMax * C_b + 4 * A ^ kMax + 14) * (Mlen + L + 1) * (L + 1) ^ 2 *
            Xbase ^ (d1 * kMax + d1) := by
            dsimp only [F, P0]; rw [pow_add]; ring
  · dsimp only [W_big]
    have hP0_le : P0 ≤ Xbase ^ (d1 * kMax + d1) :=
      Nat.pow_le_pow_right hX1 (Nat.le_add_right _ _)
    have hC_le : 10 * A ^ kMax + A ^ kMax * C_b + 14 ≤ A * (A ^ kMax * C_b + 4 * A ^ kMax + 14) := by
      have h1 : 3 * (A ^ kMax * C_b + 4 * A ^ kMax + 14) ≤ A * (A ^ kMax * C_b + 4 * A ^ kMax + 14) :=
        Nat.mul_le_mul_right _ hA3
      omega
    have hmul := Nat.mul_le_mul hC_le hP0_le
    have h4 : (10 * A ^ kMax + A ^ kMax * C_b + 10) * P0 + 4 ≤
        (10 * A ^ kMax + A ^ kMax * C_b + 14) * P0 := by
      have : (10 * A ^ kMax + A ^ kMax * C_b + 14) * P0 =
          (10 * A ^ kMax + A ^ kMax * C_b + 10) * P0 + 4 * P0 := by ring
      omega
    omega

lemma NodeMemStep.id {α : Type} [Pack α] : NodeMemStep (fun p : α × MemState => p) :=
  ⟨SmallMemValidPres.id, NodeMemRealizes.ofPT (f := fun p : α × Ctrl => p) (P.input _)⟩

lemma NodeMemStep.pipe {α : Type} [Pack α] {F G : α × MemState → α × MemState}
    (hF : NodeMemStep F) (hG : NodeMemStep G) : NodeMemStep (fun p => G (F p)) :=
  ⟨hF.vp.seq hG.vp, hF.rel.seq hF.vp hG.rel⟩

lemma NodeMemStep.sr {α : Type} [Pack α] (k : ℕ) {f : α → RingElem}
    (hf : P (fun x : α => encode x) f) : NodeMemStep (setSR k f) :=
  ⟨fun ctx L B Mlen _ x st hv hwx => by
    have hcl : ValidElem ctx (rClamp st.1.1.1 st.1.1.2.length (f x)) := by
      rw [hv.1.1.1]; exact rClamp_valid hv.1.1.2.1.1 (f x)
    exact ⟨⟨⟨validCtrl_setSReg (k := k) hv.1.1 hcl, hv.1.2⟩, hv.2.1, hv.2.2.1, hv.2.2.2⟩, hwx⟩,
   by
    have hc := (P.input (fun p : α × Ctrl => encode p)).snd
    have hcl := P_rClamp hc.fst.fst hc.fst.snd.length hc.fst.snd.length_small (hf.pull (P.input _).fst)
    exact NodeMemRealizes.ofPT ((P.input _).fst.pair (P_setSReg hc k hcl))⟩

lemma NodeMemStep.aos {α : Type} [Pack α] {F : Ctrl × List Row → Ctrl × List Row} {deg : ℕ}
    (h59 : AoS59 F) (hrel : Realizes F deg) (hdeg : deg ≤ 2 := by decide) :
    NodeMemStep (doAoS (α := α) F) :=
  ⟨fun ctx L B Mlen _ _ st hv hwx => ⟨MemValidPres.ofAoS h59.vp h59.k59 ctx L B Mlen st hv, hwx⟩,
   NodeMemRealizes.ofAoS hrel hdeg⟩

lemma NodeMemStep.load {α : Type} [Pack α] (col : ℕ) {slotFn : α → ℕ}
    (hslot : P (fun x : α => encode x) slotFn) : NodeMemStep (loadMemToColFn col slotFn) := by
  have h1 : NodeMemStep (fun p : α × MemState =>
      (p.1, (setIRegCap 6 (fun _ => slotFn p.1) p.2.1, p.2.2.1, p.2.2.2))) :=
    ⟨fun ctx L B Mlen _ x st hv hwx =>
      ⟨memValidPres_setIRegCap (r := 6) (by decide) (by decide) (by decide) (fun _ => slotFn x) ctx L B Mlen st hv, hwx⟩,
     NodeMemRealizes.ofPT ((P.input _).fst.pair
       (P_setIReg (P.input _).snd 6 (P_nmin (hslot.pull (P.input _).fst) (P_ctrlMemCap (P.input _).snd))))⟩
  have h2 : NodeMemStep (fun p : α × MemState => (p.1, loadSeriesAtFn col 0 p.2)) :=
    ⟨fun ctx L B Mlen _ _ st hv hwx => ⟨memValidPres_loadSeriesAt col 0 ctx L B Mlen st hv, hwx⟩,
     NodeMemRealizes.ofMem (memRealizes_loadSeriesAt col 0)⟩
  exact h1.pipe h2

lemma NodeMemStep.store {α : Type} [Pack α] (col : ℕ) {slotFn : α → ℕ}
    (hslot : P (fun x : α => encode x) slotFn) : NodeMemStep (storeColToMemFn col slotFn) := by
  have h1 : NodeMemStep (fun p : α × MemState =>
      (p.1, (setIRegCap 6 (fun _ => slotFn p.1) p.2.1, p.2.2.1, p.2.2.2))) :=
    ⟨fun ctx L B Mlen _ x st hv hwx =>
      ⟨memValidPres_setIRegCap (r := 6) (by decide) (by decide) (by decide) (fun _ => slotFn x) ctx L B Mlen st hv, hwx⟩,
     NodeMemRealizes.ofPT ((P.input _).fst.pair
       (P_setIReg (P.input _).snd 6 (P_nmin (hslot.pull (P.input _).fst) (P_ctrlMemCap (P.input _).snd))))⟩
  have h2 : NodeMemStep (fun p : α × MemState => (p.1, storeSeriesAtFn col 0 p.2)) :=
    ⟨fun ctx L B Mlen _ _ st hv hwx => ⟨memValidPres_storeSeriesAt col 0 ctx L B Mlen st hv, hwx⟩,
     NodeMemRealizes.ofMem (memRealizes_storeSeriesAt col 0)⟩
  exact h1.pipe h2

lemma NodeMemStep.ite {α : Type} [Pack α] {cond : α × Ctrl → Bool}
    {F_T F_F : α × MemState → α × MemState}
    (hcond : P (fun p : α × Ctrl => encode p) cond)
    (hT : NodeMemStep F_T) (hF : NodeMemStep F_F) :
    NodeMemStep (fun p : α × MemState => if cond (p.1, p.2.1) then F_T p else F_F p) :=
  ⟨fun ctx L B Mlen Wx x st hv hwx => by
    by_cases h : cond (x, st.1) = true
    · simp only [h, ↓reduceIte]; exact hT.vp ctx L B Mlen Wx x st hv hwx
    · simp only [h]; exact hF.vp ctx L B Mlen Wx x st hv hwx,
   NodeMemRealizes.ifElse hcond hT.rel hF.rel⟩

private lemma list_len_le_width {α : Type} [Pack α] (l : List α) : l.length ≤ (encode l).width := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have hw : (encode (a :: rest)).width = (encode a).width + (encode rest).width + 1 := rfl
    simp only [List.length_cons]; omega

end NodeMemCombinators

/-! ## Section 2: Group Unit Memory Layout & Stage B1 (`groupUnitsFn`) -/

section StageB1

/-- Number of unit index positions `(g_L, lam_L, U_L i, Xr_L i, Yr_L i j)`. -/
def groupUnitCount (s : ℕ) : ℕ := 2 + 2 * s + s * s

/-- Number of flat memory slots allocated for lifted group units and their inverses over `ctx_w`. -/
def groupUnitSlots (s : ℕ) : ℕ := 2 * groupUnitCount s

/-- Total memory slots needed across Stage A (`branchWorkSlots s`) + Stage B (`groupUnitSlots s`). -/
def totalBranchSlots (s : ℕ) : ℕ := branchWorkSlots s + groupUnitSlots s

theorem totalBranchSlots_le_seriesNumSlots (s : ℕ) (hs : 0 < s) :
    totalBranchSlots s ≤ seriesNumSlots (s - 1) 0 := by
  unfold totalBranchSlots branchWorkSlots groupUnitSlots groupUnitCount
    seriesNumSlots seriesOffDP seriesOffRow seriesOffAxis
  rcases s with _ | m
  · omega
  · simp only [Nat.add_sub_cancel]; nlinarith

/-- Memory slot for the positive lifted unit `u < groupUnitCount s`. -/
def guPos (s u : ℕ) : ℕ := branchWorkSlots s + 2 * u

/-- Memory slot for the inverse lifted unit `u < groupUnitCount s`. -/
def guNeg (s u : ℕ) : ℕ := branchWorkSlots s + 2 * u + 1

/-- Canonical unit-slot index list matching `SphereGroupExp.groupUnitList` and `groupUnitExpQFs` order! -/
def groupUnitSlotList (s : ℕ) : List ℕ :=
  0 :: 1 ::
    (((List.finRange s).map fun i => 2 + i.val) ++
     ((List.finRange s).map fun i => 2 + s + i.val) ++
     ((upperPairs s).map fun p => 2 + 2 * s + p.1.val * s + p.2.val))

theorem groupUnitSlotList_length (s : ℕ) :
    (groupUnitSlotList s).length = 2 + 2 * s + (upperPairs s).length := by
  unfold groupUnitSlotList
  simp only [List.length_cons, List.length_append, List.length_map, List.length_finRange]; omega

private lemma nat_size_le_self (n : ℕ) : n.size ≤ n := by
  cases n with
  | zero => simp
  | succ m => exact Nat.size_le.mpr Nat.lt_two_pow_self

theorem groupUnitSlotList_lt (s : ℕ) : ∀ u ∈ groupUnitSlotList s, u < groupUnitCount s := by
  intro u hu
  unfold groupUnitSlotList at hu
  unfold groupUnitCount
  simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hu
  rcases hu with rfl | rfl | ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨p, _, rfl⟩)
  · omega
  · omega
  · have := i.isLt; omega
  · have := i.isLt; omega
  · have h1 := p.1.isLt; have h2 := p.2.isLt
    have hmul : p.1.val * s + p.2.val < s * s := by
      have : (p.1.val + 1) * s ≤ s * s := Nat.mul_le_mul_right s h1
      nlinarith
    omega

/-- Small input for Stage B1 (`groupUnitsFn`), extracted from `BranchScalarInput`. -/
structure GroupUnitsInput where
  p : ℕ
  s : ℕ
  bx : List RingElem
  byMat : List (List RingElem)

instance : Pack GroupUnitsInput where
  encode g := encode ((g.p, g.s), (g.bx, g.byMat))

def mkGroupUnitsInput (b : BranchScalarInput) : GroupUnitsInput :=
  ⟨b.p, b.s, b.bx, b.byMat⟩

private lemma gui_proj_P {I : Type} {X : I → Tree} {g : I → GroupUnitsInput} (hg : P X g) :
    P X (fun i => (g i).p) ∧ P X (fun i => (g i).s) ∧
    P X (fun i => (g i).bx) ∧ P X (fun i => (g i).byMat) :=
  ⟨P.of_raw hg.raw.left.left, P.of_raw hg.raw.left.right,
   P.of_raw hg.raw.right.left, P.of_raw hg.raw.right.right⟩

/-- Invert the unit series in AoS column `0` over `ctx_w` into AoS column `1` using `rHenselInv` + `seriesInvFn`. -/
def invCol0To1Fn {α : Type} (pFn : α → ℕ) (p : α × MemState) : α × MemState :=
  let p := (p.1, (setIReg p.2.1 2 0, p.2.2.1, p.2.2.2))
  let p := doAoS (runScanFn 10 0 2 0) p
  let p :=
    let c := p.2.1
    let inv0 := rHenselInv (pFn p.1) c.1.1 c.1.2 (getSReg c 0)
    (p.1, (setSReg c 2 inv0, p.2.2.1, p.2.2.2))
  doAoS (seriesInvFn 1 0 15 2) p

lemma nodeMemStep_invCol0To1 {α : Type} [Pack α] {pFn : α → ℕ}
    (hp : P (fun x : α => encode x) pFn) : NodeMemStep (invCol0To1Fn pFn) := by
  have s1 : NodeMemStep (fun p : α × MemState =>
      (p.1, (setIReg p.2.1 2 0, p.2.2.1, p.2.2.2))) :=
    ⟨fun ctx L B Mlen _ x st hv hwx => by
      have hvc := validCtrl_setIReg (k := 2) hv.1.1 (by decide) (Nat.zero_le B)
      have h5 := getIReg_set_ne (v := 0) hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide : (5 : ℕ) ≠ 2)
      have h9 := getIReg_set_ne (v := 0) hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide : (9 : ℕ) ≠ 2)
      exact ⟨⟨⟨hvc, hv.1.2⟩, hv.2.1, hv.2.2.1, by simp [h5, h9, hv.2.2.2]⟩, hwx⟩,
     NodeMemRealizes.ofPT ((P.input _).fst.pair (P_setIReg (P.input _).snd 2 (P.const _ 0)))⟩
  have s2 := NodeMemStep.aos (α := α) (aos59_runScan 10 0 2 0) (Realizes.runScan 10 0 2 0)
  have s3 : NodeMemStep (fun p : α × MemState =>
      let c := p.2.1
      (p.1, (setSReg c 2 (rHenselInv (pFn p.1) c.1.1 c.1.2 (getSReg c 0)), p.2.2.1, p.2.2.2))) :=
    ⟨fun ctx L B Mlen _ x st hv hwx => by
      have hve : ValidElem ctx (rHenselInv (pFn x) st.1.1.1 st.1.1.2 (getSReg st.1 0)) := by
        rw [hv.1.1.1]; exact rHenselInv_valid hv.1.1.2.1.1 (pFn x) _
      exact ⟨⟨⟨validCtrl_setSReg (k := 2) hv.1.1 hve, hv.1.2⟩, hv.2.1, hv.2.2.1, hv.2.2.2⟩, hwx⟩,
     by
      have hi := P.input (fun p : α × Ctrl => encode p)
      exact NodeMemRealizes.ofPT (hi.fst.pair
        (P_setSReg hi.snd 2 (P_rHenselInv (hp.pull hi.fst) hi.snd.fst.fst hi.snd.fst.snd (P_getSReg hi.snd 0))))⟩
  have s4 := NodeMemStep.aos (α := α) (aos59_seriesInv 1 0 15 2) (realizes_seriesInv 1 0 15 2)
  exact ((s1.pipe s2).pipe s3).pipe s4

theorem invCol0To1Fn_spec {α : Type} {pFn : α → ℕ} {p e_w K B Mlen : ℕ} [Fact p.Prime]
    {fRem : RingElem} (hm : 0 < fRem.length) (hf_lt : ∀ x ∈ fRem, x < p)
    [Fact (Irreducible (ctxPoly p fRem))] {x : α} (hpFn : pFn x = p) {st : MemState}
    (hv : ValidMemState (p ^ (e_w + 1), fRem) (K + 1) B Mlen st)
    (u : (PowerSeries (LiftedRing p e_w (ctxPoly (p ^ (e_w + 1)) fRem)))ˣ)
    (hcol0 : evalColSeries (ctxPoly (p ^ (e_w + 1)) fRem) (p ^ (e_w + 1), fRem) 0 K st.2.1 =
      truncSeries K u.val) :
    let res := invCol0To1Fn pFn (x, st)
    res.1 = x ∧
    ValidMemState (p ^ (e_w + 1), fRem) (K + 1) B Mlen res.2 ∧
    res.2.2.2 = st.2.2 ∧
    evalColSeries (ctxPoly (p ^ (e_w + 1)) fRem) (p ^ (e_w + 1), fRem) 0 K res.2.2.1 =
      truncSeries K u.val ∧
    evalColSeries (ctxPoly (p ^ (e_w + 1)) fRem) (p ^ (e_w + 1), fRem) 1 K res.2.2.1 =
      truncSeries K (u⁻¹).val := by
  let ctx := (p ^ (e_w + 1), fRem)
  let fLift := ctxPoly (p ^ (e_w + 1)) fRem
  have hv1 : ValidMemState ctx (K + 1) B Mlen (setIReg st.1 2 0, st.2.1, st.2.2) := by
    have hvc := validCtrl_setIReg (k := 2) hv.1.1 (by decide) (Nat.zero_le B)
    have h5 := getIReg_set_ne (v := 0) hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide : (5 : ℕ) ≠ 2)
    have h9 := getIReg_set_ne (v := 0) hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide : (9 : ℕ) ≠ 2)
    exact ⟨⟨hvc, hv.1.2⟩, hv.2.1, hv.2.2.1, by simp [h5, h9, hv.2.2.2]⟩
  have hr2 : getIReg (setIReg st.1 2 0) 2 = 0 :=
    getIReg_set_eq hv.1.1.2.2.2.1 (by unfold numIRegs; omega)
  rcases hs2 : runScanFn 10 0 2 0 (setIReg st.1 2 0, st.2.1) with ⟨c2, rs2⟩
  obtain ⟨hv2_s, hrs2, _, _, hsr2⟩ := step_runScan_readAt hv1.1 hs2 (hidx := by rw [hr2]; omega)
  rw [hr2] at hsr2
  have h59_2 := (aos59_runScan 10 0 2 0).k59 ctx (K + 1) B _ _ hv1.1
  rw [hs2] at h59_2
  have hv2 : ValidMemState ctx (K + 1) B Mlen (c2, rs2, st.2.2) :=
    ⟨hv2_s, hv1.2.1, hv1.2.2.1, by simp [h59_2.1, h59_2.2, hv1.2.2.2]⟩
  have h0_eval : evalElem fLift (getSReg c2 0) = PowerSeries.constantCoeff u.val := by
    rw [hsr2]
    have h := congrFun hcol0 ⟨0, Nat.succ_pos K⟩
    simpa [evalColSeries, truncSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply] using h
  have h0_len : (getSReg c2 0).length = fRem.length := (getSReg_valid hv2.1.1 0).1
  have hu0 : IsUnit (PowerSeries.constantCoeff u.val) :=
    PowerSeries.isUnit_iff_constantCoeff.mp u.isUnit
  haveI : Fact (Irreducible (ctxPoly p (rModP p fRem))) := by
    rwa [rModP_eq_self hf_lt]
  have hred_ne : reduce (ctxPoly_map_redCoeff p e_w fRem) (evalElem fLift (getSReg c2 0)) ≠ 0 := by
    rw [h0_eval]
    exact (hu0.map (reduce (ctxPoly_map_redCoeff p e_w fRem))).ne_zero
  set inv0 := rHenselInv p (p ^ (e_w + 1)) fRem (getSReg c2 0)
  have hinv_eval : evalElem fLift inv0 = Ring.inverse (PowerSeries.constantCoeff u.val) := by
    rw [← h0_eval]
    exact evalElem_rHenselInv hm h0_len hred_ne
  have hmul1 : PowerSeries.constantCoeff u.val * evalElem fLift inv0 = 1 := by
    rw [hinv_eval]; exact Ring.mul_inverse_cancel _ hu0
  have hc2_ctx : c2.1 = ctx := hv2.1.1.1
  set c3 := setSReg c2 2 inv0
  have hv3 : ValidMemState ctx (K + 1) B Mlen (c3, rs2, st.2.2) :=
    ⟨⟨validCtrl_setSReg (k := 2) hv2.1.1 (rHenselInv_valid hv2.1.1.2.1.1 p _), hv2.1.2⟩,
      hv2.2.1, hv2.2.2.1, hv2.2.2.2⟩
  have hs3_2 : getSReg c3 2 = inv0 :=
    getSReg_set_eq hv2.1.1.2.2.2.2.2.2.1 (by unfold numSRegs; omega)
  rcases hs4 : seriesInvFn 1 0 15 2 (c3, rs2) with ⟨c4, rs4⟩
  obtain ⟨hv4_s, _, _, hval4, hfr4⟩ := step_seriesInv hv3.1 hs4
  have h59_4 := (aos59_seriesInv 1 0 15 2).k59 ctx (K + 1) B c3 rs2 hv3.1
  rw [hs4] at h59_4
  have hv4 : ValidMemState ctx (K + 1) B Mlen (c4, rs4, st.2.2) :=
    ⟨hv4_s, hv3.2.1, hv3.2.2.1, by simp [h59_4.1, h59_4.2, hv3.2.2.2]⟩
  have hres_eq : invCol0To1Fn pFn (x, st) = (x, (c4, rs4, st.2.2)) := by
    unfold invCol0To1Fn doAoS liftAoS
    dsimp only
    rw [hs2, hpFn, hc2_ctx]
    change (x, (seriesInvFn 1 0 15 2 (c3, rs2)).1, (seriesInvFn 1 0 15 2 (c3, rs2)).2, st.2.2) = _
    rw [hs4]
  rw [hres_eq]
  refine ⟨rfl, hv4, rfl, ?_, ?_⟩
  · rw [hfr4 0 (by unfold numSlots; omega) (by decide) (by decide), hrs2, hcol0]
  · rw [hval4, hrs2, hcol0, hs3_2]
    have hag := seriesInv_agrees (K := K) u.val (evalElem fLift inv0) hmul1
    have hunit_eq :
        (PowerSeries.isUnit_iff_constantCoeff.mpr (IsUnit.of_mul_eq_one (evalElem fLift inv0) hmul1)).unit = u := by
      apply Units.ext; exact IsUnit.unit_spec _
    simpa only [hunit_eq] using hag

/-- Stage B1a: copy and invert `g_L` (unit `0`) and `lam_L` (unit `1`). -/
def guInitGLamFn (p : GroupUnitsInput × MemState) : GroupUnitsInput × MemState :=
  let p := loadMemToColFn 0 (fun _ => bwRevG) p
  let p := invCol0To1Fn (·.p) p
  let p := storeColToMemFn 0 (fun g => guPos g.s 0) p
  let p := storeColToMemFn 1 (fun g => guNeg g.s 0) p
  let p := loadMemToColFn 0 (fun _ => bwRevLam) p
  let p := invCol0To1Fn (·.p) p
  let p := storeColToMemFn 0 (fun g => guPos g.s 1) p
  storeColToMemFn 1 (fun g => guNeg g.s 1) p

/-- Stage B1b step: for column `i = p.1.2`, store `U_L i` (unit `2 + i`) and
`Xr_L i = C(bx_i) * (Ax_L i)⁻¹` (unit `2 + s + i`) together with their inverses. -/
def guSingleStepFn (p : (GroupUnitsInput × ℕ) × MemState) : (GroupUnitsInput × ℕ) × MemState :=
  let p := loadMemToColFn 0 (fun q => bwRevU q.1.s q.2) p
  let p := invCol0To1Fn (fun q => q.1.p) p
  let p := storeColToMemFn 0 (fun q => guPos q.1.s (2 + q.2)) p
  let p := storeColToMemFn 1 (fun q => guNeg q.1.s (2 + q.2)) p
  let p := loadMemToColFn 0 (fun q => bwRevAx q.1.s q.2) p
  let p := invCol0To1Fn (fun q => q.1.p) p
  let p := setSR 3 (fun q => q.1.bx.getD q.2 []) p
  let p := doAoS (runScanFn 2 2 3 0) p
  let p := doAoS (seriesMulFn 0 2 1 15) p
  let p := invCol0To1Fn (fun q => q.1.p) p
  let p := storeColToMemFn 0 (fun q => guPos q.1.s (2 + q.1.s + q.2)) p
  let p := storeColToMemFn 1 (fun q => guNeg q.1.s (2 + q.1.s + q.2)) p
  ((p.1.1, min (p.1.2 + 1) (min p.1.1.s p.1.1.bx.length)), p.2)

/-- Stage B1b: loop `i = 0 .. min s bx.length - 1`. -/
def guSingleLoopFn (p : GroupUnitsInput × MemState) : GroupUnitsInput × MemState :=
  let res := guSingleStepFn^[min p.1.s p.1.bx.length] ((p.1, 0), p.2)
  (res.1.1, res.2)

/-- Stage B1c inner body for pair index `k = i * s + j` when `i < j`: store `Yr_L i j` and inverse. -/
def guPairBodyFn (p : (GroupUnitsInput × ℕ) × MemState) : (GroupUnitsInput × ℕ) × MemState :=
  let p := loadMemToColFn 0 (fun q => bwRevAy q.1.s (q.2 / q.1.s) (q.2 % q.1.s)) p
  let p := invCol0To1Fn (fun q => q.1.p) p
  let p := setSR 3 (fun q => (q.1.byMat.getD (q.2 / q.1.s) []).getD (q.2 % q.1.s) []) p
  let p := doAoS (runScanFn 2 2 3 0) p
  let p := doAoS (seriesMulFn 0 2 1 15) p
  let p := invCol0To1Fn (fun q => q.1.p) p
  let p := storeColToMemFn 0 (fun q => guPos q.1.s (2 + 2 * q.1.s + q.2)) p
  storeColToMemFn 1 (fun q => guNeg q.1.s (2 + 2 * q.1.s + q.2)) p

/-- Stage B1c step: guarded by `i < j`, then advances `k`. -/
def guPairStepFn (p : (GroupUnitsInput × ℕ) × MemState) : (GroupUnitsInput × ℕ) × MemState :=
  let s' := min p.1.1.s p.1.1.bx.length
  let p := if p.1.2 / p.1.1.s < p.1.2 % p.1.1.s then guPairBodyFn p else p
  ((p.1.1, min (p.1.2 + 1) (s' * s')), p.2)

/-- Stage B1c: loop `k = 0 .. (min s bx.length)^2 - 1`. -/
def guPairLoopFn (p : GroupUnitsInput × MemState) : GroupUnitsInput × MemState :=
  let s' := min p.1.s p.1.bx.length
  let res := guPairStepFn^[s' * s'] ((p.1, 0), p.2)
  (res.1.1, res.2)

/-- **Complete Stage B1 (`groupUnitsFn`)**: populates all `groupUnitSlots s` slots over `ctx_w`
from the Stage A slots `< branchWorkSlots s` without overwriting any slot `< branchWorkSlots s`. -/
def groupUnitsFn (p : GroupUnitsInput × MemState) : GroupUnitsInput × MemState :=
  let p := guInitGLamFn p
  let p := guSingleLoopFn p
  guPairLoopFn p

private lemma P_branchWorkSlots {I : Type} {X : I → Tree} {s : I → ℕ} (hs : P X s) :
    P X (fun i => branchWorkSlots (s i)) :=
  ((P.const X 11).nadd ((P.const X 4).nmul hs)).nadd (hs.nmul hs)

private lemma P_guPos {I : Type} {X : I → Tree} {s u : I → ℕ} (hs : P X s) (hu : P X u) :
    P X (fun i => guPos (s i) (u i)) :=
  (P_branchWorkSlots hs).nadd ((P.const X 2).nmul hu)

private lemma P_guNeg {I : Type} {X : I → Tree} {s u : I → ℕ} (hs : P X s) (hu : P X u) :
    P X (fun i => guNeg (s i) (u i)) :=
  (P_guPos hs hu).nadd (P.const X 1)

private lemma loadMemToColFn_fst {α : Type} (col : ℕ) (slotFn : α → ℕ) (p : α × MemState) :
    (loadMemToColFn col slotFn p).1 = p.1 := rfl

private lemma storeColToMemFn_fst {α : Type} (col : ℕ) (slotFn : α → ℕ) (p : α × MemState) :
    (storeColToMemFn col slotFn p).1 = p.1 := rfl

private lemma setSR_fst_node {α : Type} (sr : ℕ) (v : α → RingElem) (p : α × MemState) :
    (setSR sr v p).1 = p.1 := rfl

private lemma doAoS_fst_node0 {α : Type} (F : Ctrl × List Row → Ctrl × List Row) (p : α × MemState) :
    (doAoS F p).1 = p.1 := rfl

private lemma invCol0To1Fn_fst {α : Type} (pFn : α → ℕ) (p : α × MemState) :
    (invCol0To1Fn pFn p).1 = p.1 := by
  unfold invCol0To1Fn; dsimp only
  rw [doAoS_fst_node0, doAoS_fst_node0]

private lemma guPairBodyFn_fst (p : (GroupUnitsInput × ℕ) × MemState) :
    (guPairBodyFn p).1 = p.1 := by
  unfold guPairBodyFn; dsimp only
  rw [storeColToMemFn_fst, storeColToMemFn_fst, invCol0To1Fn_fst, doAoS_fst_node0,
    doAoS_fst_node0, setSR_fst_node, invCol0To1Fn_fst, loadMemToColFn_fst]

private lemma guSingleBody_fst (p : (GroupUnitsInput × ℕ) × MemState) :
    (let p := loadMemToColFn 0 (fun q => bwRevU q.1.s q.2) p
     let p := invCol0To1Fn (fun q => q.1.p) p
     let p := storeColToMemFn 0 (fun q => guPos q.1.s (2 + q.2)) p
     let p := storeColToMemFn 1 (fun q => guNeg q.1.s (2 + q.2)) p
     let p := loadMemToColFn 0 (fun q => bwRevAx q.1.s q.2) p
     let p := invCol0To1Fn (fun q => q.1.p) p
     let p := setSR 3 (fun q => q.1.bx.getD q.2 []) p
     let p := doAoS (runScanFn 2 2 3 0) p
     let p := doAoS (seriesMulFn 0 2 1 15) p
     let p := invCol0To1Fn (fun q => q.1.p) p
     let p := storeColToMemFn 0 (fun q => guPos q.1.s (2 + q.1.s + q.2)) p
     storeColToMemFn 1 (fun q => guNeg q.1.s (2 + q.1.s + q.2)) p).1 = p.1 := by
  dsimp only
  rw [storeColToMemFn_fst, storeColToMemFn_fst, invCol0To1Fn_fst, doAoS_fst_node0,
    doAoS_fst_node0, setSR_fst_node, invCol0To1Fn_fst, loadMemToColFn_fst,
    storeColToMemFn_fst, storeColToMemFn_fst, invCol0To1Fn_fst, loadMemToColFn_fst]

lemma nodeMemStep_guInitGLam : NodeMemStep guInitGLamFn := by
  unfold guInitGLamFn
  have gp := gui_proj_P (P.input (fun g : GroupUnitsInput => encode g))
  have hs := gp.2.1
  have h := NodeMemStep.load (α := GroupUnitsInput) 0 (P.const _ bwRevG)
  have h := h.pipe (nodeMemStep_invCol0To1 gp.1)
  have h := h.pipe (NodeMemStep.store 0 (P_guPos hs (P.const _ 0)))
  have h := h.pipe (NodeMemStep.store 1 (P_guNeg hs (P.const _ 0)))
  have h := h.pipe (NodeMemStep.load 0 (P.const _ bwRevLam))
  have h := h.pipe (nodeMemStep_invCol0To1 gp.1)
  have h := h.pipe (NodeMemStep.store 0 (P_guPos hs (P.const _ 1)))
  exact h.pipe (NodeMemStep.store 1 (P_guNeg hs (P.const _ 1)))

private lemma nodeMemStep_guSingleBody :
    NodeMemStep (fun p : (GroupUnitsInput × ℕ) × MemState =>
      let p := loadMemToColFn 0 (fun q => bwRevU q.1.s q.2) p
      let p := invCol0To1Fn (fun q => q.1.p) p
      let p := storeColToMemFn 0 (fun q => guPos q.1.s (2 + q.2)) p
      let p := storeColToMemFn 1 (fun q => guNeg q.1.s (2 + q.2)) p
      let p := loadMemToColFn 0 (fun q => bwRevAx q.1.s q.2) p
      let p := invCol0To1Fn (fun q => q.1.p) p
      let p := setSR 3 (fun q => q.1.bx.getD q.2 []) p
      let p := doAoS (runScanFn 2 2 3 0) p
      let p := doAoS (seriesMulFn 0 2 1 15) p
      let p := invCol0To1Fn (fun q => q.1.p) p
      let p := storeColToMemFn 0 (fun q => guPos q.1.s (2 + q.1.s + q.2)) p
      storeColToMemFn 1 (fun q => guNeg q.1.s (2 + q.1.s + q.2)) p) := by
  have hq := P.input (fun q : GroupUnitsInput × ℕ => encode q)
  have gp := gui_proj_P hq.fst
  have hi := hq.snd
  have hs := gp.2.1
  have h := NodeMemStep.load 0 (((P.const _ 11).nadd ((P.const _ 2).nmul hs)).nadd hi)
  have h := h.pipe (nodeMemStep_invCol0To1 gp.1)
  have h := h.pipe (NodeMemStep.store 0 (P_guPos hs ((P.const _ 2).nadd hi)))
  have h := h.pipe (NodeMemStep.store 1 (P_guNeg hs ((P.const _ 2).nadd hi)))
  have h := h.pipe (NodeMemStep.load 0 (((P.const _ 11).nadd ((P.const _ 3).nmul hs)).nadd hi))
  have h := h.pipe (nodeMemStep_invCol0To1 gp.1)
  have h := h.pipe (NodeMemStep.sr 3 (gp.2.2.1.listGetD hi (P.const _ [])))
  have h := h.pipe (NodeMemStep.aos (aos59_runScan 2 2 3 0) (Realizes.runScan 2 2 3 0))
  have h := h.pipe (NodeMemStep.aos (aos59_seriesMul 0 2 1 15) (realizes_seriesMul 0 2 1 15))
  have h := h.pipe (nodeMemStep_invCol0To1 gp.1)
  have h := h.pipe (NodeMemStep.store 0 (P_guPos hs (((P.const _ 2).nadd hs).nadd hi)))
  exact h.pipe (NodeMemStep.store 1 (P_guNeg hs (((P.const _ 2).nadd hs).nadd hi)))

private lemma nodeMemStep_guPairBody : NodeMemStep guPairBodyFn := by
  unfold guPairBodyFn
  have hq := P.input (fun q : GroupUnitsInput × ℕ => encode q)
  have gp := gui_proj_P hq.fst
  have hk := hq.snd
  have hs := gp.2.1
  have hi := hk.ndiv hs
  have hj := hk.nmod hs
  have hslot : P (fun q : GroupUnitsInput × ℕ => encode q) (fun q => bwRevAy q.1.s (q.2 / q.1.s) (q.2 % q.1.s)) :=
    ((((P.const _ 11).nadd ((P.const _ 4).nmul hs)).nadd (hi.nmul hs)).nadd hj)
  have h := NodeMemStep.load 0 hslot
  have h := h.pipe (nodeMemStep_invCol0To1 gp.1)
  have h := h.pipe (NodeMemStep.sr 3 ((gp.2.2.2.listGetD hi (P.const _ [])).listGetD hj (P.const _ [])))
  have h := h.pipe (NodeMemStep.aos (aos59_runScan 2 2 3 0) (Realizes.runScan 2 2 3 0))
  have h := h.pipe (NodeMemStep.aos (aos59_seriesMul 0 2 1 15) (realizes_seriesMul 0 2 1 15))
  have h := h.pipe (nodeMemStep_invCol0To1 gp.1)
  have h := h.pipe (NodeMemStep.store 0 (P_guPos hs (((P.const _ 2).nadd ((P.const _ 2).nmul hs)).nadd hk)))
  exact h.pipe (NodeMemStep.store 1 (P_guNeg hs (((P.const _ 2).nadd ((P.const _ 2).nmul hs)).nadd hk)))

private lemma gui_bx_len_le_width (g : GroupUnitsInput) : g.bx.length ≤ (encode g).width := by
  have h1 := list_len_le_width g.bx
  have h2 : (encode g).width = ((encode g.p).width + (encode g.s).width + 1) +
      ((encode g.bx).width + (encode g.byMat).width + 1) + 1 := rfl
  omega

lemma nodeMemStep_guSingleLoop : NodeMemStep guSingleLoopFn := by
  have hq := P.input (fun p : (GroupUnitsInput × ℕ) × Ctrl => encode p)
  have gp := gui_proj_P hq.fst.fst
  have hN_P := P_nmin gp.2.1 gp.2.2.1.length
  have hinc : NodeMemRealizes (fun p : (GroupUnitsInput × ℕ) × MemState =>
      ((p.1.1, min (p.1.2 + 1) (min p.1.1.s p.1.1.bx.length)), p.2)) :=
    NodeMemRealizes.ofPT (f := fun p : (GroupUnitsInput × ℕ) × Ctrl =>
        ((p.1.1, min (p.1.2 + 1) (min p.1.1.s p.1.1.bx.length)), p.2))
      ((hq.fst.fst.pair (P_nmin (hq.fst.snd.nadd (P.const _ 1)) hN_P)).pair hq.snd)
  have hstep_rel : NodeMemRealizes guSingleStepFn :=
    NodeMemRealizes.congr (nodeMemStep_guSingleBody.rel.seq nodeMemStep_guSingleBody.vp hinc) fun p => by
      unfold guSingleStepFn; dsimp only; rfl
  have hiter : ∀ ctx L B Mlen Wx g st, ValidMemState ctx L B Mlen st → (encode g).width ≤ Wx →
      ∀ j ≤ min g.s g.bx.length,
        (guSingleStepFn^[j] ((g, 0), st)).1 = (g, j) ∧
        ValidMemState ctx L B Mlen (guSingleStepFn^[j] ((g, 0), st)).2 := by
    intro ctx L B Mlen Wx g st hv hwg j hj
    induction j with
    | zero => exact ⟨rfl, hv⟩
    | succ j ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      rcases heq : guSingleStepFn^[j] ((g, 0), st) with ⟨q, stj⟩
      rw [heq] at h1 h2; dsimp only at h1 h2; subst h1
      have hvp := (nodeMemStep_guSingleBody.vp ctx L B Mlen (encode (g, j)).width (g, j) stj h2 le_rfl).1
      have hfst : (guSingleStepFn ((g, j), stj)).1 = (g, j + 1) := by
        unfold guSingleStepFn; dsimp only
        rw [guSingleBody_fst, Nat.min_eq_left hj]
      exact ⟨hfst, hvp⟩
  refine ⟨fun ctx L B Mlen Wx g st hv hwg => ?_, ?_⟩
  · exact ⟨(hiter ctx L B Mlen Wx g st hv hwg _ le_rfl).2,
      by simp [guSingleLoopFn, (hiter ctx L B Mlen Wx g st hv hwg _ le_rfl).1, hwg]⟩
  · have hg : P (fun g : GroupUnitsInput => encode g) (fun g => g) := P.of_raw (P.input _).raw
    have hq' := P.input (fun q : GroupUnitsInput × ℕ => encode q)
    have gp' := gui_proj_P hq'.fst
    have hfl := NodeMemRealizes.forLoop (N := fun g : GroupUnitsInput => min g.s g.bx.length)
      (step := guSingleStepFn) 2 1
      (hg.pair (P.const _ 0)) (hq'.snd.nlt (P_nmin gp'.2.1 gp'.2.2.1.length))
      hstep_rel hq'.fst
      (fun ctx _ B _ Wx g _ _ hwg => by
        have hbl := gui_bx_len_le_width g; simp only [pow_one]; omega)
      (fun ctx L B Mlen Wx g st hv hwg j hj => by
        obtain ⟨h1, h2⟩ := hiter ctx L B Mlen Wx g st hv hwg j hj
        refine ⟨h2, ?_⟩
        rw [h1]
        have hbl := gui_bx_len_le_width g
        have hsz : j.size ≤ j := nat_size_le_self j
        change (encode g).width + (encode j).width + 1 ≤ 2 * (D_unit ctx B + Wx + 2) ^ 1
        rw [width_encode_nat]; simp only [pow_one]; omega)
      (fun ctx L B Mlen Wx g st hv hwg j hj => by
        rw [(hiter ctx L B Mlen Wx g st hv hwg j hj.le).1]; simp [hj])
      (fun ctx L B Mlen Wx g st hv hwg => by
        rw [(hiter ctx L B Mlen Wx g st hv hwg _ le_rfl).1]; simp)
    exact NodeMemRealizes.congr hfl fun _ => rfl

lemma nodeMemStep_guPairLoop : NodeMemStep guPairLoopFn := by
  have hq := P.input (fun p : (GroupUnitsInput × ℕ) × Ctrl => encode p)
  have gp := gui_proj_P hq.fst.fst
  have hs' := P_nmin gp.2.1 gp.2.2.1.length
  have hcond_lt : P (fun p : (GroupUnitsInput × ℕ) × Ctrl => encode p)
      (fun p => decide (p.1.2 / p.1.1.s < p.1.2 % p.1.1.s)) :=
    (hq.fst.snd.ndiv gp.2.1).nlt (hq.fst.snd.nmod gp.2.1)
  have hguard : NodeMemStep (fun p : (GroupUnitsInput × ℕ) × MemState =>
      if p.1.2 / p.1.1.s < p.1.2 % p.1.1.s then guPairBodyFn p else p) := by
    simpa only [decide_eq_true_eq] using NodeMemStep.ite hcond_lt nodeMemStep_guPairBody NodeMemStep.id
  have hinc : NodeMemRealizes (fun p : (GroupUnitsInput × ℕ) × MemState =>
      ((p.1.1, min (p.1.2 + 1) (min p.1.1.s p.1.1.bx.length * min p.1.1.s p.1.1.bx.length)), p.2)) :=
    NodeMemRealizes.ofPT (f := fun p : (GroupUnitsInput × ℕ) × Ctrl =>
        ((p.1.1, min (p.1.2 + 1) (min p.1.1.s p.1.1.bx.length * min p.1.1.s p.1.1.bx.length)), p.2))
      ((hq.fst.fst.pair (P_nmin (hq.fst.snd.nadd (P.const _ 1)) (hs'.nmul hs'))).pair hq.snd)
  have hstep_rel : NodeMemRealizes guPairStepFn :=
    NodeMemRealizes.congr (hguard.rel.seq hguard.vp hinc) fun p => by
      dsimp only [Function.comp, guPairStepFn]
      split_ifs with h
      · rw [guPairBodyFn_fst]
      · rfl
  have hiter : ∀ ctx L B Mlen Wx g st, ValidMemState ctx L B Mlen st → (encode g).width ≤ Wx →
      ∀ j ≤ min g.s g.bx.length * min g.s g.bx.length,
        (guPairStepFn^[j] ((g, 0), st)).1 = (g, j) ∧
        ValidMemState ctx L B Mlen (guPairStepFn^[j] ((g, 0), st)).2 := by
    intro ctx L B Mlen Wx g st hv hwg j hj
    induction j with
    | zero => exact ⟨rfl, hv⟩
    | succ j ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      rcases heq : guPairStepFn^[j] ((g, 0), st) with ⟨q, stj⟩
      rw [heq] at h1 h2; dsimp only at h1 h2; subst h1
      have hvp := (hguard.vp ctx L B Mlen (encode (g, j)).width (g, j) stj h2 le_rfl).1
      have hfst : (if j / g.s < j % g.s then guPairBodyFn ((g, j), stj) else ((g, j), stj)).1 = (g, j) := by
        split_ifs
        · exact guPairBodyFn_fst _
        · rfl
      refine ⟨by unfold guPairStepFn; dsimp only; rw [hfst, Nat.min_eq_left hj], hvp⟩
  refine ⟨fun ctx L B Mlen Wx g st hv hwg => ?_, ?_⟩
  · exact ⟨(hiter ctx L B Mlen Wx g st hv hwg _ le_rfl).2,
      by simp [guPairLoopFn, (hiter ctx L B Mlen Wx g st hv hwg _ le_rfl).1, hwg]⟩
  · have hg : P (fun g : GroupUnitsInput => encode g) (fun g => g) := P.of_raw (P.input _).raw
    have hq' := P.input (fun q : GroupUnitsInput × ℕ => encode q)
    have gp' := gui_proj_P hq'.fst
    have hs'' := P_nmin gp'.2.1 gp'.2.2.1.length
    have hfl := NodeMemRealizes.forLoop
      (N := fun g : GroupUnitsInput => min g.s g.bx.length * min g.s g.bx.length)
      (step := guPairStepFn) 2 2
      (hg.pair (P.const _ 0)) (hq'.snd.nlt (hs''.nmul hs''))
      hstep_rel hq'.fst
      (fun ctx _ B _ Wx g _ _ hwg => by
        have hbl := gui_bx_len_le_width g
        have hle : min g.s g.bx.length ≤ D_unit ctx B + Wx + 2 := by omega
        calc min g.s g.bx.length * min g.s g.bx.length
            ≤ (D_unit ctx B + Wx + 2) * (D_unit ctx B + Wx + 2) := Nat.mul_le_mul hle hle
          _ = (D_unit ctx B + Wx + 2) ^ 2 := (sq _).symm
          _ ≤ 2 * (D_unit ctx B + Wx + 2) ^ 2 := by omega)
      (fun ctx L B Mlen Wx g st hv hwg j hj => by
        obtain ⟨h1, h2⟩ := hiter ctx L B Mlen Wx g st hv hwg j hj
        refine ⟨h2, ?_⟩
        rw [h1]
        have hbl := gui_bx_len_le_width g
        have hle : min g.s g.bx.length ≤ D_unit ctx B + Wx + 2 := by omega
        have hj_le : j ≤ (D_unit ctx B + Wx + 2) ^ 2 :=
          hj.trans (by rw [sq]; exact Nat.mul_le_mul hle hle)
        have hsz : j.size ≤ j := nat_size_le_self j
        have hX1 : D_unit ctx B + Wx + 2 ≤ (D_unit ctx B + Wx + 2) ^ 2 := Nat.le_self_pow (by decide) _
        change (encode g).width + (encode j).width + 1 ≤ 2 * (D_unit ctx B + Wx + 2) ^ 2
        rw [width_encode_nat]; omega)
      (fun ctx L B Mlen Wx g st hv hwg j hj => by
        rw [(hiter ctx L B Mlen Wx g st hv hwg j hj.le).1]; simp [hj])
      (fun ctx L B Mlen Wx g st hv hwg => by
        rw [(hiter ctx L B Mlen Wx g st hv hwg _ le_rfl).1]; simp)
    exact NodeMemRealizes.congr hfl fun _ => rfl

/-- Bundled validity + sharp degree-`(1, 2)` realization for Stage B1 (`groupUnitsFn`)! -/
theorem groupUnitsFn_nodeMemStep : NodeMemStep groupUnitsFn :=
  (nodeMemStep_guInitGLam.pipe nodeMemStep_guSingleLoop).pipe nodeMemStep_guPairLoop

/-- Helper: single `storeColToMemFn` step for `guPos` + `guNeg` pair. -/
private lemma storePosNeg_spec {α : Type} {ctx : RingCtx} {K B Mlen s u : ℕ}
    {x : α} {st : MemState}
    (hv : ValidMemState ctx (K + 1) B Mlen st)
    (hbound : (guNeg s u + 1) * (K + 1) ≤ Mlen)
    (hcap : (guNeg s u + 1) * (K + 1) ≤ ctrlMemCap st.1) :
    let st1 := (storeColToMemFn (α := α) 0 (fun _ => guPos s u) (x, st)).2
    let st2 := (storeColToMemFn (α := α) 1 (fun _ => guNeg s u) (x, st1)).2
    ValidMemState ctx (K + 1) B Mlen st2 ∧
    ctrlMemCap st2.1 = ctrlMemCap st.1 ∧
    memSeriesTrunc ctx K (guPos s u) st2.2.2 = evalColSeries (ctxPoly ctx.1 ctx.2) ctx 0 K st.2.1 ∧
    memSeriesTrunc ctx K (guNeg s u) st2.2.2 = evalColSeries (ctxPoly ctx.1 ctx.2) ctx 1 K st.2.1 ∧
    (∀ sl, sl ≠ guPos s u → sl ≠ guNeg s u → (sl + 1) * (K + 1) ≤ Mlen →
      memSeriesTrunc ctx K sl st2.2.2 = memSeriesTrunc ctx K sl st.2.2) := by
  have hpos_lt : guPos s u < guNeg s u := by unfold guPos guNeg; omega
  have hbp : (guPos s u + 1) * (K + 1) ≤ Mlen := le_trans (Nat.mul_le_mul_right _ (by omega)) hbound
  have hcp : (guPos s u + 1) * (K + 1) ≤ ctrlMemCap st.1 := le_trans (Nat.mul_le_mul_right _ (by omega)) hcap
  obtain ⟨_, hv1, hrs1, hw1, hpr1⟩ := storeColToMemFn_spec (col := 0) (slotFn := fun _ : α => guPos s u) (x := x) hv hbp hcp
  have hcap1 : ctrlMemCap (storeColToMemFn (α := α) 0 (fun _ => guPos s u) (x, st)).2.1 = ctrlMemCap st.1 := by
    have h4 : getIReg (storeColToMemFn (α := α) 0 (fun _ => guPos s u) (x, st)).2.1 4 = getIReg st.1 4 := by
      rw [validCtrl_ireg4 hv1.1.1, validCtrl_ireg4 hv.1.1]
    have h1 := memValidPres_setIRegCap (r := 6) (by decide) (by decide) (by decide) (fun _ => guPos s u) ctx (K + 1) B Mlen st hv
    have h5a : getIReg (setIRegCap 6 (fun _ => guPos s u) st.1) 5 = getIReg st.1 5 :=
      getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide)
    have h9a : getIReg (setIRegCap 6 (fun _ => guPos s u) st.1) 9 = getIReg st.1 9 :=
      getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide)
    obtain ⟨_, _, h59, _, _⟩ := storeSeriesAtFn_spec (col := 0) (off := 0) h1
      (by
        unfold setIRegCap; rw [getIReg_set_eq hv.1.1.2.2.2.1 (by unfold numIRegs; omega),
          Nat.min_eq_left (by nlinarith), add_zero]; exact hbp)
      (by
        unfold setIRegCap ctrlMemCap
        rw [getIReg_set_eq hv.1.1.2.2.2.1 (by unfold numIRegs; omega),
          getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide),
          getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide),
          getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide)]
        change (min (guPos s u) (ctrlMemCap st.1) + 0 + 1) * (K + 1) ≤ ctrlMemCap st.1
        rw [Nat.min_eq_left (by nlinarith), add_zero]; exact hcp)
    unfold ctrlMemCap; rw [h4, storeColToMemFn]; dsimp only
    rw [h59 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide),
        h59 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide), h5a, h9a]
  obtain ⟨_, hv2, _, hw2, hpr2⟩ := storeColToMemFn_spec (col := 1) (slotFn := fun _ : α => guNeg s u) (x := x) hv1 hbound
    (by rw [hcap1]; exact hcap)
  have hcap2 : ctrlMemCap (storeColToMemFn (α := α) 1 (fun _ => guNeg s u)
      (x, (storeColToMemFn (α := α) 0 (fun _ => guPos s u) (x, st)).2)).2.1 = ctrlMemCap st.1 := by
    have h4 : getIReg (storeColToMemFn (α := α) 1 (fun _ => guNeg s u)
        (x, (storeColToMemFn (α := α) 0 (fun _ => guPos s u) (x, st)).2)).2.1 4 = getIReg st.1 4 := by
      rw [validCtrl_ireg4 hv2.1.1, validCtrl_ireg4 hv.1.1]
    set st1 := (storeColToMemFn (α := α) 0 (fun _ => guPos s u) (x, st)).2
    have h1 := memValidPres_setIRegCap (r := 6) (by decide) (by decide) (by decide) (fun _ => guNeg s u) ctx (K + 1) B Mlen st1 hv1
    have h5a : getIReg (setIRegCap 6 (fun _ => guNeg s u) st1.1) 5 = getIReg st1.1 5 :=
      getIReg_set_ne hv1.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide)
    have h9a : getIReg (setIRegCap 6 (fun _ => guNeg s u) st1.1) 9 = getIReg st1.1 9 :=
      getIReg_set_ne hv1.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide)
    obtain ⟨_, _, h59, _, _⟩ := storeSeriesAtFn_spec (col := 1) (off := 0) h1
      (by
        unfold setIRegCap; rw [getIReg_set_eq hv1.1.1.2.2.2.1 (by unfold numIRegs; omega),
          Nat.min_eq_left (by rw [hcap1]; nlinarith), add_zero]; exact hbound)
      (by
        unfold setIRegCap ctrlMemCap
        rw [getIReg_set_eq hv1.1.1.2.2.2.1 (by unfold numIRegs; omega),
          getIReg_set_ne hv1.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide),
          getIReg_set_ne hv1.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide),
          getIReg_set_ne hv1.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide)]
        change (min (guNeg s u) (ctrlMemCap st1.1) + 0 + 1) * (K + 1) ≤ ctrlMemCap st1.1
        rw [hcap1, Nat.min_eq_left (by nlinarith), add_zero]; exact hcap)
    have h51 : getIReg st1.1 5 = getIReg st.1 5 := by
      have h1' := memValidPres_setIRegCap (r := 6) (by decide) (by decide) (by decide) (fun _ => guPos s u) ctx (K + 1) B Mlen st hv
      obtain ⟨_, _, h59', _, _⟩ := storeSeriesAtFn_spec (col := 0) (off := 0) h1'
        (by unfold setIRegCap; rw [getIReg_set_eq hv.1.1.2.2.2.1 (by unfold numIRegs; omega), Nat.min_eq_left (by nlinarith), add_zero]; exact hbp)
        (by
          unfold setIRegCap ctrlMemCap
          rw [getIReg_set_eq hv.1.1.2.2.2.1 (by unfold numIRegs; omega),
            getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide),
            getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide),
            getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide)]
          change (min (guPos s u) (ctrlMemCap st.1) + 0 + 1) * (K + 1) ≤ ctrlMemCap st.1
          rw [Nat.min_eq_left (by nlinarith), add_zero]; exact hcp)
      have h5a' : getIReg (setIRegCap 6 (fun _ => guPos s u) st.1) 5 = getIReg st.1 5 :=
        getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide : (5 : ℕ) ≠ 6)
      exact (h59' 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide)).trans h5a'
    have h91 : getIReg st1.1 9 = getIReg st.1 9 := by
      have h1' := memValidPres_setIRegCap (r := 6) (by decide) (by decide) (by decide) (fun _ => guPos s u) ctx (K + 1) B Mlen st hv
      obtain ⟨_, _, h59', _, _⟩ := storeSeriesAtFn_spec (col := 0) (off := 0) h1'
        (by unfold setIRegCap; rw [getIReg_set_eq hv.1.1.2.2.2.1 (by unfold numIRegs; omega), Nat.min_eq_left (by nlinarith), add_zero]; exact hbp)
        (by
          unfold setIRegCap ctrlMemCap
          rw [getIReg_set_eq hv.1.1.2.2.2.1 (by unfold numIRegs; omega),
            getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide),
            getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide),
            getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide)]
          change (min (guPos s u) (ctrlMemCap st.1) + 0 + 1) * (K + 1) ≤ ctrlMemCap st.1
          rw [Nat.min_eq_left (by nlinarith), add_zero]; exact hcp)
      have h9a' : getIReg (setIRegCap 6 (fun _ => guPos s u) st.1) 9 = getIReg st.1 9 :=
        getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide : (9 : ℕ) ≠ 6)
      exact (h59' 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide)).trans h9a'
    unfold ctrlMemCap; rw [h4, storeColToMemFn]; dsimp only
    rw [h59 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide),
        h59 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide), h5a, h9a, h51, h91]
  refine ⟨hv2, hcap2, ?_, ?_, ?_⟩
  · rw [hpr2 (guPos s u) (ne_of_lt hpos_lt) hbp, hw1]
  · rw [hw2, hrs1]
  · intro sl hne1 hne2 hsl
    rw [hpr2 sl hne2 hsl, hpr1 sl hne1 hsl]

private lemma ctrlMemCap_loadCol {α : Type} {col : ℕ} {slotFn : α → ℕ} {ctx : RingCtx}
    {K B Mlen : ℕ} {x : α} {st : MemState}
    (hv : ValidMemState ctx (K + 1) B Mlen st) (hcol : col < numSlots)
    (hbound : (slotFn x + 1) * (K + 1) ≤ Mlen)
    (hcap : (slotFn x + 1) * (K + 1) ≤ ctrlMemCap st.1) :
    ctrlMemCap (loadMemToColFn col slotFn (x, st)).2.1 = ctrlMemCap st.1 := by
  have h1 := memValidPres_setIRegCap (r := 6) (by decide) (by decide) (by decide) (fun _ => slotFn x) ctx (K + 1) B Mlen st hv
  have h5a : getIReg (setIRegCap 6 (fun _ => slotFn x) st.1) 5 = getIReg st.1 5 :=
    getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide : (5 : ℕ) ≠ 6)
  have h9a : getIReg (setIRegCap 6 (fun _ => slotFn x) st.1) 9 = getIReg st.1 9 :=
    getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide : (9 : ℕ) ≠ 6)
  obtain ⟨hv2, _, h59, _, _⟩ := loadSeriesAtFn_spec (col := col) (off := 0) h1 hcol
    (by unfold setIRegCap; rw [getIReg_set_eq hv.1.1.2.2.2.1 (by unfold numIRegs; omega), Nat.min_eq_left (by nlinarith), add_zero]; exact hbound)
    (by
      unfold setIRegCap ctrlMemCap
      rw [getIReg_set_eq hv.1.1.2.2.2.1 (by unfold numIRegs; omega),
        getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide),
        getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide),
        getIReg_set_ne hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide)]
      change (min (slotFn x) (ctrlMemCap st.1) + 0 + 1) * (K + 1) ≤ ctrlMemCap st.1
      rw [Nat.min_eq_left (by nlinarith), add_zero]; exact hcap)
  unfold ctrlMemCap loadMemToColFn; dsimp only
  rw [validCtrl_ireg4 hv2.1.1, validCtrl_ireg4 hv.1.1,
    h59 5 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide),
    h59 9 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide), h5a, h9a]

private lemma ctrlMemCap_invCol0To1 {α : Type} {pFn : α → ℕ} {ctx : RingCtx}
    {K B Mlen : ℕ} {x : α} {st : MemState} (hv : ValidMemState ctx (K + 1) B Mlen st) :
    ctrlMemCap (invCol0To1Fn pFn (x, st)).2.1 = ctrlMemCap st.1 := by
  have hv1 : ValidMemState ctx (K + 1) B Mlen (setIReg st.1 2 0, st.2.1, st.2.2) := by
    have hvc := validCtrl_setIReg (k := 2) hv.1.1 (by decide) (Nat.zero_le B)
    have h5 := getIReg_set_ne (v := 0) hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide : (5 : ℕ) ≠ 2)
    have h9 := getIReg_set_ne (v := 0) hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide : (9 : ℕ) ≠ 2)
    exact ⟨⟨hvc, hv.1.2⟩, hv.2.1, hv.2.2.1, by simp [h5, h9, hv.2.2.2]⟩
  have h5_1 := getIReg_set_ne (v := 0) hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide : (5 : ℕ) ≠ 2)
  have h9_1 := getIReg_set_ne (v := 0) hv.1.1.2.2.2.1 (by unfold numIRegs; omega) (by decide : (9 : ℕ) ≠ 2)
  have hv2 := MemValidPres.ofAoS (aos59_runScan 10 0 2 0).vp (aos59_runScan 10 0 2 0).k59 ctx (K + 1) B Mlen _ hv1
  have h59_2 := (aos59_runScan 10 0 2 0).k59 ctx (K + 1) B _ _ hv1.1
  set st2 := liftAoS (runScanFn 10 0 2 0) (setIReg st.1 2 0, st.2.1, st.2.2)
  set c3 := setSReg st2.1 2 (rHenselInv (pFn x) st2.1.1.1 st2.1.1.2 (getSReg st2.1 0))
  have hv3 : ValidMemState ctx (K + 1) B Mlen (c3, st2.2.1, st2.2.2) :=
    ⟨⟨validCtrl_setSReg (k := 2) hv2.1.1 (by rw [hv2.1.1.1]; exact rHenselInv_valid hv2.1.1.2.1.1 _ _), hv2.1.2⟩,
      hv2.2.1, hv2.2.2.1, hv2.2.2.2⟩
  have hv4 := MemValidPres.ofAoS (aos59_seriesInv 1 0 15 2).vp (aos59_seriesInv 1 0 15 2).k59 ctx (K + 1) B Mlen _ hv3
  have h59_4 := (aos59_seriesInv 1 0 15 2).k59 ctx (K + 1) B c3 st2.2.1 hv3.1
  have h4_eq : getIReg (seriesInvFn 1 0 15 2 (c3, st2.2.1)).1 4 = K + 1 := validCtrl_ireg4 hv4.1.1
  change seriesMemLen (getIReg (seriesInvFn 1 0 15 2 (c3, st2.2.1)).1 5)
    (getIReg (seriesInvFn 1 0 15 2 (c3, st2.2.1)).1 4)
    (getIReg (seriesInvFn 1 0 15 2 (c3, st2.2.1)).1 9) =
    seriesMemLen (getIReg st.1 5) (getIReg st.1 4) (getIReg st.1 9)
  rw [h4_eq, validCtrl_ireg4 hv.1.1, h59_4.1, h59_4.2]
  change seriesMemLen (getIReg st2.1 5) (K + 1) (getIReg st2.1 9) = _
  unfold st2 liftAoS; dsimp only at h59_2 ⊢
  rw [h59_2.1, h59_2.2, h5_1, h9_1]

set_option maxHeartbeats 600000 in
/-- **Exact Algebraic Specification of Stage B1 (`groupUnitsFn_spec`)**:
Given `mem` holding the lifted reverted units `g_L, lam_L, U_L i, Ax_L i, Ay_L i j` in slots
`bwRevG, bwRevLam, bwRevU, bwRevAx, bwRevAy` and `gui` holding valid `bx_i, by_ij`,
`groupUnitsFn` writes EVERY lifted unit in `groupUnitList g_L lam_L U_L Xr_L Yr_L` into `guPos s u`
and its inverse over `ctx_w` into `guNeg s u`, while preserving ALL slots `< branchWorkSlots s`! -/
theorem groupUnitsFn_spec {p e_w s K B Mlen : ℕ} [Fact p.Prime] {fRem : RingElem}
    (hm : 0 < fRem.length) (hf_lt : ∀ x ∈ fRem, x < p) [Fact (Irreducible (ctxPoly p fRem))]
    (gui : GroupUnitsInput) (hp_eq : gui.p = p) (hs_eq : gui.s = s) (hbx_len : gui.bx.length = s)
    {st : MemState} (hv : ValidMemState (p ^ (e_w + 1), fRem) (K + 1) B Mlen st)
    (hMlen : totalBranchSlots s * (K + 1) ≤ Mlen)
    (hcap : totalBranchSlots s * (K + 1) ≤ ctrlMemCap st.1)
    (g_L lam_L : (PowerSeries (LiftedRing p e_w (ctxPoly (p ^ (e_w + 1)) fRem)))ˣ)
    (U_L Ax_L bx_L : Fin s → (PowerSeries (LiftedRing p e_w (ctxPoly (p ^ (e_w + 1)) fRem)))ˣ)
    (Ay_L by_L : Fin s → Fin s → (PowerSeries (LiftedRing p e_w (ctxPoly (p ^ (e_w + 1)) fRem)))ˣ)
    (hg_mem : memSeriesTrunc (p ^ (e_w + 1), fRem) K bwRevG st.2.2 = truncSeries K g_L.val)
    (hlam_mem : memSeriesTrunc (p ^ (e_w + 1), fRem) K bwRevLam st.2.2 = truncSeries K lam_L.val)
    (hU_mem : ∀ i : Fin s, memSeriesTrunc (p ^ (e_w + 1), fRem) K (bwRevU s i.val) st.2.2 = truncSeries K (U_L i).val)
    (hAx_mem : ∀ i : Fin s, memSeriesTrunc (p ^ (e_w + 1), fRem) K (bwRevAx s i.val) st.2.2 = truncSeries K (Ax_L i).val)
    (hAy_mem : ∀ i j : Fin s, i < j →
      memSeriesTrunc (p ^ (e_w + 1), fRem) K (bwRevAy s i.val j.val) st.2.2 = truncSeries K (Ay_L i j).val)
    (hbx_val : ∀ i : Fin s, ValidElem (p ^ (e_w + 1), fRem) (gui.bx.getD i.val []) ∧
      seriesConst (evalElem (ctxPoly (p ^ (e_w + 1)) fRem) (gui.bx.getD i.val [])) = truncSeries K (bx_L i).val)
    (hby_val : ∀ i j : Fin s, i < j →
      ValidElem (p ^ (e_w + 1), fRem) ((gui.byMat.getD i.val []).getD j.val []) ∧
      seriesConst (evalElem (ctxPoly (p ^ (e_w + 1)) fRem) ((gui.byMat.getD i.val []).getD j.val [])) =
        truncSeries K (by_L i j).val) :
    let ctx_w := (p ^ (e_w + 1), fRem)
    let res := groupUnitsFn (gui, st)
    let Xr_L : Fin s → (PowerSeries (LiftedRing p e_w (ctxPoly (p ^ (e_w + 1)) fRem)))ˣ :=
      fun i => bx_L i * (Ax_L i)⁻¹
    let Yr_L : Fin s → Fin s → (PowerSeries (LiftedRing p e_w (ctxPoly (p ^ (e_w + 1)) fRem)))ˣ :=
      fun i j => by_L i j * (Ay_L i j)⁻¹
    let uList := groupUnitList g_L lam_L U_L Xr_L Yr_L
    res.1 = gui ∧
    ValidMemState ctx_w (K + 1) B Mlen res.2 ∧
    ctrlMemCap res.2.1 = ctrlMemCap st.1 ∧
    (∀ sl < branchWorkSlots s, memSeriesTrunc ctx_w K sl res.2.2.2 = memSeriesTrunc ctx_w K sl st.2.2) ∧
    (∀ (k : ℕ) (hk : k < uList.length),
      let u := (groupUnitSlotList s).getD k 0
      memSeriesTrunc ctx_w K (guPos s u) res.2.2.2 = truncSeries K (uList[k]'hk).val ∧
      memSeriesTrunc ctx_w K (guNeg s u) res.2.2.2 = truncSeries K ((uList[k]'hk)⁻¹).val) := by
  let ctx_w := (p ^ (e_w + 1), fRem)
  let fLift := ctxPoly (p ^ (e_w + 1)) fRem
  let Xr_L : Fin s → (PowerSeries (LiftedRing p e_w fLift))ˣ := fun i => bx_L i * (Ax_L i)⁻¹
  let Yr_L : Fin s → Fin s → (PowerSeries (LiftedRing p e_w fLift))ˣ := fun i j => by_L i j * (Ay_L i j)⁻¹
  have hslot_le : ∀ sl < totalBranchSlots s, (sl + 1) * (K + 1) ≤ Mlen ∧ (sl + 1) * (K + 1) ≤ ctrlMemCap st.1 :=
    fun sl hsl => ⟨le_trans (Nat.mul_le_mul_right _ hsl) hMlen, le_trans (Nat.mul_le_mul_right _ hsl) hcap⟩
  have hbw_lt : ∀ sl < branchWorkSlots s, sl < totalBranchSlots s := fun sl hsl => by
    unfold totalBranchSlots; omega
  have hgu_lt : ∀ u < groupUnitCount s, guNeg s u < totalBranchSlots s := fun u hu => by
    unfold guNeg totalBranchSlots groupUnitSlots; omega
  -- Helper: compute `C(bElem) * (A_unit)⁻¹` in `col 0` and its inverse in `col 1`, storing at `guPos/guNeg`
  have hRatioStep : ∀ {α : Type} {x : α} {st0 : MemState} {srcSlot uIdx : ℕ} {bElem : RingElem}
      (A_u b_u : (PowerSeries (LiftedRing p e_w fLift))ˣ),
      ValidMemState ctx_w (K + 1) B Mlen st0 →
      ctrlMemCap st0.1 = ctrlMemCap st.1 →
      srcSlot < branchWorkSlots s → uIdx < groupUnitCount s →
      memSeriesTrunc ctx_w K srcSlot st0.2.2 = truncSeries K A_u.val →
      ValidElem ctx_w bElem →
      seriesConst (evalElem fLift bElem) = truncSeries K b_u.val →
      let p1 := loadMemToColFn (α := α) 0 (fun _ => srcSlot) (x, st0)
      let p2 := invCol0To1Fn (fun _ => p) p1
      let p3 := setSR 3 (fun _ => bElem) p2
      let p4 := doAoS (runScanFn 2 2 3 0) p3
      let p5 := doAoS (seriesMulFn 0 2 1 15) p4
      let p6 := invCol0To1Fn (fun _ => p) p5
      let p7 := storeColToMemFn 0 (fun _ => guPos s uIdx) p6
      let p8 := storeColToMemFn 1 (fun _ => guNeg s uIdx) p7
      ValidMemState ctx_w (K + 1) B Mlen p8.2 ∧
      ctrlMemCap p8.2.1 = ctrlMemCap st.1 ∧
      memSeriesTrunc ctx_w K (guPos s uIdx) p8.2.2.2 = truncSeries K (b_u * A_u⁻¹).val ∧
      memSeriesTrunc ctx_w K (guNeg s uIdx) p8.2.2.2 = truncSeries K ((b_u * A_u⁻¹)⁻¹).val ∧
      (∀ sl, sl ≠ guPos s uIdx → sl ≠ guNeg s uIdx → (sl + 1) * (K + 1) ≤ Mlen →
        memSeriesTrunc ctx_w K sl p8.2.2.2 = memSeriesTrunc ctx_w K sl st0.2.2) := by
    intro α x st0 srcSlot uIdx bElem A_u b_u hv0 hcap0 hsrc hu hA hb_v hb_eq
    have hsb := hslot_le srcSlot (hbw_lt srcSlot hsrc)
    have hub := hslot_le (guNeg s uIdx) (hgu_lt uIdx hu)
    obtain ⟨h1_x, hv1, hm1, hc1, _⟩ := loadMemToColFn_spec (col := 0) (slotFn := fun _ : α => srcSlot) (x := x) hv0
      (by unfold numSlots; omega) hsb.1 (by rw [hcap0]; exact hsb.2)
    have hcap1 : ctrlMemCap (loadMemToColFn (α := α) 0 (fun _ => srcSlot) (x, st0)).2.1 = ctrlMemCap st.1 :=
      (ctrlMemCap_loadCol hv0 (by unfold numSlots; omega) hsb.1 (by rw [hcap0]; exact hsb.2)).trans hcap0
    rw [hA] at hc1
    rcases hp1 : loadMemToColFn (α := α) 0 (fun _ => srcSlot) (x, st0) with ⟨x1, st1⟩
    rw [hp1] at h1_x hv1 hm1 hc1 hcap1; dsimp only at h1_x hv1 hm1 hc1 hcap1; subst x1
    obtain ⟨h2_x, hv2, hm2, _, hc2⟩ := invCol0To1Fn_spec (pFn := fun _ : α => p) hm hf_lt rfl hv1 A_u hc1
    have hcap2 : ctrlMemCap (invCol0To1Fn (fun _ => p) (x, st1)).2.1 = ctrlMemCap st.1 :=
      (ctrlMemCap_invCol0To1 hv1).trans hcap1
    rcases hp2 : invCol0To1Fn (fun _ => p) (x, st1) with ⟨x2, st2⟩
    rw [hp2] at h2_x hv2 hm2 hc2 hcap2; dsimp only at h2_x hv2 hm2 hc2 hcap2; subst x2
    have hcl_b : rClamp st2.1.1.1 st2.1.1.2.length bElem = bElem := by
      rw [hv2.1.1.1]; exact rClamp_eq_of_valid hv2.1.1.2.1.1 hb_v
    let st3 : MemState := (setSReg st2.1 3 bElem, st2.2.1, st2.2.2)
    have hp3 : setSR 3 (fun _ : α => bElem) (x, st2) = (x, st3) := by
      unfold setSR; dsimp only; rw [hcl_b]
    have hv3 : ValidMemState ctx_w (K + 1) B Mlen st3 :=
      ⟨⟨validCtrl_setSReg (k := 3) hv2.1.1 hb_v, hv2.1.2⟩,
        hv2.2.1, hv2.2.2.1, hv2.2.2.2⟩
    have hs3 : getSReg st3.1 3 = bElem :=
      getSReg_set_eq hv2.1.1.2.2.2.2.2.2.1 (by unfold numSRegs; omega)
    have hcap3 : ctrlMemCap st3.1 = ctrlMemCap st.1 := hcap2
    rcases hs4 : runScanFn 2 2 3 0 (st3.1, st3.2.1) with ⟨c4, rs4⟩
    obtain ⟨hv4_s, _, _, hfr4⟩ := step_runScan_pure hv3.1 hs4 (by omega) (by omega)
    have h59_4 := (aos59_runScan 2 2 3 0).k59 ctx_w (K + 1) B _ _ hv3.1; rw [hs4] at h59_4
    have hv4 : ValidMemState ctx_w (K + 1) B Mlen (c4, rs4, st3.2.2) :=
      ⟨hv4_s, hv3.2.1, hv3.2.2.1, by simp [h59_4.1, h59_4.2, hv3.2.2.2]⟩
    have hcap4 : ctrlMemCap c4 = ctrlMemCap st.1 := by
      unfold ctrlMemCap at hcap3 ⊢
      rw [validCtrl_ireg4 hv4.1.1, ← validCtrl_ireg4 hv3.1.1, h59_4.1, h59_4.2]; exact hcap3
    have hc4_2 : evalColSeries fLift ctx_w 2 K rs4 = truncSeries K b_u.val := by
      have h := evalColSeries_runScan_constSReg hv3.1 (a := 2) (b := 3) (c := 0) (by unfold numSlots; omega)
      rw [hs4, hs3, hb_eq] at h; exact h
    have hc4_1 : evalColSeries fLift ctx_w 1 K rs4 = truncSeries K (A_u⁻¹).val := by
      rw [hfr4 1 (by unfold numSlots; omega) (by decide)]; exact hc2
    rcases hs5 : seriesMulFn 0 2 1 15 (c4, rs4) with ⟨c5, rs5⟩
    obtain ⟨hv5_s, _, _, hval5, _⟩ := step_seriesMul hv4.1 hs5
    have h59_5 := (aos59_seriesMul 0 2 1 15).k59 ctx_w (K + 1) B c4 rs4 hv4.1; rw [hs5] at h59_5
    have hv5 : ValidMemState ctx_w (K + 1) B Mlen (c5, rs5, st3.2.2) :=
      ⟨hv5_s, hv4.2.1, hv4.2.2.1, by simp [h59_5.1, h59_5.2, hv4.2.2.2]⟩
    have hcap5 : ctrlMemCap c5 = ctrlMemCap st.1 := by
      unfold ctrlMemCap at hcap4 ⊢
      rw [validCtrl_ireg4 hv5.1.1, ← validCtrl_ireg4 hv4.1.1, h59_5.1, h59_5.2]; exact hcap4
    have hc5_0 : evalColSeries fLift ctx_w 0 K rs5 = truncSeries K (b_u * A_u⁻¹).val := by
      rw [hval5, hc4_2, hc4_1, seriesMul_agrees]; rfl
    have hp5_eq : doAoS (seriesMulFn 0 2 1 15) (doAoS (runScanFn 2 2 3 0) (x, st3)) = (x, (c5, rs5, st3.2.2)) := by
      unfold doAoS liftAoS; dsimp only; rw [hs4]; dsimp only; rw [hs5]
    obtain ⟨h6_x, hv6, hm6, hc6_0, hc6_1⟩ := invCol0To1Fn_spec (pFn := fun _ : α => p) hm hf_lt rfl hv5 (b_u * A_u⁻¹) hc5_0
    have hcap6 : ctrlMemCap (invCol0To1Fn (fun _ => p) (x, (c5, rs5, st3.2.2))).2.1 = ctrlMemCap st.1 :=
      (ctrlMemCap_invCol0To1 hv5).trans hcap5
    rcases hp6 : invCol0To1Fn (fun _ => p) (x, (c5, rs5, st3.2.2)) with ⟨x6, st6⟩
    rw [hp6] at h6_x hv6 hm6 hc6_0 hc6_1 hcap6
    dsimp only at h6_x hv6 hm6 hc6_0 hc6_1 hcap6; subst x6
    obtain ⟨hv8, hcap8, hp8_0, hp8_1, hpr8⟩ := storePosNeg_spec (α := α) (s := s) (u := uIdx) (x := x) hv6 hub.1
      (by rw [hcap6]; exact hub.2)
    have hmem6 : st6.2.2 = st0.2.2 := hm6.trans (hm2.trans hm1)
    have hp78 : storeColToMemFn 1 (fun _ => guNeg s uIdx) (storeColToMemFn 0 (fun _ => guPos s uIdx) (x, st6)) =
        storeColToMemFn 1 (fun _ => guNeg s uIdx) (x, (storeColToMemFn 0 (fun _ => guPos s uIdx) (x, st6)).2) :=
      congrArg (storeColToMemFn 1 (fun _ => guNeg s uIdx)) (Prod.ext (storeColToMemFn_fst _ _ _) rfl)
    dsimp only
    rw [hp2, hp3, hp5_eq, hp6, hp78]
    refine ⟨hv8, hcap8.trans hcap6, by rw [hp8_0, hc6_0], by rw [hp8_1, hc6_1],
      fun sl h1 h2 hsl => (hpr8 sl h1 h2 hsl).trans (by rw [hmem6])⟩
  -- Step 1: `guInitGLamFn` writes units `0` (`g_L`) and `1` (`lam_L`)
  have hS1 :
      let st1 := (guInitGLamFn (gui, st)).2
      ValidMemState ctx_w (K + 1) B Mlen st1 ∧
      ctrlMemCap st1.1 = ctrlMemCap st.1 ∧
      (∀ sl < branchWorkSlots s, memSeriesTrunc ctx_w K sl st1.2.2 = memSeriesTrunc ctx_w K sl st.2.2) ∧
      memSeriesTrunc ctx_w K (guPos s 0) st1.2.2 = truncSeries K g_L.val ∧
      memSeriesTrunc ctx_w K (guNeg s 0) st1.2.2 = truncSeries K g_L⁻¹.val ∧
      memSeriesTrunc ctx_w K (guPos s 1) st1.2.2 = truncSeries K lam_L.val ∧
      memSeriesTrunc ctx_w K (guNeg s 1) st1.2.2 = truncSeries K lam_L⁻¹.val := by
    have hbG := hslot_le bwRevG (hbw_lt bwRevG (by unfold bwRevG branchWorkSlots; omega))
    have hbL := hslot_le bwRevLam (hbw_lt bwRevLam (by unfold bwRevLam branchWorkSlots; omega))
    have hb0 := hslot_le (guNeg s 0) (hgu_lt 0 (by unfold groupUnitCount; omega))
    have hb1 := hslot_le (guNeg s 1) (hgu_lt 1 (by unfold groupUnitCount; omega))
    obtain ⟨hg1, hv1, hm1, hc1, _⟩ := loadMemToColFn_spec (col := 0) (slotFn := fun _ : GroupUnitsInput => bwRevG)
      (x := gui) hv (by unfold numSlots; omega) hbG.1 hbG.2
    have hcap1 := ctrlMemCap_loadCol (col := 0) (slotFn := fun _ : GroupUnitsInput => bwRevG)
      (x := gui) hv (by unfold numSlots; omega) hbG.1 hbG.2
    rw [hg_mem] at hc1
    rcases hp1 : loadMemToColFn 0 (fun _ : GroupUnitsInput => bwRevG) (gui, st) with ⟨g1, st1a⟩
    rw [hp1] at hg1 hv1 hm1 hc1 hcap1; dsimp only at hg1 hv1 hm1 hc1 hcap1; subst g1
    obtain ⟨hg2, hv2, hm2, hc2_0, hc2_1⟩ := invCol0To1Fn_spec (pFn := fun g : GroupUnitsInput => g.p) hm hf_lt hp_eq hv1 g_L hc1
    have hcap2 := (ctrlMemCap_invCol0To1 (pFn := fun g : GroupUnitsInput => g.p) (x := gui) hv1).trans hcap1
    rcases hp2 : invCol0To1Fn (fun g : GroupUnitsInput => g.p) (gui, st1a) with ⟨g2, st2a⟩
    rw [hp2] at hg2 hv2 hm2 hc2_0 hc2_1 hcap2; dsimp only at hg2 hv2 hm2 hc2_0 hc2_1 hcap2; subst g2
    obtain ⟨hv3, hcap3, hg_p, hg_n, hpr3⟩ := storePosNeg_spec (α := GroupUnitsInput) (s := s) (u := 0)
      (x := gui) hv2 hb0.1 (by rw [hcap2]; exact hb0.2)
    have hcap3' := hcap3.trans hcap2
    set st3a := (storeColToMemFn (α := GroupUnitsInput) 1 (fun _ => guNeg s 0)
      (gui, (storeColToMemFn (α := GroupUnitsInput) 0 (fun _ => guPos s 0) (gui, st2a)).2)).2
    have hlam3 : memSeriesTrunc ctx_w K bwRevLam st3a.2.2 = truncSeries K lam_L.val := by
      rw [hpr3 bwRevLam (by unfold bwRevLam guPos branchWorkSlots; omega)
        (by unfold bwRevLam guNeg branchWorkSlots; omega) hbL.1, hm2, hm1, hlam_mem]
    obtain ⟨hg4, hv4, hm4, hc4, _⟩ := loadMemToColFn_spec (col := 0) (slotFn := fun _ : GroupUnitsInput => bwRevLam)
      (x := gui) hv3 (by unfold numSlots; omega) hbL.1 (by rw [hcap3']; exact hbL.2)
    have hcap4 := (ctrlMemCap_loadCol (col := 0) (slotFn := fun _ : GroupUnitsInput => bwRevLam)
      (x := gui) hv3 (by unfold numSlots; omega) hbL.1 (by rw [hcap3']; exact hbL.2)).trans hcap3'
    rw [hlam3] at hc4
    rcases hp4 : loadMemToColFn 0 (fun _ : GroupUnitsInput => bwRevLam) (gui, st3a) with ⟨g4, st4a⟩
    rw [hp4] at hg4 hv4 hm4 hc4 hcap4; dsimp only at hg4 hv4 hm4 hc4 hcap4; subst g4
    obtain ⟨hg5, hv5, hm5, hc5_0, hc5_1⟩ := invCol0To1Fn_spec (pFn := fun g : GroupUnitsInput => g.p) hm hf_lt hp_eq hv4 lam_L hc4
    have hcap5 := (ctrlMemCap_invCol0To1 (pFn := fun g : GroupUnitsInput => g.p) (x := gui) hv4).trans hcap4
    rcases hp5 : invCol0To1Fn (fun g : GroupUnitsInput => g.p) (gui, st4a) with ⟨g5, st5a⟩
    rw [hp5] at hg5 hv5 hm5 hc5_0 hc5_1 hcap5; dsimp only at hg5 hv5 hm5 hc5_0 hc5_1 hcap5; subst g5
    obtain ⟨hv6, hcap6, hl_p, hl_n, hpr6⟩ := storePosNeg_spec (α := GroupUnitsInput) (s := s) (u := 1)
      (x := gui) hv5 hb1.1 (by rw [hcap5]; exact hb1.2)
    have hcap6' := hcap6.trans hcap5
    have heq_init : guInitGLamFn (gui, st) =
        storeColToMemFn (α := GroupUnitsInput) 1 (fun _ => guNeg s 1)
          (gui, (storeColToMemFn (α := GroupUnitsInput) 0 (fun _ => guPos s 1) (gui, st5a)).2) := by
      unfold guInitGLamFn; dsimp only
      rw [hp1, hp2]
      have hs0 : storeColToMemFn (α := GroupUnitsInput) 0 (fun g => guPos g.s 0) (gui, st2a) =
          (gui, (storeColToMemFn (α := GroupUnitsInput) 0 (fun _ => guPos s 0) (gui, st2a)).2) := by
        refine Prod.ext (storeColToMemFn_fst _ _ _) ?_
        unfold storeColToMemFn; dsimp only; rw [hs_eq]
      rw [hs0]
      have hs1 : storeColToMemFn (α := GroupUnitsInput) 1 (fun g => guNeg g.s 0)
            (gui, (storeColToMemFn (α := GroupUnitsInput) 0 (fun _ => guPos s 0) (gui, st2a)).2) =
          (gui, st3a) := by
        refine Prod.ext (storeColToMemFn_fst _ _ _) ?_
        unfold st3a storeColToMemFn; dsimp only; rw [hs_eq]
      rw [hs1, hp4, hp5]
      have hs2 : storeColToMemFn (α := GroupUnitsInput) 0 (fun g => guPos g.s 1) (gui, st5a) =
          (gui, (storeColToMemFn (α := GroupUnitsInput) 0 (fun _ => guPos s 1) (gui, st5a)).2) := by
        refine Prod.ext (storeColToMemFn_fst _ _ _) ?_
        unfold storeColToMemFn; dsimp only; rw [hs_eq]
      rw [hs2]
      unfold storeColToMemFn; dsimp only; rw [hs_eq]
    dsimp only; rw [heq_init]
    refine ⟨hv6, hcap6', fun sl hsl => ?_, ?_, ?_, by rw [hl_p, hc5_0], by rw [hl_n, hc5_1]⟩
    · have hsl_b := (hslot_le sl (hbw_lt sl hsl)).1
      rw [hpr6 sl (by unfold guPos; omega) (by unfold guNeg; omega) hsl_b, hm5, hm4,
          hpr3 sl (by unfold guPos; omega) (by unfold guNeg; omega) hsl_b, hm2, hm1]
    · rw [hpr6 (guPos s 0) (by unfold guPos; omega) (by unfold guPos guNeg; omega)
        (le_trans (Nat.mul_le_mul_right _ (by unfold guPos guNeg; omega)) hb0.1), hm5, hm4, hg_p, hc2_0]
    · rw [hpr6 (guNeg s 0) (by unfold guPos guNeg; omega) (by unfold guNeg; omega) hb0.1, hm5, hm4, hg_n, hc2_1]
  -- Step 2: `guSingleLoopFn` writes `U_L i` (`2 + i`) and `Xr_L i` (`2 + s + i`) for all `i < s`
  set st1 := (guInitGLamFn (gui, st)).2
  have hS2_inv : ∀ n ≤ s,
      let res := guSingleStepFn^[n] ((gui, 0), st1)
      res.1 = (gui, n) ∧
      ValidMemState ctx_w (K + 1) B Mlen res.2 ∧
      ctrlMemCap res.2.1 = ctrlMemCap st.1 ∧
      (∀ sl < branchWorkSlots s, memSeriesTrunc ctx_w K sl res.2.2.2 = memSeriesTrunc ctx_w K sl st.2.2) ∧
      memSeriesTrunc ctx_w K (guPos s 0) res.2.2.2 = truncSeries K g_L.val ∧
      memSeriesTrunc ctx_w K (guNeg s 0) res.2.2.2 = truncSeries K g_L⁻¹.val ∧
      memSeriesTrunc ctx_w K (guPos s 1) res.2.2.2 = truncSeries K lam_L.val ∧
      memSeriesTrunc ctx_w K (guNeg s 1) res.2.2.2 = truncSeries K lam_L⁻¹.val ∧
      (∀ i : Fin s, i.val < n →
        memSeriesTrunc ctx_w K (guPos s (2 + i.val)) res.2.2.2 = truncSeries K (U_L i).val ∧
        memSeriesTrunc ctx_w K (guNeg s (2 + i.val)) res.2.2.2 = truncSeries K (U_L i)⁻¹.val ∧
        memSeriesTrunc ctx_w K (guPos s (2 + s + i.val)) res.2.2.2 = truncSeries K (Xr_L i).val ∧
        memSeriesTrunc ctx_w K (guNeg s (2 + s + i.val)) res.2.2.2 = truncSeries K (Xr_L i)⁻¹.val) := by
    intro n hn
    induction n with
    | zero =>
      exact ⟨rfl, hS1.1, hS1.2.1, hS1.2.2.1, hS1.2.2.2.1, hS1.2.2.2.2.1,
        hS1.2.2.2.2.2.1, hS1.2.2.2.2.2.2, fun _ hi => by omega⟩
    | succ n ih =>
      obtain ⟨hfst, hvn, hcapn, hbw_n, hg_p, hg_n, hl_p, hl_n, hprev⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      rcases heq : guSingleStepFn^[n] ((gui, 0), st1) with ⟨q, stn⟩
      rw [heq] at hfst hvn hcapn hbw_n hg_p hg_n hl_p hl_n hprev
      dsimp only at hfst hvn hcapn hbw_n hg_p hg_n hl_p hl_n hprev; subst hfst
      let iN : Fin s := ⟨n, hn⟩
      have hbU := hslot_le (bwRevU s n) (hbw_lt _ (by unfold bwRevU branchWorkSlots; omega))
      have hbgU := hslot_le (guNeg s (2 + n)) (hgu_lt _ (by unfold groupUnitCount; omega))
      obtain ⟨hqa, hva, hma, hca, _⟩ := loadMemToColFn_spec (col := 0) (slotFn := fun q : GroupUnitsInput × ℕ => bwRevU q.1.s q.2)
        (x := (gui, n)) hvn (by unfold numSlots; omega) (by dsimp only; rw [hs_eq]; exact hbU.1)
        (by dsimp only; rw [hcapn, hs_eq]; exact hbU.2)
      have hcapa := (ctrlMemCap_loadCol (col := 0) (slotFn := fun q : GroupUnitsInput × ℕ => bwRevU q.1.s q.2)
        (x := (gui, n)) hvn (by unfold numSlots; omega) (by dsimp only; rw [hs_eq]; exact hbU.1)
        (by dsimp only; rw [hcapn, hs_eq]; exact hbU.2)).trans hcapn
      rcases hpa : loadMemToColFn 0 (fun q : GroupUnitsInput × ℕ => bwRevU q.1.s q.2) ((gui, n), stn) with ⟨qa, sta⟩
      rw [hpa] at hqa hva hma hca hcapa; dsimp only at hqa hva hma hca hcapa; subst qa
      have hca' : evalColSeries fLift ctx_w 0 K sta.2.1 = truncSeries K (U_L iN).val := by
        rw [hca, hs_eq, hbw_n (bwRevU s n) (by unfold bwRevU branchWorkSlots; omega), hU_mem iN]
      obtain ⟨hqb, hvb, hmb, hcb0, hcb1⟩ := invCol0To1Fn_spec (pFn := fun q : GroupUnitsInput × ℕ => q.1.p)
        (x := (gui, n)) hm hf_lt hp_eq hva (U_L iN) hca'
      have hcapb := (ctrlMemCap_invCol0To1 (pFn := fun q : GroupUnitsInput × ℕ => q.1.p) (x := (gui, n)) hva).trans hcapa
      rcases hpb : invCol0To1Fn (fun q : GroupUnitsInput × ℕ => q.1.p) ((gui, n), sta) with ⟨qb, stb⟩
      rw [hpb] at hqb hvb hmb hcb0 hcb1 hcapb; dsimp only at hqb hvb hmb hcb0 hcb1 hcapb; subst qb
      obtain ⟨hvc, hcapc, hu_p, hu_n, hprc⟩ := storePosNeg_spec (α := GroupUnitsInput × ℕ) (s := s) (u := 2 + n)
        (x := (gui, n)) hvb hbgU.1 (by rw [hcapb]; exact hbgU.2)
      have hcapc' := hcapc.trans hcapb
      set stc := (storeColToMemFn (α := GroupUnitsInput × ℕ) 1 (fun _ => guNeg s (2 + n))
        ((gui, n), (storeColToMemFn (α := GroupUnitsInput × ℕ) 0 (fun _ => guPos s (2 + n)) ((gui, n), stb)).2)).2
      have hAx_c : memSeriesTrunc ctx_w K (bwRevAx s n) stc.2.2 = truncSeries K (Ax_L iN).val := by
        rw [hprc (bwRevAx s n) (by unfold bwRevAx guPos branchWorkSlots; omega)
          (by unfold bwRevAx guNeg branchWorkSlots; omega)
          (hslot_le _ (hbw_lt _ (by unfold bwRevAx branchWorkSlots; omega))).1,
          hmb, hma, hbw_n _ (by unfold bwRevAx branchWorkSlots; omega), hAx_mem iN]
      obtain ⟨hvd, hcapd, hxr_p, hxr_n, hprd⟩ := hRatioStep (α := GroupUnitsInput × ℕ) (x := (gui, n))
        (st0 := stc) (srcSlot := bwRevAx s n) (uIdx := 2 + s + n) (bElem := gui.bx.getD n [])
        (Ax_L iN) (bx_L iN) hvc hcapc' (by unfold bwRevAx branchWorkSlots; omega)
        (by unfold groupUnitCount; omega) hAx_c (hbx_val iN).1 (hbx_val iN).2
      have hstep_eq : guSingleStepFn ((gui, n), stn) =
          ((gui, n + 1),
           (storeColToMemFn (α := GroupUnitsInput × ℕ) 1 (fun _ => guNeg s (2 + s + n))
             (storeColToMemFn (α := GroupUnitsInput × ℕ) 0 (fun _ => guPos s (2 + s + n))
               (invCol0To1Fn (fun _ => p)
                 (doAoS (seriesMulFn 0 2 1 15)
                   (doAoS (runScanFn 2 2 3 0)
                     (setSR 3 (fun _ => gui.bx.getD n [])
                       (invCol0To1Fn (fun _ => p)
                         (loadMemToColFn 0 (fun _ => bwRevAx s n) ((gui, n), stc))))))))).2) := by
        have hmin : min (n + 1) (min gui.s gui.bx.length) = n + 1 := by
          rw [hs_eq, hbx_len, min_self]; exact Nat.min_eq_left hn
        unfold guSingleStepFn; dsimp only
        refine Prod.ext (by rw [guSingleBody_fst]; dsimp only; rw [hmin]) ?_
        rw [hpa, hpb]
        have hs0 : storeColToMemFn 0 (fun q : GroupUnitsInput × ℕ => guPos q.1.s (2 + q.2)) ((gui, n), stb) =
            ((gui, n), (storeColToMemFn (α := GroupUnitsInput × ℕ) 0 (fun _ => guPos s (2 + n)) ((gui, n), stb)).2) := by
          refine Prod.ext (storeColToMemFn_fst _ _ _) ?_
          unfold storeColToMemFn; dsimp only; rw [hs_eq]
        rw [hs0]
        have hs1 : storeColToMemFn 1 (fun q : GroupUnitsInput × ℕ => guNeg q.1.s (2 + q.2))
              ((gui, n), (storeColToMemFn (α := GroupUnitsInput × ℕ) 0 (fun _ => guPos s (2 + n)) ((gui, n), stb)).2) =
            ((gui, n), stc) := by
          refine Prod.ext (storeColToMemFn_fst _ _ _) ?_
          unfold stc storeColToMemFn; dsimp only; rw [hs_eq]
        rw [hs1]
        have h1 : loadMemToColFn 0 (fun q : GroupUnitsInput × ℕ => bwRevAx q.1.s q.2) ((gui, n), stc) =
            loadMemToColFn 0 (fun _ => bwRevAx s n) ((gui, n), stc) := by
          unfold loadMemToColFn; dsimp only; rw [hs_eq]
        rw [h1]
        set q1 := loadMemToColFn 0 (fun _ : GroupUnitsInput × ℕ => bwRevAx s n) ((gui, n), stc)
        have h2 : invCol0To1Fn (fun q : GroupUnitsInput × ℕ => q.1.p) q1 = invCol0To1Fn (fun _ => p) q1 := by
          unfold invCol0To1Fn; dsimp only; rw [doAoS_fst_node0]; simp only [q1, loadMemToColFn_fst, hp_eq]
        rw [h2]
        set q2 := invCol0To1Fn (fun _ : GroupUnitsInput × ℕ => p) q1
        have h3 : setSR 3 (fun q : GroupUnitsInput × ℕ => q.1.bx.getD q.2 []) q2 =
            setSR 3 (fun _ => gui.bx.getD n []) q2 := by
          unfold setSR; dsimp only; simp only [q2, q1, invCol0To1Fn_fst, loadMemToColFn_fst]
        rw [h3]
        set q5 := doAoS (seriesMulFn 0 2 1 15) (doAoS (runScanFn 2 2 3 0)
          (setSR 3 (fun _ : GroupUnitsInput × ℕ => gui.bx.getD n []) q2))
        have hq5_1 : q5.1 = (gui, n) := by
          dsimp only [q5, q2, q1]
          rw [doAoS_fst_node0, doAoS_fst_node0, setSR_fst_node, invCol0To1Fn_fst, loadMemToColFn_fst]
        have h6 : invCol0To1Fn (fun q : GroupUnitsInput × ℕ => q.1.p) q5 = invCol0To1Fn (fun _ => p) q5 := by
          unfold invCol0To1Fn; dsimp only; rw [doAoS_fst_node0]; simp only [hq5_1, hp_eq]
        rw [h6]
        set q6 := invCol0To1Fn (fun _ : GroupUnitsInput × ℕ => p) q5
        have hq6_1 : q6.1 = (gui, n) := by dsimp only [q6]; rw [invCol0To1Fn_fst, hq5_1]
        have h7 : storeColToMemFn 0 (fun q : GroupUnitsInput × ℕ => guPos q.1.s (2 + q.1.s + q.2)) q6 =
            storeColToMemFn 0 (fun _ => guPos s (2 + s + n)) q6 := by
          unfold storeColToMemFn; dsimp only; rw [hq6_1, hs_eq]
        rw [h7]
        set q7 := storeColToMemFn 0 (fun _ : GroupUnitsInput × ℕ => guPos s (2 + s + n)) q6
        have hq7_1 : q7.1 = (gui, n) := by dsimp only [q7]; rw [storeColToMemFn_fst, hq6_1]
        have h8 : storeColToMemFn 1 (fun q : GroupUnitsInput × ℕ => guNeg q.1.s (2 + q.1.s + q.2)) q7 =
            storeColToMemFn 1 (fun _ => guNeg s (2 + s + n)) q7 := by
          unfold storeColToMemFn; dsimp only; rw [hq7_1, hs_eq]
        rw [h8]
      have hpres_both : ∀ sl, sl ≠ guPos s (2 + n) → sl ≠ guNeg s (2 + n) →
          sl ≠ guPos s (2 + s + n) → sl ≠ guNeg s (2 + s + n) → (sl + 1) * (K + 1) ≤ Mlen →
          memSeriesTrunc ctx_w K sl (guSingleStepFn ((gui, n), stn)).2.2.2 =
            memSeriesTrunc ctx_w K sl stn.2.2 := fun sl h1 h2 h3 h4 hsl => by
        rw [hstep_eq]; dsimp only
        rw [hprd sl h3 h4 hsl, hprc sl h1 h2 hsl, hmb, hma]
      refine ⟨by rw [hstep_eq], by rw [hstep_eq]; exact hvd, by rw [hstep_eq]; exact hcapd,
        fun sl hsl => (hpres_both sl (by unfold guPos; omega) (by unfold guNeg; omega)
          (by unfold guPos; omega) (by unfold guNeg; omega) (hslot_le sl (hbw_lt sl hsl)).1).trans (hbw_n sl hsl),
        by rw [hpres_both (guPos s 0) (by unfold guPos; omega) (by unfold guPos guNeg; omega)
          (by unfold guPos; omega) (by unfold guPos guNeg; omega)
          (hslot_le _ (by unfold guPos totalBranchSlots groupUnitSlots groupUnitCount; omega)).1, hg_p],
        by rw [hpres_both (guNeg s 0) (by unfold guPos guNeg; omega) (by unfold guNeg; omega)
          (by unfold guPos guNeg; omega) (by unfold guNeg; omega)
          (hslot_le _ (hgu_lt 0 (by unfold groupUnitCount; omega))).1, hg_n],
        by rw [hpres_both (guPos s 1) (by unfold guPos; omega) (by unfold guPos guNeg; omega)
          (by unfold guPos; omega) (by unfold guPos guNeg; omega)
          (hslot_le _ (by unfold guPos totalBranchSlots groupUnitSlots groupUnitCount; omega)).1, hl_p],
        by rw [hpres_both (guNeg s 1) (by unfold guPos guNeg; omega) (by unfold guNeg; omega)
          (by unfold guPos guNeg; omega) (by unfold guNeg; omega)
          (hslot_le _ (hgu_lt 1 (by unfold groupUnitCount; omega))).1, hl_n],
        fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq_i
      · obtain ⟨ha, hb, hc, hd⟩ := hprev i hlt
        refine ⟨
          (hpres_both _ (by unfold guPos; omega) (by unfold guPos guNeg; omega)
            (by unfold guPos; omega) (by unfold guPos guNeg; omega)
            (hslot_le _ (by unfold guPos totalBranchSlots groupUnitSlots groupUnitCount; have := i.isLt; omega)).1).trans ha,
          (hpres_both _ (by unfold guPos guNeg; omega) (by unfold guNeg; omega)
            (by unfold guPos guNeg; omega) (by unfold guNeg; omega)
            (hslot_le _ (hgu_lt _ (by unfold groupUnitCount; have := i.isLt; omega))).1).trans hb,
          (hpres_both _ (by unfold guPos; omega) (by unfold guPos guNeg; omega)
            (by unfold guPos; omega) (by unfold guPos guNeg; omega)
            (hslot_le _ (by unfold guPos totalBranchSlots groupUnitSlots groupUnitCount; have := i.isLt; omega)).1).trans hc,
          (hpres_both _ (by unfold guPos guNeg; omega) (by unfold guNeg; omega)
            (by unfold guPos guNeg; omega) (by unfold guNeg; omega)
            (hslot_le _ (hgu_lt _ (by unfold groupUnitCount; have := i.isLt; omega))).1).trans hd⟩
      · have hi_eq : i = iN := Fin.ext heq_i
        subst hi_eq
        refine ⟨?_, ?_, by rw [hstep_eq]; exact hxr_p, by rw [hstep_eq]; exact hxr_n⟩
        · rw [hstep_eq]; dsimp only
          rw [hprd _ (by unfold guPos; omega) (by unfold guPos guNeg; omega)
            (le_trans (Nat.mul_le_mul_right _ (by unfold guPos guNeg; omega)) hbgU.1), hu_p, hcb0]
        · rw [hstep_eq]; dsimp only
          rw [hprd _ (by unfold guPos guNeg; omega) (by unfold guNeg; omega) hbgU.1, hu_n, hcb1]
  -- Step 3: `guPairLoopFn` writes `Yr_L i j` (`2 + 2 * s + i * s + j`) for all `i < j < s`
  set st2 := (guSingleLoopFn (gui, st1)).2
  have hS2 := hS2_inv s le_rfl
  have hst2_eq : st2 = (guSingleStepFn^[s] ((gui, 0), st1)).2 := by
    unfold st2 guSingleLoopFn; rw [hs_eq, hbx_len, min_self]
  have hS3_inv : ∀ m ≤ s * s,
      let res := guPairStepFn^[m] ((gui, 0), st2)
      res.1 = (gui, m) ∧
      ValidMemState ctx_w (K + 1) B Mlen res.2 ∧
      ctrlMemCap res.2.1 = ctrlMemCap st.1 ∧
      (∀ sl < branchWorkSlots s, memSeriesTrunc ctx_w K sl res.2.2.2 = memSeriesTrunc ctx_w K sl st.2.2) ∧
      (∀ u < 2 + 2 * s,
        memSeriesTrunc ctx_w K (guPos s u) res.2.2.2 = memSeriesTrunc ctx_w K (guPos s u) st2.2.2 ∧
        memSeriesTrunc ctx_w K (guNeg s u) res.2.2.2 = memSeriesTrunc ctx_w K (guNeg s u) st2.2.2) ∧
      (∀ i j : Fin s, i < j → i.val * s + j.val < m →
        memSeriesTrunc ctx_w K (guPos s (2 + 2 * s + i.val * s + j.val)) res.2.2.2 = truncSeries K (Yr_L i j).val ∧
        memSeriesTrunc ctx_w K (guNeg s (2 + 2 * s + i.val * s + j.val)) res.2.2.2 = truncSeries K (Yr_L i j)⁻¹.val) := by
    intro m hm_le
    induction m with
    | zero =>
      refine ⟨rfl, hst2_eq ▸ hS2.2.1, hst2_eq ▸ hS2.2.2.1, hst2_eq ▸ hS2.2.2.2.1,
        fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ hlt => by omega⟩
    | succ m ih =>
      obtain ⟨hfst, hvm, hcapm, hbw_m, hlow_m, hpair_m⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      rcases heq : guPairStepFn^[m] ((gui, 0), st2) with ⟨q, stm⟩
      rw [heq] at hfst hvm hcapm hbw_m hlow_m hpair_m
      dsimp only at hfst hvm hcapm hbw_m hlow_m hpair_m; subst hfst
      have hmin_m : min (m + 1) (min gui.s gui.bx.length * min gui.s gui.bx.length) = m + 1 := by
        rw [hs_eq, hbx_len, min_self]; exact Nat.min_eq_left hm_le
      by_cases hij : m / s < m % s
      · have hs_pos : 0 < s := by
          by_contra h0; push Not at h0; have : s = 0 := by omega
          subst this; simp at hm_le
        have hj_lt : m % s < s := Nat.mod_lt m hs_pos
        have hi_lt : m / s < s := lt_trans hij hj_lt
        let iM : Fin s := ⟨m / s, hi_lt⟩
        let jM : Fin s := ⟨m % s, hj_lt⟩
        have hij_fin : iM < jM := hij
        have hm_eq : iM.val * s + jM.val = m := by
          change m / s * s + m % s = m; rw [mul_comm]; exact Nat.div_add_mod m s
        have hAy_m : memSeriesTrunc ctx_w K (bwRevAy s iM.val jM.val) stm.2.2 = truncSeries K (Ay_L iM jM).val := by
          rw [hbw_m _ (by
            unfold bwRevAy branchWorkSlots
            have : (iM.val + 1) * s ≤ s * s := Nat.mul_le_mul_right s iM.isLt
            nlinarith), hAy_mem iM jM hij_fin]
        obtain ⟨hvd, hcapd, hyr_p, hyr_n, hprd⟩ := hRatioStep (α := GroupUnitsInput × ℕ) (x := (gui, m))
          (st0 := stm) (srcSlot := bwRevAy s iM.val jM.val) (uIdx := 2 + 2 * s + m)
          (bElem := (gui.byMat.getD iM.val []).getD jM.val []) (Ay_L iM jM) (by_L iM jM)
          hvm hcapm
          (by unfold bwRevAy branchWorkSlots; have : (iM.val + 1) * s ≤ s * s := Nat.mul_le_mul_right s iM.isLt; nlinarith)
          (by unfold groupUnitCount; omega) hAy_m (hby_val iM jM hij_fin).1 (hby_val iM jM hij_fin).2
        have hstep_eq : guPairStepFn ((gui, m), stm) =
            ((gui, m + 1),
             (storeColToMemFn (α := GroupUnitsInput × ℕ) 1 (fun _ => guNeg s (2 + 2 * s + m))
               (storeColToMemFn (α := GroupUnitsInput × ℕ) 0 (fun _ => guPos s (2 + 2 * s + m))
                 (invCol0To1Fn (fun _ => p)
                   (doAoS (seriesMulFn 0 2 1 15)
                     (doAoS (runScanFn 2 2 3 0)
                       (setSR 3 (fun _ => (gui.byMat.getD iM.val []).getD jM.val [])
                         (invCol0To1Fn (fun _ => p)
                           (loadMemToColFn 0 (fun _ => bwRevAy s iM.val jM.val) ((gui, m), stm))))))))).2) := by
          unfold guPairStepFn; dsimp only
          have hcond : m / gui.s < m % gui.s := by rw [hs_eq]; exact hij
          rw [if_pos hcond, guPairBodyFn_fst]; dsimp only
          rw [hmin_m]
          refine Prod.ext rfl ?_
          unfold guPairBodyFn; dsimp only
          have h1 : loadMemToColFn 0 (fun q : GroupUnitsInput × ℕ => bwRevAy q.1.s (q.2 / q.1.s) (q.2 % q.1.s)) ((gui, m), stm) =
              loadMemToColFn 0 (fun _ => bwRevAy s iM.val jM.val) ((gui, m), stm) := by
            unfold loadMemToColFn; dsimp only [iM, jM]; rw [hs_eq]
          rw [h1]
          set q1 := loadMemToColFn 0 (fun _ => bwRevAy s iM.val jM.val) ((gui, m), stm)
          have h2 : invCol0To1Fn (fun q : GroupUnitsInput × ℕ => q.1.p) q1 = invCol0To1Fn (fun _ => p) q1 := by
            unfold invCol0To1Fn; dsimp only; rw [doAoS_fst_node0]; simp only [q1, loadMemToColFn_fst, hp_eq]
          rw [h2]
          set q2 := invCol0To1Fn (fun _ => p) q1
          have h3 : setSR 3 (fun q : GroupUnitsInput × ℕ => (q.1.byMat.getD (q.2 / q.1.s) []).getD (q.2 % q.1.s) []) q2 =
              setSR 3 (fun _ => (gui.byMat.getD iM.val []).getD jM.val []) q2 := by
            unfold setSR; dsimp only [iM, jM]; simp only [q2, q1, invCol0To1Fn_fst, loadMemToColFn_fst, hs_eq]
          rw [h3]
          set q5 := doAoS (seriesMulFn 0 2 1 15) (doAoS (runScanFn 2 2 3 0)
            (setSR 3 (fun _ => (gui.byMat.getD iM.val []).getD jM.val []) q2))
          have hq5_1 : q5.1 = (gui, m) := by
            dsimp only [q5, q2, q1]
            rw [doAoS_fst_node0, doAoS_fst_node0, setSR_fst_node, invCol0To1Fn_fst, loadMemToColFn_fst]
          have h6 : invCol0To1Fn (fun q : GroupUnitsInput × ℕ => q.1.p) q5 = invCol0To1Fn (fun _ => p) q5 := by
            unfold invCol0To1Fn; dsimp only; rw [doAoS_fst_node0]; simp only [hq5_1, hp_eq]
          rw [h6]
          set q6 := invCol0To1Fn (fun _ => p) q5
          have hq6_1 : q6.1 = (gui, m) := by dsimp only [q6]; rw [invCol0To1Fn_fst, hq5_1]
          have h7 : storeColToMemFn 0 (fun q : GroupUnitsInput × ℕ => guPos q.1.s (2 + 2 * q.1.s + q.2)) q6 =
              storeColToMemFn 0 (fun _ => guPos s (2 + 2 * s + m)) q6 := by
            unfold storeColToMemFn; dsimp only; rw [hq6_1, hs_eq]
          rw [h7]
          set q7 := storeColToMemFn 0 (fun _ => guPos s (2 + 2 * s + m)) q6
          have hq7_1 : q7.1 = (gui, m) := by dsimp only [q7]; rw [storeColToMemFn_fst, hq6_1]
          have h8 : storeColToMemFn 1 (fun q : GroupUnitsInput × ℕ => guNeg q.1.s (2 + 2 * q.1.s + q.2)) q7 =
              storeColToMemFn 1 (fun _ => guNeg s (2 + 2 * s + m)) q7 := by
            unfold storeColToMemFn; dsimp only; rw [hq7_1, hs_eq]
          rw [h8]
        refine ⟨by rw [hstep_eq], by rw [hstep_eq]; exact hvd, by rw [hstep_eq]; exact hcapd,
          fun sl hsl => by
            rw [hstep_eq]; dsimp only
            exact (hprd sl (by unfold guPos; omega) (by unfold guNeg; omega)
              (hslot_le sl (hbw_lt sl hsl)).1).trans (hbw_m sl hsl),
          fun u hu => by
            rw [hstep_eq]; dsimp only
            have hb_u := hslot_le (guNeg s u) (hgu_lt u (by unfold groupUnitCount; omega))
            exact ⟨(hprd _ (by unfold guPos; omega) (by unfold guPos guNeg; omega)
                (le_trans (Nat.mul_le_mul_right _ (by unfold guPos guNeg; omega)) hb_u.1)).trans (hlow_m u hu).1,
              (hprd _ (by unfold guPos guNeg; omega) (by unfold guNeg; omega) hb_u.1).trans (hlow_m u hu).2⟩,
          fun i j hij' hlt => ?_⟩
        rw [hstep_eq]; dsimp only
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq_m
        · have hb_ij := hslot_le (guNeg s (2 + 2 * s + i.val * s + j.val))
            (hgu_lt _ (by unfold groupUnitCount; omega))
          exact ⟨(hprd _ (by unfold guPos; omega) (by unfold guPos guNeg; omega)
              (le_trans (Nat.mul_le_mul_right _ (by unfold guPos guNeg; omega)) hb_ij.1)).trans (hpair_m i j hij' hlt').1,
            (hprd _ (by unfold guPos guNeg; omega) (by unfold guNeg; omega) hb_ij.1).trans (hpair_m i j hij' hlt').2⟩
        · have hi_eq : i = iM := Fin.ext (by
            have : i.val = (i.val * s + j.val) / s := by
              rw [mul_comm i.val s, Nat.mul_add_div hs_pos, Nat.div_eq_of_lt j.isLt, add_zero]
            rw [this, heq_m])
          have hj_eq : j = jM := Fin.ext (by
            have : j.val = (i.val * s + j.val) % s := by
              rw [mul_comm i.val s, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
            rw [this, heq_m])
          subst hi_eq hj_eq
          simpa only [show 2 + 2 * s + iM.val * s + jM.val = 2 + 2 * s + m by omega] using ⟨hyr_p, hyr_n⟩
      · have hstep_eq : guPairStepFn ((gui, m), stm) = ((gui, m + 1), stm) := by
          unfold guPairStepFn; dsimp only
          have hcond : ¬ m / gui.s < m % gui.s := by rw [hs_eq]; exact hij
          rw [if_neg hcond]; dsimp only; rw [hmin_m]
        rw [hstep_eq]
        refine ⟨rfl, hvm, hcapm, hbw_m, hlow_m, fun i j hij' hlt => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq_m
        · exact hpair_m i j hij' hlt'
        · exfalso; apply hij
          have hs_pos : 0 < s := Nat.zero_lt_of_lt j.isLt
          have hd : m / s = i.val := by
            rw [← heq_m, mul_comm i.val s, Nat.mul_add_div hs_pos, Nat.div_eq_of_lt j.isLt, add_zero]
          have hm' : m % s = j.val := by
            rw [← heq_m, mul_comm i.val s, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
          rw [hd, hm']; exact hij'
  -- Assemble final result across `groupUnitSlotList s` and `groupUnitList`
  have hS3 := hS3_inv (s * s) le_rfl
  have hst1_full : guInitGLamFn (gui, st) = (gui, st1) :=
    Prod.ext (by
      unfold guInitGLamFn; dsimp only
      rw [storeColToMemFn_fst, storeColToMemFn_fst, invCol0To1Fn_fst, loadMemToColFn_fst,
        storeColToMemFn_fst, storeColToMemFn_fst, invCol0To1Fn_fst, loadMemToColFn_fst]) rfl
  have hst2_full : guSingleLoopFn (gui, st1) = (gui, st2) :=
    Prod.ext (by unfold guSingleLoopFn; dsimp only; rw [hs_eq, hbx_len, min_self, hS2.1]) rfl
  have hfin_eq : groupUnitsFn (gui, st) = (gui, (guPairStepFn^[s * s] ((gui, 0), st2)).2) := by
    unfold groupUnitsFn; dsimp only; rw [hst1_full, hst2_full]
    unfold guPairLoopFn; dsimp only; rw [hs_eq, hbx_len, min_self, hS3.1]
  dsimp only
  rw [hfin_eq]
  refine ⟨rfl, hS3.2.1, hS3.2.2.1, hS3.2.2.2.1, fun k hk => ?_⟩
  have hlow := hS3.2.2.2.2.1
  have hpair := hS3.2.2.2.2.2
  have hst2_g0 := hst2_eq ▸ hS2.2.2.2.2.1
  have hst2_gn0 := hst2_eq ▸ hS2.2.2.2.2.2.1
  have hst2_l0 := hst2_eq ▸ hS2.2.2.2.2.2.2.1
  have hst2_ln0 := hst2_eq ▸ hS2.2.2.2.2.2.2.2.1
  have hst2_single := hst2_eq ▸ hS2.2.2.2.2.2.2.2.2
  cases k with
  | zero =>
    simp only [groupUnitSlotList, groupUnitList, List.getD_cons_zero, List.getElem_cons_zero]
    rw [(hlow 0 (by omega)).1, (hlow 0 (by omega)).2, hst2_g0, hst2_gn0]; exact ⟨rfl, rfl⟩
  | succ k =>
    cases k with
    | zero =>
      simp only [groupUnitSlotList, groupUnitList, List.getD_cons_succ, List.getD_cons_zero,
        List.getElem_cons_succ, List.getElem_cons_zero]
      rw [(hlow 1 (by omega)).1, (hlow 1 (by omega)).2, hst2_l0, hst2_ln0]; exact ⟨rfl, rfl⟩
    | succ k =>
      have hk_len : k < s + s + (upperPairs s).length := by
        rw [groupUnitList_length] at hk; omega
      have hslot_k : (groupUnitSlotList s).getD (k + 2) 0 =
          ((((List.finRange s).map fun i : Fin s => 2 + i.val) ++
            ((List.finRange s).map fun i : Fin s => 2 + s + i.val) ++
            ((upperPairs s).map fun p : Fin s × Fin s => 2 + 2 * s + p.1.val * s + p.2.val)).getD k 0) := rfl
      have hu_k : (groupUnitList g_L lam_L U_L Xr_L Yr_L)[k + 2]'hk =
          (((List.finRange s).map U_L ++ (List.finRange s).map Xr_L ++
            (upperPairs s).map fun p => Yr_L p.1 p.2)[k]'(by simp; omega)) := rfl
      rw [hslot_k, hu_k]
      by_cases hk1 : k < s
      · have h1 : (((List.finRange s).map fun i : Fin s => 2 + i.val) ++
            ((List.finRange s).map fun i : Fin s => 2 + s + i.val) ++
            ((upperPairs s).map fun p : Fin s × Fin s => 2 + 2 * s + p.1.val * s + p.2.val)).getD k 0 = 2 + k := by
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega)]; simp
        have h2 : (((List.finRange s).map U_L ++ (List.finRange s).map Xr_L ++
            (upperPairs s).map fun p => Yr_L p.1 p.2)[k]'(by simp; omega)) = U_L ⟨k, hk1⟩ := by
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]; simp
        rw [h1, h2, (hlow (2 + k) (by omega)).1, (hlow (2 + k) (by omega)).2]
        exact ⟨(hst2_single ⟨k, hk1⟩ hk1).1, (hst2_single ⟨k, hk1⟩ hk1).2.1⟩
      · by_cases hk2 : k < 2 * s
        · have hk' : k - s < s := by omega
          have h1 : (((List.finRange s).map fun i : Fin s => 2 + i.val) ++
              ((List.finRange s).map fun i : Fin s => 2 + s + i.val) ++
              ((upperPairs s).map fun p : Fin s × Fin s => 2 + 2 * s + p.1.val * s + p.2.val)).getD k 0 = 2 + s + (k - s) := by
            rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega)]; simp
          have h2 : (((List.finRange s).map U_L ++ (List.finRange s).map Xr_L ++
              (upperPairs s).map fun p => Yr_L p.1 p.2)[k]'(by simp; omega)) = Xr_L ⟨k - s, hk'⟩ := by
            rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]; simp
          rw [h1, h2, (hlow (2 + s + (k - s)) (by omega)).1, (hlow (2 + s + (k - s)) (by omega)).2]
          exact ⟨(hst2_single ⟨k - s, hk'⟩ hk').2.2.1, (hst2_single ⟨k - s, hk'⟩ hk').2.2.2⟩
        · have hk' : k - 2 * s < (upperPairs s).length := by omega
          let pr := (upperPairs s)[k - 2 * s]'hk'
          have hpr_lt : pr.1 < pr.2 := upperPairs_mem_lt (List.getElem_mem hk')
          have h1 : (((List.finRange s).map fun i : Fin s => 2 + i.val) ++
              ((List.finRange s).map fun i : Fin s => 2 + s + i.val) ++
              ((upperPairs s).map fun p : Fin s × Fin s => 2 + 2 * s + p.1.val * s + p.2.val)).getD k 0 =
              2 + 2 * s + pr.1.val * s + pr.2.val := by
            rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by simp; omega)]
            simp [pr, show k - (s + s) = k - 2 * s by omega]
          have h2 : (((List.finRange s).map U_L ++ (List.finRange s).map Xr_L ++
              (upperPairs s).map fun p => Yr_L p.1 p.2)[k]'(by simp; omega)) = Yr_L pr.1 pr.2 := by
            rw [List.getElem_append_right (by simp; omega)]
            simp [pr, show k - (s + s) = k - 2 * s by omega]
          rw [h1, h2]
          exact hpair pr.1 pr.2 hpr_lt (by
            have : (pr.1.val + 1) * s ≤ s * s := Nat.mul_le_mul_right s pr.1.isLt
            have := pr.2.isLt; nlinarith)

end StageB1

/-! ## Section 3: Arbitrary-Exponent `binPowColFn` & Stage B2 (`evalNodeBasesFn`) -/

section StageB2

/-- Single binary-squaring step on AoS columns `3` (acc), `4` (base), `5` (tmp), `6` (mulScr),
tracking remaining exponent `remExp = p.1.2` in the small state (never touches `col 0, 1` or `ireg` caps!). -/
def binPowColStepFn {α : Type} (p : (α × ℕ) × MemState) : (α × ℕ) × MemState :=
  let p := if p.1.2 % 2 = 1 then
      let p := doAoS (seriesMulFn 5 3 4 6) p
      doAoS (runScanFn 1 3 5 0) p
    else p
  let p := doAoS (seriesMulFn 5 4 4 6) p
  let p := doAoS (runScanFn 1 4 5 0) p
  ((p.1.1, p.1.2 / 2), p.2)

/-- Compute `col 3 := (col 2) ^ (eFn p.1) mod X^(K+1)` via `binSteps (eFn p.1)` squaring steps,
preserving `p.1`, `col 0`, `col 1`, and `mem`! -/
def binPowColFn {α : Type} (eFn : α → ℕ) (p : α × MemState) : α × MemState :=
  let p := doAoS (runScanFn 18 3 1 0) p
  let p := doAoS (runScanFn 1 4 2 0) p
  let res := binPowColStepFn^[binSteps (eFn p.1)] ((p.1, eFn p.1), p.2)
  (res.1.1, res.2)

private lemma doAoS_fst_node {α : Type} (F : Ctrl × List Row → Ctrl × List Row) (p : α × MemState) :
    (doAoS F p).1 = p.1 := rfl

private lemma binPowColFn_fst {α : Type} (eFn : α → ℕ) (p : α × MemState) :
    (binPowColFn eFn p).1 = p.1 := by
  unfold binPowColFn
  have hstep_fst : ∀ (q : (α × ℕ) × MemState), (binPowColStepFn q).1.1 = q.1.1 := fun q => by
    unfold binPowColStepFn; dsimp only
    rw [doAoS_fst_node, doAoS_fst_node]
    split_ifs
    · rw [doAoS_fst_node, doAoS_fst_node]
    · rfl
  have hiter_fst : ∀ n (q : (α × ℕ) × MemState), (binPowColStepFn^[n] q).1.1 = q.1.1 := by
    intro n; induction n with
    | zero => intro q; rfl
    | succ n ih => intro q; rw [Function.iterate_succ_apply', hstep_fst, ih]
  dsimp only
  rw [hiter_fst, doAoS_fst_node, doAoS_fst_node]

lemma nodeMemStep_binPowCol {α : Type} [Pack α] {eFn : α → ℕ}
    (he : P (fun x : α => encode x) eFn) : NodeMemStep (binPowColFn eFn) := by
  have hq := P.input (fun p : (α × ℕ) × Ctrl => encode p)
  have hodd : P (fun p : (α × ℕ) × Ctrl => encode p) (fun p => decide (p.1.2 % 2 = 1)) :=
    (hq.fst.snd.nmod (P.const _ 2)).eq (P.const _ 1)
  have hmulDst := (NodeMemStep.aos (α := α × ℕ) (aos59_seriesMul 5 3 4 6) (realizes_seriesMul 5 3 4 6)).pipe
    (NodeMemStep.aos (aos59_runScan 1 3 5 0) (Realizes.runScan 1 3 5 0))
  have hcondStep : NodeMemStep (fun p : (α × ℕ) × MemState =>
      if p.1.2 % 2 = 1 then doAoS (runScanFn 1 3 5 0) (doAoS (seriesMulFn 5 3 4 6) p) else p) := by
    simpa only [decide_eq_true_eq] using NodeMemStep.ite hodd hmulDst NodeMemStep.id
  have hsqStep := (NodeMemStep.aos (α := α × ℕ) (aos59_seriesMul 5 4 4 6) (realizes_seriesMul 5 4 4 6)).pipe
    (NodeMemStep.aos (aos59_runScan 1 4 5 0) (Realizes.runScan 1 4 5 0))
  have hbody := hcondStep.pipe hsqStep
  have hdiv2 : NodeMemRealizes (fun p : (α × ℕ) × MemState => ((p.1.1, p.1.2 / 2), p.2)) :=
    NodeMemRealizes.ofPT (f := fun p : (α × ℕ) × Ctrl => ((p.1.1, p.1.2 / 2), p.2))
      ((hq.fst.fst.pair (hq.fst.snd.ndiv (P.const _ 2))).pair hq.snd)
  have hstep_rel : NodeMemRealizes (binPowColStepFn (α := α)) :=
    NodeMemRealizes.congr (hbody.rel.seq hbody.vp hdiv2) fun p => by
      unfold binPowColStepFn; dsimp only; rfl
  have hiter : ∀ ctx L B Mlen x st, ValidMemState ctx L B Mlen st →
      ∀ j, (binPowColStepFn^[j] ((x, eFn x), st)).1 = (x, eFn x / 2 ^ j) ∧
        ValidMemState ctx L B Mlen (binPowColStepFn^[j] ((x, eFn x), st)).2 := by
    intro ctx L B Mlen x st hv j
    induction j with
    | zero => exact ⟨by simp, hv⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      rcases heq : binPowColStepFn^[j] ((x, eFn x), st) with ⟨q, stj⟩
      rw [heq] at ih; dsimp only at ih; rcases ih with ⟨h1, h2⟩; subst h1
      have hvp := (hbody.vp ctx L B Mlen (encode (x, eFn x / 2 ^ j)).width (x, eFn x / 2 ^ j) stj h2 le_rfl).1
      have hfst : (if eFn x / 2 ^ j % 2 = 1 then
          doAoS (runScanFn 1 3 5 0) (doAoS (seriesMulFn 5 3 4 6) ((x, eFn x / 2 ^ j), stj))
          else ((x, eFn x / 2 ^ j), stj)).1 = (x, eFn x / 2 ^ j) := by
        split_ifs
        · rw [doAoS_fst_node, doAoS_fst_node]
        · rfl
      refine ⟨by unfold binPowColStepFn; dsimp only; rw [doAoS_fst_node, doAoS_fst_node, hfst, Nat.div_div_eq_div_mul, ← pow_succ], hvp⟩
  have ⟨_, k_e, hk_e⟩ := he
  have hinit1 := (NodeMemStep.aos (α := α) (aos59_runScan 18 3 1 0) (Realizes.runScan 18 3 1 0)).pipe
    (NodeMemStep.aos (aos59_runScan 1 4 2 0) (Realizes.runScan 1 4 2 0))
  have hloop : NodeMemStep (fun p : α × MemState =>
      let res := binPowColStepFn^[binSteps (eFn p.1)] ((p.1, eFn p.1), p.2)
      (res.1.1, res.2)) := by
    refine ⟨fun ctx L B Mlen Wx x st hv hwx => ?_, ?_⟩
    · exact ⟨(hiter ctx L B Mlen x st hv _).2, by dsimp only; rw [(hiter ctx L B Mlen x st hv _).1]; exact hwx⟩
    · have hx : P (fun x : α => encode x) (fun x => x) := P.of_raw (P.input _).raw
      have hq' := P.input (fun q : α × ℕ => encode q)
      have hfl := NodeMemRealizes.forLoop (N := fun x => binSteps (eFn x))
        (step := binPowColStepFn (α := α)) 3 (max k_e 1)
        (hx.pair he) ((P.const _ 0).nlt hq'.snd) hstep_rel hq'.fst
        (fun ctx _ B _ Wx x _ _ hwx => by
          rw [binSteps_eq_size]
          have h1 : (encode (eFn x)).width ≤ ((encode x).width + 2) ^ k_e := (hk_e x).out
          rw [width_encode_nat] at h1
          have h2 : ((encode x).width + 2) ^ k_e ≤ (D_unit ctx B + Wx + 2) ^ max k_e 1 :=
            (Nat.pow_le_pow_left (by omega) k_e).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
          omega)
        (fun ctx L B Mlen Wx x st hv hwx j _ => by
          obtain ⟨h1, h2⟩ := hiter ctx L B Mlen x st hv j
          refine ⟨h2, ?_⟩
          rw [h1]
          have h1' : (encode (eFn x)).width ≤ ((encode x).width + 2) ^ k_e := (hk_e x).out
          rw [width_encode_nat] at h1'
          have h2' : ((encode x).width + 2) ^ k_e ≤ (D_unit ctx B + Wx + 2) ^ max k_e 1 :=
            (Nat.pow_le_pow_left (by omega) k_e).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
          have hsz := Nat.size_le_size (Nat.div_le_self (eFn x) (2 ^ j))
          have hX1 : D_unit ctx B + Wx + 2 ≤ (D_unit ctx B + Wx + 2) ^ max k_e 1 :=
            Nat.le_self_pow (by omega) _
          change (encode x).width + (encode (eFn x / 2 ^ j)).width + 1 ≤ 3 * (D_unit ctx B + Wx + 2) ^ max k_e 1
          rw [width_encode_nat]; omega)
        (fun ctx L B Mlen Wx x st hv _ j hj => by
          rw [(hiter ctx L B Mlen x st hv j).1]; simp [div_two_iter_pos (eFn x) j hj])
        (fun ctx L B Mlen Wx x st hv _ => by
          rw [(hiter ctx L B Mlen x st hv _).1, div_two_iter_end]; rfl)
      exact NodeMemRealizes.congr hfl fun _ => rfl
  exact hinit1.pipe hloop

theorem binPowColFn_spec {α : Type} {eFn : α → ℕ} {ctx : RingCtx} {K B Mlen : ℕ}
    {x : α} {st : MemState} (hv : ValidMemState ctx (K + 1) B Mlen st) (hm : 0 < ctx.2.length)
    (F : PowerSeries (AdjoinRoot (ctxPoly ctx.1 ctx.2)))
    (hcol2 : evalColSeries (ctxPoly ctx.1 ctx.2) ctx 2 K st.2.1 = truncSeries K F) :
    let fLift := ctxPoly ctx.1 ctx.2
    let res := binPowColFn eFn (x, st)
    res.1 = x ∧
    ValidMemState ctx (K + 1) B Mlen res.2 ∧
    res.2.2.2 = st.2.2 ∧
    ctrlMemCap res.2.1 = ctrlMemCap st.1 ∧
    evalColSeries fLift ctx 3 K res.2.2.1 = truncSeries K (F ^ eFn x) ∧
    evalColSeries fLift ctx 0 K res.2.2.1 = evalColSeries fLift ctx 0 K st.2.1 ∧
    evalColSeries fLift ctx 1 K res.2.2.1 = evalColSeries fLift ctx 1 K st.2.1 := by
  let fLift := ctxPoly ctx.1 ctx.2
  rcases hs1 : runScanFn 18 3 1 0 (st.1, st.2.1) with ⟨c1, rs1⟩
  obtain ⟨hv1_s, _, _, hfr1⟩ := step_runScan_pure hv.1 hs1 (by omega) (by omega)
  have h59_1 := (aos59_runScan 18 3 1 0).k59 ctx (K + 1) B st.1 st.2.1 hv.1; rw [hs1] at h59_1
  have hv1 : ValidMemState ctx (K + 1) B Mlen (c1, rs1, st.2.2) :=
    ⟨hv1_s, hv.2.1, hv.2.2.1, by simp [h59_1.1, h59_1.2, hv.2.2.2]⟩
  have hc1_3 : evalColSeries fLift ctx 3 K rs1 = truncSeries K 1 := by
    have h := evalColSeries_runScan_constNat hv.1 (a := 3) (b := 1) (c := 0) (by unfold numSlots; omega) hm
    rw [hs1] at h; rw [h, truncSeries_one]; simp [seriesOne]
  rcases hs2 : runScanFn 1 4 2 0 (c1, rs1) with ⟨c2, rs2⟩
  obtain ⟨hv2_s, _, _, hfr2⟩ := step_runScan_pure hv1.1 hs2 (by omega) (by omega)
  have h59_2 := (aos59_runScan 1 4 2 0).k59 ctx (K + 1) B c1 rs1 hv1.1; rw [hs2] at h59_2
  have hv2 : ValidMemState ctx (K + 1) B Mlen (c2, rs2, st.2.2) :=
    ⟨hv2_s, hv1.2.1, hv1.2.2.1, by simp [h59_2.1, h59_2.2, hv1.2.2.2]⟩
  have hcap2 : ctrlMemCap c2 = ctrlMemCap st.1 := by
    unfold ctrlMemCap; rw [validCtrl_ireg4 hv2.1.1, validCtrl_ireg4 hv.1.1, h59_2.1, h59_2.2, h59_1.1, h59_1.2]
  have hc2_3 : evalColSeries fLift ctx 3 K rs2 = truncSeries K 1 := by
    rw [hfr2 3 (by unfold numSlots; omega) (by decide), hc1_3]
  have hc2_4 : evalColSeries fLift ctx 4 K rs2 = truncSeries K F := by
    have h := evalColSeries_runScan_copy hv1.1 (a := 4) (b := 2) (c := 0) (by unfold numSlots; omega)
    rw [hs2] at h; rw [h, hfr1 2 (by unfold numSlots; omega) (by decide), hcol2]
  have hc2_0 : evalColSeries fLift ctx 0 K rs2 = evalColSeries fLift ctx 0 K st.2.1 := by
    rw [hfr2 0 (by unfold numSlots; omega) (by decide), hfr1 0 (by unfold numSlots; omega) (by decide)]
  have hc2_1 : evalColSeries fLift ctx 1 K rs2 = evalColSeries fLift ctx 1 K st.2.1 := by
    rw [hfr2 1 (by unfold numSlots; omega) (by decide), hfr1 1 (by unfold numSlots; omega) (by decide)]
  have hstep_alg : ∀ (rem : ℕ) (st0 : MemState) (A_ps B_ps : PowerSeries (AdjoinRoot fLift)),
      ValidMemState ctx (K + 1) B Mlen st0 →
      evalColSeries fLift ctx 3 K st0.2.1 = truncSeries K A_ps →
      evalColSeries fLift ctx 4 K st0.2.1 = truncSeries K B_ps →
      let res := binPowColStepFn ((x, rem), st0)
      res.1 = (x, rem / 2) ∧
      ValidMemState ctx (K + 1) B Mlen res.2 ∧
      res.2.2.2 = st0.2.2 ∧
      ctrlMemCap res.2.1 = ctrlMemCap st0.1 ∧
      evalColSeries fLift ctx 3 K res.2.2.1 = truncSeries K (if rem % 2 = 1 then A_ps * B_ps else A_ps) ∧
      evalColSeries fLift ctx 4 K res.2.2.1 = truncSeries K (B_ps * B_ps) ∧
      evalColSeries fLift ctx 0 K res.2.2.1 = evalColSeries fLift ctx 0 K st0.2.1 ∧
      evalColSeries fLift ctx 1 K res.2.2.1 = evalColSeries fLift ctx 1 K st0.2.1 := by
    intro rem st0 A_ps B_ps hv0 hA hB
    have hpart1 :
        let p1 := if rem % 2 = 1 then
            doAoS (runScanFn 1 3 5 0) (doAoS (seriesMulFn 5 3 4 6) ((x, rem), st0))
          else ((x, rem), st0)
        p1.1 = (x, rem) ∧ ValidMemState ctx (K + 1) B Mlen p1.2 ∧ p1.2.2.2 = st0.2.2 ∧
        ctrlMemCap p1.2.1 = ctrlMemCap st0.1 ∧
        evalColSeries fLift ctx 3 K p1.2.2.1 = truncSeries K (if rem % 2 = 1 then A_ps * B_ps else A_ps) ∧
        evalColSeries fLift ctx 4 K p1.2.2.1 = truncSeries K B_ps ∧
        evalColSeries fLift ctx 0 K p1.2.2.1 = evalColSeries fLift ctx 0 K st0.2.1 ∧
        evalColSeries fLift ctx 1 K p1.2.2.1 = evalColSeries fLift ctx 1 K st0.2.1 := by
      dsimp only
      by_cases hodd : rem % 2 = 1
      · rw [if_pos hodd, if_pos hodd]
        rcases hm1 : seriesMulFn 5 3 4 6 (st0.1, st0.2.1) with ⟨cm, rsm⟩
        obtain ⟨hvm_s, _, _, hvalm, hfrm⟩ := step_seriesMul hv0.1 hm1
        have h59_m := (aos59_seriesMul 5 3 4 6).k59 ctx (K + 1) B _ _ hv0.1; rw [hm1] at h59_m
        rcases hc1' : runScanFn 1 3 5 0 (cm, rsm) with ⟨cc, rsc⟩
        obtain ⟨hvc_s, _, _, hfrc⟩ := step_runScan_pure hvm_s hc1' (by omega) (by omega)
        have h59_c := (aos59_runScan 1 3 5 0).k59 ctx (K + 1) B _ _ hvm_s; rw [hc1'] at h59_c
        have hcopy := evalColSeries_runScan_copy hvm_s (a := 3) (b := 5) (c := 0) (by unfold numSlots; omega)
        rw [hc1'] at hcopy
        have heq1 : doAoS (runScanFn 1 3 5 0) (doAoS (seriesMulFn 5 3 4 6) ((x, rem), st0)) =
            ((x, rem), (cc, rsc, st0.2.2)) := by
          unfold doAoS liftAoS; dsimp only; rw [hm1]; dsimp only; rw [hc1']
        rw [heq1]
        refine ⟨rfl, ⟨hvc_s, hv0.2.1, hv0.2.2.1, by simp [h59_c.1, h59_c.2, h59_m.1, h59_m.2, hv0.2.2.2]⟩, rfl,
          by unfold ctrlMemCap; rw [validCtrl_ireg4 hvc_s.1, validCtrl_ireg4 hv0.1.1, h59_c.1, h59_c.2, h59_m.1, h59_m.2],
          by rw [hcopy, hvalm, hA, hB, seriesMul_agrees],
          by rw [hfrc 4 (by unfold numSlots; omega) (by decide), hfrm 4 (by unfold numSlots; omega) (by decide) (by decide), hB],
          by rw [hfrc 0 (by unfold numSlots; omega) (by decide), hfrm 0 (by unfold numSlots; omega) (by decide) (by decide)],
          by rw [hfrc 1 (by unfold numSlots; omega) (by decide), hfrm 1 (by unfold numSlots; omega) (by decide) (by decide)]⟩
      · rw [if_neg hodd, if_neg hodd]
        exact ⟨rfl, hv0, rfl, rfl, hA, hB, rfl, rfl⟩
    set p1 := if rem % 2 = 1 then
        doAoS (runScanFn 1 3 5 0) (doAoS (seriesMulFn 5 3 4 6) ((x, rem), st0))
      else ((x, rem), st0)
    rcases hm2 : seriesMulFn 5 4 4 6 (p1.2.1, p1.2.2.1) with ⟨cm2, rsm2⟩
    obtain ⟨hvm2_s, _, _, hvalm2, hfrm2⟩ := step_seriesMul hpart1.2.1.1 hm2
    have h59_m2 := (aos59_seriesMul 5 4 4 6).k59 ctx (K + 1) B _ _ hpart1.2.1.1; rw [hm2] at h59_m2
    rcases hc2' : runScanFn 1 4 5 0 (cm2, rsm2) with ⟨cc2, rsc2⟩
    obtain ⟨hvc2_s, _, _, hfrc2⟩ := step_runScan_pure hvm2_s hc2' (by omega) (by omega)
    have h59_c2 := (aos59_runScan 1 4 5 0).k59 ctx (K + 1) B _ _ hvm2_s; rw [hc2'] at h59_c2
    have hcopy2 := evalColSeries_runScan_copy hvm2_s (a := 4) (b := 5) (c := 0) (by unfold numSlots; omega)
    rw [hc2'] at hcopy2
    have heq2 : binPowColStepFn ((x, rem), st0) = ((x, rem / 2), (cc2, rsc2, p1.2.2.2)) := by
      unfold binPowColStepFn doAoS liftAoS; dsimp only
      change (let p := doAoS (runScanFn 1 4 5 0) (doAoS (seriesMulFn 5 4 4 6) p1); ((p.1.1, p.1.2 / 2), p.2)) = _
      unfold doAoS liftAoS; dsimp only; rw [hm2]; dsimp only; rw [hc2', hpart1.1]
    dsimp only; rw [heq2]
    refine ⟨rfl, ⟨hvc2_s, hpart1.2.1.2.1, hpart1.2.1.2.2.1, by simp [h59_c2.1, h59_c2.2, h59_m2.1, h59_m2.2, hpart1.2.1.2.2.2]⟩,
      hpart1.2.2.1,
      by rw [← hpart1.2.2.2.1]; unfold ctrlMemCap; rw [validCtrl_ireg4 hvc2_s.1, validCtrl_ireg4 hpart1.2.1.1.1, h59_c2.1, h59_c2.2, h59_m2.1, h59_m2.2],
      by rw [hfrc2 3 (by unfold numSlots; omega) (by decide), hfrm2 3 (by unfold numSlots; omega) (by decide) (by decide), hpart1.2.2.2.2.1],
      by rw [hcopy2, hvalm2, hpart1.2.2.2.2.2.1, seriesMul_agrees],
      by rw [hfrc2 0 (by unfold numSlots; omega) (by decide), hfrm2 0 (by unfold numSlots; omega) (by decide) (by decide), hpart1.2.2.2.2.2.2.1],
      by rw [hfrc2 1 (by unfold numSlots; omega) (by decide), hfrm2 1 (by unfold numSlots; omega) (by decide) (by decide), hpart1.2.2.2.2.2.2.2]⟩
  have hloop : ∀ j, ∃ A_ps B_ps : PowerSeries (AdjoinRoot fLift),
      let res := binPowColStepFn^[j] ((x, eFn x), (c2, rs2, st.2.2))
      res.1 = (x, eFn x / 2 ^ j) ∧
      ValidMemState ctx (K + 1) B Mlen res.2 ∧
      res.2.2.2 = st.2.2 ∧
      ctrlMemCap res.2.1 = ctrlMemCap st.1 ∧
      evalColSeries fLift ctx 3 K res.2.2.1 = truncSeries K A_ps ∧
      evalColSeries fLift ctx 4 K res.2.2.1 = truncSeries K B_ps ∧
      A_ps * B_ps ^ (eFn x / 2 ^ j) = F ^ eFn x ∧
      evalColSeries fLift ctx 0 K res.2.2.1 = evalColSeries fLift ctx 0 K st.2.1 ∧
      evalColSeries fLift ctx 1 K res.2.2.1 = evalColSeries fLift ctx 1 K st.2.1 := by
    intro j
    induction j with
    | zero => exact ⟨1, F, by simp, hv2, rfl, hcap2, hc2_3, hc2_4, by simp, hc2_0, hc2_1⟩
    | succ j ih =>
      obtain ⟨A_ps, B_ps, hfst, hvj, hmj, hcapj, hAj, hBj, hinvj, h0j, h1j⟩ := ih
      rw [Function.iterate_succ_apply']
      rcases heq : binPowColStepFn^[j] ((x, eFn x), (c2, rs2, st.2.2)) with ⟨q, stj⟩
      rw [heq] at hfst hvj hmj hcapj hAj hBj h0j h1j
      dsimp only at hfst hvj hmj hcapj hAj hBj h0j h1j; subst hfst
      have hst := hstep_alg (eFn x / 2 ^ j) stj A_ps B_ps hvj hAj hBj
      refine ⟨if (eFn x / 2 ^ j) % 2 = 1 then A_ps * B_ps else A_ps, B_ps * B_ps,
        by rw [hst.1, Nat.div_div_eq_div_mul, ← pow_succ], hst.2.1, hst.2.2.1.trans hmj,
        hst.2.2.2.1.trans hcapj, hst.2.2.2.2.1, hst.2.2.2.2.2.1, ?_,
        hst.2.2.2.2.2.2.1.trans h0j, hst.2.2.2.2.2.2.2.trans h1j⟩
      rw [Nat.div_div_eq_div_mul, ← pow_succ] at *
      have hdm : eFn x / 2 ^ j = 2 * ((eFn x / 2 ^ j) / 2) + (eFn x / 2 ^ j) % 2 :=
        (Nat.div_add_mod _ 2).symm
      rw [← hinvj, show eFn x / 2 ^ (j + 1) = (eFn x / 2 ^ j) / 2 by rw [pow_succ, ← Nat.div_div_eq_div_mul]]
      by_cases hodd : (eFn x / 2 ^ j) % 2 = 1
      · rw [if_pos hodd]
        calc A_ps * B_ps * (B_ps * B_ps) ^ ((eFn x / 2 ^ j) / 2)
            = A_ps * B_ps ^ (2 * ((eFn x / 2 ^ j) / 2) + 1) := by rw [pow_add, pow_one, pow_mul, sq]; ring
          _ = A_ps * B_ps ^ (eFn x / 2 ^ j) := by rw [← hodd, ← hdm]
      · rw [if_neg hodd]
        have heven : 2 * ((eFn x / 2 ^ j) / 2) = eFn x / 2 ^ j := by omega
        calc A_ps * (B_ps * B_ps) ^ ((eFn x / 2 ^ j) / 2)
            = A_ps * B_ps ^ (2 * ((eFn x / 2 ^ j) / 2)) := by rw [pow_mul, sq]
          _ = A_ps * B_ps ^ (eFn x / 2 ^ j) := by rw [heven]
  obtain ⟨A_ps, B_ps, hfst, hvf, hmf, hcapf, hAf, _, hinvf, h0f, h1f⟩ := hloop (binSteps (eFn x))
  rw [div_two_iter_end, pow_zero, mul_one] at hinvf
  have hfin_eq : binPowColFn eFn (x, st) =
      (x, (binPowColStepFn^[binSteps (eFn x)] ((x, eFn x), (c2, rs2, st.2.2))).2) := by
    unfold binPowColFn doAoS liftAoS; dsimp only; rw [hs1]; dsimp only; rw [hs2, hfst]
  dsimp only; rw [hfin_eq]
  exact ⟨rfl, hvf, hmf, hcapf, by rw [hAf, hinvf], h0f, h1f⟩

/-- Input for Stage B2 (`evalNodeBasesFn`) at one canonical lifted node `lam_r`. -/
structure NodeEvalInput where
  slotOff : ℕ
  lam : RingElem
  lamInv : RingElem
  unitSlots : List ℕ
  expCols : List (List ℤ)
  cEList : List ℤ

instance : Pack NodeEvalInput where
  encode inp := encode ((inp.slotOff, (inp.lam, inp.lamInv)), (inp.unitSlots, (inp.expCols, inp.cEList)))

private lemma nei_proj_P {I : Type} {X : I → Tree} {inp : I → NodeEvalInput} (h : P X inp) :
    P X (fun i => (inp i).slotOff) ∧ P X (fun i => (inp i).lam) ∧
    P X (fun i => (inp i).lamInv) ∧ P X (fun i => (inp i).unitSlots) ∧
    P X (fun i => (inp i).expCols) ∧ P X (fun i => (inp i).cEList) :=
  ⟨P.of_raw h.raw.left.left, P.of_raw h.raw.left.right.left, P.of_raw h.raw.left.right.right,
   P.of_raw h.raw.right.left, P.of_raw h.raw.right.right.left, P.of_raw h.raw.right.right.right⟩

/-- Stage B2 state pairing `NodeEvalInput` with the accumulated `(vPos, vNeg)` pairs. -/
abbrev NodeEvalState := NodeEvalInput × List (RingElem × RingElem)

/-- Inner unit-product step for `((inp, pairs), b, k)`: multiplies `col 0` by `U_k ^ e_{k, b}` and
`col 1` by `U_k ^ (-e_{k, b})`, then advances `k`. -/
def evalBasisUnitStepFn (p : ((NodeEvalState × ℕ) × ℕ) × MemState) :
    ((NodeEvalState × ℕ) × ℕ) × MemState :=
  let slotPosFn : ((NodeEvalState × ℕ) × ℕ) → ℕ := fun q =>
    let inp := q.1.1.1
    let e := (inp.expCols.getD q.2 []).getD q.1.2 0
    let u := inp.unitSlots.getD q.2 0
    if 0 ≤ e then inp.slotOff + 2 * u else inp.slotOff + 2 * u + 1
  let slotNegFn : ((NodeEvalState × ℕ) × ℕ) → ℕ := fun q =>
    let inp := q.1.1.1
    let e := (inp.expCols.getD q.2 []).getD q.1.2 0
    let u := inp.unitSlots.getD q.2 0
    if 0 ≤ e then inp.slotOff + 2 * u + 1 else inp.slotOff + 2 * u
  let eAbsFn : ((NodeEvalState × ℕ) × ℕ) → ℕ := fun q =>
    ((q.1.1.1.expCols.getD q.2 []).getD q.1.2 0).natAbs
  let p := loadMemToColFn 2 slotPosFn p
  let p := binPowColFn eAbsFn p
  let p := doAoS (seriesMulFn 5 0 3 6) p
  let p := doAoS (runScanFn 1 0 5 0) p
  let p := loadMemToColFn 2 slotNegFn p
  let p := binPowColFn eAbsFn p
  let p := doAoS (seriesMulFn 5 1 3 6) p
  let p := doAoS (runScanFn 1 1 5 0) p
  ((p.1.1, min (p.1.2 + 1) p.1.1.1.1.unitSlots.length), p.2)

/-- Compute `col 0 := V_b(t) mod X^(K+1)` and `col 1 := V_b(t)⁻¹ mod X^(K+1)` for basis index `b`. -/
def evalBasisProdFn (p : (NodeEvalState × ℕ) × MemState) : (NodeEvalState × ℕ) × MemState :=
  let p := doAoS (runScanFn 18 0 1 0) p
  let p := doAoS (runScanFn 18 1 1 0) p
  let res := evalBasisUnitStepFn^[p.1.1.1.unitSlots.length] ((p.1, 0), p.2)
  (res.1.1, res.2)

/-- Outer basis step for `((inp, pairs), b)`: computes `V_b, V_b⁻¹`, evaluates at `lam` via `hornerEvalFn`,
multiplies by `lam^(±cE)`, appends `(vPos, vNeg)` to `pairs`, and increments `b`. -/
def evalSingleBasisFn (p : (NodeEvalState × ℕ) × MemState) : (NodeEvalState × ℕ) × MemState :=
  let p1 := evalBasisProdFn p
  let p1 := setSR 2 (fun q => q.1.1.lam) p1
  let p1 := doAoS (hornerEvalFn 0 2 3) p1
  let p1 := setSR 2 (fun q => q.1.1.lam) p1
  let p1 := doAoS (hornerEvalFn 1 2 4) p1
  let c := p1.2.1
  let inp := p1.1.1.1
  let b := p1.1.2
  let M₀ := c.1.1
  let fRem := c.1.2
  let cE := inp.cEList.getD b 0
  let lamCl := rClamp M₀ fRem.length inp.lam
  let lamInvCl := rClamp M₀ fRem.length inp.lamInv
  let basePos := if 0 ≤ cE then lamCl else lamInvCl
  let baseNeg := if 0 ≤ cE then lamInvCl else lamCl
  let vPos := rMulSafe M₀ fRem (getSReg c 3) (rPow M₀ fRem basePos cE.natAbs)
  let vNeg := rMulSafe M₀ fRem (getSReg c 4) (rPow M₀ fRem baseNeg cE.natAbs)
  (((inp, p1.1.1.2 ++ [(vPos, vNeg)]), min (b + 1) inp.cEList.length), p1.2)

/-- **Complete Stage B2 (`evalNodeBasesFn`)**: evaluates all `L_b = inp.cEList.length` shifted
universal-basis pairs `(U_b(lam_r) * lam_r^cE, U'_b(lam_r) * lam_r^(-cE))` at `lam_r`! -/
def evalNodeBasesFn (p : NodeEvalState × MemState) : NodeEvalState × MemState :=
  let res := evalSingleBasisFn^[p.1.1.cEList.length] (((p.1.1, []), 0), p.2)
  (res.1.1, res.2)

private lemma nei_unitSlots_width_le (inp : NodeEvalInput) :
    (encode inp.unitSlots).width ≤ (encode inp).width := by
  have h : (encode inp).width =
      ((encode inp.slotOff).width + ((encode inp.lam).width + (encode inp.lamInv).width + 1) + 1) +
      ((encode inp.unitSlots).width + ((encode inp.expCols).width + (encode inp.cEList).width + 1) + 1) + 1 := rfl
  omega

private lemma nei_cEList_width_le (inp : NodeEvalInput) :
    (encode inp.cEList).width ≤ (encode inp).width := by
  have h : (encode inp).width =
      ((encode inp.slotOff).width + ((encode inp.lam).width + (encode inp.lamInv).width + 1) + 1) +
      ((encode inp.unitSlots).width + ((encode inp.expCols).width + (encode inp.cEList).width + 1) + 1) + 1 := rfl
  omega

lemma nodeMemStep_evalBasisProd : NodeMemStep evalBasisProdFn := by
  have hq := P.input (fun q : (NodeEvalState × ℕ) × ℕ => encode q)
  have np := nei_proj_P hq.fst.fst.fst
  have hb := hq.fst.snd
  have hk := hq.snd
  have he := (np.2.2.2.2.1.listGetD hk (P.const _ [])).listGetD hb (P.const _ (0 : ℤ))
  have hu := np.2.2.2.1.listGetD hk (P.const _ 0)
  have hbase := np.1.nadd ((P.const _ 2).nmul hu)
  have hnn := (P.const _ (0 : ℤ)).ile he
  have hsp : P _ (fun q : (NodeEvalState × ℕ) × ℕ =>
      if 0 ≤ (q.1.1.1.expCols.getD q.2 []).getD q.1.2 0 then q.1.1.1.slotOff + 2 * (q.1.1.1.unitSlots.getD q.2 0)
      else q.1.1.1.slotOff + 2 * (q.1.1.1.unitSlots.getD q.2 0) + 1) :=
    (hnn.ite hbase (hbase.nadd (P.const _ 1))).congr fun _ => by simp
  have hsn : P _ (fun q : (NodeEvalState × ℕ) × ℕ =>
      if 0 ≤ (q.1.1.1.expCols.getD q.2 []).getD q.1.2 0 then q.1.1.1.slotOff + 2 * (q.1.1.1.unitSlots.getD q.2 0) + 1
      else q.1.1.1.slotOff + 2 * (q.1.1.1.unitSlots.getD q.2 0)) :=
    (hnn.ite (hbase.nadd (P.const _ 1)) hbase).congr fun _ => by simp
  have heAbs := he.natAbs
  have hbody := NodeMemStep.load 2 hsp
  have hbody := hbody.pipe (nodeMemStep_binPowCol heAbs)
  have hbody := hbody.pipe (NodeMemStep.aos (aos59_seriesMul 5 0 3 6) (realizes_seriesMul 5 0 3 6))
  have hbody := hbody.pipe (NodeMemStep.aos (aos59_runScan 1 0 5 0) (Realizes.runScan 1 0 5 0))
  have hbody := hbody.pipe (NodeMemStep.load 2 hsn)
  have hbody := hbody.pipe (nodeMemStep_binPowCol heAbs)
  have hbody := hbody.pipe (NodeMemStep.aos (aos59_seriesMul 5 1 3 6) (realizes_seriesMul 5 1 3 6))
  have hbody := hbody.pipe (NodeMemStep.aos (aos59_runScan 1 1 5 0) (Realizes.runScan 1 1 5 0))
  have hp := P.input (fun p : ((NodeEvalState × ℕ) × ℕ) × Ctrl => encode p)
  have np' := nei_proj_P hp.fst.fst.fst.fst
  have hinc : NodeMemRealizes (fun p : ((NodeEvalState × ℕ) × ℕ) × MemState =>
      ((p.1.1, min (p.1.2 + 1) p.1.1.1.1.unitSlots.length), p.2)) :=
    NodeMemRealizes.ofPT (f := fun p : ((NodeEvalState × ℕ) × ℕ) × Ctrl =>
        ((p.1.1, min (p.1.2 + 1) p.1.1.1.1.unitSlots.length), p.2))
      ((hp.fst.fst.pair (P_nmin (hp.fst.snd.nadd (P.const _ 1)) np'.2.2.2.1.length)).pair hp.snd)
  have hstep_rel : NodeMemRealizes evalBasisUnitStepFn :=
    NodeMemRealizes.congr (hbody.rel.seq hbody.vp hinc) fun p => by
      unfold evalBasisUnitStepFn; dsimp only; rfl
  have hiter : ∀ ctx L B Mlen x st, ValidMemState ctx L B Mlen st →
      ∀ j ≤ x.1.1.unitSlots.length,
        (evalBasisUnitStepFn^[j] ((x, 0), st)).1 = (x, j) ∧
        ValidMemState ctx L B Mlen (evalBasisUnitStepFn^[j] ((x, 0), st)).2 := by
    intro ctx L B Mlen x st hv j hj
    induction j with
    | zero => exact ⟨rfl, hv⟩
    | succ j ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      rcases heq : evalBasisUnitStepFn^[j] ((x, 0), st) with ⟨q, stj⟩
      rw [heq] at h1 h2; dsimp only at h1 h2; subst h1
      have hvp := (hbody.vp ctx L B Mlen (encode (x, j)).width (x, j) stj h2 le_rfl).1
      have hfst : (evalBasisUnitStepFn ((x, j), stj)).1 = (x, j + 1) := by
        unfold evalBasisUnitStepFn; dsimp only
        rw [doAoS_fst_node, doAoS_fst_node, binPowColFn_fst]
        have hld_fst : ∀ {γ : Type} (col : ℕ) (sf : γ → ℕ) (q' : γ × MemState), (loadMemToColFn col sf q').1 = q'.1 :=
          fun _ _ _ => rfl
        rw [hld_fst, doAoS_fst_node, doAoS_fst_node, binPowColFn_fst, hld_fst, Nat.min_eq_left hj]
      exact ⟨hfst, hvp⟩
  have hinit1 := (NodeMemStep.aos (α := NodeEvalState × ℕ) (aos59_runScan 18 0 1 0) (Realizes.runScan 18 0 1 0)).pipe
    (NodeMemStep.aos (aos59_runScan 18 1 1 0) (Realizes.runScan 18 1 1 0))
  have hloop : NodeMemStep (fun p : (NodeEvalState × ℕ) × MemState =>
      let res := evalBasisUnitStepFn^[p.1.1.1.unitSlots.length] ((p.1, 0), p.2)
      (res.1.1, res.2)) := by
    refine ⟨fun ctx L B Mlen Wx x st hv hwx => ?_, ?_⟩
    · exact ⟨(hiter ctx L B Mlen x st hv _ le_rfl).2,
        by dsimp only; rw [(hiter ctx L B Mlen x st hv _ le_rfl).1]; exact hwx⟩
    · have hx : P (fun x : NodeEvalState × ℕ => encode x) (fun x => x) := P.of_raw (P.input _).raw
      have hfl := NodeMemRealizes.forLoop (N := fun x : NodeEvalState × ℕ => x.1.1.unitSlots.length)
        (step := evalBasisUnitStepFn) 2 1
        (hx.pair (P.const _ 0)) (hq.snd.nlt np.2.2.2.1.length) hstep_rel hq.fst
        (fun ctx _ B _ Wx x _ _ hwx => by
          have hl := list_len_le_width x.1.1.unitSlots
          have hu := nei_unitSlots_width_le x.1.1
          have h0 : (encode x).width = ((encode x.1.1).width + (encode x.1.2).width + 1) + (encode x.2).width + 1 := rfl
          simp only [pow_one]; omega)
        (fun ctx L B Mlen Wx x st hv hwx j hj => by
          obtain ⟨h1, h2⟩ := hiter ctx L B Mlen x st hv j hj
          refine ⟨h2, ?_⟩
          rw [h1]
          have hl := list_len_le_width x.1.1.unitSlots
          have hu := nei_unitSlots_width_le x.1.1
          have h0 : (encode x).width = ((encode x.1.1).width + (encode x.1.2).width + 1) + (encode x.2).width + 1 := rfl
          have hsz := nat_size_le_self j
          change (encode x).width + (encode j).width + 1 ≤ 2 * (D_unit ctx B + Wx + 2) ^ 1
          rw [width_encode_nat]; simp only [pow_one]; omega)
        (fun ctx L B Mlen _ x st hv _ j hj => by
          rw [(hiter ctx L B Mlen x st hv j hj.le).1]; simp [hj])
        (fun ctx L B Mlen _ x st hv _ => by
          rw [(hiter ctx L B Mlen x st hv _ le_rfl).1]; simp)
      exact NodeMemRealizes.congr hfl fun _ => rfl
  exact hinit1.pipe hloop

/-- **Sharp Degree-`(1, 2)` Realization of Stage B2 (`evalNodeBasesFn_realizes`)**:
Time `≤ C * (Mlen + L + 1) * (L + 1)^2 * (D_unit ctx B + Wx + 2)^k`
(`≤ overhead C n * (K_deg + 1)^3` per node → `≤ overhead C n * Y^8` across all `N` nodes!)
and strictly linear space `arrayWidthBound ctx L + memWidthBound ctx Mlen + s.length + u.length + C * (D_unit + Wx + 2)^k`! -/
theorem evalNodeBasesFn_realizes : NodeMemRealizes evalNodeBasesFn := by
  have hq := P.input (fun q : NodeEvalState × ℕ => encode q)
  have hlamP : P (fun q : NodeEvalState × ℕ => encode q) (fun q => q.1.1.lam) :=
    (nei_proj_P hq.fst.fst).2.1
  have hbody := nodeMemStep_evalBasisProd
  have hbody := hbody.pipe (NodeMemStep.sr 2 hlamP)
  have hbody := hbody.pipe (NodeMemStep.aos (aos59_hornerEval 0 2 3) (realizes_hornerEval 0 2 3) (by decide))
  have hbody := hbody.pipe (NodeMemStep.sr 2 hlamP)
  have hbody := hbody.pipe (NodeMemStep.aos (aos59_hornerEval 1 2 4) (realizes_hornerEval 1 2 4) (by decide))
  have hp := P.input (fun p : (NodeEvalState × ℕ) × Ctrl => encode p)
  have hc := hp.snd
  have hinp := hp.fst.fst.fst
  have hpairs := hp.fst.fst.snd
  have hb := hp.fst.snd
  have np := nei_proj_P hinp
  have hM := hc.fst.fst
  have hfRem := hc.fst.snd
  have hcE := np.2.2.2.2.2.listGetD hb (P.const _ (0 : ℤ))
  have hlamCl := P_rClamp hM hfRem.length hfRem.length_small np.2.1
  have hlamInvCl := P_rClamp hM hfRem.length hfRem.length_small np.2.2.1
  have hnn := (P.const _ (0 : ℤ)).ile hcE
  have hbasePos : P _ (fun p : (NodeEvalState × ℕ) × Ctrl =>
      if 0 ≤ p.1.1.1.cEList.getD p.1.2 0 then rClamp p.2.1.1 p.2.1.2.length p.1.1.1.lam
      else rClamp p.2.1.1 p.2.1.2.length p.1.1.1.lamInv) :=
    (hnn.ite hlamCl hlamInvCl).congr fun _ => by simp
  have hbaseNeg : P _ (fun p : (NodeEvalState × ℕ) × Ctrl =>
      if 0 ≤ p.1.1.1.cEList.getD p.1.2 0 then rClamp p.2.1.1 p.2.1.2.length p.1.1.1.lamInv
      else rClamp p.2.1.1 p.2.1.2.length p.1.1.1.lam) :=
    (hnn.ite hlamInvCl hlamCl).congr fun _ => by simp
  have heAbs := hcE.natAbs
  have hvPos := P_rMulSafe hM hfRem (P_getSReg hc 3) (P_rPow hM hfRem hbasePos heAbs)
  have hvNeg := P_rMulSafe hM hfRem (P_getSReg hc 4) (P_rPow hM hfRem hbaseNeg heAbs)
  have hpairs' := hpairs.append ((hvPos.pair hvNeg).cons (P.const _ []))
  have hb' := P_nmin (hb.nadd (P.const _ 1)) np.2.2.2.2.2.length
  have hfinish : NodeMemRealizes (fun p : (NodeEvalState × ℕ) × MemState =>
      let c := p.2.1
      let inp := p.1.1.1
      let b := p.1.2
      let M₀ := c.1.1
      let fRem := c.1.2
      let cE := inp.cEList.getD b 0
      let lamCl := rClamp M₀ fRem.length inp.lam
      let lamInvCl := rClamp M₀ fRem.length inp.lamInv
      let basePos := if 0 ≤ cE then lamCl else lamInvCl
      let baseNeg := if 0 ≤ cE then lamInvCl else lamCl
      let vPos := rMulSafe M₀ fRem (getSReg c 3) (rPow M₀ fRem basePos cE.natAbs)
      let vNeg := rMulSafe M₀ fRem (getSReg c 4) (rPow M₀ fRem baseNeg cE.natAbs)
      (((inp, p.1.1.2 ++ [(vPos, vNeg)]), min (b + 1) inp.cEList.length), p.2)) :=
    NodeMemRealizes.ofPT (f := fun p : (NodeEvalState × ℕ) × Ctrl =>
      let c := p.2
      let inp := p.1.1.1
      let b := p.1.2
      let M₀ := c.1.1
      let fRem := c.1.2
      let cE := inp.cEList.getD b 0
      let lamCl := rClamp M₀ fRem.length inp.lam
      let lamInvCl := rClamp M₀ fRem.length inp.lamInv
      let basePos := if 0 ≤ cE then lamCl else lamInvCl
      let baseNeg := if 0 ≤ cE then lamInvCl else lamCl
      let vPos := rMulSafe M₀ fRem (getSReg c 3) (rPow M₀ fRem basePos cE.natAbs)
      let vNeg := rMulSafe M₀ fRem (getSReg c 4) (rPow M₀ fRem baseNeg cE.natAbs)
      (((inp, p.1.1.2 ++ [(vPos, vNeg)]), min (b + 1) inp.cEList.length), c))
      (((hinp.pair hpairs').pair hb').pair hc)
  have hstep_rel : NodeMemRealizes evalSingleBasisFn :=
    NodeMemRealizes.congr (hbody.rel.seq hbody.vp hfinish) fun p => by
      dsimp only [Function.comp, evalSingleBasisFn]
  have hbody_fst : ∀ q st,
      (doAoS (hornerEvalFn 1 2 4)
        (setSR 2 (fun q : NodeEvalState × ℕ => q.1.1.lam)
          (doAoS (hornerEvalFn 0 2 3)
            (setSR 2 (fun q : NodeEvalState × ℕ => q.1.1.lam)
              (evalBasisProdFn (q, st)))))).1 = q := by
    intro q st
    rw [doAoS_fst_node, setSR_fst_node, doAoS_fst_node, setSR_fst_node]
    unfold evalBasisProdFn; dsimp only
    have hstep_fst : ∀ (r : ((NodeEvalState × ℕ) × ℕ) × MemState), (evalBasisUnitStepFn r).1.1 = r.1.1 := fun r => by
      unfold evalBasisUnitStepFn; dsimp only
      rw [doAoS_fst_node, doAoS_fst_node, binPowColFn_fst, loadMemToColFn_fst,
        doAoS_fst_node, doAoS_fst_node, binPowColFn_fst, loadMemToColFn_fst]
    have hf : ∀ n (st0 : MemState), (evalBasisUnitStepFn^[n] ((q, 0), st0)).1.1 = q := by
      intro n st0; induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', hstep_fst]; exact ih
    rw [doAoS_fst_node, doAoS_fst_node]; exact hf _ _
  have hiter : ∀ ctx L B Mlen (inp : NodeEvalInput) st, ValidMemState ctx L B Mlen st →
      ∀ j ≤ inp.cEList.length,
        let res := evalSingleBasisFn^[j] (((inp, []), 0), st)
        res.1.1.1 = inp ∧ res.1.2 = j ∧ res.1.1.2.length = j ∧
        (∀ pr ∈ res.1.1.2, ValidElem ctx pr.1 ∧ ValidElem ctx pr.2) ∧
        ValidMemState ctx L B Mlen res.2 := by
    intro ctx L B Mlen inp st hv j hj
    induction j with
    | zero => exact ⟨rfl, rfl, rfl, by simp, hv⟩
    | succ j ih =>
      obtain ⟨hinp_j, hb_j, hlen_j, hpr_j, hv_j⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      rcases heq : evalSingleBasisFn^[j] (((inp, []), 0), st) with ⟨⟨⟨inp_j, pairs_j⟩, b_j⟩, st_j⟩
      rw [heq] at hinp_j hb_j hlen_j hpr_j hv_j
      dsimp only at hinp_j hb_j hlen_j hpr_j hv_j; subst inp_j; subst b_j
      have hvp := (hbody.vp ctx L B Mlen (encode ((inp, pairs_j), j)).width ((inp, pairs_j), j) st_j hv_j le_rfl).1
      set p1 := doAoS (hornerEvalFn 1 2 4)
        (setSR 2 (fun q : NodeEvalState × ℕ => q.1.1.lam)
          (doAoS (hornerEvalFn 0 2 3)
            (setSR 2 (fun q : NodeEvalState × ℕ => q.1.1.lam)
              (evalBasisProdFn (((inp, pairs_j), j), st_j)))))
      have hp1_fst : p1.1 = ((inp, pairs_j), j) := hbody_fst ((inp, pairs_j), j) st_j
      have hp1_ctx : p1.2.1.1 = ctx := hvp.1.1.1
      have hMpos : 0 < ctx.1 := hvp.1.1.2.1.1
      have hvp_pos : ValidElem ctx (rMulSafe p1.2.1.1.1 p1.2.1.1.2 (getSReg p1.2.1 3)
          (rPow p1.2.1.1.1 p1.2.1.1.2
            (if 0 ≤ p1.1.1.1.cEList.getD p1.1.2 0 then rClamp p1.2.1.1.1 p1.2.1.1.2.length p1.1.1.1.lam
             else rClamp p1.2.1.1.1 p1.2.1.1.2.length p1.1.1.1.lamInv)
            (p1.1.1.1.cEList.getD p1.1.2 0).natAbs)) := by
        rw [hp1_ctx]; exact rMulSafe_valid hMpos _ _
      have hvp_neg : ValidElem ctx (rMulSafe p1.2.1.1.1 p1.2.1.1.2 (getSReg p1.2.1 4)
          (rPow p1.2.1.1.1 p1.2.1.1.2
            (if 0 ≤ p1.1.1.1.cEList.getD p1.1.2 0 then rClamp p1.2.1.1.1 p1.2.1.1.2.length p1.1.1.1.lamInv
             else rClamp p1.2.1.1.1 p1.2.1.1.2.length p1.1.1.1.lam)
            (p1.1.1.1.cEList.getD p1.1.2 0).natAbs)) := by
        rw [hp1_ctx]; exact rMulSafe_valid hMpos _ _
      have hstep_unfold : evalSingleBasisFn (((inp, pairs_j), j), st_j) =
          (((p1.1.1.1, p1.1.1.2 ++ [(rMulSafe p1.2.1.1.1 p1.2.1.1.2 (getSReg p1.2.1 3)
              (rPow p1.2.1.1.1 p1.2.1.1.2
                (if 0 ≤ p1.1.1.1.cEList.getD p1.1.2 0 then rClamp p1.2.1.1.1 p1.2.1.1.2.length p1.1.1.1.lam
                 else rClamp p1.2.1.1.1 p1.2.1.1.2.length p1.1.1.1.lamInv)
                (p1.1.1.1.cEList.getD p1.1.2 0).natAbs),
            rMulSafe p1.2.1.1.1 p1.2.1.1.2 (getSReg p1.2.1 4)
              (rPow p1.2.1.1.1 p1.2.1.1.2
                (if 0 ≤ p1.1.1.1.cEList.getD p1.1.2 0 then rClamp p1.2.1.1.1 p1.2.1.1.2.length p1.1.1.1.lamInv
                 else rClamp p1.2.1.1.1 p1.2.1.1.2.length p1.1.1.1.lam)
                (p1.1.1.1.cEList.getD p1.1.2 0).natAbs))]),
            min (p1.1.2 + 1) p1.1.1.1.cEList.length), p1.2) := rfl
      dsimp only
      rw [hstep_unfold]
      refine ⟨by rw [hp1_fst], by rw [hp1_fst]; exact Nat.min_eq_left hj,
        by rw [hp1_fst]; simp [hlen_j], ?_, hvp⟩
      intro pr hpr
      rw [hp1_fst] at hpr
      simp only [List.mem_append, List.mem_singleton] at hpr
      rcases hpr with hpr | rfl
      · exact hpr_j pr hpr
      · rw [hp1_fst] at hvp_pos hvp_neg; exact ⟨hvp_pos, hvp_neg⟩
  have hx := P.input (fun x : NodeEvalState => encode x)
  have hcond : P (fun q : NodeEvalState × ℕ => encode q) (fun q => decide (q.2 < q.1.1.cEList.length)) :=
    hq.snd.nlt (nei_proj_P hq.fst.fst).2.2.2.2.2.length
  have hfl := NodeMemRealizes.forLoop (N := fun x : NodeEvalState => x.1.cEList.length)
    (step := evalSingleBasisFn) 4 2
    ((hx.fst.pair (P.const _ [])).pair (P.const _ 0)) hcond hstep_rel hq.fst
    (fun ctx _ B _ Wx x _ _ hwx => by
      have hl := list_len_le_width x.1.cEList
      have hc := nei_cEList_width_le x.1
      have h0 : (encode x).width = (encode x.1).width + (encode x.2).width + 1 := rfl
      set Xb := D_unit ctx B + Wx + 2
      have hX1 : Xb ≤ Xb ^ 2 := Nat.le_self_pow (by decide) Xb
      omega)
    (fun ctx L B Mlen Wx x st hv hwx j hj => by
      obtain ⟨hinp_j, hb_j, hlen_j, hpr_j, hv_j⟩ := hiter ctx L B Mlen x.1 st hv j hj
      refine ⟨hv_j, ?_⟩
      rcases heq : evalSingleBasisFn^[j] (((x.1, []), 0), st) with ⟨⟨⟨inp_j, pairs_j⟩, b_j⟩, st_j⟩
      rw [heq] at hinp_j hb_j hlen_j hpr_j hv_j
      dsimp only at hinp_j hb_j hlen_j hpr_j hv_j; subst inp_j; subst b_j
      have hel_le : elemWidthBound ctx ≤ D_unit ctx B := by
        unfold D_unit rowWidthBound numSlots; omega
      have hpw : (encode pairs_j).width ≤ j * (2 * D_unit ctx B + 2) + 1 := by
        have h1 := width_encode_list_le pairs_j (w := 2 * D_unit ctx B + 1) (fun pr hpr => by
          obtain ⟨h1, h2⟩ := hpr_j pr hpr
          have hw1 := width_encode_ringElem_le h1
          have hw2 := width_encode_ringElem_le h2
          change (encode pr.1).width + (encode pr.2).width + 1 ≤ 2 * D_unit ctx B + 1
          omega)
        rw [hlen_j] at h1; exact h1
      have hw_inp : (encode x.1).width ≤ Wx := by
        have h0 : (encode x).width = (encode x.1).width + (encode x.2).width + 1 := rfl; omega
      have hl_cE : x.1.cEList.length ≤ Wx := by
        have hl := list_len_le_width x.1.cEList
        have hc := nei_cEList_width_le x.1
        omega
      have hj_le : j ≤ Wx := hj.trans hl_cE
      have hj_w : (encode j).width ≤ Wx + 1 := by
        rw [width_encode_nat]; have := nat_size_le_self j; omega
      set Xbase := D_unit ctx B + Wx + 2
      have hmul : j * (2 * D_unit ctx B + 2) ≤ 2 * Xbase ^ 2 := by
        have h1 : j ≤ Xbase := by omega
        have h2 : 2 * D_unit ctx B + 2 ≤ 2 * Xbase := by omega
        calc j * (2 * D_unit ctx B + 2) ≤ Xbase * (2 * Xbase) := Nat.mul_le_mul h1 h2
          _ = 2 * Xbase ^ 2 := by ring
      have h2X : 2 * Xbase ≤ Xbase ^ 2 := by
        have h2le : 2 ≤ Xbase := by dsimp only [Xbase]; omega
        calc 2 * Xbase ≤ Xbase * Xbase := Nat.mul_le_mul_right Xbase h2le
          _ = Xbase ^ 2 := (sq Xbase).symm
      change ((encode x.1).width + (encode pairs_j).width + 1) + (encode j).width + 1 ≤ 4 * Xbase ^ 2
      omega)
    (fun ctx L B Mlen _ x st hv _ j hj => by
      obtain ⟨hinp_j, hb_j, _, _, _⟩ := hiter ctx L B Mlen x.1 st hv j hj.le
      rw [hinp_j, hb_j]; simp [hj])
    (fun ctx L B Mlen _ x st hv _ => by
      obtain ⟨hinp_j, hb_j, _, _, _⟩ := hiter ctx L B Mlen x.1 st hv _ le_rfl
      rw [hinp_j, hb_j]; simp)
  exact NodeMemRealizes.congr hfl fun _ => rfl

/-- Exact equality between `NodeTypes.fLiftPoly` and `ArrayScanVM.ctxPoly`. -/
lemma fLiftPoly_eq_ctxPoly (M₀ : ℕ) (fRem : List ℕ) :
    NodeTypes.fLiftPoly M₀ fRem = ctxPoly M₀ fRem := by
  unfold NodeTypes.fLiftPoly ctxPoly
  rw [listToPolyZMod_eq_evalPoly]

/-- Exact algebraic specification of `evalBasisProdFn`: computes `V_b(t)` into `col 0` and
`V_b(t)⁻¹` into `col 1` mod `X^(K+1)` without modifying `mem` or `ctrlMemCap`. -/
theorem evalBasisProdFn_spec {ctx : RingCtx} {K B Mlen b : ℕ}
    {inp : NodeEvalInput} {pairs : List (RingElem × RingElem)} {st : MemState}
    (hv : ValidMemState ctx (K + 1) B Mlen st) (hm : 0 < ctx.2.length)
    (units : List (PowerSeries (AdjoinRoot (ctxPoly ctx.1 ctx.2)))ˣ)
    (hlen_u : units.length = inp.unitSlots.length)
    (hlen_e : inp.expCols.length = units.length)
    (hcap_u : ∀ k < inp.unitSlots.length,
      let u := inp.unitSlots.getD k 0
      (inp.slotOff + 2 * u + 2) * (K + 1) ≤ Mlen ∧
      (inp.slotOff + 2 * u + 2) * (K + 1) ≤ ctrlMemCap st.1)
    (hunits_mem : ∀ (k : ℕ) (hk : k < units.length),
      let u := inp.unitSlots.getD k 0
      memSeriesTrunc ctx K (inp.slotOff + 2 * u) st.2.2 = truncSeries K (units[k]'hk).val ∧
      memSeriesTrunc ctx K (inp.slotOff + 2 * u + 1) st.2.2 = truncSeries K ((units[k]'hk)⁻¹).val) :
    let fLift := ctxPoly ctx.1 ctx.2
    let V_b : (PowerSeries (AdjoinRoot fLift))ˣ :=
      ((List.zip units inp.expCols).map fun t => t.1 ^ (t.2.getD b 0)).prod
    let res := evalBasisProdFn (((inp, pairs), b), st)
    res.1 = ((inp, pairs), b) ∧
    ValidMemState ctx (K + 1) B Mlen res.2 ∧
    res.2.2.2 = st.2.2 ∧
    ctrlMemCap res.2.1 = ctrlMemCap st.1 ∧
    evalColSeries fLift ctx 0 K res.2.2.1 = truncSeries K V_b.val ∧
    evalColSeries fLift ctx 1 K res.2.2.1 = truncSeries K (V_b⁻¹).val := by
  let fLift := ctxPoly ctx.1 ctx.2
  set q : NodeEvalState × ℕ := ((inp, pairs), b)
  rcases hs1 : runScanFn 18 0 1 0 (st.1, st.2.1) with ⟨c1, rs1⟩
  obtain ⟨hv1_s, _, _, hfr1⟩ := step_runScan_pure hv.1 hs1 (by omega) (by omega)
  have h59_1 := (aos59_runScan 18 0 1 0).k59 ctx (K + 1) B _ _ hv.1; rw [hs1] at h59_1
  have hv1 : ValidMemState ctx (K + 1) B Mlen (c1, rs1, st.2.2) :=
    ⟨hv1_s, hv.2.1, hv.2.2.1, by simp [h59_1.1, h59_1.2, hv.2.2.2]⟩
  have hc1_0 : evalColSeries fLift ctx 0 K rs1 = truncSeries K 1 := by
    have h := evalColSeries_runScan_constNat hv.1 (a := 0) (b := 1) (c := 0) (by unfold numSlots; omega) hm
    rw [hs1] at h; rw [h, truncSeries_one]; simp [seriesOne]
  rcases hs2 : runScanFn 18 1 1 0 (c1, rs1) with ⟨c2, rs2⟩
  obtain ⟨hv2_s, _, _, hfr2⟩ := step_runScan_pure hv1.1 hs2 (by omega) (by omega)
  have h59_2 := (aos59_runScan 18 1 1 0).k59 ctx (K + 1) B _ _ hv1.1; rw [hs2] at h59_2
  have hv2 : ValidMemState ctx (K + 1) B Mlen (c2, rs2, st.2.2) :=
    ⟨hv2_s, hv1.2.1, hv1.2.2.1, by simp [h59_2.1, h59_2.2, hv1.2.2.2]⟩
  have hcap2 : ctrlMemCap c2 = ctrlMemCap st.1 := by
    unfold ctrlMemCap; rw [validCtrl_ireg4 hv2.1.1, validCtrl_ireg4 hv.1.1, h59_2.1, h59_2.2, h59_1.1, h59_1.2]
  have hc2_0 : evalColSeries fLift ctx 0 K rs2 = truncSeries K 1 := by
    rw [hfr2 0 (by unfold numSlots; omega) (by decide), hc1_0]
  have hc2_1 : evalColSeries fLift ctx 1 K rs2 = truncSeries K 1 := by
    have h := evalColSeries_runScan_constNat hv1.1 (a := 1) (b := 1) (c := 0) (by unfold numSlots; omega) hm
    rw [hs2] at h; rw [h, truncSeries_one]; simp [seriesOne]
  let prefProd (k : ℕ) : (PowerSeries (AdjoinRoot fLift))ˣ :=
    (((List.zip units inp.expCols).take k).map fun t => t.1 ^ (t.2.getD b 0)).prod
  have hinv : ∀ k ≤ inp.unitSlots.length,
      let res := evalBasisUnitStepFn^[k] ((q, 0), (c2, rs2, st.2.2))
      res.1 = (q, k) ∧
      ValidMemState ctx (K + 1) B Mlen res.2 ∧
      res.2.2.2 = st.2.2 ∧
      ctrlMemCap res.2.1 = ctrlMemCap st.1 ∧
      evalColSeries fLift ctx 0 K res.2.2.1 = truncSeries K (prefProd k).val ∧
      evalColSeries fLift ctx 1 K res.2.2.1 = truncSeries K ((prefProd k)⁻¹).val := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨rfl, hv2, rfl, hcap2, ?_, ?_⟩
      · simpa [prefProd] using hc2_0
      · simpa [prefProd] using hc2_1
    | succ k ih =>
      obtain ⟨hfst_k, hv_k, hmem_k, hcap_k, h0_k, h1_k⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      rcases heq : evalBasisUnitStepFn^[k] ((q, 0), (c2, rs2, st.2.2)) with ⟨qk, stk⟩
      rw [heq] at hfst_k hv_k hmem_k hcap_k h0_k h1_k
      dsimp only at hfst_k hv_k hmem_k hcap_k h0_k h1_k; subst hfst_k
      have hk_u : k < units.length := by omega
      have hk_e : k < inp.expCols.length := by omega
      set uSlot := inp.unitSlots.getD k 0
      set eVal := (inp.expCols.getD k []).getD b 0
      set Uk : (PowerSeries (AdjoinRoot fLift))ˣ := units[k]'hk_u
      obtain ⟨hbnd_neg, hcap_neg⟩ := hcap_u k hk
      have hbnd_pos : (inp.slotOff + 2 * uSlot + 1) * (K + 1) ≤ Mlen :=
        le_trans (Nat.mul_le_mul_right _ (by omega)) hbnd_neg
      have hcap_pos : (inp.slotOff + 2 * uSlot + 1) * (K + 1) ≤ ctrlMemCap stk.1 :=
        le_trans (Nat.mul_le_mul_right _ (by omega)) (hcap_k ▸ hcap_neg)
      have hcap_neg' : (inp.slotOff + 2 * uSlot + 2) * (K + 1) ≤ ctrlMemCap stk.1 := hcap_k ▸ hcap_neg
      obtain ⟨hUk_pos, hUk_neg⟩ := hunits_mem k hk_u
      rw [← hmem_k] at hUk_pos hUk_neg
      let slotPosFn : ((NodeEvalState × ℕ) × ℕ) → ℕ := fun q' =>
        let inp' := q'.1.1.1
        let e' := (inp'.expCols.getD q'.2 []).getD q'.1.2 0
        let u' := inp'.unitSlots.getD q'.2 0
        if 0 ≤ e' then inp'.slotOff + 2 * u' else inp'.slotOff + 2 * u' + 1
      let slotNegFn : ((NodeEvalState × ℕ) × ℕ) → ℕ := fun q' =>
        let inp' := q'.1.1.1
        let e' := (inp'.expCols.getD q'.2 []).getD q'.1.2 0
        let u' := inp'.unitSlots.getD q'.2 0
        if 0 ≤ e' then inp'.slotOff + 2 * u' + 1 else inp'.slotOff + 2 * u'
      let eAbsFn : ((NodeEvalState × ℕ) × ℕ) → ℕ := fun q' =>
        ((q'.1.1.1.expCols.getD q'.2 []).getD q'.1.2 0).natAbs
      set Upos : (PowerSeries (AdjoinRoot fLift))ˣ := if 0 ≤ eVal then Uk else Uk⁻¹
      set Uneg : (PowerSeries (AdjoinRoot fLift))ˣ := if 0 ≤ eVal then Uk⁻¹ else Uk
      have hsPos_b : (slotPosFn (q, k) + 1) * (K + 1) ≤ Mlen ∧
          (slotPosFn (q, k) + 1) * (K + 1) ≤ ctrlMemCap stk.1 := by
        dsimp only [slotPosFn, q]; split_ifs
        · exact ⟨hbnd_pos, hcap_pos⟩
        · exact ⟨hbnd_neg, hcap_neg'⟩
      have hsPos_mem : memSeriesTrunc ctx K (slotPosFn (q, k)) stk.2.2 = truncSeries K Upos.val := by
        dsimp only [slotPosFn, q, Upos]
        split_ifs
        · exact hUk_pos
        · exact hUk_neg
      -- Positive half: load sPos → col 2, binPow eVal.natAbs → col 3, col 0 *= col 3
      set p1 := loadMemToColFn 2 slotPosFn ((q, k), stk)
      have hp1 := loadMemToColFn_spec (col := 2) (slotFn := slotPosFn) hv_k (by unfold numSlots; omega)
        hsPos_b.1 hsPos_b.2
      have hcap_p1 : ctrlMemCap p1.2.1 = ctrlMemCap stk.1 :=
        ctrlMemCap_loadCol (col := 2) (slotFn := slotPosFn) hv_k (by unfold numSlots; omega) hsPos_b.1 hsPos_b.2
      have hp1_col2 : evalColSeries fLift ctx 2 K p1.2.2.1 = truncSeries K Upos.val :=
        hp1.2.2.2.1.trans hsPos_mem
      have hp1_col0 : evalColSeries fLift ctx 0 K p1.2.2.1 = truncSeries K (prefProd k).val := by
        rw [hp1.2.2.2.2 0 (by unfold numSlots; omega) (by decide), h0_k]
      have hp1_col1 : evalColSeries fLift ctx 1 K p1.2.2.1 = truncSeries K ((prefProd k)⁻¹).val := by
        rw [hp1.2.2.2.2 1 (by unfold numSlots; omega) (by decide), h1_k]
      set p2 := binPowColFn eAbsFn p1
      have hp2 := binPowColFn_spec (eFn := eAbsFn) (x := p1.1) hp1.2.1 hm Upos.val hp1_col2
      have hp2_v : ValidMemState ctx (K + 1) B Mlen p2.2 := hp2.2.1
      have hp2_fst : p2.1 = (q, k) := hp2.1.trans hp1.1
      have hp2_col3 : evalColSeries fLift ctx 3 K p2.2.2.1 = truncSeries K ((Uk ^ eVal : (PowerSeries (AdjoinRoot fLift))ˣ).val) := by
        have h : evalColSeries fLift ctx 3 K p2.2.2.1 = truncSeries K (Upos.val ^ eAbsFn p1.1) := hp2.2.2.2.2.1
        rw [hp1.1] at h
        rw [h, (unit_zpow_eq_ite_pow Uk eVal).1]
      rcases hm1 : seriesMulFn 5 0 3 6 (p2.2.1, p2.2.2.1) with ⟨cm1, rsm1⟩
      obtain ⟨hvm1_s, _, _, hvalm1, hfrm1⟩ := step_seriesMul hp2_v.1 hm1
      have h59_m1 := (aos59_seriesMul 5 0 3 6).k59 ctx (K + 1) B _ _ hp2_v.1; rw [hm1] at h59_m1
      rcases hc1' : runScanFn 1 0 5 0 (cm1, rsm1) with ⟨cc1, rsc1⟩
      obtain ⟨hvc1_s, _, _, hfrc1⟩ := step_runScan_pure hvm1_s hc1' (by omega) (by omega)
      have h59_c1 := (aos59_runScan 1 0 5 0).k59 ctx (K + 1) B _ _ hvm1_s; rw [hc1'] at h59_c1
      dsimp only at h59_m1 h59_c1
      have hcopy1 := evalColSeries_runScan_copy hvm1_s (a := 0) (b := 5) (c := 0) (by unfold numSlots; omega)
      rw [hc1'] at hcopy1
      set st_mid : MemState := (cc1, rsc1, p2.2.2.2)
      have hv_mid : ValidMemState ctx (K + 1) B Mlen st_mid :=
        ⟨hvc1_s, hp2_v.2.1, hp2_v.2.2.1, by simp [st_mid, h59_c1.1, h59_c1.2, h59_m1.1, h59_m1.2, hp2_v.2.2.2]⟩
      have hmem_mid : st_mid.2.2 = stk.2.2 := hp2.2.2.1.trans hp1.2.2.1
      have hcap_mid : ctrlMemCap st_mid.1 = ctrlMemCap stk.1 := by
        have hc_eq : ctrlMemCap st_mid.1 = ctrlMemCap p2.2.1 := by
          unfold ctrlMemCap; rw [validCtrl_ireg4 hvc1_s.1, validCtrl_ireg4 hp2.2.1.1.1, h59_c1.1, h59_c1.2, h59_m1.1, h59_m1.2]
        exact hc_eq.trans (hp2.2.2.2.1.trans hcap_p1)
      have hmid_col0 : evalColSeries fLift ctx 0 K st_mid.2.1 =
          truncSeries K ((prefProd k * Uk ^ eVal : (PowerSeries (AdjoinRoot fLift))ˣ).val) := by
        rw [hcopy1, hvalm1, hp2.2.2.2.2.2.1, hp1_col0, hp2_col3, seriesMul_agrees, Units.val_mul]
      have hmid_col1 : evalColSeries fLift ctx 1 K st_mid.2.1 = truncSeries K ((prefProd k)⁻¹).val := by
        rw [hfrc1 1 (by unfold numSlots; omega) (by decide),
          hfrm1 1 (by unfold numSlots; omega) (by decide) (by decide), hp2.2.2.2.2.2.2, hp1_col1]
      -- Negative half: load sNeg → col 2, binPow eVal.natAbs → col 3, col 1 *= col 3
      have hsNeg_b : (slotNegFn (q, k) + 1) * (K + 1) ≤ Mlen ∧
          (slotNegFn (q, k) + 1) * (K + 1) ≤ ctrlMemCap st_mid.1 := by
        rw [hcap_mid]; dsimp only [slotNegFn, q]; split_ifs
        · exact ⟨hbnd_neg, hcap_neg'⟩
        · exact ⟨hbnd_pos, hcap_pos⟩
      have hsNeg_mem : memSeriesTrunc ctx K (slotNegFn (q, k)) st_mid.2.2 = truncSeries K Uneg.val := by
        rw [hmem_mid]; dsimp only [slotNegFn, q, Uneg]
        split_ifs
        · exact hUk_neg
        · exact hUk_pos
      set p5 := loadMemToColFn 2 slotNegFn ((q, k), st_mid)
      have hp5 := loadMemToColFn_spec (col := 2) (slotFn := slotNegFn) hv_mid (by unfold numSlots; omega)
        hsNeg_b.1 hsNeg_b.2
      have hcap_p5 : ctrlMemCap p5.2.1 = ctrlMemCap st_mid.1 :=
        ctrlMemCap_loadCol (col := 2) (slotFn := slotNegFn) hv_mid (by unfold numSlots; omega) hsNeg_b.1 hsNeg_b.2
      have hp5_col2 : evalColSeries fLift ctx 2 K p5.2.2.1 = truncSeries K Uneg.val :=
        hp5.2.2.2.1.trans hsNeg_mem
      have hp5_col0 : evalColSeries fLift ctx 0 K p5.2.2.1 =
          truncSeries K ((prefProd k * Uk ^ eVal : (PowerSeries (AdjoinRoot fLift))ˣ).val) := by
        rw [hp5.2.2.2.2 0 (by unfold numSlots; omega) (by decide), hmid_col0]
      have hp5_col1 : evalColSeries fLift ctx 1 K p5.2.2.1 = truncSeries K ((prefProd k)⁻¹).val := by
        rw [hp5.2.2.2.2 1 (by unfold numSlots; omega) (by decide), hmid_col1]
      set p6 := binPowColFn eAbsFn p5
      have hp6 := binPowColFn_spec (eFn := eAbsFn) (x := p5.1) hp5.2.1 hm Uneg.val hp5_col2
      have hp6_v : ValidMemState ctx (K + 1) B Mlen p6.2 := hp6.2.1
      have hp6_col3 : evalColSeries fLift ctx 3 K p6.2.2.1 = truncSeries K ((Uk ^ (-eVal) : (PowerSeries (AdjoinRoot fLift))ˣ).val) := by
        have h : evalColSeries fLift ctx 3 K p6.2.2.1 = truncSeries K (Uneg.val ^ eAbsFn p5.1) := hp6.2.2.2.2.1
        rw [hp5.1] at h
        rw [h, (unit_zpow_eq_ite_pow Uk eVal).2]
      rcases hm2 : seriesMulFn 5 1 3 6 (p6.2.1, p6.2.2.1) with ⟨cm2, rsm2⟩
      obtain ⟨hvm2_s, _, _, hvalm2, hfrm2⟩ := step_seriesMul hp6_v.1 hm2
      have h59_m2 := (aos59_seriesMul 5 1 3 6).k59 ctx (K + 1) B _ _ hp6_v.1; rw [hm2] at h59_m2
      rcases hc2' : runScanFn 1 1 5 0 (cm2, rsm2) with ⟨cc2, rsc2⟩
      obtain ⟨hvc2_s, _, _, hfrc2⟩ := step_runScan_pure hvm2_s hc2' (by omega) (by omega)
      have h59_c2 := (aos59_runScan 1 1 5 0).k59 ctx (K + 1) B _ _ hvm2_s; rw [hc2'] at h59_c2
      dsimp only at h59_m2 h59_c2
      have hcopy2 := evalColSeries_runScan_copy hvm2_s (a := 1) (b := 5) (c := 0) (by unfold numSlots; omega)
      rw [hc2'] at hcopy2
      have hstep_eq : evalBasisUnitStepFn ((q, k), stk) = ((q, k + 1), (cc2, rsc2, p6.2.2.2)) := by
        have hmid_eq : doAoS (runScanFn 1 0 5 0) (doAoS (seriesMulFn 5 0 3 6) p2) = ((q, k), st_mid) := by
          unfold doAoS liftAoS; dsimp only; rw [hm1]; dsimp only; rw [hc1', hp2_fst]
        have hfin_eq : doAoS (runScanFn 1 1 5 0) (doAoS (seriesMulFn 5 1 3 6) p6) =
            ((q, k), (cc2, rsc2, p6.2.2.2)) := by
          unfold doAoS liftAoS; dsimp only; rw [hm2]; dsimp only; rw [hc2', hp6.1, hp5.1]
        change (let p := doAoS (runScanFn 1 1 5 0) (doAoS (seriesMulFn 5 1 3 6)
            (binPowColFn eAbsFn (loadMemToColFn 2 slotNegFn (doAoS (runScanFn 1 0 5 0) (doAoS (seriesMulFn 5 0 3 6) p2)))));
            ((p.1.1, min (p.1.2 + 1) p.1.1.1.1.unitSlots.length), p.2)) = _
        rw [hmid_eq]
        change (let p := doAoS (runScanFn 1 1 5 0) (doAoS (seriesMulFn 5 1 3 6) p6);
            ((p.1.1, min (p.1.2 + 1) p.1.1.1.1.unitSlots.length), p.2)) = _
        rw [hfin_eq]; dsimp only; rw [Nat.min_eq_left hk]
      have hpref_succ : prefProd (k + 1) = prefProd k * Uk ^ eVal := by
        have hk_z : k < (List.zip units inp.expCols).length := by rw [List.length_zip]; omega
        unfold prefProd
        rw [List.take_succ_eq_append_getElem hk_z, List.map_append, List.prod_append,
          List.map_singleton, List.prod_singleton, List.getElem_zip]
        have he_eq : inp.expCols.getD k [] = inp.expCols[k]'hk_e := List.getD_eq_getElem _ _ hk_e
        simp only [Uk, eVal, he_eq]
      have hpref_succ_inv : (prefProd (k + 1))⁻¹ = (prefProd k)⁻¹ * Uk ^ (-eVal) := by
        rw [hpref_succ, mul_inv_rev, mul_comm, zpow_neg]
      dsimp only; rw [hstep_eq]
      refine ⟨rfl,
        ⟨hvc2_s, hp6_v.2.1, hp6_v.2.2.1, by simp [h59_c2.1, h59_c2.2, h59_m2.1, h59_m2.2, hp6_v.2.2.2]⟩,
        hp6.2.2.1.trans (hp5.2.2.1.trans (hmem_mid.trans hmem_k)),
        ?_,
        by rw [hfrc2 0 (by unfold numSlots; omega) (by decide),
            hfrm2 0 (by unfold numSlots; omega) (by decide) (by decide),
            hp6.2.2.2.2.2.1, hp5_col0, ← hpref_succ],
        by rw [hcopy2, hvalm2, hp6.2.2.2.2.2.2, hp5_col1, hp6_col3, seriesMul_agrees,
            ← Units.val_mul, ← hpref_succ_inv]⟩
      have hc_eq2 : ctrlMemCap cc2 = ctrlMemCap p6.2.1 := by
        unfold ctrlMemCap; rw [validCtrl_ireg4 hvc2_s.1, validCtrl_ireg4 hp6_v.1.1, h59_c2.1, h59_c2.2, h59_m2.1, h59_m2.2]
      exact hc_eq2.trans (hp6.2.2.2.1.trans (hcap_p5.trans (hcap_mid.trans hcap_k)))
  have hfin := hinv inp.unitSlots.length le_rfl
  have htake_all : (List.zip units inp.expCols).take inp.unitSlots.length = List.zip units inp.expCols := by
    apply List.take_of_length_le; rw [List.length_zip]; omega
  have hfin_eq : evalBasisProdFn (q, st) =
      (q, (evalBasisUnitStepFn^[inp.unitSlots.length] ((q, 0), (c2, rs2, st.2.2))).2) := by
    unfold evalBasisProdFn doAoS liftAoS; dsimp only
    rw [hs1]; dsimp only; rw [hs2, hfin.1]
  dsimp only; rw [hfin_eq]
  refine ⟨rfl, hfin.2.1, hfin.2.2.1, hfin.2.2.2.1, ?_, ?_⟩
  · have h1 := hfin.2.2.2.2.1; dsimp only [prefProd] at h1; rw [htake_all] at h1; exact h1
  · have h2 := hfin.2.2.2.2.2; dsimp only [prefProd] at h2; rw [htake_all] at h2; exact h2

/-- **Exact Algebraic Specification of Stage B2 (`evalNodeBasesFn_spec`)**:
Evaluates all `L_b = inp.cEList.length` shifted basis pairs `(U_b(lam_r) * lam_r^cE, U'_b(lam_r) * lam_r^(-cE))`
in `AdjoinRoot (ctxPoly ctx.1 ctx.2)`, preserving `mem`, `ValidMemState`, and `ctrlMemCap`! -/
theorem evalNodeBasesFn_spec {ctx : RingCtx} {K B Mlen : ℕ}
    {inp : NodeEvalInput} {st : MemState}
    (hv : ValidMemState ctx (K + 1) B Mlen st) (hm : 0 < ctx.2.length)
    (hlam_val : ValidElem ctx inp.lam) (hlamInv_val : ValidElem ctx inp.lamInv)
    (lam_u : (AdjoinRoot (ctxPoly ctx.1 ctx.2))ˣ)
    (hlam_eq : evalElem (ctxPoly ctx.1 ctx.2) inp.lam = lam_u.val)
    (hlamInv_eq : evalElem (ctxPoly ctx.1 ctx.2) inp.lamInv = (lam_u⁻¹).val)
    (units : List (PowerSeries (AdjoinRoot (ctxPoly ctx.1 ctx.2)))ˣ)
    (hlen_u : units.length = inp.unitSlots.length)
    (hlen_e : inp.expCols.length = units.length)
    (hcap_u : ∀ k < inp.unitSlots.length,
      let u := inp.unitSlots.getD k 0
      (inp.slotOff + 2 * u + 2) * (K + 1) ≤ Mlen ∧
      (inp.slotOff + 2 * u + 2) * (K + 1) ≤ ctrlMemCap st.1)
    (hunits_mem : ∀ (k : ℕ) (hk : k < units.length),
      let u := inp.unitSlots.getD k 0
      memSeriesTrunc ctx K (inp.slotOff + 2 * u) st.2.2 = truncSeries K (units[k]'hk).val ∧
      memSeriesTrunc ctx K (inp.slotOff + 2 * u + 1) st.2.2 = truncSeries K ((units[k]'hk)⁻¹).val) :
    let fLift := ctxPoly ctx.1 ctx.2
    let res := evalNodeBasesFn ((inp, []), st)
    res.1.1 = inp ∧
    ValidMemState ctx (K + 1) B Mlen res.2 ∧
    res.2.2.2 = st.2.2 ∧
    ctrlMemCap res.2.1 = ctrlMemCap st.1 ∧
    res.1.2.length = inp.cEList.length ∧
    (∀ pr ∈ res.1.2, ValidElem ctx pr.1 ∧ ValidElem ctx pr.2) ∧
    (∀ (b : ℕ), b < inp.cEList.length →
      let V_b : (PowerSeries (AdjoinRoot fLift))ˣ :=
        ((List.zip units inp.expCols).map fun t => t.1 ^ (t.2.getD b 0)).prod
      let cE : ℤ := inp.cEList.getD b 0
      let pr := res.1.2.getD b ([], [])
      evalElem fLift pr.1 = (PowerSeries.trunc (K + 1) V_b.val).eval lam_u.val * (lam_u ^ cE).val ∧
      evalElem fLift pr.2 = (PowerSeries.trunc (K + 1) (V_b⁻¹).val).eval lam_u.val * (lam_u ^ (-cE)).val) := by
  let fLift := ctxPoly ctx.1 ctx.2
  have hMpos : 0 < ctx.1 := hv.1.1.2.1.1
  have hclamp_lam : rClamp ctx.1 ctx.2.length inp.lam = inp.lam := rClamp_eq_of_valid hMpos hlam_val
  have hclamp_inv : rClamp ctx.1 ctx.2.length inp.lamInv = inp.lamInv := rClamp_eq_of_valid hMpos hlamInv_val
  have hinv : ∀ j ≤ inp.cEList.length,
      let res := evalSingleBasisFn^[j] (((inp, []), 0), st)
      res.1.1.1 = inp ∧ res.1.2 = j ∧
      ValidMemState ctx (K + 1) B Mlen res.2 ∧
      res.2.2.2 = st.2.2 ∧
      ctrlMemCap res.2.1 = ctrlMemCap st.1 ∧
      res.1.1.2.length = j ∧
      (∀ pr ∈ res.1.1.2, ValidElem ctx pr.1 ∧ ValidElem ctx pr.2) ∧
      (∀ b < j,
        let V_b : (PowerSeries (AdjoinRoot fLift))ˣ :=
          ((List.zip units inp.expCols).map fun t => t.1 ^ (t.2.getD b 0)).prod
        let cE : ℤ := inp.cEList.getD b 0
        let pr := res.1.1.2.getD b ([], [])
        evalElem fLift pr.1 = (PowerSeries.trunc (K + 1) V_b.val).eval lam_u.val * (lam_u ^ cE).val ∧
        evalElem fLift pr.2 = (PowerSeries.trunc (K + 1) (V_b⁻¹).val).eval lam_u.val * (lam_u ^ (-cE)).val) := by
    intro j hj
    induction j with
    | zero => exact ⟨rfl, rfl, hv, rfl, rfl, rfl, by simp, fun b hb => by omega⟩
    | succ j ih =>
      obtain ⟨hinp_j, hb_j, hv_j, hmem_j, hcap_j, hlen_j, hval_j, hspec_j⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      rcases heq : evalSingleBasisFn^[j] (((inp, []), 0), st) with ⟨⟨⟨inp_j, pairs_j⟩, b_j⟩, st_j⟩
      rw [heq] at hinp_j hb_j hv_j hmem_j hcap_j hlen_j hval_j hspec_j
      dsimp only at hinp_j hb_j hv_j hmem_j hcap_j hlen_j hval_j hspec_j
      subst inp_j; subst b_j
      -- Step 1: `evalBasisProdFn`
      set V_j : (PowerSeries (AdjoinRoot fLift))ˣ :=
        ((List.zip units inp.expCols).map fun t => t.1 ^ (t.2.getD j 0)).prod
      have hcap_j' : ∀ k < inp.unitSlots.length,
          let u := inp.unitSlots.getD k 0
          (inp.slotOff + 2 * u + 2) * (K + 1) ≤ Mlen ∧
          (inp.slotOff + 2 * u + 2) * (K + 1) ≤ ctrlMemCap st_j.1 := by
        rw [hcap_j]; exact hcap_u
      have hunits_j : ∀ (k : ℕ) (hk : k < units.length),
          let u := inp.unitSlots.getD k 0
          memSeriesTrunc ctx K (inp.slotOff + 2 * u) st_j.2.2 = truncSeries K (units[k]'hk).val ∧
          memSeriesTrunc ctx K (inp.slotOff + 2 * u + 1) st_j.2.2 = truncSeries K ((units[k]'hk)⁻¹).val := by
        rw [hmem_j]; exact hunits_mem
      set rP := evalBasisProdFn (((inp, pairs_j), j), st_j)
      obtain ⟨hrP_fst, hv_rP, hmem_rP, hcap_rP, hcol0_rP, hcol1_rP⟩ :=
        evalBasisProdFn_spec hv_j hm units hlen_u hlen_e hcap_j' hunits_j
      -- Step 2: `setSR 2 lam` + `hornerEvalFn 0 2 3`
      set c_sr1 := setSReg rP.2.1 2 (rClamp rP.2.1.1.1 rP.2.1.1.2.length inp.lam)
      have hsr1_cl : rClamp rP.2.1.1.1 rP.2.1.1.2.length inp.lam = inp.lam := by
        rw [hv_rP.1.1.1]; exact hclamp_lam
      have hv_sr1 : ValidMemState ctx (K + 1) B Mlen (c_sr1, rP.2.2.1, rP.2.2.2) :=
        ⟨⟨validCtrl_setSReg hv_rP.1.1 (by rw [hsr1_cl]; exact hlam_val), hv_rP.1.2⟩,
          hv_rP.2.1, hv_rP.2.2.1, hv_rP.2.2.2⟩
      have hsr1_2 : getSReg c_sr1 2 = inp.lam := by
        have hlen2 : 2 < rP.2.1.2.2.length := by rw [hv_rP.1.1.2.2.2.2.2.2.1]; unfold numSRegs; omega
        rw [getSReg_setSReg_same hlen2, hsr1_cl]
      rcases hh1 : hornerEvalFn 0 2 3 (c_sr1, rP.2.2.1) with ⟨ch1, rsh1⟩
      have hv_h1_s := validPres_hornerEval 0 2 3 ctx (K + 1) B c_sr1 rP.2.2.1 hv_sr1.1
      rw [hh1] at hv_h1_s
      have h59_h1 := (aos59_hornerEval 0 2 3).k59 ctx (K + 1) B c_sr1 rP.2.2.1 hv_sr1.1; rw [hh1] at h59_h1
      have hag1 := hornerEvalFn_agrees (src := 0) (lamReg := 2) (outReg := 3) hv_sr1.1
        (by unfold numSRegs; omega) (by unfold numSRegs; omega) (by decide)
      rw [hh1] at hag1
      have hch1_s3 : evalElem fLift (getSReg ch1 3) = (PowerSeries.trunc (K + 1) V_j.val).eval lam_u.val := by
        rw [hag1.1, hcol0_rP, hsr1_2, hlam_eq, hornerEval_eq_poly_eval, toPoly_truncSeries_eq_trunc]
      have hv_h1 : ValidMemState ctx (K + 1) B Mlen (ch1, rsh1, rP.2.2.2) :=
        ⟨hv_h1_s, hv_sr1.2.1, hv_sr1.2.2.1, by simp [h59_h1.1, h59_h1.2, hv_sr1.2.2.2]⟩
      -- Step 3: `setSR 2 lam` + `hornerEvalFn 1 2 4`
      set c_sr2 := setSReg ch1 2 (rClamp ch1.1.1 ch1.1.2.length inp.lam)
      have hsr2_cl : rClamp ch1.1.1 ch1.1.2.length inp.lam = inp.lam := by
        rw [hv_h1.1.1.1]; exact hclamp_lam
      have hv_sr2 : ValidMemState ctx (K + 1) B Mlen (c_sr2, rsh1, rP.2.2.2) :=
        ⟨⟨validCtrl_setSReg hv_h1.1.1 (by rw [hsr2_cl]; exact hlam_val), hv_h1.1.2⟩,
          hv_h1.2.1, hv_h1.2.2.1, hv_h1.2.2.2⟩
      have hsr2_2 : getSReg c_sr2 2 = inp.lam := by
        have hlen2 : 2 < ch1.2.2.length := by rw [hv_h1.1.1.2.2.2.2.2.2.1]; unfold numSRegs; omega
        rw [getSReg_setSReg_same hlen2, hsr2_cl]
      have hsr2_3 : getSReg c_sr2 3 = getSReg ch1 3 := by
        have hlen3 : 3 < ch1.2.2.length := by rw [hv_h1.1.1.2.2.2.2.2.2.1]; unfold numSRegs; omega
        exact getSReg_setSReg_ne hlen3 (by decide)
      rcases hh2 : hornerEvalFn 1 2 4 (c_sr2, rsh1) with ⟨ch2, rsh2⟩
      have hv_h2_s := validPres_hornerEval 1 2 4 ctx (K + 1) B c_sr2 rsh1 hv_sr2.1
      rw [hh2] at hv_h2_s
      have h59_h2 := (aos59_hornerEval 1 2 4).k59 ctx (K + 1) B c_sr2 rsh1 hv_sr2.1; rw [hh2] at h59_h2
      have hag2 := hornerEvalFn_agrees (src := 1) (lamReg := 2) (outReg := 4) hv_sr2.1
        (by unfold numSRegs; omega) (by unfold numSRegs; omega) (by decide)
      rw [hh2] at hag2
      have hch2_s3 : getSReg ch2 3 = getSReg ch1 3 := by
        have h := hornerEvalFn_getSReg_ne (src := 1) (lamReg := 2) (outReg := 4) (sr := 3) hv_sr2.1
          (by unfold numSRegs; omega) (by decide)
        rw [hh2] at h; exact h.trans hsr2_3
      have hch2_s4 : evalElem fLift (getSReg ch2 4) = (PowerSeries.trunc (K + 1) (V_j⁻¹).val).eval lam_u.val := by
        dsimp only at hag1 hag2
        rw [hag2.1, hag1.2, hcol1_rP, hsr2_2, hlam_eq, hornerEval_eq_poly_eval, toPoly_truncSeries_eq_trunc]
      have hv_h2 : ValidMemState ctx (K + 1) B Mlen (ch2, rsh2, rP.2.2.2) :=
        ⟨hv_h2_s, hv_sr2.2.1, hv_sr2.2.2.1, by simp [h59_h2.1, h59_h2.2, hv_sr2.2.2.2]⟩
      have hcap_h2 : ctrlMemCap ch2 = ctrlMemCap st.1 := by
        have h1 : ctrlMemCap ch2 = ctrlMemCap ch1 := by
          unfold ctrlMemCap; rw [validCtrl_ireg4 hv_h2.1.1, validCtrl_ireg4 hv_h1.1.1, h59_h2.1, h59_h2.2]; rfl
        have h2 : ctrlMemCap ch1 = ctrlMemCap rP.2.1 := by
          unfold ctrlMemCap; rw [validCtrl_ireg4 hv_h1.1.1, validCtrl_ireg4 hv_rP.1.1, h59_h1.1, h59_h1.2]; rfl
        exact h1.trans (h2.trans (hcap_rP.trans hcap_j))
      -- Step 4: Multiply by `lam^(±cE)` and append
      set cE := inp.cEList.getD j 0
      set basePos := if 0 ≤ cE then inp.lam else inp.lamInv
      set baseNeg := if 0 ≤ cE then inp.lamInv else inp.lam
      set vPos := rMulSafe ctx.1 ctx.2 (getSReg ch2 3) (rPow ctx.1 ctx.2 basePos cE.natAbs)
      set vNeg := rMulSafe ctx.1 ctx.2 (getSReg ch2 4) (rPow ctx.1 ctx.2 baseNeg cE.natAbs)
      have hbasePos_len : basePos.length = ctx.2.length := by
        dsimp only [basePos]; split_ifs <;> [exact hlam_val.1; exact hlamInv_val.1]
      have hbaseNeg_len : baseNeg.length = ctx.2.length := by
        dsimp only [baseNeg]; split_ifs <;> [exact hlamInv_val.1; exact hlam_val.1]
      have hvPos_eval : evalElem fLift vPos =
          (PowerSeries.trunc (K + 1) V_j.val).eval lam_u.val * (lam_u ^ cE).val := by
        dsimp only [vPos]
        rw [evalElem_rMulSafe hMpos (rPow_valid hMpos basePos cE.natAbs).1, hch2_s3, hch1_s3,
          evalElem_rPow hMpos hm hbasePos_len cE.natAbs, (unit_zpow_eq_ite_pow lam_u cE).1]
        congr 1; dsimp only [basePos]; split_ifs <;> simp [hlam_eq, hlamInv_eq]
      have hvNeg_eval : evalElem fLift vNeg =
          (PowerSeries.trunc (K + 1) (V_j⁻¹).val).eval lam_u.val * (lam_u ^ (-cE)).val := by
        dsimp only [vNeg]
        rw [evalElem_rMulSafe hMpos (rPow_valid hMpos baseNeg cE.natAbs).1, hch2_s4,
          evalElem_rPow hMpos hm hbaseNeg_len cE.natAbs, (unit_zpow_eq_ite_pow lam_u cE).2]
        congr 1; dsimp only [baseNeg]; split_ifs <;> simp [hlam_eq, hlamInv_eq]
      have hstep_full : evalSingleBasisFn (((inp, pairs_j), j), st_j) =
          (((inp, pairs_j ++ [(vPos, vNeg)]), j + 1), (ch2, rsh2, rP.2.2.2)) := by
        have htr : doAoS (hornerEvalFn 1 2 4)
            (setSR 2 (fun q : NodeEvalState × ℕ => q.1.1.lam)
              (doAoS (hornerEvalFn 0 2 3)
                (setSR 2 (fun q : NodeEvalState × ℕ => q.1.1.lam) rP))) =
            (((inp, pairs_j), j), (ch2, rsh2, rP.2.2.2)) := by
          unfold setSR doAoS liftAoS; dsimp only; rw [hrP_fst]; dsimp only
          change (((inp, pairs_j), j),
            (hornerEvalFn 1 2 4 (setSReg (hornerEvalFn 0 2 3 (c_sr1, rP.2.2.1)).1 2
              (rClamp (hornerEvalFn 0 2 3 (c_sr1, rP.2.2.1)).1.1.1 (hornerEvalFn 0 2 3 (c_sr1, rP.2.2.1)).1.1.2.length inp.lam),
              (hornerEvalFn 0 2 3 (c_sr1, rP.2.2.1)).2)).1,
            (hornerEvalFn 1 2 4 (setSReg (hornerEvalFn 0 2 3 (c_sr1, rP.2.2.1)).1 2
              (rClamp (hornerEvalFn 0 2 3 (c_sr1, rP.2.2.1)).1.1.1 (hornerEvalFn 0 2 3 (c_sr1, rP.2.2.1)).1.1.2.length inp.lam),
              (hornerEvalFn 0 2 3 (c_sr1, rP.2.2.1)).2)).2, rP.2.2.2) = _
          rw [hh1]; dsimp only; rw [hh2]
        unfold evalSingleBasisFn; dsimp only
        rw [htr]; dsimp only
        rw [hv_h2.1.1.1, hclamp_lam, hclamp_inv, Nat.min_eq_left hj]
      dsimp only; rw [hstep_full]
      refine ⟨rfl, rfl, hv_h2, hmem_rP.trans hmem_j, hcap_h2, by simp [hlen_j], ?_, ?_⟩
      · intro pr hpr
        simp only [List.mem_append, List.mem_singleton] at hpr
        rcases hpr with hpr | rfl
        · exact hval_j pr hpr
        · exact ⟨rMulSafe_valid hMpos _ _, rMulSafe_valid hMpos _ _⟩
      · intro b hb
        rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | heq_b
        · have hget : (pairs_j ++ [(vPos, vNeg)]).getD b ([], []) = pairs_j.getD b ([], []) := by
            rw [List.getD_eq_getElem _ _ (by simp [hlen_j]; omega),
              List.getElem_append_left (by omega), List.getD_eq_getElem _ _ (by omega)]
          dsimp only; rw [hget]; exact hspec_j b hlt
        · subst b
          have hget : (pairs_j ++ [(vPos, vNeg)]).getD j ([], []) = (vPos, vNeg) := by
            rw [List.getD_eq_getElem _ _ (by simp [hlen_j]),
              List.getElem_append_right (by omega)]
            simp [hlen_j]
          dsimp only; rw [hget]; exact ⟨hvPos_eval, hvNeg_eval⟩
  have hfin := hinv inp.cEList.length le_rfl
  exact ⟨hfin.1, hfin.2.2.1, hfin.2.2.2.1, hfin.2.2.2.2.1, hfin.2.2.2.2.2.1, hfin.2.2.2.2.2.2.1,
    hfin.2.2.2.2.2.2.2⟩

/-- Truncated memory series evaluated directly into `AdjoinRoot f₁` (avoids `Eq.rec` transports!). -/
noncomputable def memSeriesTruncF (M₀ : ℕ) (fRem : List ℕ) (f₁ : (ZMod M₀)[X]) (K slot : ℕ)
    (mem : List RingElem) : Fin (K + 1) → AdjoinRoot f₁ :=
  fun k => evalElem f₁ (mem.getD (slot * (K + 1) + k.val) (rZero fRem.length))

/-- Transport helper for `evalNodeBasesFn_spec` across any equality `f₁ = ctxPoly M₀ fRem`. -/
private lemma evalNodeBasesFn_spec_of_eq {M₀ K B Mlen : ℕ} {fRem : List ℕ}
    {f₁ : (ZMod M₀)[X]} (hf₁ : f₁ = ctxPoly M₀ fRem)
    {inp : NodeEvalInput} {st : MemState}
    (hv : ValidMemState (M₀, fRem) (K + 1) B Mlen st) (hm : 0 < fRem.length)
    (hlam_val : ValidElem (M₀, fRem) inp.lam) (hlamInv_val : ValidElem (M₀, fRem) inp.lamInv)
    (lam_u : (AdjoinRoot f₁)ˣ)
    (hlam_eq : evalElem f₁ inp.lam = lam_u.val)
    (hlamInv_eq : evalElem f₁ inp.lamInv = (lam_u⁻¹).val)
    (units : List (PowerSeries (AdjoinRoot f₁))ˣ)
    (hlen_u : units.length = inp.unitSlots.length)
    (hlen_e : inp.expCols.length = units.length)
    (hcap_u : ∀ k < inp.unitSlots.length,
      let u := inp.unitSlots.getD k 0
      (inp.slotOff + 2 * u + 2) * (K + 1) ≤ Mlen ∧
      (inp.slotOff + 2 * u + 2) * (K + 1) ≤ ctrlMemCap st.1)
    (hunits_mem : ∀ (k : ℕ) (hk : k < units.length),
      let u := inp.unitSlots.getD k 0
      memSeriesTruncF M₀ fRem f₁ K (inp.slotOff + 2 * u) st.2.2 =
        truncSeries K (units[k]'hk).val ∧
      memSeriesTruncF M₀ fRem f₁ K (inp.slotOff + 2 * u + 1) st.2.2 =
        truncSeries K ((units[k]'hk)⁻¹).val) :
    let res := evalNodeBasesFn ((inp, []), st)
    res.1.2.length = inp.cEList.length ∧
    (∀ pr ∈ res.1.2, ValidElem (M₀, fRem) pr.1 ∧ ValidElem (M₀, fRem) pr.2) ∧
    (∀ (b : ℕ), b < inp.cEList.length →
      let V_b : (PowerSeries (AdjoinRoot f₁))ˣ :=
        ((List.zip units inp.expCols).map fun t => t.1 ^ (t.2.getD b 0)).prod
      let cE : ℤ := inp.cEList.getD b 0
      let pr := res.1.2.getD b ([], [])
      evalElem f₁ pr.1 = (PowerSeries.trunc (K + 1) V_b.val).eval lam_u.val * (lam_u ^ cE).val ∧
      evalElem f₁ pr.2 = (PowerSeries.trunc (K + 1) (V_b⁻¹).val).eval lam_u.val * (lam_u ^ (-cE)).val) := by
  subst hf₁
  have h := evalNodeBasesFn_spec hv hm hlam_val hlamInv_val lam_u hlam_eq hlamInv_eq units hlen_u hlen_e hcap_u hunits_mem
  exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- Zip the evaluated `(vPos, vNeg)` pairs from `evalNodeBasesFn` with `univBasisQF dim` to form
`basePairs` for `NodeInputBridge.buildNodeInput` and `SphereRecovery.sphereGroup_nodeValues_eq_sum_validTaus`! -/
def zipNodeBasePairs (dim : ℕ) (pairs : List (RingElem × RingElem)) :
    List (List ℕ × List ℕ × QuadFormData) :=
  List.zipWith (fun pr q => (pr.1, pr.2, q)) pairs (univBasisQF dim)

set_option maxHeartbeats 800000 in
/-- **End-to-End Stage B → `SphereRecovery` Bridge (`evalNodeBasesFn_matches_sphereGroup_nodeValues`)**:
On any group `G` and lifted unit node `lam_r`, zipping the output of `evalNodeBasesFn` with
`univBasisQF G.dim` satisfies EVERY hypothesis of `SphereRecovery.sphereGroup_nodeValues_eq_sum_validTaus`,
so summing `nodeTargetRem (buildNodeInput ...)` over `τ ∈ G.validTaus` equals
`(shiftedGroupPoly ...).eval lam_r.val` **IDENTICALLY** in `LiftedRing p e_w (fLiftPoly (p^(e_w+1)) fRem)`! -/
theorem evalNodeBasesFn_matches_sphereGroup_nodeValues
    {p m e_w s B Mlen : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    {fRem : List ℕ} (hf_len : fRem.length = m) (hf_lt : ∀ x ∈ fRem, x < p ^ (e_w + 1))
    (G : GroupSpec) (hg : 1 ≤ G.g) (hK : 0 < G.K_deg)
    (ordVecs : Fin G.h₀ → Fin s → AffForm)
    (quotVecs : Fin G.σ.length → ℕ × (Fin s → AffForm))
    (g_u lam_u : (PowerSeries (LiftedRing p e_w (fLiftPoly (p ^ (e_w + 1)) fRem)))ˣ)
    (U_u Ax_u bx_u : Fin s → (PowerSeries (LiftedRing p e_w (fLiftPoly (p ^ (e_w + 1)) fRem)))ˣ)
    (Ay_u by_u : Fin s → Fin s → (PowerSeries (LiftedRing p e_w (fLiftPoly (p ^ (e_w + 1)) fRem)))ˣ)
    (lam_r : (LiftedRing p e_w (fLiftPoly (p ^ (e_w + 1)) fRem))ˣ)
    {constPoly : List ℕ} (hc_len : constPoly.length ≤ m) (hc_lt : ∀ c ∈ constPoly, c < p ^ (e_w + 1))
    (hc_one : AdjoinRoot.mk (fLiftPoly (p ^ (e_w + 1)) fRem) (listToPolyZMod (p ^ (e_w + 1)) constPoly) = 1)
    {lamElem lamInvElem : RingElem}
    (hlam_val : ValidElem (p ^ (e_w + 1), fRem) lamElem)
    (hlamInv_val : ValidElem (p ^ (e_w + 1), fRem) lamInvElem)
    (hlam_eq : evalElem (fLiftPoly (p ^ (e_w + 1)) fRem) lamElem = lam_r.val)
    (hlamInv_eq : evalElem (fLiftPoly (p ^ (e_w + 1)) fRem) lamInvElem = (lam_r⁻¹).val)
    {st : MemState} (hv : ValidMemState (p ^ (e_w + 1), fRem) (G.K_deg + 1) B Mlen st)
    (hcap_s : ∀ u < groupUnitCount s,
      (guNeg s u + 1) * (G.K_deg + 1) ≤ Mlen ∧ (guNeg s u + 1) * (G.K_deg + 1) ≤ ctrlMemCap st.1)
    (hunits_mem :
      let Xr_u : Fin s → (PowerSeries (LiftedRing p e_w (fLiftPoly (p ^ (e_w + 1)) fRem)))ˣ :=
        fun i => bx_u i * (Ax_u i)⁻¹
      let Yr_u : Fin s → Fin s → (PowerSeries (LiftedRing p e_w (fLiftPoly (p ^ (e_w + 1)) fRem)))ˣ :=
        fun i j => by_u i j * (Ay_u i j)⁻¹
      let uList := groupUnitList g_u lam_u U_u Xr_u Yr_u
      ∀ (k : ℕ) (hk : k < uList.length),
        let u := (groupUnitSlotList s).getD k 0
        memSeriesTruncF (p ^ (e_w + 1)) fRem (fLiftPoly (p ^ (e_w + 1)) fRem) G.K_deg (guPos s u) st.2.2 =
          truncSeries G.K_deg (uList[k]'hk).val ∧
        memSeriesTruncF (p ^ (e_w + 1)) fRem (fLiftPoly (p ^ (e_w + 1)) fRem) G.K_deg (guNeg s u) st.2.2 =
          truncSeries G.K_deg ((uList[k]'hk)⁻¹).val) :
    let M₀ := p ^ (e_w + 1)
    let fLift := fLiftPoly M₀ fRem
    let toR (cs : List ℕ) : LiftedRing p e_w fLift := AdjoinRoot.mk fLift (listToPolyZMod M₀ cs)
    let inp : NodeEvalInput :=
      { slotOff := branchWorkSlots s
        lam := lamElem
        lamInv := lamInvElem
        unitSlots := groupUnitSlotList s
        expCols := (groupUnitExpQFs G ordVecs quotVecs).map (quadBasisCoeffs G.dim)
        cEList := quadBasisCoeffs G.dim (groupTExpQF G) }
    let basePairs := zipNodeBasePairs G.dim (evalNodeBasesFn ((inp, []), st)).1.2
    let V_b := groupBasisUnits G ordVecs quotVecs g_u lam_u U_u Ax_u bx_u Ay_u by_u
    let U_p : Fin (univBasisQF G.dim).length → (LiftedRing p e_w fLift)[X] :=
      fun r => PowerSeries.trunc (G.K_deg + 1) (V_b r).val
    let U'_p : Fin (univBasisQF G.dim).length → (LiftedRing p e_w fLift)[X] :=
      fun r => PowerSeries.trunc (G.K_deg + 1) ((V_b r)⁻¹).val
    let J₀ : ℕ := (max (G.boundC M₀) 1) ^ 2 + 1
    (∑ τ ∈ G.validTaus, toR (nodeTargetRem (buildNodeInput G p e_w m fRem constPoly basePairs τ))) =
      (shiftedGroupPoly (groupActiveDom G M₀) U_p U'_p J₀
        (groupSignedWeight G M₀)
        (fun z => ((groupTExpQF G).evalZ G.dim z).toNat)
        (fun z r => ((univBasisQF G.dim)[r.val]'r.isLt).evalZ G.dim z)).eval lam_r.val := by
  intro M₀ fLift toR inp basePairs V_b U_p U'_p J₀
  let Xr_u : Fin s → (PowerSeries (LiftedRing p e_w fLift))ˣ := fun i => bx_u i * (Ax_u i)⁻¹
  let Yr_u : Fin s → Fin s → (PowerSeries (LiftedRing p e_w fLift))ˣ := fun i j => by_u i j * (Ay_u i j)⁻¹
  let uList := groupUnitList g_u lam_u U_u Xr_u Yr_u
  obtain ⟨hp_len_cE, hp_val, hp_eval⟩ :=
    evalNodeBasesFn_spec_of_eq (inp := inp) (fLiftPoly_eq_ctxPoly M₀ fRem) hv (by omega)
      hlam_val hlamInv_val lam_r hlam_eq hlamInv_eq uList
      (by dsimp only [inp, uList]; rw [groupUnitList_length, groupUnitSlotList_length])
      (by dsimp only [inp, uList]; rw [List.length_map, groupUnitExpQFs_length, groupUnitList_length])
      (fun k hk => by
        have hu_lt : inp.unitSlots.getD k 0 < groupUnitCount s := by
          dsimp only [inp] at hk ⊢
          rw [List.getD_eq_getElem _ _ hk]
          exact groupUnitSlotList_lt s _ (List.getElem_mem hk)
        have hc := hcap_s _ hu_lt
        simpa only [inp, guNeg, show branchWorkSlots s + 2 * ((groupUnitSlotList s).getD k 0) + 1 + 1 =
          branchWorkSlots s + 2 * ((groupUnitSlotList s).getD k 0) + 2 by omega] using hc)
      hunits_mem
  have hp_len : (evalNodeBasesFn ((inp, []), st)).1.2.length = (univBasisQF G.dim).length :=
    hp_len_cE.trans (quadBasisCoeffs_length G.dim (groupTExpQF G))
  have hbp1 : ∀ bp ∈ basePairs, bp.1.length ≤ m ∧ bp.2.1.length ≤ m := by
    intro bp hbp
    unfold basePairs zipNodeBasePairs at hbp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hbp
    simp only [List.length_zipWith, hp_len, min_self] at hi
    rw [List.getElem_zipWith]
    have hmem := hp_val ((evalNodeBasesFn ((inp, []), st)).1.2[i]'(by omega)) (List.getElem_mem (by omega))
    exact ⟨le_of_eq (hmem.1.1.trans hf_len), le_of_eq (hmem.2.1.trans hf_len)⟩
  have hbp2 : ∀ bp ∈ basePairs,
      (∀ c ∈ bp.1, c < p ^ (e_w + 1)) ∧ (∀ c ∈ bp.2.1, c < p ^ (e_w + 1)) := by
    intro bp hbp
    unfold basePairs zipNodeBasePairs at hbp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hbp
    simp only [List.length_zipWith, hp_len, min_self] at hi
    rw [List.getElem_zipWith]
    have hmem := hp_val ((evalNodeBasesFn ((inp, []), st)).1.2[i]'(by omega)) (List.getElem_mem (by omega))
    exact ⟨hmem.1.2, hmem.2.2⟩
  have hbp3 : basePairs.length = (univBasisQF G.dim).length := by
    unfold basePairs zipNodeBasePairs; simp [hp_len]
  have hbp4 : ∀ r : Fin (univBasisQF G.dim).length,
      let fLift' := fLiftPoly (p ^ (e_w + 1)) fRem
      let toR' (cs : List ℕ) : LiftedRing p e_w fLift' := AdjoinRoot.mk fLift' (listToPolyZMod (p ^ (e_w + 1)) cs)
      let V_b' := groupBasisUnits G ordVecs quotVecs g_u lam_u U_u Ax_u bx_u Ay_u by_u
      let U_p' : (LiftedRing p e_w fLift')[X] := PowerSeries.trunc (G.K_deg + 1) (V_b' r).val
      let U'_p' : (LiftedRing p e_w fLift')[X] := PowerSeries.trunc (G.K_deg + 1) ((V_b' r)⁻¹).val
      let cE : ℤ := (quadBasisCoeffs G.dim (groupTExpQF G)).getD r.val 0
      let bp := basePairs[r.val]'(by omega)
      bp.2.2 = (univBasisQF G.dim)[r.val]'r.isLt ∧
      toR' bp.1 = U_p'.eval lam_r.val * (lam_r ^ cE : (LiftedRing p e_w fLift')ˣ).val ∧
      toR' bp.2.1 = U'_p'.eval lam_r.val * (lam_r ^ (-cE) : (LiftedRing p e_w fLift')ˣ).val := by
    intro r
    have hr_cE : r.val < inp.cEList.length := by
      dsimp only [inp]; rw [quadBasisCoeffs_length]; exact r.isLt
    have hr := hp_eval r.val hr_cE
    have hV_eq : ((List.zip uList inp.expCols).map fun t => t.1 ^ t.2.getD r.val 0).prod = V_b r := by
      dsimp only [inp, V_b, groupBasisUnits, uList, Xr_u, Yr_u]
      rw [List.zip_map_right, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun _ _ => rfl)
    rw [hV_eq] at hr
    have hget : basePairs[r.val]'(by omega) =
        (((evalNodeBasesFn ((inp, []), st)).1.2[r.val]'(by omega)).1,
         ((evalNodeBasesFn ((inp, []), st)).1.2[r.val]'(by omega)).2,
         (univBasisQF G.dim)[r.val]'r.isLt) := by
      unfold basePairs zipNodeBasePairs; rw [List.getElem_zipWith]
    have hgetD : (evalNodeBasesFn ((inp, []), st)).1.2.getD r.val ([], []) =
        (evalNodeBasesFn ((inp, []), st)).1.2[r.val]'(by omega) :=
      List.getD_eq_getElem _ _ (by omega)
    rw [hgetD] at hr
    dsimp only
    rw [hget]
    exact ⟨rfl, by rw [← evalElem_fLiftPoly_eq_toR]; exact hr.1,
      by rw [← evalElem_fLiftPoly_eq_toR]; exact hr.2⟩
  exact sphereGroup_nodeValues_eq_sum_validTaus hp hm hf_len hf_lt G hg hK ordVecs quotVecs
    g_u lam_u U_u Ax_u bx_u Ay_u by_u lam_r hc_len hc_lt hc_one basePairs hbp1 hbp2 hbp3 hbp4

end StageB2

end Sqrt12.OuterNodeEvalVM
