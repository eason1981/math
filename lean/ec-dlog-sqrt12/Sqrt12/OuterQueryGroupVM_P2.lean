import Sqrt12.OuterQueryGroupVM1
import Mathlib.Tactic

namespace Sqrt12.OuterQueryGroupVM

open Finset BigOperators Polynomial PowerSeries
open ECSolve ECSolve.Primary ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT ECSolve.TraceCRT.BinaryPT.StackVM
open ECSolve.TraceCRT.BinaryPT.SingleTape
open ECIdentity ECIdentity.Rate ECIdentity.Uniqueness
open SqrtTwelveRate
open Sqrt12.TwoZoneTape Sqrt12.TwoZoneDSL Sqrt12.PTKit Sqrt12.ParamsPT Sqrt12.SeriesOps
open Sqrt12.PadicLift Sqrt12.TateSphereBridge Sqrt12.NodeTypes Sqrt12.QuadFormBuild Sqrt12.GroupLayout Sqrt12.NodeInputBridge
open Sqrt12.SphereGroupExp Sqrt12.SphereRecovery
open Sqrt12.ArrayScanVM Sqrt12.OuterArrayVM Sqrt12.DenomMemoVM
open Sqrt12.OuterParams Sqrt12.OuterBudgets Sqrt12.OuterGroupPT Sqrt12.OuterNodeBuildPT Sqrt12.OuterFieldBridge
open Sqrt12.OuterVMKit Sqrt12.OuterBranchVM1 Sqrt12.OuterBranchVM2
open Sqrt12.OuterNodeEvalVM Sqrt12.OuterQueryHelpers Sqrt12.InnerMachine

section GroupPhase4

/-! ### Phase 4 Budget Constants & Spec Wrappers -/

private noncomputable def p4_k_nc : ℕ := Classical.choose (Classical.choose_spec (P_spaceRuns_tight P_nodeLoopCond))
private noncomputable def p4_k_pe : ℕ := Classical.choose (Classical.choose_spec (P_spaceRuns_tight P_nodePrepEval))
private noncomputable def p4_k_pm : ℕ := Classical.choose (Classical.choose_spec (P_spaceRuns_tight P_nodePrepMask))
private noncomputable def p4_k_pw : ℕ := Classical.choose (Classical.choose_spec (P_spaceRuns_tight P_nodePrepWrite))
private noncomputable def p4_k_awr : ℕ := Classical.choose (Classical.choose_spec (P_spaceRuns_tight P_nodeAfterWrite))
private noncomputable def p4_C_ev : ℕ := Classical.choose (Classical.choose_spec evalNodeBasesFn_realizes)
private noncomputable def p4_k_ev : ℕ := Classical.choose (Classical.choose_spec (Classical.choose_spec evalNodeBasesFn_realizes))
private noncomputable def p4_k_mk : ℕ := Classical.choose maskLoopProg_spec
private noncomputable def p4_C_w1 : ℕ := Classical.choose (Classical.choose_spec (Realizes.runScan 11 0 2 0))
private noncomputable def p4_k_w1 : ℕ := Classical.choose (Classical.choose_spec (Classical.choose_spec (Realizes.runScan 11 0 2 0)))
private noncomputable def p4_C_w2 : ℕ := Classical.choose (Classical.choose_spec (Realizes.runScan 11 1 2 1))
private noncomputable def p4_k_w2 : ℕ := Classical.choose (Classical.choose_spec (Classical.choose_spec (Realizes.runScan 11 1 2 1)))

private lemma p4_P_spec {I : Type} {X : I → Tree} {A : I → Type} [∀ i, Pack (A i)]
    {f : ∀ i, A i} (h : P X f) (k : ℕ)
    (hk : k = Classical.choose (Classical.choose_spec (P_spaceRuns_tight h))) :
    ∀ i, ∀ s u : Word,
      SpaceRuns (Classical.choose (P_spaceRuns_tight h))
        (io ((X i).bits ++ s) u) (io ((encode (f i)).bits ++ s) u)
        (((X i).width + 2) ^ k)
        (max (2 * (X i).width + s.length) u.length + 2 * ((X i).width + 2) ^ k) := by
  subst hk; exact Classical.choose_spec (Classical.choose_spec (P_spaceRuns_tight h))

private lemma p4_NodeMem_spec {α : Type} [Pack α] {F : α × MemState → α × MemState}
    (h : NodeMemRealizes F) (C k : ℕ)
    (hC : C = Classical.choose (Classical.choose_spec h))
    (hk : k = Classical.choose (Classical.choose_spec (Classical.choose_spec h))) :
    ∀ (ctx : RingCtx) (L B Mlen Wx : ℕ) (x : α) (st : MemState) (s u : Word),
      ValidMemState ctx L B Mlen st →
      (encode x).width ≤ Wx →
      let res := F (x, st)
      SpaceRuns (Classical.choose h)
        (smallMemStore x st s u)
        (smallMemStore res.1 res.2 s u)
        (C * (Mlen + L + 1) * (L + 1) ^ 2 * (D_unit ctx B + Wx + 2) ^ k)
        (arrayWidthBound ctx L + memWidthBound ctx Mlen + s.length + u.length +
          C * (D_unit ctx B + Wx + 2) ^ k) := by
  subst hC; subst hk; exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))

private lemma p4_Realizes_spec {F : Ctrl × List Row → Ctrl × List Row} {deg : ℕ}
    (h : Realizes F deg) (C k : ℕ)
    (hC : C = Classical.choose (Classical.choose_spec h))
    (hk : k = Classical.choose (Classical.choose_spec (Classical.choose_spec h))) :
    AoSRuns (Classical.choose h) F
      (fun ctx L B => C * (L + 1) ^ deg * (D_unit ctx B) ^ k)
      (fun ctx _ B => C * (D_unit ctx B) ^ k) := by
  subst hC; subst hk; exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))

private def p4_hM_nc := p4_P_spec P_nodeLoopCond p4_k_nc rfl
private def p4_hM_pe := p4_P_spec P_nodePrepEval p4_k_pe rfl
private def p4_hM_pm := p4_P_spec P_nodePrepMask p4_k_pm rfl
private def p4_hM_pw := p4_P_spec P_nodePrepWrite p4_k_pw rfl
private def p4_hM_awr := p4_P_spec P_nodeAfterWrite p4_k_awr rfl
private def p4_hM_ev := p4_NodeMem_spec evalNodeBasesFn_realizes p4_C_ev p4_k_ev rfl rfl
private def p4_hM_w1 := p4_Realizes_spec (Realizes.runScan 11 0 2 0) p4_C_w1 p4_k_w1 rfl rfl
private def p4_hM_w2 := p4_Realizes_spec (Realizes.runScan 11 1 2 1) p4_C_w2 p4_k_w2 rfl rfl

private lemma p4_hM_mk :
    ∀ (c : MaskCtx) (_ : c.Ok) (s u : Word) (W_node L_node S0_node : ℕ),
      (∀ mask < 2 ^ c.gd.σCodes.length, tauMaskValidCodes c.gd.σCodes mask = true →
        let inp := buildNodeInput c.gd.toSpec c.p c.e_w c.m c.fRem c.constPoly c.basePairs
          (decodeTauMask c.gd.toSpec.σ.length mask)
        (encode inp).width ≤ W_node ∧ innerTime inp ≤ L_node ∧ innerSpace inp ≤ S0_node) →
      let M₀ := c.p ^ (c.e_w + 1)
      let W_base := (encode c).width + c.m * (M₀.size + 2) + W_node + 4
      maskLoopProg.Runs
        (max s.length u.length + (W_base + 2) ^ p4_k_mk)
        L_node
        (max S0_node (2 * W_base))
        (io ((encode c).bits ++ s) u) (io [] [])
        (io ((encode (maskLoopFn c)).bits ++ s) u) (io [] [])
        ((2 ^ c.gd.σCodes.length + 1) * (W_base + 2) ^ p4_k_mk)
        (2 ^ c.gd.σCodes.length) :=
  Classical.choose_spec maskLoopProg_spec

attribute [irreducible] p4_k_nc p4_k_pe p4_k_pm p4_k_pw p4_k_awr
  p4_C_ev p4_k_ev p4_k_mk p4_C_w1 p4_k_w1 p4_C_w2 p4_k_w2

private noncomputable def p4_kPT : ℕ := p4_k_nc + p4_k_pe + p4_k_pm + p4_k_pw + p4_k_awr
private noncomputable def p4_kVM : ℕ := p4_k_ev + p4_k_mk + p4_k_w1 + p4_k_w2
private noncomputable def p4_kMax : ℕ := p4_kPT + p4_kVM + 2
private noncomputable def p4_Csum : ℕ := p4_C_ev + p4_C_w1 + p4_C_w2 + 500
private noncomputable def p4_kOut : ℕ := 4 * p4_kMax + 20
private noncomputable def p4_COut : ℕ := 1000 * p4_Csum * 4 ^ (p4_kMax + 4)
/-- `p4_COut` with `p4_Csum` abstracted. Proofs unfold `p4_COut` only through this definition
(`p4_COut = p4_COut_fn p4_Csum` by one unfolding on each side, then `p4_COut_fn c` with `c` a
variable): comparing `p4_COut` with its body directly makes the kernel evaluate `1000 * p4_Csum`
by unary recursion. -/
private noncomputable def p4_COut_fn (c : ℕ) : ℕ := 1000 * c * 4 ^ (p4_kMax + 4)

/-! ### Pure Arithmetic Helpers -/

private lemma p4_pow_le_4P {W_base v e : ℕ} (hWb_ge4 : 4 ≤ W_base) (hv_le : v ≤ 20 * W_base)
    (he_le : e ≤ p4_kMax + 2) :
    (v + 2) ^ e ≤ 4 ^ (p4_kMax + 4) * (W_base + 2) ^ p4_kOut := by
  have hW2_ge6 : 6 ≤ W_base + 2 := by omega
  have h1 : v + 2 ≤ 20 * (W_base + 2) := by omega
  have h2 : 20 ≤ (W_base + 2) ^ 2 := by nlinarith only [hW2_ge6]
  calc (v + 2) ^ e ≤ (20 * (W_base + 2)) ^ e := Nat.pow_le_pow_left h1 e
    _ ≤ ((W_base + 2) ^ 2 * (W_base + 2)) ^ e :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h2) e
    _ = ((W_base + 2) ^ 3) ^ e := by rw [← pow_succ]
    _ = (W_base + 2) ^ (3 * e) := (pow_mul _ _ _).symm
    _ ≤ (W_base + 2) ^ p4_kOut := Nat.pow_le_pow_right (by omega) (by dsimp only [p4_kOut]; omega)
    _ ≤ 4 ^ (p4_kMax + 4) * (W_base + 2) ^ p4_kOut :=
        Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by decide))

private lemma p4_W2_le_4P {W_base : ℕ} (hWb_ge4 : 4 ≤ W_base) :
    200 * W_base + 200 ≤ 4 ^ (p4_kMax + 4) * (W_base + 2) ^ p4_kOut := by
  have hP_pos : 1 ≤ (W_base + 2) ^ p4_kOut := Nat.one_le_pow _ _ (by omega)
  have hW_le_P : W_base ≤ (W_base + 2) ^ p4_kOut :=
    (Nat.le_add_right W_base 2).trans (Nat.le_self_pow (by dsimp only [p4_kOut]; omega) _)
  have h4 : 256 ≤ 4 ^ (p4_kMax + 4) :=
    (by decide : 256 ≤ 4 ^ 4).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hmul : 256 * (W_base + 2) ^ p4_kOut ≤ 4 ^ (p4_kMax + 4) * (W_base + 2) ^ p4_kOut :=
    Nat.mul_le_mul_right _ h4
  omega

private lemma p4_Csum_le_COut4 {W_base : ℕ} (hWb_ge4 : 4 ≤ W_base) :
    50 * (p4_Csum * (4 ^ (p4_kMax + 4) * (W_base + 2) ^ p4_kOut)) + 4 ≤
      p4_COut * (W_base + 2) ^ p4_kOut := by
  have hW2 := p4_W2_le_4P hWb_ge4
  have hCO : p4_COut = p4_COut_fn p4_Csum := rfl
  have hfn : ∀ c, p4_COut_fn c = 1000 * c * 4 ^ (p4_kMax + 4) := fun _ => rfl
  have hCs : 500 ≤ p4_Csum := by dsimp only [p4_Csum]; omega
  rw [hCO, hfn]
  clear hCO hfn
  -- From here on every closed `p4_*` term is a variable, so the kernel never evaluates one.
  generalize (W_base + 2) ^ p4_kOut = P at *
  generalize 4 ^ (p4_kMax + 4) = Q at *
  generalize p4_Csum = Cs at *
  have h1 : Q * P ≤ Cs * (Q * P) := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : 1000 * Cs * Q * P = 1000 * (Cs * (Q * P)) := by ring
  rw [h2]
  omega

private lemma p4_S4_max {A K S a b c : ℕ} (hC : A + 50 * K + 4 ≤ S)
    (ha : a ≤ A + 25 * K) (hb : b ≤ A + 25 * K) (hc : c ≤ 25 * K) :
    max a b + c ≤ S - 4 := by
  apply Nat.le_sub_of_add_le
  rcases le_total a b with h | h <;> simp only [max_eq_right, max_eq_left, h] <;> omega

private lemma p4_S4_max2 {A K S a b c d : ℕ} (hC : A + 50 * K + 4 ≤ S)
    (ha : a ≤ A + 25 * K) (hb : b ≤ A + 25 * K) (hc : c + d ≤ 25 * K) :
    max a b + c + d ≤ S - 4 := by
  apply Nat.le_sub_of_add_le
  rcases le_total a b with h | h <;> simp only [max_eq_right, max_eq_left, h] <;> omega

private lemma p4_S4_max3 {A K S a b c d e : ℕ} (hC : A + 50 * K + 4 ≤ S)
    (ha : a ≤ A + 25 * K) (hb : b ≤ A + 25 * K) (hc : c + d + e ≤ 25 * K) :
    max a b + c + d + e ≤ S - 4 := by
  apply Nat.le_sub_of_add_le
  rcases le_total a b with h | h <;> simp only [max_eq_right, max_eq_left, h] <;> omega

private lemma p4_S4_max0 {A K S a b : ℕ} (hC : A + 50 * K + 4 ≤ S)
    (ha : a ≤ A + 25 * K) (hb : b ≤ A + 25 * K) :
    max a b ≤ S - 4 := by
  apply Nat.le_sub_of_add_le
  rcases le_total a b with h | h <;> simp only [max_eq_right, max_eq_left, h] <;> omega

private lemma p4_S4_lin {A K S x : ℕ} (hC : A + 50 * K + 4 ≤ S) (hx : x ≤ A + 50 * K) :
    x ≤ S - 4 := by
  apply Nat.le_sub_of_add_le; omega

/-! ### Domain Validity & Width Helpers -/

private lemma p4_list_len_le_width {α : Type} [Pack α] (l : List α) : l.length ≤ (encode l).width := by
  induction l with
  | nil => simp [encode]
  | cons a t ih =>
    have h : (encode (a :: t)).width = (encode a).width + (encode t).width + 1 := rfl
    simp only [List.length_cons]; omega

private lemma p4_dunit_bounds (grc : GroupRunCtx) (B_tot : ℕ) :
    D_unit (grc.p, grc.fRem) B_tot ≤
      D_unit (grc.p ^ (grc.e_w + 1), grc.fRem) (max B_tot (max grc.N (max grc.p (grc.p ^ grc.e_w)))) ∧
    D_unit (grc.p ^ (grc.e_w + 1), grc.fRem) (max grc.N (max grc.p (grc.p ^ grc.e_w))) ≤
      D_unit (grc.p ^ (grc.e_w + 1), grc.fRem) (max B_tot (max grc.N (max grc.p (grc.p ^ grc.e_w)))) ∧
    D_unit (grc.p ^ (grc.e_w + 1), grc.fRem) B_tot ≤
      D_unit (grc.p ^ (grc.e_w + 1), grc.fRem) (max B_tot (max grc.N (max grc.p (grc.p ^ grc.e_w)))) := by
  let ctx_p : RingCtx := (grc.p, grc.fRem)
  let ctx_w : RingCtx := (grc.p ^ (grc.e_w + 1), grc.fRem)
  let B_nd := max grc.N (max grc.p (grc.p ^ grc.e_w))
  let B_all := max B_tot B_nd
  have hp_le_M0 : grc.p ≤ ctx_w.1 := Nat.le_self_pow (Nat.succ_ne_zero _) grc.p
  have h1 : D_unit ctx_p B_tot ≤ D_unit ctx_w B_all := by
    have hszp : grc.p.size ≤ ctx_w.1.size := Nat.size_le_size hp_le_M0
    have he : elemWidthBound ctx_p ≤ elemWidthBound ctx_w := by
      unfold elemWidthBound
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by change grc.p.size + 2 ≤ ctx_w.1.size + 2; omega)) 1
    have hr : rowWidthBound ctx_p ≤ rowWidthBound ctx_w := by unfold rowWidthBound numSlots; omega
    have hc : ctrlWidthBound ctx_p B_tot ≤ ctrlWidthBound ctx_w B_all := by
      unfold ctrlWidthBound ctxWidthBound numIRegs numSRegs
      have hs1 : B_tot.size ≤ B_all.size := Nat.size_le_size (le_max_left B_tot B_nd)
      have hmul : ctx_p.2.length * (ctx_p.1.size + 1) ≤ ctx_w.2.length * (ctx_w.1.size + 1) :=
        Nat.mul_le_mul_left ctx_p.2.length (by change grc.p.size + 1 ≤ ctx_w.1.size + 1; omega)
      have hsz' : ctx_p.1.size ≤ ctx_w.1.size := hszp
      omega
    unfold D_unit; omega
  have h2 : D_unit ctx_w B_nd ≤ D_unit ctx_w B_all := by
    have hc : ctrlWidthBound ctx_w B_nd ≤ ctrlWidthBound ctx_w B_all := by
      unfold ctrlWidthBound numIRegs
      have : B_nd.size ≤ B_all.size := Nat.size_le_size (le_max_right B_tot B_nd); omega
    unfold D_unit; omega
  have h3 : D_unit ctx_w B_tot ≤ D_unit ctx_w B_all := by
    have hc : ctrlWidthBound ctx_w B_tot ≤ ctrlWidthBound ctx_w B_all := by
      unfold ctrlWidthBound numIRegs
      have : B_tot.size ≤ B_all.size := Nat.size_le_size (le_max_left B_tot B_nd); omega
    unfold D_unit; omega
  exact ⟨h1, h2, h3⟩

private lemma p4_validElem_maskLoopFn (mc : MaskCtx)
    (hm0 : 0 < mc.p ^ (mc.e_w + 1)) (hm_eq : mc.m = mc.fRem.length) :
    ValidElem (mc.p ^ (mc.e_w + 1), mc.fRem) (maskLoopFn mc) := by
  have h1st : ∀ j, (maskStepFn^[j] (mc, (0, rZero mc.m))).1 = mc := by
    intro j; induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply']; exact ih
  have hstep : ∀ k, ValidElem (mc.p ^ (mc.e_w + 1), mc.fRem) ((maskStepFn^[k] (mc, (0, rZero mc.m))).2.2) := by
    intro k; induction k with
    | zero =>
      simp only [Function.iterate_zero_apply]
      rw [hm_eq]; exact rZero_valid hm0
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      dsimp only [maskStepFn]; rw [h1st k]
      split_ifs
      · exact rAdd_valid hm0 ih.1
      · exact ih
  exact hstep _

private lemma ndAt_inv (grc : GroupRunCtx) (hok : grc.Ok)
    (B_tot Mlen_br : ℕ) (c_node0 : Ctrl) (rs_node0 : List Row) (st_b1 : MemState)
    (hM0_pos : 0 < grc.p ^ (grc.e_w + 1))
    (hv_nd0 : ValidState (grc.p ^ (grc.e_w + 1), grc.fRem) grc.N
      (max grc.N (max grc.p (grc.p ^ grc.e_w))) c_node0 rs_node0)
    (hv_b1 : ValidMemState (grc.p ^ (grc.e_w + 1), grc.fRem) (grc.K_deg + 1) B_tot Mlen_br st_b1) :
    ∀ r ≤ grc.N,
      ((nodeEvalWriteStepFn grc)^[r] (0, (c_node0, rs_node0), st_b1)).1 = r ∧
      ValidState (grc.p ^ (grc.e_w + 1), grc.fRem) grc.N
        (max grc.N (max grc.p (grc.p ^ grc.e_w)))
        ((nodeEvalWriteStepFn grc)^[r] (0, (c_node0, rs_node0), st_b1)).2.1.1
        ((nodeEvalWriteStepFn grc)^[r] (0, (c_node0, rs_node0), st_b1)).2.1.2 ∧
      ValidMemState (grc.p ^ (grc.e_w + 1), grc.fRem) (grc.K_deg + 1) B_tot Mlen_br
        ((nodeEvalWriteStepFn grc)^[r] (0, (c_node0, rs_node0), st_b1)).2.2 := by
  let ndAt : ℕ → ℕ × (Ctrl × List Row) × MemState := fun r =>
    (nodeEvalWriteStepFn grc)^[r] (0, (c_node0, rs_node0), st_b1)
  have hp_pos : 0 < grc.p := by have := hok.1; omega
  change ∀ r ≤ grc.N, (ndAt r).1 = r ∧
    ValidState (grc.p ^ (grc.e_w + 1), grc.fRem) grc.N
      (max grc.N (max grc.p (grc.p ^ grc.e_w))) (ndAt r).2.1.1 (ndAt r).2.1.2 ∧
    ValidMemState (grc.p ^ (grc.e_w + 1), grc.fRem) (grc.K_deg + 1) B_tot Mlen_br (ndAt r).2.2
  intro r hr; induction r with
  | zero => exact ⟨rfl, hv_nd0, hv_b1⟩
  | succ r ih =>
    obtain ⟨hr1, hv_ndr, hv_wkr⟩ := ih (by omega)
    have hstep_eq : ndAt (r + 1) = nodeEvalWriteStepFn grc (ndAt r) :=
      Function.iterate_succ_apply' _ _ _
    rw [hstep_eq]; unfold nodeEvalWriteStepFn; rw [hr1]
    dsimp only
    have hev := evalNodeBasesFn_valid (inp := mkGroupNodeEvalInput grc r) hv_wkr
    have hlam_v : ValidElem (grc.p ^ (grc.e_w + 1), grc.fRem) (mkGroupNodeEvalInput grc r).lam :=
      ⟨by change (nodeDigits grc.p grc.m r).length = grc.fRem.length
          rw [nodeDigits_length]; exact hok.2.2.2.2.2.1.symm,
       fun x hx => nodeDigits_lt_pow hp_pos x hx⟩
    have hval_v : ValidElem (grc.p ^ (grc.e_w + 1), grc.fRem) (maskLoopFn (mkGroupMaskCtx grc
        (evalNodeBasesFn ((mkGroupNodeEvalInput grc r, []), (ndAt r).2.2)).1.2)) :=
      p4_validElem_maskLoopFn _ hM0_pos hok.2.2.2.2.2.1.symm
    have hwr := nodeRowWrite_valid hv_ndr (le_trans (Nat.le_of_lt hr) (le_max_left _ _)) hlam_v hval_v
    exact ⟨rfl, hwr.2.2, hev.2.2.2⟩

private lemma p4_width_zipWith_quad (ps : List (RingElem × RingElem)) (qs : List QuadFormData) :
    (encode (List.zipWith (fun pr q => (pr.1, pr.2, q)) ps qs)).width ≤
      (encode ps).width + (encode qs).width + 2 * ps.length + 1 := by
  induction ps generalizing qs with
  | nil => simp [encode, listCode]; omega
  | cons pr rest ih =>
    cases qs with
    | nil => simp [encode, listCode]; omega
    | cons q qrest =>
      have h1 : (encode ((pr.1, pr.2, q) :: List.zipWith (fun pr q => (pr.1, pr.2, q)) rest qrest)).width =
          ((encode pr.1).width + ((encode pr.2).width + (encode q).width + 1) + 1) +
          (encode (List.zipWith (fun pr q => (pr.1, pr.2, q)) rest qrest)).width + 1 := rfl
      have h2 : (encode (pr :: rest)).width =
          ((encode pr.1).width + (encode pr.2).width + 1) + (encode rest).width + 1 := rfl
      have h3 : (encode (q :: qrest)).width = (encode q).width + (encode qrest).width + 1 := rfl
      have hih := ih qrest
      simp only [List.zipWith_cons_cons, List.length_cons] at h1 ⊢; omega

private lemma p4_nei_valid_and_width (grc : GroupRunCtx) (hok : grc.Ok)
    (B_tot W_node r : ℕ) (hM0_pos : 0 < grc.p ^ (grc.e_w + 1)) :
    let ctx_w : RingCtx := (grc.p ^ (grc.e_w + 1), grc.fRem)
    let B_all := max B_tot (max grc.N (max grc.p (grc.p ^ grc.e_w)))
    let W_base := (encode grc).width + D_unit ctx_w B_all + W_node + 4
    let nei := mkGroupNodeEvalInput grc r
    ValidElem ctx_w nei.lam ∧ ValidElem ctx_w nei.lamInv ∧
    (encode nei).width ≤ 4 * W_base ∧
    (encode (nei, ([] : List (RingElem × RingElem)))).width ≤ 5 * W_base := by
  intro ctx_w B_all W_base nei
  have hp_pos : 0 < grc.p := by have := hok.1; omega
  have hlam_v : ValidElem ctx_w nei.lam :=
    ⟨by change (nodeDigits grc.p grc.m r).length = grc.fRem.length
        rw [nodeDigits_length]; exact hok.2.2.2.2.2.1.symm,
     fun x hx => nodeDigits_lt_pow hp_pos x hx⟩
  have hlamInv_v : ValidElem ctx_w nei.lamInv := rHenselInv_valid hM0_pos grc.p nei.lam
  have hgrc_enc : (encode grc).width =
      (((encode grc.p).width + (encode grc.e_w).width + 1) + ((encode grc.m).width + (encode grc.fRem).width + 1) + 1) +
      ((((encode grc.s).width + (encode grc.K_deg).width + 1) + ((encode grc.N).width + (encode grc.dInv).width + 1) + 1) +
       (((encode grc.gd).width + (encode grc.gui).width + 1) +
        (((encode grc.unitSlots).width + (encode grc.expCols).width + 1) +
         ((encode grc.cEList).width + ((encode grc.univBasis).width + (encode grc.pad).width + 1) + 1) + 1) + 1) + 1) + 1 := rfl
  have hnei_w : (encode nei).width ≤ 4 * W_base := by
    have hlam_w := width_encode_validElem_le' hlam_v
    have hlinv_w := width_encode_validElem_le' hlamInv_v
    have hel_le := elemWidth_le_dunit ctx_w B_all
    have hoff_w : (encode (branchWorkSlots grc.s)).width ≤ 2 * (encode grc.s).width + 10 := by
      rw [width_encode_nat, width_encode_nat]
      have hs_sz : (branchWorkSlots grc.s).size ≤ 2 * grc.s.size + 6 := by
        unfold branchWorkSlots
        apply Nat.size_le.mpr
        have h1 : grc.s < 2 ^ grc.s.size := Nat.lt_size_self grc.s
        have h2 : grc.s * grc.s < 2 ^ (2 * grc.s.size) := by
          rw [two_mul, pow_add]; exact Nat.mul_lt_mul'' h1 h1
        have h3 : 2 ^ (2 * grc.s.size + 6) = 64 * 2 ^ (2 * grc.s.size) := by rw [pow_add]; ring
        have h4 : 1 ≤ 2 ^ (2 * grc.s.size) := Nat.one_le_pow _ _ (by decide)
        have h5 : 2 ^ grc.s.size ≤ 2 ^ (2 * grc.s.size) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      omega
    have hnei_enc : (encode nei).width =
        ((encode (branchWorkSlots grc.s)).width + ((encode nei.lam).width + (encode nei.lamInv).width + 1) + 1) +
        ((encode grc.unitSlots).width + ((encode grc.expCols).width + (encode grc.cEList).width + 1) + 1) + 1 := rfl
    dsimp only [W_base]; omega
  have hnei_st_w : (encode (nei, ([] : List (RingElem × RingElem)))).width ≤ 5 * W_base := by
    have hnil : (encode ([] : List (RingElem × RingElem))).width = 1 := rfl
    change (encode nei).width + (encode ([] : List (RingElem × RingElem))).width + 1 ≤ 5 * W_base
    rw [hnil]; dsimp only [W_base] at hnei_w ⊢; omega
  exact ⟨hlam_v, hlamInv_v, hnei_w, hnei_st_w⟩

private lemma p4_pairs_mc_width (grc : GroupRunCtx) (hok : grc.Ok)
    (B_tot W_node : ℕ) (hM0_pos : 0 < grc.p ^ (grc.e_w + 1))
    (pairs : List (RingElem × RingElem))
    (hev_len : pairs.length = grc.cEList.length)
    (hev_pr_v : ∀ pr ∈ pairs,
      ValidElem (grc.p ^ (grc.e_w + 1), grc.fRem) pr.1 ∧
      ValidElem (grc.p ^ (grc.e_w + 1), grc.fRem) pr.2) :
    let ctx_w : RingCtx := (grc.p ^ (grc.e_w + 1), grc.fRem)
    let B_all := max B_tot (max grc.N (max grc.p (grc.p ^ grc.e_w)))
    let W_base := (encode grc).width + D_unit ctx_w B_all + W_node + 4
    (encode pairs).width ≤ 2 * W_base * W_base ∧
    (encode (mkGroupMaskCtx grc pairs)).width ≤ 4 * W_base * W_base := by
  intro ctx_w B_all W_base
  change ∀ pr ∈ pairs, ValidElem ctx_w pr.1 ∧ ValidElem ctx_w pr.2 at hev_pr_v
  have hWb_ge4 : 4 ≤ W_base := by dsimp only [W_base]; omega
  have hgrc_le : (encode grc).width ≤ W_base := by dsimp only [W_base]; omega
  have hDu_le : D_unit ctx_w B_all ≤ W_base := by dsimp only [W_base]; omega
  have hgrc_enc : (encode grc).width =
      (((encode grc.p).width + (encode grc.e_w).width + 1) + ((encode grc.m).width + (encode grc.fRem).width + 1) + 1) +
      ((((encode grc.s).width + (encode grc.K_deg).width + 1) + ((encode grc.N).width + (encode grc.dInv).width + 1) + 1) +
       (((encode grc.gd).width + (encode grc.gui).width + 1) +
        (((encode grc.unitSlots).width + (encode grc.expCols).width + 1) +
         ((encode grc.cEList).width + ((encode grc.univBasis).width + (encode grc.pad).width + 1) + 1) + 1) + 1) + 1) + 1 := rfl
  have hpairs_w : (encode pairs).width ≤ 2 * W_base * W_base := by
    have hlen_cE : grc.cEList.length ≤ (encode grc.cEList).width := p4_list_len_le_width grc.cEList
    have h1 := width_encode_list_le pairs (w := 2 * elemWidthBound ctx_w + 1) (fun pr hpr => by
      obtain ⟨h1, h2⟩ := hev_pr_v pr hpr
      have hw1 := width_encode_validElem_le' h1
      have hw2 := width_encode_validElem_le' h2
      change (encode pr.1).width + (encode pr.2).width + 1 ≤ 2 * elemWidthBound ctx_w + 1; omega)
    rw [hev_len] at h1
    have hel_le := elemWidth_le_dunit ctx_w B_all
    have hcE_le : grc.cEList.length + 1 ≤ W_base := by dsimp only [W_base]; omega
    have he2 : 2 * elemWidthBound ctx_w + 1 + 1 ≤ 2 * W_base := by dsimp only [W_base]; omega
    have hprod : (grc.cEList.length + 1) * (2 * elemWidthBound ctx_w + 1 + 1) ≤ W_base * (2 * W_base) :=
      Nat.mul_le_mul hcE_le he2
    nlinarith only [h1, hprod, hWb_ge4]
  have hmc_w : (encode (mkGroupMaskCtx grc pairs)).width ≤ 4 * W_base * W_base := by
    have hbp_w : (encode (mkGroupMaskCtx grc pairs).basePairs).width ≤
        (encode pairs).width + (encode grc.univBasis).width + 2 * pairs.length + 1 :=
      p4_width_zipWith_quad pairs grc.univBasis
    have hc1_v : ValidElem ctx_w (rOne ctx_w.1 grc.m) := by
      rw [← hok.2.2.2.2.2.1]; exact rOne_valid hM0_pos
    have hc1_w := width_encode_validElem_le' hc1_v
    have hel_le := elemWidth_le_dunit ctx_w B_all
    have hmc_enc : (encode (mkGroupMaskCtx grc pairs)).width =
        ((encode grc.gd).width + ((encode grc.p).width + ((encode grc.e_w).width + (encode grc.m).width + 1) + 1) + 1) +
        ((encode grc.fRem).width + ((encode (rOne ctx_w.1 grc.m)).width +
          ((encode (mkGroupMaskCtx grc pairs).basePairs).width + (encode grc.pad).width + 1) + 1) + 1) + 1 := rfl
    have hplen : pairs.length ≤ W_base := by
      rw [hev_len]; have := p4_list_len_le_width grc.cEList; dsimp only [W_base]; omega
    have h4W : 4 * W_base ≤ W_base * W_base := Nat.mul_le_mul_right W_base hWb_ge4
    have h2w : 2 * W_base * W_base = 2 * (W_base * W_base) := mul_assoc _ _ _
    have h4w : 4 * W_base * W_base = 4 * (W_base * W_base) := mul_assoc _ _ _
    rw [h2w] at hpairs_w; rw [h4w]; omega
  exact ⟨hpairs_w, hmc_w⟩

/-! ### Phase 4 Step Lemmas (`nodeCond_step`, `nodeBody_step1..3`, `nodeBody_step`) -/

private lemma nodeCond_step
    (grc : GroupRunCtx) (B_tot Mlen_br W_node s_len r : ℕ)
    (c_tot c_nd c_wk : Ctrl) (rest u : Word)
    (hr : r ≤ grc.N)
    (hct_w : (encode c_tot).width ≤ D_unit (grc.p ^ (grc.e_w + 1), grc.fRem)
      (max B_tot (max grc.N (max grc.p (grc.p ^ grc.e_w)))))
    (hcn_w : (encode c_nd).width ≤ D_unit (grc.p ^ (grc.e_w + 1), grc.fRem)
      (max B_tot (max grc.N (max grc.p (grc.p ^ grc.e_w)))))
    (hcw_w : (encode c_wk).width ≤ D_unit (grc.p ^ (grc.e_w + 1), grc.fRem)
      (max B_tot (max grc.N (max grc.p (grc.p ^ grc.e_w)))))
    (hrest_len : rest.length ≤
      arrayWidthBound (grc.p ^ (grc.e_w + 1), grc.fRem) grc.N +
      arrayWidthBound (grc.p ^ (grc.e_w + 1), grc.fRem) (grc.K_deg + 1) +
      memWidthBound (grc.p ^ (grc.e_w + 1), grc.fRem) Mlen_br +
      arrayWidthBound (grc.p, grc.fRem) (grc.K_deg + 1) + s_len) :
    let ctx_p : RingCtx := (grc.p, grc.fRem)
    let ctx_w : RingCtx := (grc.p ^ (grc.e_w + 1), grc.fRem)
    let L := grc.K_deg + 1
    let N := grc.N
    let B_all := max B_tot (max N (max grc.p (grc.p ^ grc.e_w)))
    let W_base := (encode grc).width + D_unit ctx_w B_all + W_node + 4
    let P_big := (W_base + 2) ^ p4_kOut
    let S_tot := s_len + u.length + arrayWidthBound ctx_p L + memWidthBound ctx_w Mlen_br +
      arrayWidthBound ctx_w L + arrayWidthBound ctx_w N + p4_COut * P_big
    let hdr : NodeLoopHdr := ((grc, c_tot), (r, (c_nd, c_wk)))
    SpaceRuns nodeLoopCondM
      (io ((encode hdr).bits ++ rest) u)
      (io ((Tree.pair (encode (decide (r < N))) (encode hdr)).bits ++ rest) u)
      (4 ^ (p4_kMax + 4) * P_big) (S_tot - 4) := by
  intro ctx_p ctx_w L N B_all W_base P_big S_tot hdr
  change (encode c_tot).width ≤ D_unit ctx_w B_all at hct_w
  change (encode c_nd).width ≤ D_unit ctx_w B_all at hcn_w
  change (encode c_wk).width ≤ D_unit ctx_w B_all at hcw_w
  change rest.length ≤ arrayWidthBound ctx_w N + arrayWidthBound ctx_w L +
    memWidthBound ctx_w Mlen_br + arrayWidthBound ctx_p L + s_len at hrest_len
  have hWb_ge4 : 4 ≤ W_base := by dsimp only [W_base]; omega
  have hN_sz : N.size ≤ D_unit ctx_w B_all := by
    have h1 : N ≤ B_all := (le_max_left _ _).trans (le_max_right _ _)
    have h2 := Nat.size_le_size h1
    unfold D_unit ctrlWidthBound numIRegs; omega
  have hr_sz : r.size ≤ D_unit ctx_w B_all := (Nat.size_le_size hr).trans hN_sz
  have hw : (encode hdr).width ≤ 8 * W_base := by
    change ((encode grc).width + (encode c_tot).width + 1) +
      ((encode r).width + ((encode c_nd).width + (encode c_wk).width + 1) + 1) + 1 ≤ 8 * W_base
    rw [width_encode_nat]; dsimp only [W_base]; omega
  have hpow : ((encode hdr).width + 2) ^ p4_k_nc ≤ 4 ^ (p4_kMax + 4) * P_big :=
    p4_pow_le_4P hWb_ge4 (by omega) (by dsimp only [p4_kMax, p4_kPT]; omega)
  have hW2_le_4P : 200 * W_base + 200 ≤ 4 ^ (p4_kMax + 4) * P_big := p4_W2_le_4P hWb_ge4
  have hC4 : 50 * (p4_Csum * (4 ^ (p4_kMax + 4) * P_big)) + 4 ≤ p4_COut * P_big := p4_Csum_le_COut4 hWb_ge4
  have h4P_le_Csum : 4 ^ (p4_kMax + 4) * P_big ≤ p4_Csum * (4 ^ (p4_kMax + 4) * P_big) :=
    Nat.le_mul_of_pos_left _ (by dsimp only [p4_Csum]; omega)
  let A_arr := s_len + u.length + arrayWidthBound ctx_p L + memWidthBound ctx_w Mlen_br +
    arrayWidthBound ctx_w L + arrayWidthBound ctx_w N
  let K_big := p4_Csum * (4 ^ (p4_kMax + 4) * P_big)
  have hC : A_arr + 50 * K_big + 4 ≤ S_tot := by dsimp only [S_tot, A_arr, K_big]; omega
  have hraw := p4_hM_nc hdr rest u
  refine to_S (S_tot - 4) (hraw.mono hpow le_rfl) ?_
  refine p4_S4_max hC ?_ ?_ ?_ <;> dsimp only [A_arr, K_big] <;>
    linarith only [hw, hrest_len, hpow, hW2_le_4P, h4P_le_Csum]

private lemma nodeBody_step1
    (grc : GroupRunCtx) (hok : grc.Ok)
    (B_tot Mlen_br W_node L_node S0_node s_len r : ℕ)
    (c_tot c_nd : Ctrl) (rs_nd : List Row) (st_wk : MemState) (s_rsTot u : Word)
    (hr : r < grc.N)
    (hM0_pos : 0 < grc.p ^ (grc.e_w + 1))
    (hv_ndr : ValidState (grc.p ^ (grc.e_w + 1), grc.fRem) grc.N
      (max grc.N (max grc.p (grc.p ^ grc.e_w))) c_nd rs_nd)
    (hv_wkr : ValidMemState (grc.p ^ (grc.e_w + 1), grc.fRem) (grc.K_deg + 1) B_tot Mlen_br st_wk)
    (hct_w : (encode c_tot).width ≤ D_unit (grc.p ^ (grc.e_w + 1), grc.fRem)
      (max B_tot (max grc.N (max grc.p (grc.p ^ grc.e_w)))))
    (hrsTot_len : s_rsTot.length ≤ arrayWidthBound (grc.p, grc.fRem) (grc.K_deg + 1) + s_len) :
    let ctx_p : RingCtx := (grc.p, grc.fRem)
    let ctx_w : RingCtx := (grc.p ^ (grc.e_w + 1), grc.fRem)
    let L := grc.K_deg + 1
    let N := grc.N
    let B_all := max B_tot (max N (max grc.p (grc.p ^ grc.e_w)))
    let W_base := (encode grc).width + D_unit ctx_w B_all + W_node + 4
    let P_big := (W_base + 2) ^ p4_kOut
    let S_tot := s_len + u.length + arrayWidthBound ctx_p L + memWidthBound ctx_w Mlen_br +
      arrayWidthBound ctx_w L + arrayWidthBound ctx_w N + p4_COut * P_big
    let S0_tot := max S0_node (p4_COut * P_big)
    let nei := mkGroupNodeEvalInput grc r
    let evRes := evalNodeBasesFn ((nei, []), st_wk)
    let mc := mkGroupMaskCtx grc evRes.1.2
    let hdr_r : NodeLoopHdr := ((grc, c_tot), (r, (c_nd, st_wk.1)))
    let rest_r := arrayBits (rs_nd.map encode) ++
      (arrayBits (st_wk.2.1.map encode) ++ (arrayBits (st_wk.2.2.map encode) ++ s_rsTot))
    let s_wk' := arrayBits (evRes.2.2.1.map encode) ++ (arrayBits (evRes.2.2.2.map encode) ++ s_rsTot)
    let saved2 := ((grc, c_tot), (r, (c_nd, (evRes.2.1, nei.lam))))
    let u_nd := arrayBits (rs_nd.map encode).reverse ++ u
    (TwoZoneProg.liftR (inner := innerMachine)
      (hideArrM.seq (nodePrepEvalM.seq (unpairTag.seq (stash.seq (evalNodeBasesM.seq
        (restore.seq (pairTag.seq (nodePrepMaskM.seq (unpairTag.seq stash)))))))))).Runs
      (S_tot - 4) L_node S0_tot
      (io ((encode hdr_r).bits ++ rest_r) u) (io [] [])
      (io ((encode mc).bits ++ s_wk') ((encode saved2).bits ++ u_nd)) (io [] [])
      ((p4_C_ev + 20) * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * 4 ^ (p4_kMax + 4) * P_big) 0 := by
  intro ctx_p ctx_w L N B_all W_base P_big S_tot S0_tot nei evRes mc hdr_r rest_r s_wk' saved2 u_nd
  let B_nd := max N (max grc.p (grc.p ^ grc.e_w))
  change ValidState ctx_w N B_nd c_nd rs_nd at hv_ndr
  change ValidMemState ctx_w L B_tot Mlen_br st_wk at hv_wkr
  change (encode c_tot).width ≤ D_unit ctx_w B_all at hct_w
  change s_rsTot.length ≤ arrayWidthBound ctx_p L + s_len at hrsTot_len
  obtain ⟨_, hDu_nd_le, hDu_tot_le⟩ := p4_dunit_bounds grc B_tot
  change D_unit ctx_w B_nd ≤ D_unit ctx_w B_all at hDu_nd_le
  change D_unit ctx_w B_tot ≤ D_unit ctx_w B_all at hDu_tot_le
  have hWb_ge4 : 4 ≤ W_base := by dsimp only [W_base]; omega
  have hDu_le_Wb : D_unit ctx_w B_all ≤ W_base := by dsimp only [W_base]; omega
  have h4k_pos : 1 ≤ 4 ^ (p4_kMax + 4) := Nat.one_le_pow _ _ (by decide)
  have hP_le_4P : P_big ≤ 4 ^ (p4_kMax + 4) * P_big := Nat.le_mul_of_pos_left _ h4k_pos
  have hW2_le_4P : 200 * W_base + 200 ≤ 4 ^ (p4_kMax + 4) * P_big := p4_W2_le_4P hWb_ge4
  have h4P_le_Csum : 4 ^ (p4_kMax + 4) * P_big ≤ p4_Csum * (4 ^ (p4_kMax + 4) * P_big) :=
    Nat.le_mul_of_pos_left _ (by dsimp only [p4_Csum]; omega)
  let A_arr := s_len + u.length + arrayWidthBound ctx_p L + memWidthBound ctx_w Mlen_br +
    arrayWidthBound ctx_w L + arrayWidthBound ctx_w N
  let K_big := p4_Csum * (4 ^ (p4_kMax + 4) * P_big)
  have hC : A_arr + 50 * K_big + 4 ≤ S_tot := by
    have hC4 : 50 * (p4_Csum * (4 ^ (p4_kMax + 4) * P_big)) + 4 ≤ p4_COut * P_big := p4_Csum_le_COut4 hWb_ge4
    dsimp only [S_tot, A_arr, K_big]; omega
  rcases hev_eq : evalNodeBasesFn ((nei, []), st_wk) with ⟨ev_s, st_wk'⟩
  have hev_v := evalNodeBasesFn_valid (inp := nei) hv_wkr
  rw [hev_eq] at hev_v
  obtain ⟨hev_inp, hev_len, hev_pr_v, hv_wk'⟩ := hev_v
  obtain ⟨hlam_v, _, hnei_w, hnei_st_w⟩ := p4_nei_valid_and_width grc hok B_tot W_node r hM0_pos
  change ValidElem ctx_w nei.lam at hlam_v
  change (encode nei).width ≤ 4 * W_base at hnei_w
  change (encode (nei, ([] : List (RingElem × RingElem)))).width ≤ 5 * W_base at hnei_st_w
  obtain ⟨hpairs_w, hmc_w'⟩ := p4_pairs_mc_width grc hok B_tot W_node hM0_pos ev_s.2 hev_len hev_pr_v
  change (encode ev_s.2).width ≤ 2 * W_base * W_base at hpairs_w
  change (encode (mkGroupMaskCtx grc ev_s.2)).width ≤ 4 * W_base * W_base at hmc_w'
  have hN_sz : N.size ≤ D_unit ctx_w B_all := by
    have h1 : N ≤ B_all := (le_max_left _ _).trans (le_max_right _ _)
    have h2 := Nat.size_le_size h1
    unfold D_unit ctrlWidthBound numIRegs; omega
  have hr_sz : r.size ≤ D_unit ctx_w B_all := (Nat.size_le_size hr.le).trans hN_sz
  have hcn_w : (encode c_nd).width ≤ D_unit ctx_w B_all :=
    (width_encode_ctrl_le hv_ndr.1).trans ((ctrlWidth_le_dunit ctx_w B_nd).trans hDu_nd_le)
  have hcw_w : (encode st_wk.1).width ≤ D_unit ctx_w B_all :=
    (width_encode_ctrl_le hv_wkr.1.1).trans ((ctrlWidth_le_dunit ctx_w B_tot).trans hDu_tot_le)
  have hcw'_w : (encode st_wk'.1).width ≤ D_unit ctx_w B_all :=
    (width_encode_ctrl_le hv_wk'.1.1).trans ((ctrlWidth_le_dunit ctx_w B_tot).trans hDu_tot_le)
  have hlam_w : (encode nei.lam).width ≤ D_unit ctx_w B_all :=
    (width_encode_validElem_le' hlam_v).trans (elemWidth_le_dunit ctx_w B_all)
  have hw_hdr_r : (encode hdr_r).width ≤ 8 * W_base := by
    change ((encode grc).width + (encode c_tot).width + 1) +
      ((encode r).width + ((encode c_nd).width + (encode st_wk.1).width + 1) + 1) + 1 ≤ 8 * W_base
    rw [width_encode_nat]; dsimp only [W_base]; omega
  let s_wk := arrayBits (st_wk.2.1.map encode) ++ (arrayBits (st_wk.2.2.map encode) ++ s_rsTot)
  let saved1 := ((grc, c_tot), (r, (c_nd, nei.lam)))
  have hsaved1_w : (encode saved1).width ≤ 9 * W_base := by
    change ((encode grc).width + (encode c_tot).width + 1) +
      ((encode r).width + ((encode c_nd).width + (encode nei.lam).width + 1) + 1) + 1 ≤ 9 * W_base
    rw [width_encode_nat]; dsimp only [W_base]; omega
  have hsaved2_w' : (encode ((grc, c_tot), (r, (c_nd, (st_wk'.1, nei.lam))))).width ≤ 10 * W_base := by
    change ((encode grc).width + (encode c_tot).width + 1) +
      ((encode r).width + ((encode c_nd).width + ((encode st_wk'.1).width + (encode nei.lam).width + 1) + 1) + 1) + 1 ≤ 10 * W_base
    rw [width_encode_nat]; dsimp only [W_base]; omega
  have hrs_nd_len : (arrayBits (rs_nd.map encode)).length ≤ arrayWidthBound ctx_w N :=
    arrayBits_rows_length_le hv_ndr.2.1 hv_ndr.2.2
  have hswk_len : s_wk.length ≤ arrayWidthBound ctx_w L + memWidthBound ctx_w Mlen_br + arrayWidthBound ctx_p L + s_len := by
    have h1 := arrayBits_rows_length_le hv_wkr.1.2.1 hv_wkr.1.2.2
    have h2 := arrayBits_mem_length_le hv_wkr.2.1 hv_wkr.2.2.1
    simp only [s_wk, List.length_append]; omega
  let s_wk'_loc := arrayBits (st_wk'.2.1.map encode) ++ (arrayBits (st_wk'.2.2.map encode) ++ s_rsTot)
  have hswk'_len : s_wk'_loc.length ≤ arrayWidthBound ctx_w L + memWidthBound ctx_w Mlen_br + arrayWidthBound ctx_p L + s_len := by
    have h1 := arrayBits_rows_length_le hv_wk'.1.2.1 hv_wk'.1.2.2
    have h2 := arrayBits_mem_length_le hv_wk'.2.1 hv_wk'.2.2.1
    dsimp only at h1 h2
    simp only [s_wk'_loc, List.length_append]; omega
  have hev_s_w2 : (encode (ev_s, st_wk'.1)).width ≤ 2 * W_base * W_base + 6 * W_base := by
    change ((encode ev_s.1).width + (encode ev_s.2).width + 1) + (encode st_wk'.1).width + 1 ≤ 2 * W_base * W_base + 6 * W_base
    rw [hev_inp]; omega
  have hev_s_w : (encode (ev_s, st_wk'.1)).width ≤ 4 * W_base * W_base := by
    nlinarith only [hev_s_w2, hWb_ge4]
  have hS1_raw : SpaceRuns
      (hideArrM.seq (nodePrepEvalM.seq (unpairTag.seq (stash.seq (evalNodeBasesM.seq
        (restore.seq (pairTag.seq (nodePrepMaskM.seq (unpairTag.seq stash)))))))))
      (io ((encode hdr_r).bits ++ rest_r) u)
      (io ((encode (mkGroupMaskCtx grc ev_s.2)).bits ++ s_wk'_loc)
        ((encode ((grc, c_tot), (r, (c_nd, (st_wk'.1, nei.lam))))).bits ++ u_nd))
      ((p4_C_ev + 20) * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * 4 ^ (p4_kMax + 4) * P_big) (S_tot - 4) := by
    have ha1 := hideArrM_space (encode hdr_r) (rs_nd.map encode) s_wk u (8 * W_base) (rowWidthBound ctx_w)
      hw_hdr_r (fun t ht => by obtain ⟨rw0, hrw0, rfl⟩ := List.mem_map.mp ht; exact width_encode_row_le (hv_ndr.2.2 rw0 hrw0))
    rw [List.length_map, hv_ndr.2.1] at ha1
    have ha2 := p4_hM_pe ((⟨grc, hok⟩, c_tot), (r, (c_nd, st_wk.1))) s_wk u_nd
    have ha3 := unpairTag_space (encode saved1) (encode ((nei, ([] : List (RingElem × RingElem))), st_wk.1)) s_wk u_nd
    have ha4 := stash_space (encode saved1) ((encode ((nei, ([] : List (RingElem × RingElem))), st_wk.1)).bits ++ s_wk) u_nd
    have ha5 := p4_hM_ev ctx_w L B_tot Mlen_br (5 * W_base) (nei, []) st_wk s_rsTot ((encode saved1).bits ++ u_nd) hv_wkr hnei_st_w
    rw [hev_eq] at ha5
    have ha6 := restore_space (encode saved1) ((encode (ev_s, st_wk'.1)).bits ++ s_wk'_loc) u_nd
    have ha7 := pairTag_space (encode saved1) (encode (ev_s, st_wk'.1)) s_wk'_loc u_nd
    have ha8 := p4_hM_pm (((⟨grc, hok⟩, c_tot), (r, (c_nd, nei.lam))), (ev_s, st_wk'.1)) s_wk'_loc u_nd
    have ha9 := unpairTag_space (encode ((grc, c_tot), (r, (c_nd, (st_wk'.1, nei.lam))))) (encode (mkGroupMaskCtx grc ev_s.2)) s_wk'_loc u_nd
    have ha10 := stash_space (encode ((grc, c_tot), (r, (c_nd, (st_wk'.1, nei.lam))))) ((encode (mkGroupMaskCtx grc ev_s.2)).bits ++ s_wk'_loc) u_nd
    have hp_pe : ((encode hdr_r).width + 2) ^ p4_k_pe ≤ 4 ^ (p4_kMax + 4) * P_big :=
      p4_pow_le_4P hWb_ge4 (by omega) (by dsimp only [p4_kMax, p4_kPT]; omega)
    have hp_ev : (D_unit ctx_w B_tot + 5 * W_base + 2) ^ p4_k_ev ≤ 4 ^ (p4_kMax + 4) * P_big :=
      p4_pow_le_4P hWb_ge4 (by dsimp only [W_base]; omega) (by dsimp only [p4_kMax, p4_kVM]; omega)
    have hw_pm_in : (encode (saved1, (ev_s, st_wk'.1))).width + 2 ≤ 4 * (W_base + 2) ^ 2 := by
      change (encode saved1).width + (encode (ev_s, st_wk'.1)).width + 1 + 2 ≤ 4 * (W_base + 2) ^ 2
      nlinarith only [hsaved1_w, hev_s_w2, hWb_ge4]
    have hp_pm : ((encode (saved1, (ev_s, st_wk'.1))).width + 2) ^ p4_k_pm ≤ 4 ^ (p4_kMax + 4) * P_big := by
      have h4w : 4 ≤ (W_base + 2) ^ 2 := by nlinarith only [hWb_ge4]
      calc ((encode (saved1, (ev_s, st_wk'.1))).width + 2) ^ p4_k_pm
          ≤ ((W_base + 2) ^ 2 * (W_base + 2) ^ 2) ^ p4_k_pm :=
            Nat.pow_le_pow_left (hw_pm_in.trans (Nat.mul_le_mul_right _ h4w)) p4_k_pm
        _ = (W_base + 2) ^ (4 * p4_k_pm) := by rw [← pow_add, ← pow_mul]
        _ ≤ P_big := Nat.pow_le_pow_right (by omega) (by dsimp only [p4_kOut, p4_kMax, p4_kPT]; omega)
        _ ≤ 4 ^ (p4_kMax + 4) * P_big := Nat.le_mul_of_pos_left _ h4k_pos
    have hfac_pos : 1 ≤ (Mlen_br + L + N + 1) * (L + 1) ^ 2 :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_pow 2 (L + 1) (Nat.succ_pos L))
    have hrw := rowWidth_le_dunit ctx_w B_all
    have harr_nd : N * (2 * rowWidthBound ctx_w + 1) + 1 = arrayWidthBound ctx_w N := rfl
    have h4w : 4 * W_base * W_base ≤ P_big := by
      have hsq1 : 4 ≤ (W_base + 2) ^ 2 := by nlinarith only [hWb_ge4]
      have hsq2 : W_base * W_base ≤ (W_base + 2) ^ 2 := by nlinarith only [hWb_ge4]
      have h4 : 4 * W_base * W_base ≤ (W_base + 2) ^ 4 := by
        calc 4 * W_base * W_base = 4 * (W_base * W_base) := mul_assoc _ _ _
          _ ≤ (W_base + 2) ^ 2 * (W_base + 2) ^ 2 := Nat.mul_le_mul hsq1 hsq2
          _ = (W_base + 2) ^ 4 := by rw [← pow_add]
      exact h4.trans (Nat.pow_le_pow_right (by omega) (by dsimp only [p4_kOut]; omega))
    have hCev : p4_C_ev * (D_unit ctx_w B_tot + 5 * W_base + 2) ^ p4_k_ev ≤ p4_Csum * (4 ^ (p4_kMax + 4) * P_big) :=
      Nat.mul_le_mul (by dsimp only [p4_Csum]; omega) hp_ev
    have hnei_w_pair : (encode ((nei, ([] : List (RingElem × RingElem))), st_wk.1)).width ≤ 7 * W_base := by
      change (encode (nei, ([] : List (RingElem × RingElem)))).width + (encode st_wk.1).width + 1 ≤ 7 * W_base
      linarith only [hnei_st_w, hcw_w, hDu_le_Wb, hWb_ge4]
    have hpm_w : (encode (saved1, (ev_s, st_wk'.1))).width ≤ 4 * W_base * W_base + 9 * W_base + 1 := by
      change (encode saved1).width + (encode (ev_s, st_wk'.1)).width + 1 ≤ _
      linarith only [hsaved1_w, hev_s_w]
    have hund_len : u_nd.length ≤ arrayWidthBound ctx_w N + u.length := by
      simp only [u_nd, List.length_append, arrayBits_reverse_length]; linarith only [hrs_nd_len]
    have hs1 := to_S (S_tot - 4) ha1 (by rw [harr_nd]; refine p4_S4_max3 hC ?_ ?_ ?_ <;> dsimp only [A_arr, K_big] <;> linarith only [hswk_len, hrw, hDu_le_Wb, hW2_le_4P, h4P_le_Csum])
    have hs2 := to_S (S_tot - 4) ha2 (by refine p4_S4_max hC ?_ ?_ ?_ <;> dsimp only [A_arr, K_big] <;> linarith only [hw_hdr_r, hswk_len, hund_len, hp_pe, hW2_le_4P, h4P_le_Csum])
    have hs3 := to_S (S_tot - 4) ha3 (by refine p4_S4_max0 hC ?_ ?_ <;> dsimp only [A_arr, K_big] <;> linarith only [hsaved1_w, hnei_w_pair, hswk_len, hund_len, hW2_le_4P, h4P_le_Csum])
    have hs4 := to_S (S_tot - 4) ha4 (by simp only [List.length_append, Tree.bits_length]; refine p4_S4_max2 hC ?_ ?_ ?_ <;> dsimp only [A_arr, K_big] <;> linarith only [hsaved1_w, hnei_w_pair, hswk_len, hund_len, hW2_le_4P, h4P_le_Csum])
    have hs5 := to_S (S_tot - 4) ha5 (by simp only [List.length_append, Tree.bits_length]; refine p4_S4_lin hC ?_; dsimp only [A_arr, K_big]; linarith only [hrsTot_len, hsaved1_w, hund_len, hCev, hW2_le_4P, h4P_le_Csum])
    have hs6 := to_S (S_tot - 4) ha6 (by simp only [List.length_append, Tree.bits_length]; refine p4_S4_max2 hC ?_ ?_ ?_ <;> dsimp only [A_arr, K_big] <;> linarith only [hsaved1_w, hev_s_w, hswk'_len, hund_len, h4w, hP_le_4P, hW2_le_4P, h4P_le_Csum])
    have hs7 := to_S (S_tot - 4) ha7 (by refine p4_S4_max0 hC ?_ ?_ <;> dsimp only [A_arr, K_big] <;> linarith only [hsaved1_w, hev_s_w, hswk'_len, hund_len, h4w, hP_le_4P, hW2_le_4P, h4P_le_Csum])
    have hs8 := to_S (S_tot - 4) ha8 (by refine p4_S4_max hC ?_ ?_ ?_ <;> dsimp only [A_arr, K_big] <;> linarith only [hpm_w, hswk'_len, hund_len, hp_pm, h4w, hP_le_4P, hW2_le_4P, h4P_le_Csum])
    have hs9 := to_S (S_tot - 4) ha9 (by refine p4_S4_max0 hC ?_ ?_ <;> dsimp only [A_arr, K_big] <;> linarith only [hsaved2_w', hmc_w', hswk'_len, hund_len, h4w, hP_le_4P, hW2_le_4P, h4P_le_Csum])
    have hs10 := to_S (S_tot - 4) ha10 (by simp only [List.length_append, Tree.bits_length]; refine p4_S4_max2 hC ?_ ?_ ?_ <;> dsimp only [A_arr, K_big] <;> linarith only [hsaved2_w', hmc_w', hswk'_len, hund_len, h4w, hP_le_4P, hW2_le_4P, h4P_le_Csum])
    have hseq := seq_S hs1 (seq_S hs2 (seq_S hs3 (seq_S hs4
      (seq_S hs5 (seq_S hs6 (seq_S hs7 (seq_S hs8 (seq_S hs9 hs10))))))))
    refine hseq.mono ?_ le_rfl
    have h1 : N * (6 * rowWidthBound ctx_w + 6) ≤ 10 * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * 4 ^ (p4_kMax + 4) * P_big := by
      have h1a : 6 * rowWidthBound ctx_w + 6 ≤ 4 ^ (p4_kMax + 4) * P_big := by dsimp only [W_base] at hW2_le_4P ⊢; omega
      have h1b : N ≤ (Mlen_br + L + N + 1) * (L + 1) ^ 2 :=
        le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.one_le_pow 2 (L + 1) (Nat.succ_pos L)))
      calc N * (6 * rowWidthBound ctx_w + 6)
          ≤ ((Mlen_br + L + N + 1) * (L + 1) ^ 2) * (4 ^ (p4_kMax + 4) * P_big) := Nat.mul_le_mul h1b h1a
        _ ≤ 10 * (((Mlen_br + L + N + 1) * (L + 1) ^ 2) * (4 ^ (p4_kMax + 4) * P_big)) :=
            Nat.le_mul_of_pos_left _ (by decide)
        _ = 10 * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * 4 ^ (p4_kMax + 4) * P_big := by simp only [mul_assoc]
    have h2 : p4_C_ev * (Mlen_br + L + 1) * (L + 1) ^ 2 * (D_unit ctx_w B_tot + 5 * W_base + 2) ^ p4_k_ev ≤
        p4_C_ev * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * 4 ^ (p4_kMax + 4) * P_big := by
      have h2a : (Mlen_br + L + 1) * (L + 1) ^ 2 ≤ (Mlen_br + L + N + 1) * (L + 1) ^ 2 :=
        Nat.mul_le_mul_right _ (by omega)
      calc _ = p4_C_ev * ((Mlen_br + L + 1) * (L + 1) ^ 2) * (D_unit ctx_w B_tot + 5 * W_base + 2) ^ p4_k_ev := by simp only [mul_assoc]
        _ ≤ p4_C_ev * ((Mlen_br + L + N + 1) * (L + 1) ^ 2) * (4 ^ (p4_kMax + 4) * P_big) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left p4_C_ev h2a) hp_ev
        _ = _ := by simp only [mul_assoc]
    have h3 : 4 ^ (p4_kMax + 4) * P_big ≤ (Mlen_br + L + N + 1) * (L + 1) ^ 2 * 4 ^ (p4_kMax + 4) * P_big := by
      have h := Nat.le_mul_of_pos_left (4 ^ (p4_kMax + 4) * P_big) hfac_pos
      rwa [← mul_assoc] at h
    have hdist : (p4_C_ev + 20) * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * 4 ^ (p4_kMax + 4) * P_big =
        p4_C_ev * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * 4 ^ (p4_kMax + 4) * P_big +
        10 * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * 4 ^ (p4_kMax + 4) * P_big +
        10 * ((Mlen_br + L + N + 1) * (L + 1) ^ 2 * 4 ^ (p4_kMax + 4) * P_big) := by
      simp only [show p4_C_ev + 20 = p4_C_ev + 10 + 10 from rfl, add_mul, mul_assoc]
    have hZ0 : 0 ≤ (Mlen_br + L + N + 1) * (L + 1) ^ 2 * 4 ^ (p4_kMax + 4) * P_big := Nat.zero_le _
    linarith only [h1, h2, h3, hp_pe, hp_pm, hsaved1_w, hsaved2_w', hW2_le_4P, hdist, hZ0]
  have hS1_raw' : SpaceRuns
      (hideArrM.seq (nodePrepEvalM.seq (unpairTag.seq (stash.seq (evalNodeBasesM.seq
        (restore.seq (pairTag.seq (nodePrepMaskM.seq (unpairTag.seq stash)))))))))
      (io ((encode hdr_r).bits ++ rest_r) u)
      (io ((encode mc).bits ++ s_wk') ((encode saved2).bits ++ u_nd))
      ((p4_C_ev + 20) * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * 4 ^ (p4_kMax + 4) * P_big) (S_tot - 4) := by
    have hmc_eq : mkGroupMaskCtx grc ev_s.2 = mc := by dsimp only [mc, evRes]; rw [hev_eq]
    have hswk_eq : s_wk'_loc = s_wk' := by dsimp only [s_wk'_loc, s_wk', evRes]; rw [hev_eq]
    have hsav_eq : ((grc, c_tot), (r, (c_nd, (st_wk'.1, nei.lam)))) = saved2 := by
      dsimp only [saved2, evRes]; rw [hev_eq]
    rwa [hmc_eq, hswk_eq, hsav_eq] at hS1_raw
  exact (TwoZoneProg.liftR_runs (inner := innerMachine) (l := io [] []) (L₀ := L_node) hS1_raw').mono
    le_rfl le_rfl (by rw [width_io_two]; exact Nat.zero_le _) le_rfl le_rfl

private lemma nodeBody_step2
    (grc : GroupRunCtx) (hok : grc.Ok)
    (B_tot W_node L_node S0_node A_arr : ℕ)
    (pairs : List (RingElem × RingElem))
    (s_wk' u_saved : Word)
    (hmc_ok : (mkGroupMaskCtx grc pairs).Ok)
    (hmc_bd : ∀ mask < 2 ^ grc.gd.σCodes.length, tauMaskValidCodes grc.gd.σCodes mask = true →
      let inp := buildNodeInput grc.gd.toSpec grc.p grc.e_w grc.m grc.fRem
        (rOne (grc.p ^ (grc.e_w + 1)) grc.m) (mkGroupMaskCtx grc pairs).basePairs
        (decodeTauMask grc.gd.toSpec.σ.length mask)
      (encode inp).width ≤ W_node ∧ innerTime inp ≤ L_node ∧ innerSpace inp ≤ S0_node)
    (hmc_w : (encode (mkGroupMaskCtx grc pairs)).width ≤
      4 * ((encode grc).width + D_unit (grc.p ^ (grc.e_w + 1), grc.fRem)
        (max B_tot (max grc.N (max grc.p (grc.p ^ grc.e_w)))) + W_node + 4) *
      ((encode grc).width + D_unit (grc.p ^ (grc.e_w + 1), grc.fRem)
        (max B_tot (max grc.N (max grc.p (grc.p ^ grc.e_w)))) + W_node + 4))
    (hsu_len : s_wk'.length + u_saved.length ≤
      A_arr + 20 * ((encode grc).width + D_unit (grc.p ^ (grc.e_w + 1), grc.fRem)
        (max B_tot (max grc.N (max grc.p (grc.p ^ grc.e_w)))) + W_node + 4)) :
    let ctx_w : RingCtx := (grc.p ^ (grc.e_w + 1), grc.fRem)
    let B_all := max B_tot (max grc.N (max grc.p (grc.p ^ grc.e_w)))
    let W_base := (encode grc).width + D_unit ctx_w B_all + W_node + 4
    let P_big := (W_base + 2) ^ p4_kOut
    let S_tot := A_arr + p4_COut * P_big
    let S0_tot := max S0_node (p4_COut * P_big)
    let mc := mkGroupMaskCtx grc pairs
    maskLoopProg.Runs (S_tot - 4) L_node S0_tot
      (io ((encode mc).bits ++ s_wk') u_saved) (io [] [])
      (io ((encode (maskLoopFn mc)).bits ++ s_wk') u_saved) (io [] [])
      ((2 ^ grc.gd.σCodes.length + 1) * 4 ^ (p4_kMax + 4) * P_big) (2 ^ grc.gd.σCodes.length) := by
  intro ctx_w B_all W_base P_big S_tot S0_tot mc
  change (encode mc).width ≤ 4 * W_base * W_base at hmc_w
  change s_wk'.length + u_saved.length ≤ A_arr + 20 * W_base at hsu_len
  have hWb_ge4 : 4 ≤ W_base := by dsimp only [W_base]; omega
  have hDu_le_Wb : D_unit ctx_w B_all ≤ W_base := by dsimp only [W_base]; omega
  have hWn_le_Wb : W_node ≤ W_base := by dsimp only [W_base]; omega
  have h4k_pos : 1 ≤ 4 ^ (p4_kMax + 4) := Nat.one_le_pow _ _ (by decide)
  have hP_le_4P : P_big ≤ 4 ^ (p4_kMax + 4) * P_big := Nat.le_mul_of_pos_left _ h4k_pos
  have hW2_le_4P : 200 * W_base + 200 ≤ 4 ^ (p4_kMax + 4) * P_big := p4_W2_le_4P hWb_ge4
  have h4P_le_Csum : 4 ^ (p4_kMax + 4) * P_big ≤ p4_Csum * (4 ^ (p4_kMax + 4) * P_big) :=
    Nat.le_mul_of_pos_left _ (by dsimp only [p4_Csum]; omega)
  have hCsum_le_COut4 : 50 * (p4_Csum * (4 ^ (p4_kMax + 4) * P_big)) + 4 ≤ p4_COut * P_big :=
    p4_Csum_le_COut4 hWb_ge4
  have hS2_raw := p4_hM_mk mc hmc_ok s_wk' u_saved W_node L_node S0_node hmc_bd
  have hWmc_le : (encode mc).width + mc.m * ((mc.p ^ (mc.e_w + 1)).size + 2) + W_node + 4 + 2 ≤ 6 * (W_base + 2) ^ 2 := by
    have hm_sz : mc.m * ((mc.p ^ (mc.e_w + 1)).size + 2) ≤ elemWidthBound ctx_w := by
      change grc.m * (ctx_w.1.size + 2) ≤ grc.fRem.length * (ctx_w.1.size + 2) + 1
      rw [hok.2.2.2.2.2.1]; omega
    have hel_le := elemWidth_le_dunit ctx_w B_all
    nlinarith only [hmc_w, hm_sz, hel_le, hDu_le_Wb, hWn_le_Wb, hWb_ge4]
  have hpow_mk : ((encode mc).width + mc.m * ((mc.p ^ (mc.e_w + 1)).size + 2) + W_node + 4 + 2) ^ p4_k_mk ≤
      4 ^ (p4_kMax + 4) * P_big := by
    have h6 : 6 ≤ (W_base + 2) ^ 2 := by nlinarith only [hWb_ge4]
    calc _ ≤ ((W_base + 2) ^ 2 * (W_base + 2) ^ 2) ^ p4_k_mk :=
          Nat.pow_le_pow_left (hWmc_le.trans (Nat.mul_le_mul_right _ h6)) p4_k_mk
      _ = (W_base + 2) ^ (4 * p4_k_mk) := by rw [← pow_add, ← pow_mul]
      _ ≤ P_big := Nat.pow_le_pow_right (by omega) (by dsimp only [p4_kOut, p4_kMax, p4_kVM]; omega)
      _ ≤ 4 ^ (p4_kMax + 4) * P_big := Nat.le_mul_of_pos_left _ h4k_pos
  refine hS2_raw.mono ?_ le_rfl ?_ ?_ le_rfl
  · have hsq : (W_base + 2) ^ 2 ≤ P_big := Nat.pow_le_pow_right (by omega) (by dsimp only [p4_kOut]; omega)
    apply Nat.le_sub_of_add_le
    dsimp only [S_tot]
    simp only [max_add_eq]
    repeat any_goals apply max_le
    all_goals linarith only [hsu_len, hWmc_le, hpow_mk, hsq, hP_le_4P, hW2_le_4P, h4P_le_Csum, hCsum_le_COut4]
  · have h2w : 2 * ((encode mc).width + mc.m * ((mc.p ^ (mc.e_w + 1)).size + 2) + W_node + 4) ≤ 12 * (W_base + 2) ^ 2 := by omega
    have h12 : 12 * (W_base + 2) ^ 2 ≤ p4_COut * P_big := by
      have hsq : (W_base + 2) ^ 2 ≤ P_big := Nat.pow_le_pow_right (by omega) (by dsimp only [p4_kOut]; omega)
      -- `p4_COut` stays folded: `hCsum_le_COut4` already bounds `p4_COut * P_big` from below.
      omega
    dsimp only [S0_tot]; omega
  · rw [mul_assoc]; exact Nat.mul_le_mul_left _ hpow_mk

private lemma nodeBody_step3
    (grc : GroupRunCtx)
    (B_tot Mlen_br W_node L_node S0_node s_len r : ℕ)
    (c_tot c_nd : Ctrl) (rs_nd : List Row) (st_wk' : MemState)
    (lam val : RingElem) (s_rsTot u : Word)
    (hr : r < grc.N)
    (hv_ndr : ValidState (grc.p ^ (grc.e_w + 1), grc.fRem) grc.N
      (max grc.N (max grc.p (grc.p ^ grc.e_w))) c_nd rs_nd)
    (hv_wk' : ValidMemState (grc.p ^ (grc.e_w + 1), grc.fRem) (grc.K_deg + 1) B_tot Mlen_br st_wk')
    (hlam_v : ValidElem (grc.p ^ (grc.e_w + 1), grc.fRem) lam)
    (hval_v : ValidElem (grc.p ^ (grc.e_w + 1), grc.fRem) val)
    (hct_w : (encode c_tot).width ≤ D_unit (grc.p ^ (grc.e_w + 1), grc.fRem)
      (max B_tot (max grc.N (max grc.p (grc.p ^ grc.e_w)))))
    (hrsTot_len : s_rsTot.length ≤ arrayWidthBound (grc.p, grc.fRem) (grc.K_deg + 1) + s_len) :
    let ctx_p : RingCtx := (grc.p, grc.fRem)
    let ctx_w : RingCtx := (grc.p ^ (grc.e_w + 1), grc.fRem)
    let L := grc.K_deg + 1
    let N := grc.N
    let B_all := max B_tot (max N (max grc.p (grc.p ^ grc.e_w)))
    let W_base := (encode grc).width + D_unit ctx_w B_all + W_node + 4
    let P_big := (W_base + 2) ^ p4_kOut
    let S_tot := s_len + u.length + arrayWidthBound ctx_p L + memWidthBound ctx_w Mlen_br +
      arrayWidthBound ctx_w L + arrayWidthBound ctx_w N + p4_COut * P_big
    let S0_tot := max S0_node (p4_COut * P_big)
    let cn0 := setSReg (setSReg (setIReg c_nd 2 r) 0 lam) 1 val
    let res2 := runScanFn 11 1 2 1 (runScanFn 11 0 2 0 (cn0, rs_nd))
    let s_wk' := arrayBits (st_wk'.2.1.map encode) ++ (arrayBits (st_wk'.2.2.map encode) ++ s_rsTot)
    let saved2 := ((grc, c_tot), (r, (c_nd, (st_wk'.1, lam))))
    let u_nd := arrayBits (rs_nd.map encode).reverse ++ u
    let hdr_next : NodeLoopHdr := ((grc, c_tot), (r + 1, (res2.1, st_wk'.1)))
    let rest_next := arrayBits (res2.2.map encode) ++ s_wk'
    (TwoZoneProg.liftR (inner := innerMachine)
      (restore.seq (pairTag.seq (nodePrepWriteM.seq (showArrM.seq (unpairTag.seq (stash.seq
        (writeLamM.seq (writeValM.seq (restore.seq (pairTag.seq nodeAfterWriteM))))))))))).Runs
      (S_tot - 4) L_node S0_tot
      (io ((encode val).bits ++ s_wk') ((encode saved2).bits ++ u_nd)) (io [] [])
      (io ((encode hdr_next).bits ++ rest_next) u) (io [] [])
      ((p4_C_w1 + p4_C_w2 + 20) * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * 4 ^ (p4_kMax + 4) * P_big) 0 := by
  intro ctx_p ctx_w L N B_all W_base P_big S_tot S0_tot cn0 res2 s_wk' saved2 u_nd hdr_next rest_next
  let B_nd := max N (max grc.p (grc.p ^ grc.e_w))
  change ValidState ctx_w N B_nd c_nd rs_nd at hv_ndr
  change ValidMemState ctx_w L B_tot Mlen_br st_wk' at hv_wk'
  change ValidElem ctx_w lam at hlam_v
  change ValidElem ctx_w val at hval_v
  change (encode c_tot).width ≤ D_unit ctx_w B_all at hct_w
  change s_rsTot.length ≤ arrayWidthBound ctx_p L + s_len at hrsTot_len
  obtain ⟨_, hDu_nd_le, hDu_tot_le⟩ := p4_dunit_bounds grc B_tot
  change D_unit ctx_w B_nd ≤ D_unit ctx_w B_all at hDu_nd_le
  change D_unit ctx_w B_tot ≤ D_unit ctx_w B_all at hDu_tot_le
  have hWb_ge4 : 4 ≤ W_base := by dsimp only [W_base]; omega
  have hDu_le_Wb : D_unit ctx_w B_all ≤ W_base := by dsimp only [W_base]; omega
  have hW2_le_4P : 200 * W_base + 200 ≤ 4 ^ (p4_kMax + 4) * P_big := p4_W2_le_4P hWb_ge4
  have h4P_le_Csum : 4 ^ (p4_kMax + 4) * P_big ≤ p4_Csum * (4 ^ (p4_kMax + 4) * P_big) :=
    Nat.le_mul_of_pos_left _ (by dsimp only [p4_Csum]; omega)
  let A_arr := s_len + u.length + arrayWidthBound ctx_p L + memWidthBound ctx_w Mlen_br +
    arrayWidthBound ctx_w L + arrayWidthBound ctx_w N
  let K_big := p4_Csum * (4 ^ (p4_kMax + 4) * P_big)
  have hC : A_arr + 50 * K_big + 4 ≤ S_tot := by
    have hC4 : 50 * (p4_Csum * (4 ^ (p4_kMax + 4) * P_big)) + 4 ≤ p4_COut * P_big := p4_Csum_le_COut4 hWb_ge4
    dsimp only [S_tot, A_arr, K_big]; omega
  rcases hwr1_eq : runScanFn 11 0 2 0 (cn0, rs_nd) with ⟨cn1, rs_nd1⟩
  rcases hwr2_eq : runScanFn 11 1 2 1 (cn1, rs_nd1) with ⟨cn2, rs_nd2⟩
  have hwr_v := nodeRowWrite_valid hv_ndr (le_trans hr.le (le_max_left _ _)) hlam_v hval_v
  dsimp only at hwr_v; rw [hwr1_eq] at hwr_v; rw [hwr2_eq] at hwr_v
  have hN_sz : N.size ≤ D_unit ctx_w B_all := by
    have h1 : N ≤ B_all := (le_max_left _ _).trans (le_max_right _ _)
    have h2 := Nat.size_le_size h1
    unfold D_unit ctrlWidthBound numIRegs; omega
  have hcn_w : (encode c_nd).width ≤ D_unit ctx_w B_all :=
    (width_encode_ctrl_le hv_ndr.1).trans ((ctrlWidth_le_dunit ctx_w B_nd).trans hDu_nd_le)
  have hcw'_w : (encode st_wk'.1).width ≤ D_unit ctx_w B_all :=
    (width_encode_ctrl_le hv_wk'.1.1).trans ((ctrlWidth_le_dunit ctx_w B_tot).trans hDu_tot_le)
  have hlam_w : (encode lam).width ≤ D_unit ctx_w B_all :=
    (width_encode_validElem_le' hlam_v).trans (elemWidth_le_dunit ctx_w B_all)
  have hval_w : (encode val).width ≤ D_unit ctx_w B_all :=
    (width_encode_validElem_le' hval_v).trans (elemWidth_le_dunit ctx_w B_all)
  have hcn0_w : (encode cn0).width ≤ D_unit ctx_w B_all :=
    (width_encode_ctrl_le hwr_v.1.1).trans ((ctrlWidth_le_dunit ctx_w B_nd).trans hDu_nd_le)
  have hcn2_w : (encode cn2).width ≤ D_unit ctx_w B_all :=
    (width_encode_ctrl_le hwr_v.2.2.1).trans ((ctrlWidth_le_dunit ctx_w B_nd).trans hDu_nd_le)
  let saved3 := ((grc, c_tot), (r + 1, st_wk'.1))
  have hsaved2_w : (encode saved2).width ≤ 10 * W_base := by
    have hr_sz : r.size ≤ D_unit ctx_w B_all := (Nat.size_le_size hr.le).trans hN_sz
    change ((encode grc).width + (encode c_tot).width + 1) +
      ((encode r).width + ((encode c_nd).width + ((encode st_wk'.1).width + (encode lam).width + 1) + 1) + 1) + 1 ≤ 10 * W_base
    rw [width_encode_nat]; dsimp only [W_base]; omega
  have hsaved3_w : (encode saved3).width ≤ 8 * W_base := by
    have hr1_sz : (r + 1).size ≤ D_unit ctx_w B_all := (Nat.size_le_size hr).trans hN_sz
    change ((encode grc).width + (encode c_tot).width + 1) +
      ((encode (r + 1)).width + (encode st_wk'.1).width + 1) + 1 ≤ 8 * W_base
    rw [width_encode_nat]; dsimp only [W_base]; omega
  have hrs_nd_len : (arrayBits (rs_nd.map encode)).length ≤ arrayWidthBound ctx_w N :=
    arrayBits_rows_length_le hv_ndr.2.1 hv_ndr.2.2
  have hrs_nd2_len : (arrayBits (rs_nd2.map encode)).length ≤ arrayWidthBound ctx_w N :=
    arrayBits_rows_length_le hwr_v.2.2.2.1 hwr_v.2.2.2.2
  have hswk'_len : s_wk'.length ≤ arrayWidthBound ctx_w L + memWidthBound ctx_w Mlen_br + arrayWidthBound ctx_p L + s_len := by
    have h1 := arrayBits_rows_length_le hv_wk'.1.2.1 hv_wk'.1.2.2
    have h2 := arrayBits_mem_length_le hv_wk'.2.1 hv_wk'.2.2.1
    simp only [s_wk', List.length_append]; omega
  have hS3_raw : SpaceRuns
      (restore.seq (pairTag.seq (nodePrepWriteM.seq (showArrM.seq (unpairTag.seq (stash.seq
        (writeLamM.seq (writeValM.seq (restore.seq (pairTag.seq nodeAfterWriteM))))))))))
      (io ((encode val).bits ++ s_wk') ((encode saved2).bits ++ u_nd))
      (io ((encode hdr_next).bits ++ rest_next) u)
      ((p4_C_w1 + p4_C_w2 + 20) * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * 4 ^ (p4_kMax + 4) * P_big) (S_tot - 4) := by
    have hb1 := restore_space (encode saved2) ((encode val).bits ++ s_wk') u_nd
    have hb2 := pairTag_space (encode saved2) (encode val) s_wk' u_nd
    have hb3 := p4_hM_pw (saved2, val) s_wk' u_nd
    have hb4 := showArrM_space (encode (saved3, cn0)) (rs_nd.map encode) s_wk' u (10 * W_base) (rowWidthBound ctx_w)
      (by change (encode saved3).width + (encode cn0).width + 1 ≤ 10 * W_base; dsimp only [W_base] at hcn0_w ⊢; omega)
      (fun t ht => by obtain ⟨rw0, hrw0, rfl⟩ := List.mem_map.mp ht; exact width_encode_row_le (hv_ndr.2.2 rw0 hrw0))
    rw [List.length_map, hv_ndr.2.1] at hb4
    have hb5 := unpairTag_space (encode saved3) (encode cn0) (arrayBits (rs_nd.map encode) ++ s_wk') u
    have hb6 := stash_space (encode saved3) ((encode cn0).bits ++ (arrayBits (rs_nd.map encode) ++ s_wk')) u
    have hb7 := p4_hM_w1 ctx_w N B_nd cn0 rs_nd s_wk' ((encode saved3).bits ++ u) hwr_v.1
    rw [hwr1_eq] at hb7
    have hb8 := p4_hM_w2 ctx_w N B_nd cn1 rs_nd1 s_wk' ((encode saved3).bits ++ u) hwr_v.2.1
    rw [hwr2_eq] at hb8
    have hb9 := restore_space (encode saved3) ((encode cn2).bits ++ (arrayBits (rs_nd2.map encode) ++ s_wk')) u
    have hb10 := pairTag_space (encode saved3) (encode cn2) (arrayBits (rs_nd2.map encode) ++ s_wk') u
    have hb11 := p4_hM_awr (saved3, cn2) (arrayBits (rs_nd2.map encode) ++ s_wk') u
    have hp_pw : ((encode (saved2, val)).width + 2) ^ p4_k_pw ≤ 4 ^ (p4_kMax + 4) * P_big :=
      p4_pow_le_4P hWb_ge4 (by change (encode saved2).width + (encode val).width + 1 ≤ 20 * W_base; dsimp only [W_base] at hval_w ⊢; omega)
        (by dsimp only [p4_kMax, p4_kPT]; omega)
    have hp_awr : ((encode (saved3, cn2)).width + 2) ^ p4_k_awr ≤ 4 ^ (p4_kMax + 4) * P_big :=
      p4_pow_le_4P hWb_ge4 (by change (encode saved3).width + (encode cn2).width + 1 ≤ 20 * W_base; dsimp only [W_base] at hcn2_w ⊢; omega)
        (by dsimp only [p4_kMax, p4_kPT]; omega)
    have hp_w1 : D_unit ctx_w B_nd ^ p4_k_w1 ≤ 4 ^ (p4_kMax + 4) * P_big :=
      (Nat.pow_le_pow_left (by omega) p4_k_w1).trans
        (p4_pow_le_4P hWb_ge4 (v := D_unit ctx_w B_all) (by dsimp only [W_base]; omega) (by dsimp only [p4_kMax, p4_kVM]; omega))
    have hp_w2 : D_unit ctx_w B_nd ^ p4_k_w2 ≤ 4 ^ (p4_kMax + 4) * P_big :=
      (Nat.pow_le_pow_left (by omega) p4_k_w2).trans
        (p4_pow_le_4P hWb_ge4 (v := D_unit ctx_w B_all) (by dsimp only [W_base]; omega) (by dsimp only [p4_kMax, p4_kVM]; omega))
    have hfac_pos : 1 ≤ (Mlen_br + L + N + 1) * (L + 1) ^ 2 :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_pow 2 (L + 1) (Nat.succ_pos L))
    have hrw := rowWidth_le_dunit ctx_w B_all
    have harr_nd : N * (2 * rowWidthBound ctx_w + 1) + 1 = arrayWidthBound ctx_w N := rfl
    have hCw1 : p4_C_w1 * D_unit ctx_w B_nd ^ p4_k_w1 ≤ p4_Csum * (4 ^ (p4_kMax + 4) * P_big) :=
      Nat.mul_le_mul (by dsimp only [p4_Csum]; omega) hp_w1
    have hCw2 : p4_C_w2 * D_unit ctx_w B_nd ^ p4_k_w2 ≤ p4_Csum * (4 ^ (p4_kMax + 4) * P_big) :=
      Nat.mul_le_mul (by dsimp only [p4_Csum]; omega) hp_w2
    have hpw_w : (encode (saved2, val)).width ≤ 12 * W_base := by
      change (encode saved2).width + (encode val).width + 1 ≤ _
      linarith only [hsaved2_w, hval_w, hDu_le_Wb, hWb_ge4]
    have hawr_w : (encode (saved3, cn2)).width ≤ 10 * W_base := by
      change (encode saved3).width + (encode cn2).width + 1 ≤ _
      linarith only [hsaved3_w, hcn2_w, hDu_le_Wb, hWb_ge4]
    have hund_len : u_nd.length ≤ arrayWidthBound ctx_w N + u.length := by
      simp only [u_nd, List.length_append, arrayBits_reverse_length]; linarith only [hrs_nd_len]
    have hs1 := to_S (S_tot - 4) hb1 (by simp only [List.length_append, Tree.bits_length]; refine p4_S4_max2 hC ?_ ?_ ?_ <;> dsimp only [A_arr, K_big] <;> linarith only [hsaved2_w, hval_w, hswk'_len, hund_len, hDu_le_Wb, hW2_le_4P, h4P_le_Csum])
    have hs2 := to_S (S_tot - 4) hb2 (by refine p4_S4_max0 hC ?_ ?_ <;> dsimp only [A_arr, K_big] <;> linarith only [hsaved2_w, hval_w, hswk'_len, hund_len, hDu_le_Wb, hW2_le_4P, h4P_le_Csum])
    have hs3 := to_S (S_tot - 4) hb3 (by refine p4_S4_max hC ?_ ?_ ?_ <;> dsimp only [A_arr, K_big] <;> linarith only [hpw_w, hswk'_len, hund_len, hp_pw, hW2_le_4P, h4P_le_Csum])
    have hs4 := to_S (S_tot - 4) hb4 (by rw [harr_nd]; refine p4_S4_max3 hC ?_ ?_ ?_ <;> dsimp only [A_arr, K_big] <;> linarith only [hswk'_len, hrw, hDu_le_Wb, hW2_le_4P, h4P_le_Csum])
    have hs5 := to_S (S_tot - 4) hb5 (by simp only [List.length_append]; refine p4_S4_max0 hC ?_ ?_ <;> dsimp only [A_arr, K_big] <;> linarith only [hsaved3_w, hcn0_w, hrs_nd_len, hswk'_len, hDu_le_Wb, hW2_le_4P, h4P_le_Csum])
    have hs6 := to_S (S_tot - 4) hb6 (by simp only [List.length_append, Tree.bits_length]; refine p4_S4_max2 hC ?_ ?_ ?_ <;> dsimp only [A_arr, K_big] <;> linarith only [hsaved3_w, hcn0_w, hrs_nd_len, hswk'_len, hDu_le_Wb, hW2_le_4P, h4P_le_Csum])
    have hs7 := to_S (S_tot - 4) hb7 (by simp only [List.length_append, Tree.bits_length]; refine p4_S4_lin hC ?_; simp only [add_max_eq, max_add_eq]; apply max_le <;> dsimp only [A_arr, K_big] <;> linarith only [hswk'_len, hsaved3_w, hCw1, hW2_le_4P, h4P_le_Csum])
    have hs8 := to_S (S_tot - 4) hb8 (by simp only [List.length_append, Tree.bits_length]; refine p4_S4_lin hC ?_; simp only [add_max_eq, max_add_eq]; apply max_le <;> dsimp only [A_arr, K_big] <;> linarith only [hswk'_len, hsaved3_w, hCw2, hW2_le_4P, h4P_le_Csum])
    have hs9 := to_S (S_tot - 4) hb9 (by simp only [List.length_append, Tree.bits_length]; refine p4_S4_max2 hC ?_ ?_ ?_ <;> dsimp only [A_arr, K_big] <;> linarith only [hsaved3_w, hcn2_w, hrs_nd2_len, hswk'_len, hDu_le_Wb, hW2_le_4P, h4P_le_Csum])
    have hs10 := to_S (S_tot - 4) hb10 (by simp only [List.length_append]; refine p4_S4_max0 hC ?_ ?_ <;> dsimp only [A_arr, K_big] <;> linarith only [hsaved3_w, hcn2_w, hrs_nd2_len, hswk'_len, hDu_le_Wb, hW2_le_4P, h4P_le_Csum])
    have hs11 := to_S (S_tot - 4) hb11 (by simp only [List.length_append]; refine p4_S4_max hC ?_ ?_ ?_ <;> dsimp only [A_arr, K_big] <;> linarith only [hawr_w, hrs_nd2_len, hswk'_len, hp_awr, hW2_le_4P, h4P_le_Csum])
    have hseq := seq_S hs1 (seq_S hs2 (seq_S hs3 (seq_S hs4
      (seq_S hs5 (seq_S hs6 (seq_S hs7 (seq_S hs8 (seq_S hs9 (seq_S hs10 hs11)))))))))
    have hfin_hdr : ((saved3.1, (saved3.2.1, (cn2, saved3.2.2))) : NodeLoopHdr) = hdr_next := by
      dsimp only [hdr_next, res2, saved3]; rw [hwr1_eq, hwr2_eq]
    have hfin_rest : arrayBits (rs_nd2.map encode) ++ s_wk' = rest_next := by
      dsimp only [rest_next, res2]; rw [hwr1_eq, hwr2_eq]
    rw [hfin_hdr, hfin_rest] at hseq
    refine hseq.mono ?_ le_rfl
    have h1 : N * (6 * rowWidthBound ctx_w + 6) ≤ 10 * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * 4 ^ (p4_kMax + 4) * P_big := by
      have h1a : 6 * rowWidthBound ctx_w + 6 ≤ 4 ^ (p4_kMax + 4) * P_big := by dsimp only [W_base] at hW2_le_4P ⊢; omega
      have h1b : N ≤ (Mlen_br + L + N + 1) * (L + 1) ^ 2 :=
        le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.one_le_pow 2 (L + 1) (Nat.succ_pos L)))
      calc N * (6 * rowWidthBound ctx_w + 6)
          ≤ ((Mlen_br + L + N + 1) * (L + 1) ^ 2) * (4 ^ (p4_kMax + 4) * P_big) := Nat.mul_le_mul h1b h1a
        _ ≤ 10 * (((Mlen_br + L + N + 1) * (L + 1) ^ 2) * (4 ^ (p4_kMax + 4) * P_big)) :=
            Nat.le_mul_of_pos_left _ (by decide)
        _ = 10 * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * 4 ^ (p4_kMax + 4) * P_big := by simp only [mul_assoc]
    have hN1 : N + 1 ≤ (Mlen_br + L + N + 1) * (L + 1) ^ 2 :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.one_le_pow 2 (L + 1) (Nat.succ_pos L)))
    have hw1t : p4_C_w1 * (N + 1) ^ 1 * D_unit ctx_w B_nd ^ p4_k_w1 ≤
        p4_C_w1 * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * 4 ^ (p4_kMax + 4) * P_big := by
      rw [pow_one]
      calc _ ≤ p4_C_w1 * ((Mlen_br + L + N + 1) * (L + 1) ^ 2) * (4 ^ (p4_kMax + 4) * P_big) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left p4_C_w1 hN1) hp_w1
        _ = _ := by simp only [mul_assoc]
    have hw2t : p4_C_w2 * (N + 1) ^ 1 * D_unit ctx_w B_nd ^ p4_k_w2 ≤
        p4_C_w2 * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * 4 ^ (p4_kMax + 4) * P_big := by
      rw [pow_one]
      calc _ ≤ p4_C_w2 * ((Mlen_br + L + N + 1) * (L + 1) ^ 2) * (4 ^ (p4_kMax + 4) * P_big) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left p4_C_w2 hN1) hp_w2
        _ = _ := by simp only [mul_assoc]
    have h3 : 4 ^ (p4_kMax + 4) * P_big ≤ (Mlen_br + L + N + 1) * (L + 1) ^ 2 * 4 ^ (p4_kMax + 4) * P_big := by
      have h := Nat.le_mul_of_pos_left (4 ^ (p4_kMax + 4) * P_big) hfac_pos
      rwa [← mul_assoc] at h
    have hdist : (p4_C_w1 + p4_C_w2 + 20) * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * 4 ^ (p4_kMax + 4) * P_big =
        p4_C_w1 * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * 4 ^ (p4_kMax + 4) * P_big +
        p4_C_w2 * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * 4 ^ (p4_kMax + 4) * P_big +
        10 * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * 4 ^ (p4_kMax + 4) * P_big +
        10 * ((Mlen_br + L + N + 1) * (L + 1) ^ 2 * 4 ^ (p4_kMax + 4) * P_big) := by
      simp only [show p4_C_w1 + p4_C_w2 + 20 = p4_C_w1 + p4_C_w2 + 10 + 10 from rfl, add_mul, mul_assoc]
    have hZ0 : 0 ≤ (Mlen_br + L + N + 1) * (L + 1) ^ 2 * 4 ^ (p4_kMax + 4) * P_big := Nat.zero_le _
    linarith only [h1, hw1t, hw2t, h3, hp_pw, hp_awr, hsaved2_w, hsaved3_w, hW2_le_4P, hdist, hZ0]
  exact (TwoZoneProg.liftR_runs (inner := innerMachine) (l := io [] []) (L₀ := L_node) hS3_raw).mono
    le_rfl le_rfl (by rw [width_io_two]; exact Nat.zero_le _) le_rfl le_rfl

private lemma nodeBody_step
    (grc : GroupRunCtx) (hok : grc.Ok)
    (B_tot Mlen_br W_node L_node S0_node s_len r : ℕ)
    (c_tot c_nd : Ctrl) (rs_nd : List Row) (st_wk : MemState) (s_rsTot u : Word)
    (hr : r < grc.N)
    (hM0_pos : 0 < grc.p ^ (grc.e_w + 1))
    (hv_ndr : ValidState (grc.p ^ (grc.e_w + 1), grc.fRem) grc.N
      (max grc.N (max grc.p (grc.p ^ grc.e_w))) c_nd rs_nd)
    (hv_wkr : ValidMemState (grc.p ^ (grc.e_w + 1), grc.fRem) (grc.K_deg + 1) B_tot Mlen_br st_wk)
    (hct_w : (encode c_tot).width ≤ D_unit (grc.p ^ (grc.e_w + 1), grc.fRem)
      (max B_tot (max grc.N (max grc.p (grc.p ^ grc.e_w)))))
    (hrsTot_len : s_rsTot.length ≤ arrayWidthBound (grc.p, grc.fRem) (grc.K_deg + 1) + s_len)
    (hmc_ok : (mkGroupMaskCtx grc (evalNodeBasesFn ((mkGroupNodeEvalInput grc r, []), st_wk)).1.2).Ok)
    (hmc_bd : ∀ mask < 2 ^ grc.gd.σCodes.length, tauMaskValidCodes grc.gd.σCodes mask = true →
      let inp := buildNodeInput grc.gd.toSpec grc.p grc.e_w grc.m grc.fRem
        (rOne (grc.p ^ (grc.e_w + 1)) grc.m)
        (mkGroupMaskCtx grc (evalNodeBasesFn ((mkGroupNodeEvalInput grc r, []), st_wk)).1.2).basePairs
        (decodeTauMask grc.gd.toSpec.σ.length mask)
      (encode inp).width ≤ W_node ∧ innerTime inp ≤ L_node ∧ innerSpace inp ≤ S0_node) :
    let ctx_p : RingCtx := (grc.p, grc.fRem)
    let ctx_w : RingCtx := (grc.p ^ (grc.e_w + 1), grc.fRem)
    let L := grc.K_deg + 1
    let N := grc.N
    let B_all := max B_tot (max N (max grc.p (grc.p ^ grc.e_w)))
    let W_base := (encode grc).width + D_unit ctx_w B_all + W_node + 4
    let P_big := (W_base + 2) ^ p4_kOut
    let S_tot := s_len + u.length + arrayWidthBound ctx_p L + memWidthBound ctx_w Mlen_br +
      arrayWidthBound ctx_w L + arrayWidthBound ctx_w N + p4_COut * P_big
    let S0_tot := max S0_node (p4_COut * P_big)
    let hdr_r : NodeLoopHdr := ((grc, c_tot), (r, (c_nd, st_wk.1)))
    let rest_r := arrayBits (rs_nd.map encode) ++
      (arrayBits (st_wk.2.1.map encode) ++ (arrayBits (st_wk.2.2.map encode) ++ s_rsTot))
    let nd1 := nodeEvalWriteStepFn grc (r, (c_nd, rs_nd), st_wk)
    let hdr_1 : NodeLoopHdr := ((grc, c_tot), (nd1.1, (nd1.2.1.1, nd1.2.2.1)))
    let rest_1 := arrayBits (nd1.2.1.2.map encode) ++
      (arrayBits (nd1.2.2.2.1.map encode) ++ (arrayBits (nd1.2.2.2.2.map encode) ++ s_rsTot))
    nodeLoopBodyProg.Runs (S_tot - 4) L_node S0_tot
      (io ((encode hdr_r).bits ++ rest_r) u) (io [] [])
      (io ((encode hdr_1).bits ++ rest_1) u) (io [] [])
      ((p4_C_ev + p4_C_w1 + p4_C_w2 + 100) * (Mlen_br + L + N + 1) * (L + 1) ^ 2 *
        (2 ^ grc.gd.σCodes.length + 1) * 4 ^ (p4_kMax + 4) * P_big)
      (2 ^ grc.gd.σCodes.length) := by
  intro ctx_p ctx_w L N B_all W_base P_big S_tot S0_tot hdr_r rest_r nd1 hdr_1 rest_1
  let B_nd := max N (max grc.p (grc.p ^ grc.e_w))
  change ValidState ctx_w N B_nd c_nd rs_nd at hv_ndr
  change ValidMemState ctx_w L B_tot Mlen_br st_wk at hv_wkr
  change (encode c_tot).width ≤ D_unit ctx_w B_all at hct_w
  change s_rsTot.length ≤ arrayWidthBound ctx_p L + s_len at hrsTot_len
  let nei := mkGroupNodeEvalInput grc r
  let evRes := evalNodeBasesFn ((nei, []), st_wk)
  let pairs := evRes.1.2
  let st_wk' := evRes.2
  let mc := mkGroupMaskCtx grc pairs
  let val := maskLoopFn mc
  let s_wk' := arrayBits (st_wk'.2.1.map encode) ++ (arrayBits (st_wk'.2.2.map encode) ++ s_rsTot)
  let saved2 := ((grc, c_tot), (r, (c_nd, (st_wk'.1, nei.lam))))
  let u_nd := arrayBits (rs_nd.map encode).reverse ++ u
  let A_arr := s_len + u.length + arrayWidthBound ctx_p L + memWidthBound ctx_w Mlen_br +
    arrayWidthBound ctx_w L + arrayWidthBound ctx_w N
  have hev_v := evalNodeBasesFn_valid (inp := nei) hv_wkr
  have hev_len : pairs.length = grc.cEList.length := hev_v.2.1
  have hev_pr_v : ∀ pr ∈ pairs, ValidElem ctx_w pr.1 ∧ ValidElem ctx_w pr.2 := hev_v.2.2.1
  have hv_wk' : ValidMemState ctx_w L B_tot Mlen_br st_wk' := hev_v.2.2.2
  obtain ⟨hlam_v, _, _, _⟩ := p4_nei_valid_and_width grc hok B_tot W_node r hM0_pos
  change ValidElem ctx_w nei.lam at hlam_v
  obtain ⟨_, hmc_w⟩ := p4_pairs_mc_width grc hok B_tot W_node hM0_pos pairs hev_len hev_pr_v
  have hval_v : ValidElem ctx_w val := p4_validElem_maskLoopFn mc hM0_pos hok.2.2.2.2.2.1.symm
  obtain ⟨_, hDu_nd_le, hDu_tot_le⟩ := p4_dunit_bounds grc B_tot
  change D_unit ctx_w B_nd ≤ D_unit ctx_w B_all at hDu_nd_le
  change D_unit ctx_w B_tot ≤ D_unit ctx_w B_all at hDu_tot_le
  have hN_sz : N.size ≤ D_unit ctx_w B_all := by
    have h1 : N ≤ B_all := (le_max_left _ _).trans (le_max_right _ _)
    have h2 := Nat.size_le_size h1
    unfold D_unit ctrlWidthBound numIRegs; omega
  have hsaved2_w : (encode saved2).width ≤ 10 * W_base := by
    have hcn_w : (encode c_nd).width ≤ D_unit ctx_w B_all :=
      (width_encode_ctrl_le hv_ndr.1).trans ((ctrlWidth_le_dunit ctx_w B_nd).trans hDu_nd_le)
    have hcw'_w : (encode st_wk'.1).width ≤ D_unit ctx_w B_all :=
      (width_encode_ctrl_le hv_wk'.1.1).trans ((ctrlWidth_le_dunit ctx_w B_tot).trans hDu_tot_le)
    have hlam_w : (encode nei.lam).width ≤ D_unit ctx_w B_all :=
      (width_encode_validElem_le' hlam_v).trans (elemWidth_le_dunit ctx_w B_all)
    have hr_sz : r.size ≤ D_unit ctx_w B_all := (Nat.size_le_size hr.le).trans hN_sz
    change ((encode grc).width + (encode c_tot).width + 1) +
      ((encode r).width + ((encode c_nd).width + ((encode st_wk'.1).width + (encode nei.lam).width + 1) + 1) + 1) + 1 ≤ 10 * W_base
    rw [width_encode_nat]; dsimp only [W_base]; omega
  have hsu_len : s_wk'.length + ((encode saved2).bits ++ u_nd).length ≤ A_arr + 20 * W_base := by
    have h1 := arrayBits_rows_length_le hv_wk'.1.2.1 hv_wk'.1.2.2
    have h2 := arrayBits_mem_length_le hv_wk'.2.1 hv_wk'.2.2.1
    have h3 := arrayBits_rows_length_le hv_ndr.2.1 hv_ndr.2.2
    simp only [s_wk', u_nd, List.length_append, Tree.bits_length, arrayBits_reverse_length, A_arr]
    omega
  have hS1 : (TwoZoneProg.liftR (inner := innerMachine)
      (hideArrM.seq (nodePrepEvalM.seq (unpairTag.seq (stash.seq (evalNodeBasesM.seq
        (restore.seq (pairTag.seq (nodePrepMaskM.seq (unpairTag.seq stash)))))))))).Runs
      (S_tot - 4) L_node S0_tot
      (io ((encode hdr_r).bits ++ rest_r) u) (io [] [])
      (io ((encode mc).bits ++ s_wk') ((encode saved2).bits ++ u_nd)) (io [] [])
      ((p4_C_ev + 20) * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * 4 ^ (p4_kMax + 4) * P_big) 0 :=
    nodeBody_step1 grc hok B_tot Mlen_br W_node L_node S0_node s_len r
      c_tot c_nd rs_nd st_wk s_rsTot u hr hM0_pos hv_ndr hv_wkr hct_w hrsTot_len
  have hS2 : maskLoopProg.Runs (S_tot - 4) L_node S0_tot
      (io ((encode mc).bits ++ s_wk') ((encode saved2).bits ++ u_nd)) (io [] [])
      (io ((encode val).bits ++ s_wk') ((encode saved2).bits ++ u_nd)) (io [] [])
      ((2 ^ grc.gd.σCodes.length + 1) * 4 ^ (p4_kMax + 4) * P_big) (2 ^ grc.gd.σCodes.length) :=
    nodeBody_step2 grc hok B_tot W_node L_node S0_node A_arr pairs
      s_wk' ((encode saved2).bits ++ u_nd) hmc_ok hmc_bd hmc_w hsu_len
  have hS3 : (TwoZoneProg.liftR (inner := innerMachine)
      (restore.seq (pairTag.seq (nodePrepWriteM.seq (showArrM.seq (unpairTag.seq (stash.seq
        (writeLamM.seq (writeValM.seq (restore.seq (pairTag.seq nodeAfterWriteM))))))))))).Runs
      (S_tot - 4) L_node S0_tot
      (io ((encode val).bits ++ s_wk') ((encode saved2).bits ++ u_nd)) (io [] [])
      (io ((encode hdr_1).bits ++ rest_1) u) (io [] [])
      ((p4_C_w1 + p4_C_w2 + 20) * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * 4 ^ (p4_kMax + 4) * P_big) 0 :=
    nodeBody_step3 grc B_tot Mlen_br W_node L_node S0_node s_len r
      c_tot c_nd rs_nd st_wk' nei.lam val s_rsTot u hr hv_ndr hv_wk' hlam_v hval_v hct_w hrsTot_len
  have h123 := TwoZoneProg.seq_runs (TwoZoneProg.seq_runs hS1 hS2) hS3
  refine h123.mono (by simp) (by simp) (by simp) ?_ (by omega)
  have hfac_pos : 1 ≤ (Mlen_br + L + N + 1) * (L + 1) ^ 2 :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_pow 2 (L + 1) (Nat.succ_pos L))
  have h1_le_2s : 1 ≤ 2 ^ grc.gd.σCodes.length + 1 := Nat.succ_pos _
  have hS1_le : (p4_C_ev + 20) * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * 4 ^ (p4_kMax + 4) * P_big ≤
      (p4_C_ev + 20) * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * (2 ^ grc.gd.σCodes.length + 1) * 4 ^ (p4_kMax + 4) * P_big := by
    have h := Nat.mul_le_mul_right (4 ^ (p4_kMax + 4) * P_big)
      (Nat.le_mul_of_pos_right ((p4_C_ev + 20) * (Mlen_br + L + N + 1) * (L + 1) ^ 2) h1_le_2s)
    simpa only [mul_assoc] using h
  have hS2_le : (2 ^ grc.gd.σCodes.length + 1) * 4 ^ (p4_kMax + 4) * P_big ≤
      (Mlen_br + L + N + 1) * (L + 1) ^ 2 * (2 ^ grc.gd.σCodes.length + 1) * 4 ^ (p4_kMax + 4) * P_big := by
    have h := Nat.le_mul_of_pos_left ((2 ^ grc.gd.σCodes.length + 1) * 4 ^ (p4_kMax + 4) * P_big) hfac_pos
    simpa only [mul_assoc] using h
  have hS3_le : (p4_C_w1 + p4_C_w2 + 20) * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * 4 ^ (p4_kMax + 4) * P_big ≤
      (p4_C_w1 + p4_C_w2 + 20) * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * (2 ^ grc.gd.σCodes.length + 1) * 4 ^ (p4_kMax + 4) * P_big := by
    have h := Nat.mul_le_mul_right (4 ^ (p4_kMax + 4) * P_big)
      (Nat.le_mul_of_pos_right ((p4_C_w1 + p4_C_w2 + 20) * (Mlen_br + L + N + 1) * (L + 1) ^ 2) h1_le_2s)
    simpa only [mul_assoc] using h
  have hG_dist : (p4_C_ev + p4_C_w1 + p4_C_w2 + 100) * (Mlen_br + L + N + 1) * (L + 1) ^ 2 *
      (2 ^ grc.gd.σCodes.length + 1) * 4 ^ (p4_kMax + 4) * P_big =
      (p4_C_ev + 20) * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * (2 ^ grc.gd.σCodes.length + 1) * 4 ^ (p4_kMax + 4) * P_big +
      (p4_C_w1 + p4_C_w2 + 20) * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * (2 ^ grc.gd.σCodes.length + 1) * 4 ^ (p4_kMax + 4) * P_big +
      60 * ((Mlen_br + L + N + 1) * (L + 1) ^ 2 * (2 ^ grc.gd.σCodes.length + 1) * 4 ^ (p4_kMax + 4) * P_big) := by
    simp only [show p4_C_ev + p4_C_w1 + p4_C_w2 + 100 = (p4_C_ev + 20) + (p4_C_w1 + p4_C_w2 + 20) + 60 by omega, add_mul, mul_assoc]
  omega

/-! ### Standalone Phase 4 Theorem (`grpPhase4_runs`) -/

theorem grpPhase4_runs :
    ∃ C k : ℕ,
      ∀ (grc : GroupRunCtx) (_ : grc.Ok)
        (B_tot Mlen_br : ℕ) (c_tot : Ctrl) (rs_tot : List Row) (mem_br : List RingElem)
        (s u : Word) (W_node L_node S0_node : ℕ),
        let ctx_p : RingCtx := (grc.p, grc.fRem)
        let ctx_w : RingCtx := (grc.p ^ (grc.e_w + 1), grc.fRem)
        let L := grc.K_deg + 1
        let N := grc.N
        let B_nd := max N (max grc.p (grc.p ^ grc.e_w))
        let W_base := (encode grc).width + D_unit ctx_w (max B_tot B_nd) + W_node + 4
        let c_work0 := liftCtxCtrl ctx_w.1 c_tot
        let rs_work0 := List.replicate L (mkZeroRow ctx_w)
        let st_b1 := (groupUnitsFn (grc.gui, (c_work0, rs_work0, mem_br))).2
        let c_node0 := mkInitCtrl ctx_w N grc.p 0
        let rs_node0 := List.replicate N (mkZeroRow ctx_w)
        let s_rsTot := arrayBits (rs_tot.map encode) ++ s
        let ndAt : ℕ → ℕ × (Ctrl × List Row) × MemState := fun r =>
          (nodeEvalWriteStepFn grc)^[r] (0, (c_node0, rs_node0), st_b1)
        let hdrAt : ℕ → NodeLoopHdr := fun r => ((grc, c_tot), ((ndAt r).1, ((ndAt r).2.1.1, (ndAt r).2.2.1)))
        let restAt : ℕ → Word := fun r =>
          arrayBits ((ndAt r).2.1.2.map encode) ++
            (arrayBits ((ndAt r).2.2.2.1.map encode) ++ (arrayBits ((ndAt r).2.2.2.2.map encode) ++ s_rsTot))
        ValidMemState ctx_p L B_tot Mlen_br (c_tot, rs_tot, mem_br) →
        grc.K_deg ≤ B_tot →
        (∀ r < N,
          let st_r := (ndAt r).2.2
          let pairs_r := (evalNodeBasesFn ((mkGroupNodeEvalInput grc r, []), st_r)).1.2
          let mc_r := mkGroupMaskCtx grc pairs_r
          mc_r.Ok ∧
          ∀ mask < 2 ^ grc.gd.σCodes.length, tauMaskValidCodes grc.gd.σCodes mask = true →
            let inp := buildNodeInput grc.gd.toSpec grc.p grc.e_w grc.m grc.fRem (rOne ctx_w.1 grc.m)
              mc_r.basePairs (decodeTauMask grc.gd.toSpec.σ.length mask)
            (encode inp).width ≤ W_node ∧ innerTime inp ≤ L_node ∧ innerSpace inp ≤ S0_node) →
        (ctrlWhileTZ nodeLoopCondM nodeLoopBodyProg).Runs
          (s.length + u.length + arrayWidthBound ctx_p L + memWidthBound ctx_w Mlen_br +
            arrayWidthBound ctx_w L + arrayWidthBound ctx_w N + C * (W_base + 2) ^ k)
          L_node
          (max S0_node (C * (W_base + 2) ^ k))
          (io ((encode (hdrAt 0)).bits ++ restAt 0) u) (io [] [])
          (io ((encode (hdrAt N)).bits ++ restAt N) u) (io [] [])
          (C * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * (N + 1) * (2 ^ grc.gd.σCodes.length + 1) * (W_base + 2) ^ k)
          (N * 2 ^ grc.gd.σCodes.length) := by
  refine ⟨p4_COut, p4_kOut, fun grc hok B_tot Mlen_br c_tot rs_tot mem_br s u W_node L_node S0_node hv _hK_Btot hNodes => ?_⟩
  let ctx_p : RingCtx := (grc.p, grc.fRem)
  let ctx_w : RingCtx := (grc.p ^ (grc.e_w + 1), grc.fRem)
  let L := grc.K_deg + 1
  let N := grc.N
  let B_nd := max N (max grc.p (grc.p ^ grc.e_w))
  let B_all := max B_tot B_nd
  let W_base := (encode grc).width + D_unit ctx_w B_all + W_node + 4
  let P_big := (W_base + 2) ^ p4_kOut
  let S_tot := s.length + u.length + arrayWidthBound ctx_p L + memWidthBound ctx_w Mlen_br +
    arrayWidthBound ctx_w L + arrayWidthBound ctx_w N + p4_COut * P_big
  let S0_tot := max S0_node (p4_COut * P_big)
  let c_work0 := liftCtxCtrl ctx_w.1 c_tot
  let rs_work0 := List.replicate L (mkZeroRow ctx_w)
  let st_b1 := (groupUnitsFn (grc.gui, (c_work0, rs_work0, mem_br))).2
  let c_node0 := mkInitCtrl ctx_w N grc.p 0
  let rs_node0 := List.replicate N (mkZeroRow ctx_w)
  let s_rsTot := arrayBits (rs_tot.map encode) ++ s
  let ndAt : ℕ → ℕ × (Ctrl × List Row) × MemState := fun r =>
    (nodeEvalWriteStepFn grc)^[r] (0, (c_node0, rs_node0), st_b1)
  let hdrAt : ℕ → NodeLoopHdr := fun r => ((grc, c_tot), ((ndAt r).1, ((ndAt r).2.1.1, (ndAt r).2.2.1)))
  let restAt : ℕ → Word := fun r =>
    arrayBits ((ndAt r).2.1.2.map encode) ++
      (arrayBits ((ndAt r).2.2.2.1.map encode) ++ (arrayBits ((ndAt r).2.2.2.2.map encode) ++ s_rsTot))
  have hctx_w : ValidRingCtx ctx_w := validRingCtx_lift hv.1.1.2.1
  have hM0_pos : 0 < ctx_w.1 := hctx_w.1
  have hWb_ge4 : 4 ≤ W_base := by dsimp only [W_base]; omega
  change ValidMemState ctx_p L B_tot Mlen_br (c_tot, rs_tot, mem_br) at hv
  obtain ⟨hDu_p_le_w, hDu_nd_le, hDu_tot_le⟩ := p4_dunit_bounds grc B_tot
  change D_unit ctx_p B_tot ≤ D_unit ctx_w B_all at hDu_p_le_w
  change D_unit ctx_w B_nd ≤ D_unit ctx_w B_all at hDu_nd_le
  change D_unit ctx_w B_tot ≤ D_unit ctx_w B_all at hDu_tot_le
  have hct_w : (encode c_tot).width ≤ D_unit ctx_w B_all :=
    (width_encode_ctrl_le hv.1.1).trans ((ctrlWidth_le_dunit ctx_p B_tot).trans hDu_p_le_w)
  have hrsTot_len : s_rsTot.length ≤ arrayWidthBound ctx_p L + s.length := by
    have h := arrayBits_rows_length_le hv.1.2.1 hv.1.2.2
    dsimp only at h
    simp only [s_rsTot, List.length_append]; omega
  have hv_w0 : ValidMemState ctx_w L B_tot Mlen_br (c_work0, rs_work0, mem_br) := by
    have hvl := validMemState_liftCtx (e := grc.e_w) hv
    exact ⟨⟨hvl.1.1, by simp [rs_work0], fun r hr => by
        rw [List.mem_replicate] at hr; rw [hr.2]; exact validRow_mkZeroRow hctx_w⟩,
      hvl.2.1, hvl.2.2.1, hvl.2.2.2⟩
  have hgui_w : (encode grc.gui).width ≤ (encode grc).width := by
    have hgrc_enc : (encode grc).width =
        (((encode grc.p).width + (encode grc.e_w).width + 1) + ((encode grc.m).width + (encode grc.fRem).width + 1) + 1) +
        ((((encode grc.s).width + (encode grc.K_deg).width + 1) + ((encode grc.N).width + (encode grc.dInv).width + 1) + 1) +
         (((encode grc.gd).width + (encode grc.gui).width + 1) +
          (((encode grc.unitSlots).width + (encode grc.expCols).width + 1) +
           ((encode grc.cEList).width + ((encode grc.univBasis).width + (encode grc.pad).width + 1) + 1) + 1) + 1) + 1) + 1 := rfl
    omega
  have hv_b1 : ValidMemState ctx_w L B_tot Mlen_br st_b1 :=
    (groupUnitsFn_nodeMemStep.vp ctx_w L B_tot Mlen_br (encode grc).width grc.gui
      (c_work0, rs_work0, mem_br) hv_w0 hgui_w).1
  have hv_nd0 : ValidState ctx_w N B_nd c_node0 rs_node0 :=
    ⟨validCtrl_mkInitCtrl hctx_w (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)) (Nat.zero_le _),
     by simp [rs_node0], fun r hr => by rw [List.mem_replicate] at hr; rw [hr.2]; exact validRow_mkZeroRow hctx_w⟩
  have hnd_inv : ∀ r ≤ N, (ndAt r).1 = r ∧ ValidState ctx_w N B_nd (ndAt r).2.1.1 (ndAt r).2.1.2 ∧
      ValidMemState ctx_w L B_tot Mlen_br (ndAt r).2.2 :=
    ndAt_inv grc hok B_tot Mlen_br c_node0 rs_node0 st_b1 hM0_pos hv_nd0 hv_b1
  have hNodeCond : ∀ r ≤ N,
      SpaceRuns nodeLoopCondM
        (io ((encode (hdrAt r)).bits ++ restAt r) u)
        (io ((Tree.pair (encode (decide (r < N))) (encode (hdrAt r))).bits ++ restAt r) u)
        (4 ^ (p4_kMax + 4) * P_big) (S_tot - 4) := fun r hr => by
    obtain ⟨hr1, hv_ndr, hv_wkr⟩ := hnd_inv r hr
    have hcn_w : (encode (ndAt r).2.1.1).width ≤ D_unit ctx_w B_all :=
      (width_encode_ctrl_le hv_ndr.1).trans ((ctrlWidth_le_dunit ctx_w B_nd).trans hDu_nd_le)
    have hcw_w : (encode (ndAt r).2.2.1).width ≤ D_unit ctx_w B_all :=
      (width_encode_ctrl_le hv_wkr.1.1).trans ((ctrlWidth_le_dunit ctx_w B_tot).trans hDu_tot_le)
    have hrest_len : (restAt r).length ≤
        arrayWidthBound ctx_w N + arrayWidthBound ctx_w L + memWidthBound ctx_w Mlen_br +
          arrayWidthBound ctx_p L + s.length := by
      have h1 := arrayBits_rows_length_le hv_ndr.2.1 hv_ndr.2.2
      have h2 := arrayBits_rows_length_le hv_wkr.1.2.1 hv_wkr.1.2.2
      have h3 := arrayBits_mem_length_le hv_wkr.2.1 hv_wkr.2.2.1
      simp only [restAt, List.length_append]; omega
    have hstep : SpaceRuns nodeLoopCondM
        (io ((encode (((grc, c_tot), (r, ((ndAt r).2.1.1, (ndAt r).2.2.1))) : NodeLoopHdr)).bits ++ restAt r) u)
        (io ((Tree.pair (encode (decide (r < N)))
          (encode (((grc, c_tot), (r, ((ndAt r).2.1.1, (ndAt r).2.2.1))) : NodeLoopHdr))).bits ++ restAt r) u)
        (4 ^ (p4_kMax + 4) * P_big) (S_tot - 4) :=
      nodeCond_step grc B_tot Mlen_br W_node s.length r
        c_tot (ndAt r).2.1.1 (ndAt r).2.2.1 (restAt r) u hr hct_w hcn_w hcw_w hrest_len
    have hhdr_eq : (((grc, c_tot), (r, ((ndAt r).2.1.1, (ndAt r).2.2.1))) : NodeLoopHdr) = hdrAt r := by
      dsimp only [hdrAt]; rw [hr1]
    rwa [hhdr_eq] at hstep
  let G_nodeBody : ℕ :=
    (p4_C_ev + p4_C_w1 + p4_C_w2 + 100) * (Mlen_br + L + N + 1) * (L + 1) ^ 2 *
      (2 ^ grc.gd.σCodes.length + 1) * 4 ^ (p4_kMax + 4) * P_big
  have hNodeBody : ∀ r < N,
      nodeLoopBodyProg.Runs (S_tot - 4) L_node S0_tot
        (io ((encode (hdrAt r)).bits ++ restAt r) u) (io [] [])
        (io ((encode (hdrAt (r + 1))).bits ++ restAt (r + 1)) u) (io [] [])
        G_nodeBody (2 ^ grc.gd.σCodes.length) := fun r hr => by
    obtain ⟨hr1, hv_ndr, hv_wkr⟩ := hnd_inv r hr.le
    obtain ⟨hmc_ok, hmc_bd⟩ := hNodes r hr
    let nd1 := nodeEvalWriteStepFn grc (r, ((ndAt r).2.1.1, (ndAt r).2.1.2), (ndAt r).2.2)
    have hstep : nodeLoopBodyProg.Runs (S_tot - 4) L_node S0_tot
        (io ((encode (((grc, c_tot), (r, ((ndAt r).2.1.1, (ndAt r).2.2.1))) : NodeLoopHdr)).bits ++ restAt r) u) (io [] [])
        (io ((encode (((grc, c_tot), (nd1.1, (nd1.2.1.1, nd1.2.2.1))) : NodeLoopHdr)).bits ++
          (arrayBits (nd1.2.1.2.map encode) ++
            (arrayBits (nd1.2.2.2.1.map encode) ++ (arrayBits (nd1.2.2.2.2.map encode) ++ s_rsTot)))) u) (io [] [])
        G_nodeBody (2 ^ grc.gd.σCodes.length) :=
      nodeBody_step grc hok B_tot Mlen_br W_node L_node S0_node s.length r
        c_tot (ndAt r).2.1.1 (ndAt r).2.1.2 (ndAt r).2.2 s_rsTot u hr hM0_pos hv_ndr hv_wkr
        hct_w hrsTot_len hmc_ok hmc_bd
    have hhdr0 : (((grc, c_tot), (r, ((ndAt r).2.1.1, (ndAt r).2.2.1))) : NodeLoopHdr) = hdrAt r := by
      dsimp only [hdrAt]; rw [hr1]
    have hnd1 : nd1 = ndAt (r + 1) := by
      have h1 : (r, ((ndAt r).2.1.1, (ndAt r).2.1.2), (ndAt r).2.2) = ndAt r := by
        rcases hnd : ndAt r with ⟨a, ⟨b1, b2⟩, c⟩
        rw [hnd] at hr1; exact Prod.ext hr1.symm rfl
      dsimp only [nd1]; rw [h1]; exact (Function.iterate_succ_apply' _ _ _).symm
    have hhdr1 : (((grc, c_tot), (nd1.1, (nd1.2.1.1, nd1.2.2.1))) : NodeLoopHdr) = hdrAt (r + 1) := by
      dsimp only [hdrAt]; rw [hnd1]
    have hrest1 : arrayBits (nd1.2.1.2.map encode) ++
        (arrayBits (nd1.2.2.2.1.map encode) ++ (arrayBits (nd1.2.2.2.2.map encode) ++ s_rsTot)) =
        restAt (r + 1) := by
      dsimp only [restAt]; rw [hnd1]
    rwa [hhdr0, hhdr1, hrest1] at hstep
  have hP4 := ctrlWhileTZ_runs_rest nodeLoopCondM nodeLoopBodyProg
    (fun r => encode (hdrAt r)) restAt (fun r => decide (r < N)) u
    N (4 ^ (p4_kMax + 4) * P_big) (S_tot - 4) G_nodeBody (2 ^ grc.gd.σCodes.length)
    (S_tot - 4) L_node S0_tot
    (fun r hr => decide_eq_true hr) (decide_eq_false (lt_irrefl N)) hNodeCond hNodeBody
  change (ctrlWhileTZ nodeLoopCondM nodeLoopBodyProg).Runs S_tot L_node S0_tot
    (io ((encode (hdrAt 0)).bits ++ restAt 0) u) (io [] [])
    (io ((encode (hdrAt N)).bits ++ restAt N) u) (io [] [])
    (p4_COut * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * (N + 1) * (2 ^ grc.gd.σCodes.length + 1) * P_big)
    (N * 2 ^ grc.gd.σCodes.length)
  refine hP4.mono ?_ le_rfl le_rfl ?_ le_rfl
  · have h4le : 4 ≤ S_tot := by
      have hC4 : 50 * (p4_Csum * (4 ^ (p4_kMax + 4) * P_big)) + 4 ≤ p4_COut * P_big := p4_Csum_le_COut4 hWb_ge4
      dsimp only [S_tot]; omega
    simp only [max_self]; omega
  · set F := (Mlen_br + L + N + 1) * (L + 1) ^ 2
    set Sfac := 2 ^ grc.gd.σCodes.length + 1
    set Q := 4 ^ (p4_kMax + 4) * P_big
    have hF_pos : 1 ≤ F := Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_pow 2 (L + 1) (Nat.succ_pos L))
    have hS_pos : 1 ≤ Sfac := Nat.succ_pos _
    have hQ_ge4 : 4 ≤ Q := by
      have hW2 : 200 * W_base + 200 ≤ Q := p4_W2_le_4P hWb_ge4
      omega
    have h6 : Q + 6 ≤ 10 * (F * Sfac * Q) := by
      have h1 : Q ≤ F * Sfac * Q := Nat.le_mul_of_pos_left Q (Nat.mul_pos hF_pos hS_pos)
      omega
    have hbody_le : G_nodeBody + Q + 6 ≤ p4_Csum * (F * Sfac * Q) := by
      have hcs : p4_C_ev + p4_C_w1 + p4_C_w2 + 110 ≤ p4_Csum := by dsimp only [p4_Csum]; omega
      have hd : (p4_C_ev + p4_C_w1 + p4_C_w2 + 110) * (F * Sfac * Q) = G_nodeBody + 10 * (F * Sfac * Q) := by
        dsimp only [G_nodeBody, F, Sfac, Q]
        have hadd : p4_C_ev + p4_C_w1 + p4_C_w2 + 110 = (p4_C_ev + p4_C_w1 + p4_C_w2 + 100) + 10 := by omega
        rw [hadd, add_mul]; simp only [mul_assoc]
      have hle := Nat.mul_le_mul_right (F * Sfac * Q) hcs
      omega
    have hmul : N * (G_nodeBody + Q + 6) ≤ p4_Csum * (F * (N + 1) * Sfac * Q) := by
      have hN_le : N ≤ N + 1 := Nat.le_succ N
      calc N * (G_nodeBody + Q + 6)
          ≤ N * (p4_Csum * (F * Sfac * Q)) := Nat.mul_le_mul_left N hbody_le
        _ ≤ (N + 1) * (p4_Csum * (F * Sfac * Q)) := Nat.mul_le_mul_right _ hN_le
        _ = p4_Csum * (F * (N + 1) * Sfac * Q) := by ring
    have htail : Q + 4 ≤ p4_Csum * (F * (N + 1) * Sfac * Q) := by
      have h1 : Q ≤ F * (N + 1) * Sfac * Q :=
        Nat.le_mul_of_pos_left Q (Nat.mul_pos (Nat.mul_pos hF_pos (Nat.succ_pos N)) hS_pos)
      have h2 : 10 * (F * (N + 1) * Sfac * Q) ≤ p4_Csum * (F * (N + 1) * Sfac * Q) :=
        Nat.mul_le_mul_right _ (by dsimp only [p4_Csum]; omega)
      omega
    -- `p4_COut` stays folded: `p4_Csum_le_COut4` gives `50 * (p4_Csum * Q) < p4_COut * P_big`,
    -- more than the factor 2 that `hmul` and `htail` need.
    have hC4 : 50 * (p4_Csum * Q) + 4 ≤ p4_COut * P_big := p4_Csum_le_COut4 hWb_ge4
    have hRhs : 50 * (p4_Csum * (F * (N + 1) * Sfac * Q)) ≤
        p4_COut * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * (N + 1) * Sfac * P_big := by
      have h1 : 50 * (p4_Csum * (F * (N + 1) * Sfac * Q)) = (50 * (p4_Csum * Q)) * (F * (N + 1) * Sfac) := by
        ring
      have h2 : p4_COut * (Mlen_br + L + N + 1) * (L + 1) ^ 2 * (N + 1) * Sfac * P_big =
          (p4_COut * P_big) * (F * (N + 1) * Sfac) := by
        dsimp only [F]; ring
      rw [h1, h2]
      exact Nat.mul_le_mul_right _ (by omega)
    omega

end GroupPhase4

end Sqrt12.OuterQueryGroupVM

#print axioms Sqrt12.OuterQueryGroupVM.grpPhase4_runs
