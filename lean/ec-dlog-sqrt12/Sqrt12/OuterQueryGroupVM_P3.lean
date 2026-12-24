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

section Phase58

/-! ### Fixed Polynomial Budget Constants & Typed Specs for Phases 5–8 (`postNodeLoopM`) -/

private noncomputable def k_plg : ℕ := (Classical.choose_spec (P_spaceRuns_tight P_prepLagrange)).choose
private noncomputable def k_pld : ℕ := (Classical.choose_spec (P_spaceRuns_tight P_prepLateDiv)).choose
private noncomputable def k_ai : ℕ := (Classical.choose_spec (P_spaceRuns_tight P_accInit)).choose
private noncomputable def k_ac : ℕ := (Classical.choose_spec (P_spaceRuns_tight P_accCond)).choose
private noncomputable def k_ar : ℕ := (Classical.choose_spec (P_spaceRuns_tight P_accPrepRead)).choose
private noncomputable def k_aa : ℕ := (Classical.choose_spec (P_spaceRuns_tight P_accPrepAdd)).choose
private noncomputable def k_anx : ℕ := (Classical.choose_spec (P_spaceRuns_tight P_accNext)).choose
private noncomputable def k_af : ℕ := (Classical.choose_spec (P_spaceRuns_tight P_accFin)).choose
private noncomputable def k_rm : ℕ := rModPScanM_space.choose

private noncomputable def C_lg : ℕ := (Classical.choose_spec (lagrangePolyVM_spec 0 1 2 3)).choose
private noncomputable def k_lg : ℕ := (Classical.choose_spec (lagrangePolyVM_spec 0 1 2 3)).choose_spec.choose
private noncomputable def C_ld : ℕ := (Classical.choose_spec (lateDivVM_spec 2)).choose
private noncomputable def k_ld : ℕ := (Classical.choose_spec (lateDivVM_spec 2)).choose_spec.choose
private noncomputable def C_rd : ℕ := (Classical.choose_spec (Realizes.runScan 10 2 2 0)).choose
private noncomputable def k_rd : ℕ := (Classical.choose_spec (Realizes.runScan 10 2 2 0)).choose_spec.choose
private noncomputable def C_ad : ℕ := (Classical.choose_spec (Realizes.runScan 12 0 2 0)).choose
private noncomputable def k_ad : ℕ := (Classical.choose_spec (Realizes.runScan 12 0 2 0)).choose_spec.choose

private lemma spec_plg (h : NodeLoopHdr) (s u : Word) :
    SpaceRuns prepLagrangeM (io ((encode h).bits ++ s) u)
      (io ((encode (h.1, setIReg h.2.2.1 5 h.1.1.p)).bits ++ s) u)
      (((encode h).width + 2) ^ k_plg)
      (max (2 * (encode h).width + s.length) u.length + 2 * ((encode h).width + 2) ^ k_plg) :=
  (Classical.choose_spec (P_spaceRuns_tight P_prepLagrange)).choose_spec h s u

private lemma spec_pld (q : (OkGRC × Ctrl) × Ctrl) (s u : Word) :
    SpaceRuns prepLateDivM (io ((encode ((q.1.1.val, q.1.2), q.2)).bits ++ s) u)
      (io ((encode ((q.1.1.val, q.1.2),
        setIReg (setIReg (setIReg q.2 5 q.1.1.val.p) 6 (q.1.1.val.p ^ q.1.1.val.e_w)) 7 q.1.1.val.dInv)).bits ++ s) u)
      (((encode ((q.1.1.val, q.1.2), q.2)).width + 2) ^ k_pld)
      (max (2 * (encode ((q.1.1.val, q.1.2), q.2)).width + s.length) u.length +
        2 * ((encode ((q.1.1.val, q.1.2), q.2)).width + 2) ^ k_pld) :=
  (Classical.choose_spec (P_spaceRuns_tight P_prepLateDiv)).choose_spec q s u

private lemma spec_ai (q : (GroupRunCtx × Ctrl) × Ctrl) (s u : Word) :
    SpaceRuns accInitM (io ((encode q).bits ++ s) u)
      (io ((encode (((q.1.1, 0), (q.2, q.1.2)) : AccLoopHdr)).bits ++ s) u)
      (((encode q).width + 2) ^ k_ai)
      (max (2 * (encode q).width + s.length) u.length + 2 * ((encode q).width + 2) ^ k_ai) :=
  (Classical.choose_spec (P_spaceRuns_tight P_accInit)).choose_spec q s u

private lemma spec_ac (h : AccLoopHdr) (s u : Word) :
    SpaceRuns accCondM (io ((encode h).bits ++ s) u)
      (io ((encode (decide (h.1.2 < h.1.1.K_deg + 1), h)).bits ++ s) u)
      (((encode h).width + 2) ^ k_ac)
      (max (2 * (encode h).width + s.length) u.length + 2 * ((encode h).width + 2) ^ k_ac) :=
  (Classical.choose_spec (P_spaceRuns_tight P_accCond)).choose_spec h s u

private lemma spec_ar (h : AccLoopHdr) (s u : Word) :
    SpaceRuns accPrepReadM (io ((encode h).bits ++ s) u)
      (io ((encode ((h.1, h.2.2), setIReg h.2.1 2 h.1.2)).bits ++ s) u)
      (((encode h).width + 2) ^ k_ar)
      (max (2 * (encode h).width + s.length) u.length + 2 * ((encode h).width + 2) ^ k_ar) :=
  (Classical.choose_spec (P_spaceRuns_tight P_accPrepRead)).choose_spec h s u

private lemma spec_aa (q : ((GroupRunCtx × ℕ) × Ctrl) × Ctrl) (s u : Word) :
    SpaceRuns accPrepAddM (io ((encode q).bits ++ s) u)
      (io ((encode ((q.1.1, q.2), setSReg (setIReg q.1.2 2 q.1.1.2) 0 (getSReg q.2 0))).bits ++ s) u)
      (((encode q).width + 2) ^ k_aa)
      (max (2 * (encode q).width + s.length) u.length + 2 * ((encode q).width + 2) ^ k_aa) :=
  (Classical.choose_spec (P_spaceRuns_tight P_accPrepAdd)).choose_spec q s u

private lemma spec_anx (q : ((GroupRunCtx × ℕ) × Ctrl) × Ctrl) (s u : Word) :
    SpaceRuns accNextM (io ((encode q).bits ++ s) u)
      (io ((encode (((q.1.1.1, q.1.1.2 + 1), (q.1.2, q.2)) : AccLoopHdr)).bits ++ s) u)
      (((encode q).width + 2) ^ k_anx)
      (max (2 * (encode q).width + s.length) u.length + 2 * ((encode q).width + 2) ^ k_anx) :=
  (Classical.choose_spec (P_spaceRuns_tight P_accNext)).choose_spec q s u

private lemma spec_af (h : AccLoopHdr) (s u : Word) :
    SpaceRuns accFinM (io ((encode h).bits ++ s) u)
      (io ((encode (h.2.2, h.1.1.p)).bits ++ s) u)
      (((encode h).width + 2) ^ k_af)
      (max (2 * (encode h).width + s.length) u.length + 2 * ((encode h).width + 2) ^ k_af) :=
  (Classical.choose_spec (P_spaceRuns_tight P_accFin)).choose_spec h s u

private lemma spec_rm (p M₀ Mlen : ℕ) (fRem : RingElem) (mem : List RingElem) (s u : Word)
    (hp : 0 < p) (hpM : p ≤ M₀) (hlen : mem.length = Mlen) (hmem : ∀ e ∈ mem, ValidElem (M₀, fRem) e) :
    SpaceRuns rModPScanM
      (io ((encode p).bits ++ (arrayBits (mem.map encode) ++ s)) u)
      (io ((encode p).bits ++ (arrayBits ((mem.map (rModP p)).map encode) ++ s)) u)
      ((Mlen + 1) * (p.size + elemWidthBound (M₀, fRem) + 2) ^ (k_rm + 3) * 100)
      (memWidthBound (M₀, fRem) Mlen + max s.length u.length +
        100 * (p.size + elemWidthBound (M₀, fRem) + 2) ^ (k_rm + 3)) :=
  rModPScanM_space.choose_spec p M₀ Mlen fRem mem s u hp hpM hlen hmem

private lemma spec_lg (ctx : RingCtx) (N B : ℕ) (c : Ctrl) (rs : List Row) (s u : Word)
    (hv : ValidState ctx N B c rs) :
    SpaceRuns lagrangeM
      (io ((encode c).bits ++ (arrayBits (rs.map encode) ++ s)) u)
      (io ((encode (lagrangePolyFn 0 1 2 3 (c, rs)).1).bits ++
        (arrayBits ((lagrangePolyFn 0 1 2 3 (c, rs)).2.map encode) ++ s)) u)
      (C_lg * (N + 1) ^ 3 * D_unit ctx B ^ k_lg)
      (arrayWidthBound ctx N + max s.length u.length + C_lg * D_unit ctx B ^ k_lg) :=
  (Classical.choose_spec (lagrangePolyVM_spec 0 1 2 3)).choose_spec.choose_spec.1 ctx N B c rs s u hv

private lemma spec_ld (ctx : RingCtx) (N B : ℕ) (c : Ctrl) (rs : List Row) (s u : Word)
    (hv : ValidState ctx N B c rs) :
    SpaceRuns lateDivM
      (io ((encode c).bits ++ (arrayBits (rs.map encode) ++ s)) u)
      (io ((encode (lateDivFn 2 (c, rs)).1).bits ++
        (arrayBits ((lateDivFn 2 (c, rs)).2.map encode) ++ s)) u)
      (C_ld * (N + 1) ^ 1 * D_unit ctx B ^ k_ld)
      (arrayWidthBound ctx N + max s.length u.length + C_ld * D_unit ctx B ^ k_ld) :=
  (Classical.choose_spec (lateDivVM_spec 2)).choose_spec.choose_spec.1 ctx N B c rs s u hv

private lemma spec_rd (ctx : RingCtx) (N B : ℕ) (c : Ctrl) (rs : List Row) (s u : Word)
    (hv : ValidState ctx N B c rs) :
    SpaceRuns readCol2M
      (io ((encode c).bits ++ (arrayBits (rs.map encode) ++ s)) u)
      (io ((encode (runScanFn 10 2 2 0 (c, rs)).1).bits ++
        (arrayBits ((runScanFn 10 2 2 0 (c, rs)).2.map encode) ++ s)) u)
      (C_rd * (N + 1) ^ 1 * D_unit ctx B ^ k_rd)
      (arrayWidthBound ctx N + max s.length u.length + C_rd * D_unit ctx B ^ k_rd) :=
  (Classical.choose_spec (Realizes.runScan 10 2 2 0)).choose_spec.choose_spec ctx N B c rs s u hv

private lemma spec_ad (ctx : RingCtx) (N B : ℕ) (c : Ctrl) (rs : List Row) (s u : Word)
    (hv : ValidState ctx N B c rs) :
    SpaceRuns addCol0M
      (io ((encode c).bits ++ (arrayBits (rs.map encode) ++ s)) u)
      (io ((encode (runScanFn 12 0 2 0 (c, rs)).1).bits ++
        (arrayBits ((runScanFn 12 0 2 0 (c, rs)).2.map encode) ++ s)) u)
      (C_ad * (N + 1) ^ 1 * D_unit ctx B ^ k_ad)
      (arrayWidthBound ctx N + max s.length u.length + C_ad * D_unit ctx B ^ k_ad) :=
  (Classical.choose_spec (Realizes.runScan 12 0 2 0)).choose_spec.choose_spec ctx N B c rs s u hv

attribute [irreducible] k_plg k_pld k_ai k_ac k_ar k_aa k_anx k_af k_rm
  C_lg k_lg C_ld k_ld C_rd k_rd C_ad k_ad

private noncomputable def kPT58 : ℕ := k_plg + k_pld + k_ai + k_ac + k_ar + k_aa + k_anx + k_af
private noncomputable def kVM58 : ℕ := k_lg + k_ld + k_rd + k_ad + (k_rm + 3)
private noncomputable def kMax58 : ℕ := kPT58 + kVM58 + 2
private noncomputable def Csum58 : ℕ := C_lg + C_ld + C_rd + C_ad + 500
private noncomputable def kOut58 : ℕ := 4 * kMax58 + 20
private noncomputable def COut58 : ℕ := 1000 * Csum58 * 4 ^ (kMax58 + 4)
/-- `COut58` with `Csum58` abstracted. Proofs unfold `COut58` only through this definition
(`COut58 = COut58_fn Csum58` by one unfolding on each side, then `COut58_fn c` with `c` a
variable): comparing `COut58` with its body directly makes the kernel evaluate `1000 * Csum58`
by unary recursion. -/
private noncomputable def COut58_fn (c : ℕ) : ℕ := 1000 * c * 4 ^ (kMax58 + 4)

/-! ### Small Arithmetic & Space-Bound Helpers -/

private lemma space_max {A K S a b c : ℕ} (hAK : A + 50 * K ≤ S)
    (ha : a ≤ A + 25 * K) (hb : b ≤ A + 25 * K) (hc : c ≤ 25 * K) :
    max a b + c ≤ S := by
  rcases le_total a b with h | h <;> simp only [max_eq_right, max_eq_left, h] <;> omega

private lemma space_max2 {A K S a b c d : ℕ} (hAK : A + 50 * K ≤ S)
    (ha : a ≤ A + 25 * K) (hb : b ≤ A + 25 * K) (hc : c + d ≤ 25 * K) :
    max a b + c + d ≤ S := by
  rcases le_total a b with h | h <;> simp only [max_eq_right, max_eq_left, h] <;> omega

private lemma space_max3 {A K S a b c d e : ℕ} (hAK : A + 50 * K ≤ S)
    (ha : a ≤ A + 25 * K) (hb : b ≤ A + 25 * K) (hc : c + d + e ≤ 25 * K) :
    max a b + c + d + e ≤ S := by
  rcases le_total a b with h | h <;> simp only [max_eq_right, max_eq_left, h] <;> omega

private lemma space_max0 {A K S a b : ℕ} (hAK : A + 50 * K ≤ S)
    (ha : a ≤ A + 25 * K) (hb : b ≤ A + 25 * K) :
    max a b ≤ S := by
  rcases le_total a b with h | h <;> simp only [max_eq_right, max_eq_left, h] <;> omega

private lemma space_addmax {A K S a b c d : ℕ} (hAK : A + 50 * K ≤ S)
    (h1 : a + b + d ≤ A + 50 * K) (h2 : a + c + d ≤ A + 50 * K) :
    a + max b c + d ≤ S := by
  rcases le_total b c with h | h <;> simp only [max_eq_right, max_eq_left, h] <;> omega

private lemma dunit_bounds (grc : GroupRunCtx) (ctx_p ctx_w : RingCtx) (B_tot B_nd : ℕ)
    (hp : ctx_p = (grc.p, grc.fRem)) (hw : ctx_w = (grc.p ^ (grc.e_w + 1), grc.fRem)) :
    D_unit ctx_p B_tot ≤ D_unit ctx_w (max B_tot B_nd) ∧
    D_unit ctx_w B_nd ≤ D_unit ctx_w (max B_tot B_nd) ∧
    D_unit ctx_w B_tot ≤ D_unit ctx_w (max B_tot B_nd) := by
  subst hp; subst hw
  have hp_le_M0 : grc.p ≤ grc.p ^ (grc.e_w + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) grc.p
  have h1 : D_unit (grc.p, grc.fRem) B_tot ≤ D_unit (grc.p ^ (grc.e_w + 1), grc.fRem) (max B_tot B_nd) := by
    have hszp : grc.p.size ≤ (grc.p ^ (grc.e_w + 1)).size := Nat.size_le_size hp_le_M0
    have he : elemWidthBound (grc.p, grc.fRem) ≤ elemWidthBound (grc.p ^ (grc.e_w + 1), grc.fRem) := by
      unfold elemWidthBound
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by change grc.p.size + 2 ≤ (grc.p ^ (grc.e_w + 1)).size + 2; omega)) 1
    have hr : rowWidthBound (grc.p, grc.fRem) ≤ rowWidthBound (grc.p ^ (grc.e_w + 1), grc.fRem) := by
      unfold rowWidthBound numSlots; omega
    have hc : ctrlWidthBound (grc.p, grc.fRem) B_tot ≤ ctrlWidthBound (grc.p ^ (grc.e_w + 1), grc.fRem) (max B_tot B_nd) := by
      unfold ctrlWidthBound ctxWidthBound numIRegs numSRegs
      have hs1 : B_tot.size ≤ (max B_tot B_nd).size := Nat.size_le_size (le_max_left B_tot B_nd)
      have hmul : grc.fRem.length * (grc.p.size + 1) ≤ grc.fRem.length * ((grc.p ^ (grc.e_w + 1)).size + 1) :=
        Nat.mul_le_mul_left grc.fRem.length (by omega)
      dsimp only
      omega
    unfold D_unit; omega
  have h2 : D_unit (grc.p ^ (grc.e_w + 1), grc.fRem) B_nd ≤ D_unit (grc.p ^ (grc.e_w + 1), grc.fRem) (max B_tot B_nd) := by
    have hc : ctrlWidthBound (grc.p ^ (grc.e_w + 1), grc.fRem) B_nd ≤ ctrlWidthBound (grc.p ^ (grc.e_w + 1), grc.fRem) (max B_tot B_nd) := by
      unfold ctrlWidthBound numIRegs
      have : B_nd.size ≤ (max B_tot B_nd).size := Nat.size_le_size (le_max_right B_tot B_nd); omega
    unfold D_unit; omega
  have h3 : D_unit (grc.p ^ (grc.e_w + 1), grc.fRem) B_tot ≤ D_unit (grc.p ^ (grc.e_w + 1), grc.fRem) (max B_tot B_nd) := by
    have hc : ctrlWidthBound (grc.p ^ (grc.e_w + 1), grc.fRem) B_tot ≤ ctrlWidthBound (grc.p ^ (grc.e_w + 1), grc.fRem) (max B_tot B_nd) := by
      unfold ctrlWidthBound numIRegs
      have : B_tot.size ≤ (max B_tot B_nd).size := Nat.size_le_size (le_max_left B_tot B_nd); omega
    unfold D_unit; omega
  exact ⟨h1, h2, h3⟩

private lemma pow_le_big58 {W_base P_big Q_big v e : ℕ}
    (hP : P_big = (W_base + 2) ^ kOut58) (hQ : Q_big = 4 ^ (kMax58 + 4) * P_big)
    (hWb4 : 4 ≤ W_base) (hv_le : v ≤ 20 * W_base) (he_le : e ≤ kMax58 + 2) :
    (v + 2) ^ e ≤ Q_big := by
  rw [hQ, hP]
  have hW2 : 6 ≤ W_base + 2 := by omega
  have h1 : v + 2 ≤ 20 * (W_base + 2) := by omega
  have h2 : 20 ≤ (W_base + 2) ^ 2 := by
    have hmul : 6 * 6 ≤ (W_base + 2) * (W_base + 2) := Nat.mul_le_mul hW2 hW2
    rw [sq]; omega
  calc (v + 2) ^ e ≤ (20 * (W_base + 2)) ^ e := Nat.pow_le_pow_left h1 e
    _ ≤ ((W_base + 2) ^ 2 * (W_base + 2)) ^ e := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h2) e
    _ = ((W_base + 2) ^ 3) ^ e := by rw [← pow_succ]
    _ = (W_base + 2) ^ (3 * e) := (pow_mul _ _ _).symm
    _ ≤ (W_base + 2) ^ kOut58 := Nat.pow_le_pow_right (by omega) (by unfold kOut58; omega)
    _ ≤ 4 ^ (kMax58 + 4) * (W_base + 2) ^ kOut58 := Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by decide))

private lemma budget_consts58 (W_base P_big Q_big K_big : ℕ)
    (hP : P_big = (W_base + 2) ^ kOut58) (hQ : Q_big = 4 ^ (kMax58 + 4) * P_big)
    (hK : K_big = Csum58 * Q_big) (hWb4 : 4 ≤ W_base) :
    200 * W_base + 200 ≤ Q_big ∧ Q_big ≤ K_big ∧ 100 * Q_big ≤ K_big ∧
    50 * K_big ≤ COut58 * P_big ∧ 50 * K_big + 4 ≤ COut58 * P_big := by
  rw [hK, hQ, hP]
  have hCO : COut58 = COut58_fn Csum58 := rfl
  have hfn : ∀ c, COut58_fn c = 1000 * c * 4 ^ (kMax58 + 4) := fun _ => rfl
  have hCs : 500 ≤ Csum58 := by unfold Csum58; omega
  have hP_pos : 1 ≤ (W_base + 2) ^ kOut58 := Nat.one_le_pow _ _ (by omega)
  have hW_le_P : W_base ≤ (W_base + 2) ^ kOut58 :=
    (Nat.le_add_right W_base 2).trans (Nat.le_self_pow (by unfold kOut58; omega) _)
  have h4 : 256 ≤ 4 ^ (kMax58 + 4) :=
    (by decide : 256 ≤ 4 ^ 4).trans (Nat.pow_le_pow_right (by decide) (by omega))
  rw [hCO, hfn]
  clear hCO hfn
  -- From here on every closed `*58` term is a variable, so the kernel never evaluates one.
  generalize (W_base + 2) ^ kOut58 = P at *
  generalize 4 ^ (kMax58 + 4) = Q at *
  generalize Csum58 = Cs at *
  have hmul : 256 * P ≤ Q * P := Nat.mul_le_mul_right _ h4
  have hQ_le_K : Q * P ≤ Cs * (Q * P) := Nat.le_mul_of_pos_left _ (by omega)
  have h100_le_K : 100 * (Q * P) ≤ Cs * (Q * P) := Nat.mul_le_mul_right _ (by omega)
  have h1000 : 1000 * Cs * Q * P = 1000 * (Cs * (Q * P)) := by ring
  rw [h1000]
  exact ⟨by omega, hQ_le_K, h100_le_K, by omega, by omega⟩

private lemma grc_width_fields (grc : GroupRunCtx) :
    (encode grc.gui).width ≤ (encode grc).width ∧ (encode grc.p).width ≤ (encode grc).width := by
  have hgrc_enc : (encode grc).width =
      (((encode grc.p).width + (encode grc.e_w).width + 1) + ((encode grc.m).width + (encode grc.fRem).width + 1) + 1) +
      ((((encode grc.s).width + (encode grc.K_deg).width + 1) + ((encode grc.N).width + (encode grc.dInv).width + 1) + 1) +
       (((encode grc.gd).width + (encode grc.gui).width + 1) +
        (((encode grc.unitSlots).width + (encode grc.expCols).width + 1) +
         ((encode grc.cEList).width + ((encode grc.univBasis).width + (encode grc.pad).width + 1) + 1) + 1) + 1) + 1) + 1 := rfl
  omega

/-! ### State Validity Invariants (`ndAt_N_valid` & `postNode_acc_valid`) -/

private lemma ndAt_N_valid
    (grc : GroupRunCtx) (hok : grc.Ok)
    (B_tot Mlen_br : ℕ) (c_tot : Ctrl) (rs_tot : List Row) (mem_br : List RingElem) :
    let ctx_p : RingCtx := (grc.p, grc.fRem)
    let ctx_w : RingCtx := (grc.p ^ (grc.e_w + 1), grc.fRem)
    let L := grc.K_deg + 1
    let N := grc.N
    let B_nd := max N (max grc.p (grc.p ^ grc.e_w))
    let c_work0 := liftCtxCtrl ctx_w.1 c_tot
    let rs_work0 := List.replicate L (mkZeroRow ctx_w)
    let st_b1 := (groupUnitsFn (grc.gui, (c_work0, rs_work0, mem_br))).2
    let c_node0 := mkInitCtrl ctx_w N grc.p 0
    let rs_node0 := List.replicate N (mkZeroRow ctx_w)
    let ndN := (nodeEvalWriteStepFn grc)^[N] (0, (c_node0, rs_node0), st_b1)
    ValidMemState ctx_p L B_tot Mlen_br (c_tot, rs_tot, mem_br) →
    ndN.1 = N ∧ ValidState ctx_w N B_nd ndN.2.1.1 ndN.2.1.2 ∧ ValidMemState ctx_w L B_tot Mlen_br ndN.2.2 := by
  intro ctx_p ctx_w L N B_nd c_work0 rs_work0 st_b1 c_node0 rs_node0 ndN hv
  have hp_pos : 0 < grc.p := by have := hok.1; omega
  have hctx_w : ValidRingCtx ctx_w := validRingCtx_lift hv.1.1.2.1
  have hM0_pos : 0 < ctx_w.1 := hctx_w.1
  have hv_w0 : ValidMemState ctx_w L B_tot Mlen_br (c_work0, rs_work0, mem_br) := by
    have hvl := validMemState_liftCtx (e := grc.e_w) hv
    exact ⟨⟨hvl.1.1, by simp [rs_work0], fun r hr => by
        rw [List.mem_replicate] at hr; rw [hr.2]; exact validRow_mkZeroRow hctx_w⟩,
      hvl.2.1, hvl.2.2.1, hvl.2.2.2⟩
  have hgui_w : (encode grc.gui).width ≤ (encode grc).width := (grc_width_fields grc).1
  have hv_b1 : ValidMemState ctx_w L B_tot Mlen_br st_b1 :=
    (groupUnitsFn_nodeMemStep.vp ctx_w L B_tot Mlen_br (encode grc).width grc.gui
      (c_work0, rs_work0, mem_br) hv_w0 hgui_w).1
  have hv_nd0 : ValidState ctx_w N B_nd c_node0 rs_node0 :=
    ⟨validCtrl_mkInitCtrl hctx_w (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)) (Nat.zero_le _),
     by simp [rs_node0], fun r hr => by rw [List.mem_replicate] at hr; rw [hr.2]; exact validRow_mkZeroRow hctx_w⟩
  let ndAt : ℕ → ℕ × (Ctrl × List Row) × MemState := fun r =>
    (nodeEvalWriteStepFn grc)^[r] (0, (c_node0, rs_node0), st_b1)
  have hinv : ∀ r ≤ N,
      (ndAt r).1 = r ∧ ValidState ctx_w N B_nd (ndAt r).2.1.1 (ndAt r).2.1.2 ∧
      ValidMemState ctx_w L B_tot Mlen_br (ndAt r).2.2 := by
    intro r hr; induction r with
    | zero => exact ⟨rfl, hv_nd0, hv_b1⟩
    | succ r ih =>
      obtain ⟨hr1, hv_ndr, hv_wkr⟩ := ih (by omega)
      have hstep_eq : ndAt (r + 1) = nodeEvalWriteStepFn grc (ndAt r) := Function.iterate_succ_apply' _ _ _
      rw [hstep_eq]; unfold nodeEvalWriteStepFn; rw [hr1]; dsimp only
      have hev := evalNodeBasesFn_valid (inp := mkGroupNodeEvalInput grc r) hv_wkr
      have hlam_v : ValidElem ctx_w (mkGroupNodeEvalInput grc r).lam :=
        ⟨by change (nodeDigits grc.p grc.m r).length = grc.fRem.length
            rw [nodeDigits_length]; exact hok.2.2.2.2.2.1.symm,
         fun x hx => nodeDigits_lt_pow hp_pos x hx⟩
      have hval_v : ValidElem ctx_w (maskLoopFn (mkGroupMaskCtx grc
          (evalNodeBasesFn ((mkGroupNodeEvalInput grc r, []), (ndAt r).2.2)).1.2)) := by
        have hstep_v : ∀ j, ValidElem ctx_w ((maskStepFn^[j]
            (mkGroupMaskCtx grc (evalNodeBasesFn ((mkGroupNodeEvalInput grc r, []), (ndAt r).2.2)).1.2,
              (0, rZero grc.m))).2.2) := by
          intro j; induction j with
          | zero =>
            simp only [Function.iterate_zero_apply]
            have : grc.m = grc.fRem.length := hok.2.2.2.2.2.1.symm
            rw [this]; exact rZero_valid hM0_pos
          | succ j ihj =>
            rw [Function.iterate_succ_apply']
            have h1st : ∀ i, (maskStepFn^[i]
                (mkGroupMaskCtx grc (evalNodeBasesFn ((mkGroupNodeEvalInput grc r, []), (ndAt r).2.2)).1.2,
                  (0, rZero grc.m))).1 =
                mkGroupMaskCtx grc (evalNodeBasesFn ((mkGroupNodeEvalInput grc r, []), (ndAt r).2.2)).1.2 := by
              intro i; induction i with
              | zero => rfl
              | succ i ihi => rw [Function.iterate_succ_apply']; exact ihi
            dsimp only [maskStepFn]; rw [h1st j]
            split_ifs
            · exact rAdd_valid hM0_pos ihj.1
            · exact ihj
        exact hstep_v _
      have hwr := nodeRowWrite_valid hv_ndr (le_trans (Nat.le_of_lt hr) (le_max_left _ _)) hlam_v hval_v
      exact ⟨rfl, hwr.2.2, hev.2.2.2⟩
  exact hinv N le_rfl

private lemma postNode_acc_valid
    (grc : GroupRunCtx) (hok : grc.Ok)
    (B_tot Mlen_br : ℕ) (c_tot : Ctrl) (rs_tot : List Row) (mem_br : List RingElem)
    (cn_nd : Ctrl) (rs_nd : List Row) :
    let ctx_p : RingCtx := (grc.p, grc.fRem)
    let ctx_w : RingCtx := (grc.p ^ (grc.e_w + 1), grc.fRem)
    let L := grc.K_deg + 1
    let N := grc.N
    let B_nd := max N (max grc.p (grc.p ^ grc.e_w))
    let cn_lag0 := setIReg cn_nd 5 grc.p
    let afterLag := lagrangePolyFn 0 1 2 3 (cn_lag0, rs_nd)
    let cn_ld0 := setIReg (setIReg (setIReg afterLag.1 5 grc.p) 6 (grc.p ^ grc.e_w)) 7 grc.dInv
    let afterLD := lateDivFn 2 (cn_ld0, afterLag.2)
    let accAt : ℕ → ℕ × (Ctrl × List Row) × (Ctrl × List Row) := fun k =>
      accPolyStepFn^[k] (0, afterLD, (c_tot, rs_tot))
    ValidMemState ctx_p L B_tot Mlen_br (c_tot, rs_tot, mem_br) →
    grc.K_deg ≤ B_tot →
    ValidState ctx_w N B_nd cn_nd rs_nd →
    ValidState ctx_w N B_nd cn_lag0 rs_nd ∧
    ValidState ctx_w N B_nd afterLag.1 afterLag.2 ∧
    ValidState ctx_w N B_nd cn_ld0 afterLag.2 ∧
    ValidState ctx_w N B_nd afterLD.1 afterLD.2 ∧
    (∀ k < N, ValidElem ctx_p (readEntry ctx_w afterLD.2 k 2)) ∧
    (∀ k ≤ L,
      (accAt k).1 = k ∧
      ValidState ctx_w N B_nd (accAt k).2.1.1 (accAt k).2.1.2 ∧
      (accAt k).2.1.2 = afterLD.2 ∧
      ValidState ctx_p L B_tot (accAt k).2.2.1 (accAt k).2.2.2) := by
  intro ctx_p ctx_w L N B_nd cn_lag0 afterLag cn_ld0 afterLD accAt hv hK_Btot hv_ndN
  have hp_pos : 0 < grc.p := by have := hok.1; omega
  have hv_lag0 : ValidState ctx_w N B_nd cn_lag0 rs_nd :=
    ⟨validCtrl_setIReg (k := 5) hv_ndN.1 (by decide) ((le_max_left _ _).trans (le_max_right _ _)), hv_ndN.2⟩
  have hv_lag : ValidState ctx_w N B_nd afterLag.1 afterLag.2 :=
    validPres_lagrangePoly 0 1 2 3 ctx_w N B_nd cn_lag0 rs_nd hv_lag0
  have hv_ld0 : ValidState ctx_w N B_nd cn_ld0 afterLag.2 :=
    ⟨validCtrl_setIReg (k := 7)
      (validCtrl_setIReg (k := 6)
        (validCtrl_setIReg (k := 5) hv_lag.1 (by decide) ((le_max_left _ _).trans (le_max_right _ _)))
        (by decide) ((le_max_right _ _).trans (le_max_right _ _)))
      (by decide) (le_trans hok.2.2.2.2.2.2.2.1.le ((le_max_left _ _).trans (le_max_right _ _))), hv_lag.2⟩
  have hv_ld : ValidState ctx_w N B_nd afterLD.1 afterLD.2 :=
    validPres_lateDiv 2 ctx_w N B_nd cn_ld0 afterLag.2 hv_ld0
  have hld_col2_p : ∀ k < N, ValidElem ctx_p (readEntry ctx_w afterLD.2 k 2) := fun k hk =>
    lateDivFn_readEntry_valid_p (p := grc.p) (e_w := grc.e_w) (dInv := grc.dInv) (src := 2)
      hp_pos hv_ld0 (by unfold numSlots; omega)
      (by
        dsimp only [cn_ld0]
        rw [getIReg_set_ne (by simp [setIReg, hv_lag.1.2.2.2.1]) (by unfold numIRegs; omega) (by decide),
            getIReg_set_ne (by simp [setIReg, hv_lag.1.2.2.2.1]) (by unfold numIRegs; omega) (by decide),
            getIReg_set_eq hv_lag.1.2.2.2.1 (by unfold numIRegs; omega)])
      (by
        dsimp only [cn_ld0]
        rw [getIReg_set_ne (by simp [setIReg, hv_lag.1.2.2.2.1]) (by unfold numIRegs; omega) (by decide),
            getIReg_set_eq (by simp [setIReg, hv_lag.1.2.2.2.1]) (by unfold numIRegs; omega)])
      (by
        dsimp only [cn_ld0]
        exact getIReg_set_eq (by simp [setIReg, hv_lag.1.2.2.2.1]) (by unfold numIRegs; omega))
      hk
  have hacc_inv : ∀ k ≤ L,
      (accAt k).1 = k ∧ ValidState ctx_w N B_nd (accAt k).2.1.1 (accAt k).2.1.2 ∧
      (accAt k).2.1.2 = afterLD.2 ∧ ValidState ctx_p L B_tot (accAt k).2.2.1 (accAt k).2.2.2 := by
    intro k hk; induction k with
    | zero => exact ⟨rfl, hv_ld, rfl, hv.1⟩
    | succ k ih =>
      obtain ⟨hk1, hv1, hrs1, hv2⟩ := ih (by omega)
      have hstep : accAt (k + 1) = accPolyStepFn (accAt k) := Function.iterate_succ_apply' _ _ _
      rw [hstep]
      have hst := accStep_valid (p := grc.p) (e_w := grc.e_w) (L := L) (N := N) (B_nd := B_nd) (B_tot := B_tot)
        (k := k) (fRem := grc.fRem) hv1 hv2 hk (lt_of_lt_of_le hk hok.2.2.2.2.1)
        (le_trans (lt_of_lt_of_le hk hok.2.2.2.2.1).le (le_max_left _ _))
        (by dsimp only [L] at hk; omega)
        (by rw [hrs1]; exact hld_col2_p k (lt_of_lt_of_le hk hok.2.2.2.2.1))
      rw [show accAt k = (k, ((accAt k).2.1.1, (accAt k).2.1.2), ((accAt k).2.2.1, (accAt k).2.2.2)) from Prod.ext hk1 rfl]
      exact ⟨hst.1, hst.2.1, hst.2.2.1.trans hrs1, hst.2.2.2.1⟩
  exact ⟨hv_lag0, hv_lag, hv_ld0, hv_ld, hld_col2_p, hacc_inv⟩

/-! ### Phase 5c: Accumulation Loop (`accStep_runs` & `accLoop_runs`) -/

private lemma accStep_runs
    (grc : GroupRunCtx) (hok : grc.Ok)
    (B_tot Mlen_br W_node : ℕ) (c_tot : Ctrl) (rs_tot : List Row) (mem_b1 : List RingElem)
    (s u : Word) (afterLD : Ctrl × List Row) (k : ℕ) :
    let ctx_p : RingCtx := (grc.p, grc.fRem)
    let ctx_w : RingCtx := (grc.p ^ (grc.e_w + 1), grc.fRem)
    let L := grc.K_deg + 1
    let N := grc.N
    let B_nd := max N (max grc.p (grc.p ^ grc.e_w))
    let W_base := (encode grc).width + D_unit ctx_w (max B_tot B_nd) + W_node + 4
    let P_big := (W_base + 2) ^ kOut58
    let Q_big := 4 ^ (kMax58 + 4) * P_big
    let S_tot := s.length + u.length + arrayWidthBound ctx_p L + memWidthBound ctx_w Mlen_br +
      arrayWidthBound ctx_w L + arrayWidthBound ctx_w N + COut58 * P_big
    let accAt := fun j => accPolyStepFn^[j] (0, afterLD, (c_tot, rs_tot))
    let accHdr : ℕ → AccLoopHdr := fun j => ((grc, (accAt j).1), ((accAt j).2.1.1, (accAt j).2.2.1))
    let accRest : ℕ → Word := fun j =>
      arrayBits ((accAt j).2.1.2.map encode) ++
        (arrayBits (mem_b1.map encode) ++ (arrayBits ((accAt j).2.2.2.map encode) ++ s))
    grc.K_deg ≤ B_tot →
    ValidState ctx_w N B_nd afterLD.1 afterLD.2 →
    (∀ j < N, ValidElem ctx_p (readEntry ctx_w afterLD.2 j 2)) →
    mem_b1.length = Mlen_br →
    (∀ e ∈ mem_b1, ValidElem ctx_w e) →
    k < L →
    (∀ j ≤ L,
      (accAt j).1 = j ∧
      ValidState ctx_w N B_nd (accAt j).2.1.1 (accAt j).2.1.2 ∧
      (accAt j).2.1.2 = afterLD.2 ∧
      ValidState ctx_p L B_tot (accAt j).2.2.1 (accAt j).2.2.2) →
    SpaceRuns accStepM
      (io ((encode (accHdr k)).bits ++ accRest k) u)
      (io ((encode (accHdr (k + 1))).bits ++ accRest (k + 1)) u)
      ((C_rd + C_ad + 50) * (Mlen_br + N + L + 1) * Q_big)
      (S_tot - 4) := by
  intro ctx_p ctx_w L N B_nd W_base P_big Q_big S_tot accAt accHdr accRest
    hK_Btot hv_ld hld_col2_p hmem_len hmem_v hk hacc_inv
  let K_big := Csum58 * Q_big
  let A_arr := arrayWidthBound ctx_p L + memWidthBound ctx_w Mlen_br +
    arrayWidthBound ctx_w L + arrayWidthBound ctx_w N + s.length + u.length
  have hWb4 : 4 ≤ W_base := by dsimp only [W_base]; omega
  have hDu_le_Wb : D_unit ctx_w (max B_tot B_nd) ≤ W_base := by dsimp only [W_base]; omega
  obtain ⟨hDu_p_le_w, hDu_nd_le, _⟩ := dunit_bounds grc ctx_p ctx_w B_tot B_nd rfl rfl
  obtain ⟨hW2_le_Q, hQ_le_K, _, _, h50_4⟩ := budget_consts58 W_base P_big Q_big K_big rfl rfl rfl hWb4
  have hAK4 : A_arr + 50 * K_big ≤ S_tot - 4 := by
    apply Nat.le_sub_of_add_le; dsimp only [S_tot, A_arr]; omega
  have hL_sz : L.size ≤ D_unit ctx_w (max B_tot B_nd) := by
    have h1 : L ≤ max B_tot B_nd := hok.2.2.2.2.1.trans ((le_max_left _ _).trans (le_max_right _ _))
    have h2 := Nat.size_le_size h1
    unfold D_unit ctrlWidthBound numIRegs; omega
  have haccHdr_w : ∀ j ≤ L, (encode (accHdr j)).width ≤ 8 * W_base := fun j hj => by
    obtain ⟨hj1, hv1, _, hv2⟩ := hacc_inv j hj
    have h1 := (width_encode_ctrl_le hv1.1).trans ((ctrlWidth_le_dunit ctx_w B_nd).trans hDu_nd_le)
    have h2 := (width_encode_ctrl_le hv2.1).trans ((ctrlWidth_le_dunit ctx_p B_tot).trans hDu_p_le_w)
    have hjsz : j.size ≤ D_unit ctx_w (max B_tot B_nd) := (Nat.size_le_size hj).trans hL_sz
    change ((encode grc).width + (encode (accAt j).1).width + 1) +
      ((encode (accAt j).2.1.1).width + (encode (accAt j).2.2.1).width + 1) + 1 ≤ 8 * W_base
    rw [hj1, width_encode_nat]; dsimp only [W_base]; omega
  obtain ⟨hk1, hv_ndk, hrs_ndk, hv_totk⟩ := hacc_inv k hk.le
  set cn_k := (accAt k).2.1.1
  set ct_k := (accAt k).2.2.1
  set rst_k := (accAt k).2.2.2
  set cn_k0 := setIReg cn_k 2 k
  rcases hrd_eq : runScanFn 10 2 2 0 (cn_k0, afterLD.2) with ⟨cn_rd, rs_rd⟩
  have hv_cnk0 : ValidState ctx_w N B_nd cn_k0 afterLD.2 :=
    ⟨validCtrl_setIReg (k := 2) hv_ndk.1 (by decide) (le_trans (lt_of_lt_of_le hk hok.2.2.2.2.1).le (le_max_left _ _)),
     (hrs_ndk ▸ hv_ndk).2⟩
  have hrs_rd_eq : rs_rd = afterLD.2 := by
    have := runScanFn_rows_eq (op := 10) (a := 2) (b := 2) (c := 0) (Or.inl rfl) cn_k0 afterLD.2
    rw [hrd_eq] at this; exact this
  have hval_k : ValidElem ctx_p (getSReg cn_rd 0) := by
    have h := runScanFn_readAt (a := 2) (b := 2) (c := 0) hv_cnk0
      (by unfold numIRegs; omega) (by decide) (by unfold numSRegs; omega)
      (by rw [getIReg_set_eq hv_ndk.1.2.2.2.1 (by unfold numIRegs; omega)]; exact lt_of_lt_of_le hk hok.2.2.2.2.1)
    rw [hrd_eq, getIReg_set_eq hv_ndk.1.2.2.2.1 (by unfold numIRegs; omega)] at h
    rw [h]; exact hld_col2_p k (lt_of_lt_of_le hk hok.2.2.2.2.1)
  set ct_k0 := setSReg (setIReg ct_k 2 k) 0 (getSReg cn_rd 0)
  have hv_ctk0 : ValidState ctx_p L B_tot ct_k0 rst_k :=
    ⟨validCtrl_setSReg (k := 0) (validCtrl_setIReg (k := 2) hv_totk.1 (by decide) (by dsimp only [L] at hk; omega)) hval_k, hv_totk.2⟩
  rcases had_eq : runScanFn 12 0 2 0 (ct_k0, rst_k) with ⟨ct_next, rst_next⟩
  have hnext_acc : accAt (k + 1) = (k + 1, (cn_rd, rs_rd), (ct_next, rst_next)) := by
    dsimp only [accAt]; rw [Function.iterate_succ_apply']
    change accPolyStepFn (accAt k) = _
    unfold accPolyStepFn; rw [hk1, hrs_ndk]
    change (k + 1, runScanFn 10 2 2 0 (cn_k0, afterLD.2),
      runScanFn 12 0 2 0 (setSReg (setIReg ct_k 2 k) 0 (getSReg (runScanFn 10 2 2 0 (cn_k0, afterLD.2)).1 0), rst_k)) = _
    rw [hrd_eq]; dsimp only
    change (k + 1, (cn_rd, rs_rd), runScanFn 12 0 2 0 (ct_k0, rst_k)) = _
    rw [had_eq]
  have hv_cnrd : ValidState ctx_w N B_nd cn_rd rs_rd := by
    have := ValidPres.runScan 10 2 2 0 ctx_w N B_nd cn_k0 afterLD.2 hv_cnk0; rwa [hrd_eq] at this
  have hv_ctnext : ValidState ctx_p L B_tot ct_next rst_next := by
    have := ValidPres.runScan 12 0 2 0 ctx_p L B_tot ct_k0 rst_k hv_ctk0; rwa [had_eq] at this
  let s_mt := arrayBits (mem_b1.map encode) ++ (arrayBits (rst_k.map encode) ++ s)
  let s_t := arrayBits (rst_k.map encode) ++ s
  let s_tn := arrayBits (rst_next.map encode) ++ s
  let u_ld := arrayBits (afterLD.2.map encode).reverse ++ u
  let u_ml := arrayBits (mem_b1.map encode).reverse ++ u_ld
  let sv1 := ((grc, k), ct_k)
  let sv2 := ((grc, k), cn_rd)
  have hsv1_w : (encode sv1).width ≤ 6 * W_base := by
    have hctk_w := (width_encode_ctrl_le hv_totk.1).trans ((ctrlWidth_le_dunit ctx_p B_tot).trans hDu_p_le_w)
    have hksz : k.size ≤ D_unit ctx_w (max B_tot B_nd) := (Nat.size_le_size hk.le).trans hL_sz
    change ((encode grc).width + (encode k).width + 1) + (encode ct_k).width + 1 ≤ 6 * W_base
    rw [width_encode_nat]; dsimp only [W_base]; omega
  have hsv2_w : (encode sv2).width ≤ 6 * W_base := by
    have hcnr_w := (width_encode_ctrl_le hv_cnrd.1).trans ((ctrlWidth_le_dunit ctx_w B_nd).trans hDu_nd_le)
    have hksz : k.size ≤ D_unit ctx_w (max B_tot B_nd) := (Nat.size_le_size hk.le).trans hL_sz
    change ((encode grc).width + (encode k).width + 1) + (encode cn_rd).width + 1 ≤ 6 * W_base
    rw [width_encode_nat]; dsimp only [W_base]; omega
  have hct0_w := (width_encode_ctrl_le hv_ctk0.1).trans ((ctrlWidth_le_dunit ctx_p B_tot).trans hDu_p_le_w)
  have hctn_w := (width_encode_ctrl_le hv_ctnext.1).trans ((ctrlWidth_le_dunit ctx_p B_tot).trans hDu_p_le_w)
  have hcnk0_w := (width_encode_ctrl_le hv_cnk0.1).trans ((ctrlWidth_le_dunit ctx_w B_nd).trans hDu_nd_le)
  have hcnrd_w := (width_encode_ctrl_le hv_cnrd.1).trans ((ctrlWidth_le_dunit ctx_w B_nd).trans hDu_nd_le)
  have hrstk_len : (arrayBits (rst_k.map encode)).length ≤ arrayWidthBound ctx_p L :=
    arrayBits_rows_length_le hv_totk.2.1 hv_totk.2.2
  have hrstn_len : (arrayBits (rst_next.map encode)).length ≤ arrayWidthBound ctx_p L :=
    arrayBits_rows_length_le hv_ctnext.2.1 hv_ctnext.2.2
  have hmem_len' : (arrayBits (mem_b1.map encode)).length ≤ memWidthBound ctx_w Mlen_br :=
    arrayBits_mem_length_le hmem_len hmem_v
  have hrs_ld_len' : (arrayBits (afterLD.2.map encode)).length ≤ arrayWidthBound ctx_w N :=
    arrayBits_rows_length_le hv_ld.2.1 hv_ld.2.2
  have hsmt_len : s_mt.length ≤ memWidthBound ctx_w Mlen_br + arrayWidthBound ctx_p L + s.length := by
    simp only [s_mt, List.length_append]; omega
  have hst_len : s_t.length ≤ arrayWidthBound ctx_p L + s.length := by
    simp only [s_t, List.length_append]; omega
  have hstn_len : s_tn.length ≤ arrayWidthBound ctx_p L + s.length := by
    simp only [s_tn, List.length_append]; omega
  have huld_len : u_ld.length ≤ arrayWidthBound ctx_w N + u.length := by
    simp only [u_ld, List.length_append, arrayBits_reverse_length]; omega
  have huml_len : u_ml.length ≤ memWidthBound ctx_w Mlen_br + arrayWidthBound ctx_w N + u.length := by
    simp only [u_ml, List.length_append, arrayBits_reverse_length]; omega
  have haccRest_k_eq : accRest k = arrayBits (afterLD.2.map encode) ++ s_mt := by
    change arrayBits ((accAt k).2.1.2.map encode) ++ (arrayBits (mem_b1.map encode) ++ (arrayBits (rst_k.map encode) ++ s)) = _
    rw [hrs_ndk]
  have hrlk : (accRest k).length ≤ arrayWidthBound ctx_w N + memWidthBound ctx_w Mlen_br + arrayWidthBound ctx_p L + s.length := by
    rw [haccRest_k_eq, List.length_append]; omega
  -- Instantiate the 17 primitive SpaceRuns steps of `accStepM`
  have ha1 := spec_ar (accHdr k) (accRest k) u
  have hhdrk_eq : accHdr k = ((grc, k), (cn_k, ct_k)) := by
    change ((grc, (accAt k).1), (cn_k, ct_k)) = _; rw [hk1]
  have ha1_out : io ((encode (((accHdr k).1, (accHdr k).2.2), setIReg (accHdr k).2.1 2 (accHdr k).1.2)).bits ++ accRest k) u =
      io ((encode (sv1, cn_k0)).bits ++ (arrayBits (afterLD.2.map encode) ++ s_mt)) u := by
    rw [hhdrk_eq, haccRest_k_eq]
  rw [ha1_out] at ha1
  have ha2 := unpairTag_space (encode sv1) (encode cn_k0) (arrayBits (afterLD.2.map encode) ++ s_mt) u
  have ha3 := stash_space (encode sv1) ((encode cn_k0).bits ++ (arrayBits (afterLD.2.map encode) ++ s_mt)) u
  have ha4 := spec_rd ctx_w N B_nd cn_k0 afterLD.2 s_mt ((encode sv1).bits ++ u) hv_cnk0
  rw [hrd_eq, hrs_rd_eq] at ha4
  have ha5 := restore_space (encode sv1) ((encode cn_rd).bits ++ (arrayBits (afterLD.2.map encode) ++ s_mt)) u
  have ha6 := pairTag_space (encode sv1) (encode cn_rd) (arrayBits (afterLD.2.map encode) ++ s_mt) u
  have ha7 := spec_aa (sv1, cn_rd) (arrayBits (afterLD.2.map encode) ++ s_mt) u
  have ha8 := hideArrM_space (encode (sv2, ct_k0)) (afterLD.2.map encode) s_mt u (8 * W_base) (rowWidthBound ctx_w)
    (by change (encode sv2).width + (encode ct_k0).width + 1 ≤ 8 * W_base; omega)
    (fun t ht => by obtain ⟨rw0, hrw0, rfl⟩ := List.mem_map.mp ht; exact width_encode_row_le (hv_ld.2.2 rw0 hrw0))
  rw [List.length_map, hv_ld.2.1] at ha8
  have ha9 := hideArrM_space (encode (sv2, ct_k0)) (mem_b1.map encode) s_t u_ld (8 * W_base) (elemWidthBound ctx_w)
    (by change (encode sv2).width + (encode ct_k0).width + 1 ≤ 8 * W_base; omega)
    (fun t ht => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht; exact width_encode_ringElem_le (hmem_v e he))
  rw [List.length_map, hmem_len] at ha9
  have ha10 := unpairTag_space (encode sv2) (encode ct_k0) s_t u_ml
  have ha11 := stash_space (encode sv2) ((encode ct_k0).bits ++ s_t) u_ml
  have ha12 := spec_ad ctx_p L B_tot ct_k0 rst_k s ((encode sv2).bits ++ u_ml) hv_ctk0
  rw [had_eq] at ha12
  have ha13 := restore_space (encode sv2) ((encode ct_next).bits ++ s_tn) u_ml
  have ha14 := pairTag_space (encode sv2) (encode ct_next) s_tn u_ml
  have ha15 := spec_anx (sv2, ct_next) s_tn u_ml
  have hhdr_n_eq : (((sv2.1.1, sv2.1.2 + 1), (sv2.2, ct_next)) : AccLoopHdr) = accHdr (k + 1) := by
    simp only [accHdr, hnext_acc, sv2]
  rw [hhdr_n_eq] at ha15
  have ha16 := showArrM_space (encode (accHdr (k + 1))) (mem_b1.map encode) s_tn u_ld (8 * W_base) (elemWidthBound ctx_w)
    (haccHdr_w (k + 1) hk)
    (fun t ht => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht; exact width_encode_ringElem_le (hmem_v e he))
  rw [List.length_map, hmem_len] at ha16
  have ha17 := showArrM_space (encode (accHdr (k + 1))) (afterLD.2.map encode) (arrayBits (mem_b1.map encode) ++ s_tn) u
    (8 * W_base) (rowWidthBound ctx_w) (haccHdr_w (k + 1) hk)
    (fun t ht => by obtain ⟨rw0, hrw0, rfl⟩ := List.mem_map.mp ht; exact width_encode_row_le (hv_ld.2.2 rw0 hrw0))
  rw [List.length_map, hv_ld.2.1] at ha17
  have haccRest_n_eq : arrayBits (afterLD.2.map encode) ++ (arrayBits (mem_b1.map encode) ++ s_tn) = accRest (k + 1) := by
    simp only [accRest, hnext_acc, hrs_rd_eq, s_tn]
  rw [haccRest_n_eq] at ha17
  -- Power & width bounds
  have hw_hdrk := haccHdr_w k hk.le
  have haa_w : (encode (sv1, cn_rd)).width ≤ 8 * W_base := by
    change (encode sv1).width + (encode cn_rd).width + 1 ≤ _; omega
  have hanx_w : (encode (sv2, ct_next)).width ≤ 8 * W_base := by
    change (encode sv2).width + (encode ct_next).width + 1 ≤ _; omega
  have hp_ar : ((encode (accHdr k)).width + 2) ^ k_ar ≤ Q_big :=
    pow_le_big58 rfl rfl hWb4 (by omega) (by unfold kMax58 kPT58; omega)
  have hp_aa : ((encode (sv1, cn_rd)).width + 2) ^ k_aa ≤ Q_big :=
    pow_le_big58 rfl rfl hWb4 (by omega) (by unfold kMax58 kPT58; omega)
  have hp_anx : ((encode (sv2, ct_next)).width + 2) ^ k_anx ≤ Q_big :=
    pow_le_big58 rfl rfl hWb4 (by omega) (by unfold kMax58 kPT58; omega)
  have hp_rd : D_unit ctx_w B_nd ^ k_rd ≤ Q_big :=
    (Nat.pow_le_pow_left hDu_nd_le k_rd).trans
      ((Nat.pow_le_pow_left (Nat.le_add_right _ 2) k_rd).trans
        (pow_le_big58 rfl rfl hWb4 (by omega) (by unfold kMax58 kVM58; omega)))
  have hp_ad : D_unit ctx_p B_tot ^ k_ad ≤ Q_big :=
    (Nat.pow_le_pow_left hDu_p_le_w k_ad).trans
      ((Nat.pow_le_pow_left (Nat.le_add_right _ 2) k_ad).trans
        (pow_le_big58 rfl rfl hWb4 (by omega) (by unfold kMax58 kVM58; omega)))
  have hrw := rowWidth_le_dunit ctx_w (max B_tot B_nd)
  have hew := elemWidth_le_dunit ctx_w (max B_tot B_nd)
  have harr_nd : N * (2 * rowWidthBound ctx_w + 1) + 1 = arrayWidthBound ctx_w N := rfl
  have hmem_w : Mlen_br * (2 * elemWidthBound ctx_w + 1) + 1 = memWidthBound ctx_w Mlen_br := rfl
  have hCrd : C_rd * D_unit ctx_w B_nd ^ k_rd ≤ K_big := Nat.mul_le_mul (by unfold Csum58; omega) hp_rd
  have hCad : C_ad * D_unit ctx_p B_tot ^ k_ad ≤ K_big := Nat.mul_le_mul (by unfold Csum58; omega) hp_ad
  have hs1 := to_S (S_tot - 4) ha1 (by refine space_max hAK4 ?_ ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have hs2 := to_S (S_tot - 4) ha2 (by simp only [List.length_append]; refine space_max0 hAK4 ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have hs3 := to_S (S_tot - 4) ha3 (by simp only [List.length_append, Tree.bits_length]; refine space_max2 hAK4 ?_ ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have hs4 := to_S (S_tot - 4) ha4 (by simp only [List.length_append, Tree.bits_length]; refine space_addmax hAK4 ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have hs5 := to_S (S_tot - 4) ha5 (by simp only [List.length_append, Tree.bits_length]; refine space_max2 hAK4 ?_ ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have hs6 := to_S (S_tot - 4) ha6 (by simp only [List.length_append]; refine space_max0 hAK4 ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have hs7 := to_S (S_tot - 4) ha7 (by simp only [List.length_append]; refine space_max hAK4 ?_ ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have hs8 := to_S (S_tot - 4) ha8 (by rw [harr_nd]; refine space_max3 hAK4 ?_ ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have hs9 := to_S (S_tot - 4) ha9 (by rw [hmem_w]; refine space_max3 hAK4 ?_ ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have hs10 := to_S (S_tot - 4) ha10 (by refine space_max0 hAK4 ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have hs11 := to_S (S_tot - 4) ha11 (by simp only [List.length_append, Tree.bits_length]; refine space_max2 hAK4 ?_ ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have hs12 := to_S (S_tot - 4) ha12 (by simp only [List.length_append, Tree.bits_length]; refine space_addmax hAK4 ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have hs13 := to_S (S_tot - 4) ha13 (by simp only [List.length_append, Tree.bits_length]; refine space_max2 hAK4 ?_ ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have hs14 := to_S (S_tot - 4) ha14 (by refine space_max0 hAK4 ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have hs15 := to_S (S_tot - 4) ha15 (by refine space_max hAK4 ?_ ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have hs16 := to_S (S_tot - 4) ha16 (by rw [hmem_w]; refine space_max3 hAK4 ?_ ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have hs17 := to_S (S_tot - 4) ha17 (by simp only [List.length_append]; rw [harr_nd]; refine space_max3 hAK4 ?_ ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have hseq := seq_S hs1 (seq_S hs2 (seq_S hs3 (seq_S hs4 (seq_S hs5
    (seq_S hs6 (seq_S hs7 (seq_S hs8 (seq_S hs9 (seq_S hs10
      (seq_S hs11 (seq_S hs12 (seq_S hs13 (seq_S hs14 (seq_S hs15
        (seq_S hs16 hs17)))))))))))))))
  refine hseq.mono ?_ le_rfl
  set M := Mlen_br + N + L + 1
  have hlin1 : N * (6 * rowWidthBound ctx_w + 6) ≤ M * Q_big :=
    Nat.mul_le_mul (by omega) (by omega)
  have hlin2 : Mlen_br * (6 * elemWidthBound ctx_w + 6) ≤ M * Q_big :=
    Nat.mul_le_mul (by omega) (by omega)
  have hrdt : C_rd * (N + 1) ^ 1 * D_unit ctx_w B_nd ^ k_rd ≤ C_rd * (M * Q_big) := by
    rw [pow_one]
    calc _ ≤ C_rd * M * Q_big := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hp_rd
      _ = C_rd * (M * Q_big) := by rw [mul_assoc]
  have hadt : C_ad * (L + 1) ^ 1 * D_unit ctx_p B_tot ^ k_ad ≤ C_ad * (M * Q_big) := by
    rw [pow_one]
    calc _ ≤ C_ad * M * Q_big := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hp_ad
      _ = C_ad * (M * Q_big) := by rw [mul_assoc]
  have h1M : Q_big ≤ M * Q_big := Nat.le_mul_of_pos_left Q_big (by dsimp only [M]; omega)
  have hdist : (C_rd + C_ad + 50) * M * Q_big =
      C_rd * (M * Q_big) + C_ad * (M * Q_big) + 50 * (M * Q_big) := by
    rw [add_mul, add_mul, add_mul, add_mul, mul_assoc C_rd, mul_assoc C_ad, mul_assoc 50]
  have hZ0 : 0 ≤ M * Q_big := Nat.zero_le _
  linarith only [hlin1, hlin2, hrdt, hadt, h1M, hp_ar, hp_aa, hp_anx, hsv1_w, hsv2_w, hW2_le_Q, hdist, hZ0]

private lemma accLoop_runs
    (grc : GroupRunCtx) (hok : grc.Ok)
    (B_tot Mlen_br W_node : ℕ) (c_tot : Ctrl) (rs_tot : List Row) (mem_b1 : List RingElem)
    (s u : Word) (afterLD : Ctrl × List Row) :
    let ctx_p : RingCtx := (grc.p, grc.fRem)
    let ctx_w : RingCtx := (grc.p ^ (grc.e_w + 1), grc.fRem)
    let L := grc.K_deg + 1
    let N := grc.N
    let B_nd := max N (max grc.p (grc.p ^ grc.e_w))
    let W_base := (encode grc).width + D_unit ctx_w (max B_tot B_nd) + W_node + 4
    let P_big := (W_base + 2) ^ kOut58
    let Q_big := 4 ^ (kMax58 + 4) * P_big
    let F5 := (N + 1) ^ 3 + (L + 1) * (Mlen_br + N + L + 1) + (Mlen_br + L + N + 1)
    let S_tot := s.length + u.length + arrayWidthBound ctx_p L + memWidthBound ctx_w Mlen_br +
      arrayWidthBound ctx_w L + arrayWidthBound ctx_w N + COut58 * P_big
    let accAt := fun j => accPolyStepFn^[j] (0, afterLD, (c_tot, rs_tot))
    let accHdr : ℕ → AccLoopHdr := fun j => ((grc, (accAt j).1), ((accAt j).2.1.1, (accAt j).2.2.1))
    let accRest : ℕ → Word := fun j =>
      arrayBits ((accAt j).2.1.2.map encode) ++
        (arrayBits (mem_b1.map encode) ++ (arrayBits ((accAt j).2.2.2.map encode) ++ s))
    grc.K_deg ≤ B_tot →
    ValidState ctx_w N B_nd afterLD.1 afterLD.2 →
    (∀ j < N, ValidElem ctx_p (readEntry ctx_w afterLD.2 j 2)) →
    mem_b1.length = Mlen_br →
    (∀ e ∈ mem_b1, ValidElem ctx_w e) →
    (∀ j ≤ L,
      (accAt j).1 = j ∧
      ValidState ctx_w N B_nd (accAt j).2.1.1 (accAt j).2.1.2 ∧
      (accAt j).2.1.2 = afterLD.2 ∧
      ValidState ctx_p L B_tot (accAt j).2.2.1 (accAt j).2.2.2) →
    SpaceRuns (ctrlWhile accCondM accStepM)
      (io ((encode (accHdr 0)).bits ++ accRest 0) u)
      (io ((encode (accHdr L)).bits ++ accRest L) u)
      ((C_rd + C_ad + 70) * F5 * Q_big)
      S_tot := by
  intro ctx_p ctx_w L N B_nd W_base P_big Q_big F5 S_tot accAt accHdr accRest
    hK_Btot hv_ld hld_col2_p hmem_len hmem_v hacc_inv
  let K_big := Csum58 * Q_big
  let A_arr := arrayWidthBound ctx_p L + memWidthBound ctx_w Mlen_br +
    arrayWidthBound ctx_w L + arrayWidthBound ctx_w N + s.length + u.length
  have hWb4 : 4 ≤ W_base := by dsimp only [W_base]; omega
  obtain ⟨hDu_p_le_w, hDu_nd_le, _⟩ := dunit_bounds grc ctx_p ctx_w B_tot B_nd rfl rfl
  obtain ⟨hW2_le_Q, hQ_le_K, _, _, h50_4⟩ := budget_consts58 W_base P_big Q_big K_big rfl rfl rfl hWb4
  have hAK4 : A_arr + 50 * K_big ≤ S_tot - 4 := by
    apply Nat.le_sub_of_add_le; dsimp only [S_tot, A_arr]; omega
  have hSsub4 : S_tot - 4 + 4 = S_tot := by
    have h4 : 4 ≤ COut58 * P_big := by omega
    exact Nat.sub_add_cancel (by dsimp only [S_tot]; omega)
  have hL_sz : L.size ≤ D_unit ctx_w (max B_tot B_nd) := by
    have h1 : L ≤ max B_tot B_nd := hok.2.2.2.2.1.trans ((le_max_left _ _).trans (le_max_right _ _))
    have h2 := Nat.size_le_size h1
    unfold D_unit ctrlWidthBound numIRegs; omega
  have hmem_len' : (arrayBits (mem_b1.map encode)).length ≤ memWidthBound ctx_w Mlen_br :=
    arrayBits_mem_length_le hmem_len hmem_v
  have hAccCond : ∀ k ≤ L, SpaceRuns accCondM (io ((encode (accHdr k)).bits ++ accRest k) u)
      (io ((encode (decide (k < L), accHdr k)).bits ++ accRest k) u) Q_big (S_tot - 4) := fun k hk => by
    obtain ⟨hk1, hv1, _, hv2⟩ := hacc_inv k hk
    have hraw := spec_ac (accHdr k) (accRest k) u
    have hceq : decide ((accHdr k).1.2 < (accHdr k).1.1.K_deg + 1) = decide (k < L) := by
      change decide ((accAt k).1 < L) = _; rw [hk1]
    rw [hceq] at hraw
    have hw : (encode (accHdr k)).width ≤ 8 * W_base := by
      have h1 := (width_encode_ctrl_le hv1.1).trans ((ctrlWidth_le_dunit ctx_w B_nd).trans hDu_nd_le)
      have h2 := (width_encode_ctrl_le hv2.1).trans ((ctrlWidth_le_dunit ctx_p B_tot).trans hDu_p_le_w)
      have hksz : k.size ≤ D_unit ctx_w (max B_tot B_nd) := (Nat.size_le_size hk).trans hL_sz
      change ((encode grc).width + (encode (accAt k).1).width + 1) +
        ((encode (accAt k).2.1.1).width + (encode (accAt k).2.2.1).width + 1) + 1 ≤ 8 * W_base
      rw [hk1, width_encode_nat]; dsimp only [W_base]; omega
    have hrl : (accRest k).length ≤ arrayWidthBound ctx_w N + memWidthBound ctx_w Mlen_br + arrayWidthBound ctx_p L + s.length := by
      have h1 := arrayBits_rows_length_le hv1.2.1 hv1.2.2
      have h2 := arrayBits_rows_length_le hv2.2.1 hv2.2.2
      simp only [accRest, List.length_append]; omega
    have hpow : ((encode (accHdr k)).width + 2) ^ k_ac ≤ Q_big :=
      pow_le_big58 rfl rfl hWb4 (by omega) (by unfold kMax58 kPT58; omega)
    refine to_S (S_tot - 4) (hraw.mono hpow le_rfl) ?_
    refine space_max hAK4 ?_ ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega
  have hloop := ctrlWhile_space accCondM accStepM
    (fun h : AccLoopHdr => decide (h.1.2 < h.1.1.K_deg + 1)) accHdr accRest u
    L Q_big ((C_rd + C_ad + 50) * (Mlen_br + N + L + 1) * Q_big) (S_tot - 4)
    (fun k hk => by change decide ((accAt k).1 < L) = true; rw [(hacc_inv k hk.le).1]; exact decide_eq_true hk)
    (by change decide ((accAt L).1 < L) = false; rw [(hacc_inv L le_rfl).1]; exact decide_eq_false (lt_irrefl L))
    (fun k hk => by
      have hceq : decide ((accHdr k).1.2 < (accHdr k).1.1.K_deg + 1) = decide (k < L) := by
        change decide ((accAt k).1 < L) = _; rw [(hacc_inv k hk).1]
      rw [hceq]; exact hAccCond k hk)
    (fun k hk => accStep_runs grc hok B_tot Mlen_br W_node c_tot rs_tot mem_b1 s u afterLD k
      hK_Btot hv_ld hld_col2_p hmem_len hmem_v hk hacc_inv)
  refine hloop.mono ?_ (by rw [hSsub4])
  have hF5_ge1 : 1 ≤ F5 := by dsimp only [F5]; omega
  have hF5_L : L * (Mlen_br + N + L + 1) ≤ F5 := by
    have := Nat.mul_le_mul_right (Mlen_br + N + L + 1) (Nat.le_add_right L 1)
    dsimp only [F5]; omega
  have h1M : Q_big ≤ (Mlen_br + N + L + 1) * Q_big := Nat.le_mul_of_pos_left Q_big (Nat.succ_pos _)
  have h1F : Q_big ≤ F5 * Q_big := Nat.le_mul_of_pos_left Q_big hF5_ge1
  have hbody : (C_rd + C_ad + 50) * (Mlen_br + N + L + 1) * Q_big + Q_big + 6 ≤
      (C_rd + C_ad + 60) * ((Mlen_br + N + L + 1) * Q_big) := by
    have h60 : C_rd + C_ad + 60 = (C_rd + C_ad + 50) + 10 := by omega
    have hd : (C_rd + C_ad + 60) * ((Mlen_br + N + L + 1) * Q_big) =
        (C_rd + C_ad + 50) * (Mlen_br + N + L + 1) * Q_big + 10 * ((Mlen_br + N + L + 1) * Q_big) := by
      rw [h60, add_mul, ← mul_assoc (C_rd + C_ad + 50)]
    omega
  have hLmul : L * ((C_rd + C_ad + 50) * (Mlen_br + N + L + 1) * Q_big + Q_big + 6) ≤
      (C_rd + C_ad + 60) * F5 * Q_big := by
    calc _ ≤ L * ((C_rd + C_ad + 60) * ((Mlen_br + N + L + 1) * Q_big)) := Nat.mul_le_mul_left L hbody
      _ = (C_rd + C_ad + 60) * (L * (Mlen_br + N + L + 1)) * Q_big := by
          rw [mul_left_comm L (C_rd + C_ad + 60), ← mul_assoc L, ← mul_assoc]
      _ ≤ (C_rd + C_ad + 60) * F5 * Q_big := Nat.mul_le_mul_right Q_big (Nat.mul_le_mul_left _ hF5_L)
  have h70 : C_rd + C_ad + 70 = (C_rd + C_ad + 60) + 10 := by omega
  have hdist : (C_rd + C_ad + 70) * F5 * Q_big = (C_rd + C_ad + 60) * F5 * Q_big + 10 * (F5 * Q_big) := by
    rw [h70, add_mul, add_mul, mul_assoc 10]
  have hZ0 : 0 ≤ F5 * Q_big := Nat.zero_le _
  linarith only [hLmul, h1F, hW2_le_Q, hdist, hZ0]

/-! ### Phase 5d: Discard `rs_node` & Restore `mem_br` mod `p` -/

private lemma phase5d_runs
    (grc : GroupRunCtx) (hok : grc.Ok)
    (B_tot Mlen_br W_node : ℕ) (c_tot : Ctrl) (rs_tot : List Row) (mem_b1 : List RingElem)
    (s u : Word) (afterLD : Ctrl × List Row) :
    let ctx_p : RingCtx := (grc.p, grc.fRem)
    let ctx_w : RingCtx := (grc.p ^ (grc.e_w + 1), grc.fRem)
    let L := grc.K_deg + 1
    let N := grc.N
    let B_nd := max N (max grc.p (grc.p ^ grc.e_w))
    let W_base := (encode grc).width + D_unit ctx_w (max B_tot B_nd) + W_node + 4
    let P_big := (W_base + 2) ^ kOut58
    let Q_big := 4 ^ (kMax58 + 4) * P_big
    let F5 := (N + 1) ^ 3 + (L + 1) * (Mlen_br + N + L + 1) + (Mlen_br + L + N + 1)
    let S_tot := s.length + u.length + arrayWidthBound ctx_p L + memWidthBound ctx_w Mlen_br +
      arrayWidthBound ctx_w L + arrayWidthBound ctx_w N + COut58 * P_big
    let accL := accPolyStepFn^[L] (0, afterLD, (c_tot, rs_tot))
    let accHdrL : AccLoopHdr := ((grc, accL.1), (accL.2.1.1, accL.2.2.1))
    let accRestL : Word :=
      arrayBits (accL.2.1.2.map encode) ++
        (arrayBits (mem_b1.map encode) ++ (arrayBits (accL.2.2.2.map encode) ++ s))
    ValidState ctx_w N B_nd afterLD.1 afterLD.2 →
    mem_b1.length = Mlen_br →
    (∀ e ∈ mem_b1, ValidElem ctx_w e) →
    (accL.1 = L ∧ ValidState ctx_w N B_nd accL.2.1.1 accL.2.1.2 ∧
      accL.2.1.2 = afterLD.2 ∧ ValidState ctx_p L B_tot accL.2.2.1 accL.2.2.2) →
    SpaceRuns
      (accFinM.seq (stash.seq (discardArrayMachine.seq (restore.seq
        (unpairTag.seq (stash.seq (rModPScanM.seq (discard.seq restore))))))))
      (io ((encode accHdrL).bits ++ accRestL) u)
      (io ((encode accL.2.2.1).bits ++
        (arrayBits ((mem_b1.map (rModP grc.p)).map encode) ++ (arrayBits (accL.2.2.2.map encode) ++ s))) u)
      (120 * F5 * Q_big)
      S_tot := by
  intro ctx_p ctx_w L N B_nd W_base P_big Q_big F5 S_tot accL accHdrL accRestL
    hv_ld hmem_len hmem_v haccL
  let K_big := Csum58 * Q_big
  let A_arr := arrayWidthBound ctx_p L + memWidthBound ctx_w Mlen_br +
    arrayWidthBound ctx_w L + arrayWidthBound ctx_w N + s.length + u.length
  have hp_pos : 0 < grc.p := by have := hok.1; omega
  have hp_le_M0 : grc.p ≤ ctx_w.1 := Nat.le_self_pow (Nat.succ_ne_zero _) grc.p
  have hWb4 : 4 ≤ W_base := by dsimp only [W_base]; omega
  have hDu_le_Wb : D_unit ctx_w (max B_tot B_nd) ≤ W_base := by dsimp only [W_base]; omega
  obtain ⟨hDu_p_le_w, hDu_nd_le, _⟩ := dunit_bounds grc ctx_p ctx_w B_tot B_nd rfl rfl
  obtain ⟨hW2_le_Q, hQ_le_K, h100_le_K, h50, _⟩ := budget_consts58 W_base P_big Q_big K_big rfl rfl rfl hWb4
  have hAK : A_arr + 50 * K_big ≤ S_tot := by dsimp only [S_tot, A_arr]; omega
  obtain ⟨hL1, hv_ndL, hrs_ndL, hv_totL⟩ := haccL
  set c_totF := accL.2.2.1
  set rs_totF := accL.2.2.2
  let tail_F := arrayBits (rs_totF.map encode) ++ s
  let tail_mF := arrayBits (mem_b1.map encode) ++ tail_F
  have hL_sz : L.size ≤ D_unit ctx_w (max B_tot B_nd) := by
    have h1 : L ≤ max B_tot B_nd := hok.2.2.2.2.1.trans ((le_max_left _ _).trans (le_max_right _ _))
    have h2 := Nat.size_le_size h1
    unfold D_unit ctrlWidthBound numIRegs; omega
  have hw_accL : (encode accHdrL).width ≤ 8 * W_base := by
    have h1 : (encode accL.2.1.1).width ≤ D_unit ctx_w (max B_tot B_nd) :=
      (width_encode_ctrl_le hv_ndL.1).trans ((ctrlWidth_le_dunit ctx_w B_nd).trans hDu_nd_le)
    have h2 : (encode c_totF).width ≤ D_unit ctx_w (max B_tot B_nd) :=
      (width_encode_ctrl_le hv_totL.1).trans ((ctrlWidth_le_dunit ctx_p B_tot).trans hDu_p_le_w)
    change ((encode grc).width + (encode accL.1).width + 1) +
      ((encode accL.2.1.1).width + (encode c_totF).width + 1) + 1 ≤ 8 * W_base
    rw [hL1, width_encode_nat]; dsimp only [W_base]; omega
  have hctF_w := (width_encode_ctrl_le hv_totL.1).trans ((ctrlWidth_le_dunit ctx_p B_tot).trans hDu_p_le_w)
  have hp_w : (encode grc.p).width ≤ W_base :=
    (grc_width_fields grc).2.trans (by dsimp only [W_base]; omega)
  have hpsz_le : grc.p.size ≤ W_base := by rw [width_encode_nat] at hp_w; omega
  have hctFp_w : (encode (c_totF, grc.p)).width ≤ 3 * W_base := by
    change (encode c_totF).width + (encode grc.p).width + 1 ≤ 3 * W_base; omega
  have hrs_ld_len : (arrayBits (afterLD.2.map encode)).length ≤ arrayWidthBound ctx_w N :=
    arrayBits_rows_length_le hv_ld.2.1 hv_ld.2.2
  have hmem_b1_len : (arrayBits (mem_b1.map encode)).length ≤ memWidthBound ctx_w Mlen_br :=
    arrayBits_mem_length_le hmem_len hmem_v
  have hrsF_len : (arrayBits (rs_totF.map encode)).length ≤ arrayWidthBound ctx_p L :=
    arrayBits_rows_length_le hv_totL.2.1 hv_totL.2.2
  have hmem_rest_len : (arrayBits ((mem_b1.map (rModP grc.p)).map encode)).length ≤ memWidthBound ctx_w Mlen_br := by
    refine arrayBits_mem_length_le (by rw [List.length_map]; exact hmem_len) (fun e he => ?_)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he
    have hvy := hmem_v y hy
    refine ⟨by simp [rModP, hvy.1], fun x hx => ?_⟩
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
    exact (Nat.mod_lt z hp_pos).trans_le hp_le_M0
  have htail_F : tail_F.length ≤ arrayWidthBound ctx_p L + s.length := by
    simp only [tail_F, List.length_append]; omega
  have htail_mF : tail_mF.length ≤ memWidthBound ctx_w Mlen_br + arrayWidthBound ctx_p L + s.length := by
    simp only [tail_mF, List.length_append]; omega
  have haccRest_L : accRestL = arrayBits (afterLD.2.map encode) ++ tail_mF := by
    change arrayBits (accL.2.1.2.map encode) ++ (arrayBits (mem_b1.map encode) ++ (arrayBits (rs_totF.map encode) ++ s)) = _
    rw [hrs_ndL]
  have haccRest_L_len : accRestL.length ≤ arrayWidthBound ctx_w N + memWidthBound ctx_w Mlen_br + arrayWidthBound ctx_p L + s.length := by
    rw [haccRest_L, List.length_append]; omega
  -- Instantiate the 9 primitive steps of Phase 5d
  have hp5d1 := spec_af accHdrL accRestL u
  have hp5d1_out : io ((encode (accHdrL.2.2, accHdrL.1.1.p)).bits ++ accRestL) u =
      io ((encode (c_totF, grc.p)).bits ++ (arrayBits (afterLD.2.map encode) ++ tail_mF)) u := by
    rw [haccRest_L]
  rw [hp5d1_out] at hp5d1
  have hp5d2 := stash_space (encode (c_totF, grc.p)) (arrayBits (afterLD.2.map encode) ++ tail_mF) u
  have hp5d3 := discardArray_space (afterLD.2.map encode) tail_mF ((encode (c_totF, grc.p)).bits ++ u) (rowWidthBound ctx_w)
    (fun t ht => by obtain ⟨rw0, hrw0, rfl⟩ := List.mem_map.mp ht; exact width_encode_row_le (hv_ld.2.2 rw0 hrw0))
  rw [List.length_map, hv_ld.2.1] at hp5d3
  have hp5d4 := restore_space (encode (c_totF, grc.p)) tail_mF u
  have hp5d5 := unpairTag_space (encode c_totF) (encode grc.p) tail_mF u
  have hp5d6 := stash_space (encode c_totF) ((encode grc.p).bits ++ tail_mF) u
  have hp5d7 := spec_rm grc.p ctx_w.1 Mlen_br grc.fRem mem_b1 tail_F ((encode c_totF).bits ++ u)
    hp_pos hp_le_M0 hmem_len hmem_v
  change SpaceRuns rModPScanM
    (io ((encode grc.p).bits ++ (arrayBits (mem_b1.map encode) ++ tail_F)) ((encode c_totF).bits ++ u))
    (io ((encode grc.p).bits ++ (arrayBits ((mem_b1.map (rModP grc.p)).map encode) ++ tail_F)) ((encode c_totF).bits ++ u))
    ((Mlen_br + 1) * (grc.p.size + elemWidthBound ctx_w + 2) ^ (k_rm + 3) * 100)
    (memWidthBound ctx_w Mlen_br + max tail_F.length ((encode c_totF).bits ++ u).length +
      100 * (grc.p.size + elemWidthBound ctx_w + 2) ^ (k_rm + 3)) at hp5d7
  have hp5d8 := discard_space (encode grc.p) (arrayBits ((mem_b1.map (rModP grc.p)).map encode) ++ tail_F) ((encode c_totF).bits ++ u)
  have hp5d9 := restore_space (encode c_totF) (arrayBits ((mem_b1.map (rModP grc.p)).map encode) ++ tail_F) u
  have hpow_af : ((encode accHdrL).width + 2) ^ k_af ≤ Q_big :=
    pow_le_big58 rfl rfl hWb4 (by omega) (by unfold kMax58 kPT58; omega)
  have hpow_rm : (grc.p.size + elemWidthBound ctx_w + 2) ^ (k_rm + 3) ≤ Q_big :=
    pow_le_big58 rfl rfl hWb4 (by have := elemWidth_le_dunit ctx_w (max B_tot B_nd); omega) (by unfold kMax58 kVM58; omega)
  have hrw := rowWidth_le_dunit ctx_w (max B_tot B_nd)
  have harr_nd : N * (2 * rowWidthBound ctx_w + 1) + 1 = arrayWidthBound ctx_w N := rfl
  have q1 := to_S S_tot hp5d1 (by refine space_max hAK ?_ ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have q2 := to_S S_tot hp5d2 (by simp only [List.length_append]; refine space_max2 hAK ?_ ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have q3 := to_S S_tot hp5d3 (by simp only [List.length_append, Tree.bits_length]; rw [harr_nd]; refine space_max2 hAK ?_ ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have q4 := to_S S_tot hp5d4 (by refine space_max2 hAK ?_ ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have q5 := to_S S_tot hp5d5 (by refine space_max0 hAK ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have q6 := to_S S_tot hp5d6 (by simp only [List.length_append, Tree.bits_length]; refine space_max2 hAK ?_ ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have q7 := to_S S_tot hp5d7 (by simp only [List.length_append, Tree.bits_length]; refine space_addmax hAK ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have q8 := to_S S_tot hp5d8 (by simp only [List.length_append, Tree.bits_length]; refine space_max2 hAK ?_ ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have q9 := to_S S_tot hp5d9 (by simp only [List.length_append]; refine space_max2 hAK ?_ ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have hseq := seq_S q1 (seq_S q2 (seq_S q3 (seq_S q4 (seq_S q5 (seq_S q6 (seq_S q7 (seq_S q8 q9)))))))
  refine hseq.mono ?_ le_rfl
  have hF5_ge1 : 1 ≤ F5 := by dsimp only [F5]; omega
  have h1F : Q_big ≤ F5 * Q_big := Nat.le_mul_of_pos_left Q_big hF5_ge1
  have hlin_Nd : N * (6 * rowWidthBound ctx_w + 5) ≤ F5 * Q_big :=
    Nat.mul_le_mul (by dsimp only [F5]; omega) (by omega)
  have hrm_t : (Mlen_br + 1) * (grc.p.size + elemWidthBound ctx_w + 2) ^ (k_rm + 3) * 100 ≤ 100 * (F5 * Q_big) := by
    calc _ = 100 * ((Mlen_br + 1) * (grc.p.size + elemWidthBound ctx_w + 2) ^ (k_rm + 3)) := by
            rw [mul_comm _ 100]
      _ ≤ 100 * (F5 * Q_big) := Nat.mul_le_mul_left 100 (Nat.mul_le_mul (by dsimp only [F5]; omega) hpow_rm)
  have h120 : 120 * F5 * Q_big = 100 * (F5 * Q_big) + 20 * (F5 * Q_big) := by
    rw [show (120 : ℕ) = 100 + 20 by decide, add_mul, add_mul, mul_assoc 100, mul_assoc 20]
  have hZ0 : 0 ≤ F5 * Q_big := Nat.zero_le _
  linarith only [hrm_t, hlin_Nd, h1F, hpow_af, hctFp_w, hctF_w, hp_w, hDu_le_Wb, hW2_le_Q, h120, hZ0]

/-! ### Phase 5b2: Late Division & Accumulation Init (`phase5b2_runs`) -/

private lemma phase5b2_runs
    (grc : GroupRunCtx) (hok : grc.Ok)
    (B_tot Mlen_br W_node : ℕ) (c_tot : Ctrl) (rs_tot : List Row) (mem_b1 : List RingElem)
    (s u : Word) (afterLag : Ctrl × List Row)
    (M_tail : StackVM.Machine) (st_end : StackVM.Store) (t_tail : ℕ) :
    let ctx_p : RingCtx := (grc.p, grc.fRem)
    let ctx_w : RingCtx := (grc.p ^ (grc.e_w + 1), grc.fRem)
    let L := grc.K_deg + 1
    let N := grc.N
    let B_nd := max N (max grc.p (grc.p ^ grc.e_w))
    let W_base := (encode grc).width + D_unit ctx_w (max B_tot B_nd) + W_node + 4
    let P_big := (W_base + 2) ^ kOut58
    let Q_big := 4 ^ (kMax58 + 4) * P_big
    let F5 := (N + 1) ^ 3 + (L + 1) * (Mlen_br + N + L + 1) + (Mlen_br + L + N + 1)
    let S_tot := s.length + u.length + arrayWidthBound ctx_p L + memWidthBound ctx_w Mlen_br +
      arrayWidthBound ctx_w L + arrayWidthBound ctx_w N + COut58 * P_big
    let cn_ld0 := setIReg (setIReg (setIReg afterLag.1 5 grc.p) 6 (grc.p ^ grc.e_w)) 7 grc.dInv
    let afterLD := lateDivFn 2 (cn_ld0, afterLag.2)
    let tail_m := arrayBits (mem_b1.map encode) ++ (arrayBits (rs_tot.map encode) ++ s)
    let accHdr0 : AccLoopHdr := ((grc, 0), (afterLD.1, c_tot))
    let accRest0 : Word := arrayBits (afterLD.2.map encode) ++ tail_m
    ValidState ctx_p L B_tot c_tot rs_tot →
    ValidState ctx_w N B_nd afterLag.1 afterLag.2 →
    ValidState ctx_w N B_nd cn_ld0 afterLag.2 →
    ValidState ctx_w N B_nd afterLD.1 afterLD.2 →
    mem_b1.length = Mlen_br →
    (∀ e ∈ mem_b1, ValidElem ctx_w e) →
    SpaceRuns M_tail (io ((encode accHdr0).bits ++ accRest0) u) st_end t_tail S_tot →
    SpaceRuns
      (prepLateDivM.seq (unpairTag.seq (stash.seq (lateDivM.seq (restore.seq (pairTag.seq (accInitM.seq M_tail)))))))
      (io ((encode ((grc, c_tot), afterLag.1)).bits ++ (arrayBits (afterLag.2.map encode) ++ tail_m)) u)
      st_end
      ((C_ld + 10) * F5 * Q_big + t_tail)
      S_tot := by
  intro ctx_p ctx_w L N B_nd W_base P_big Q_big F5 S_tot cn_ld0 afterLD tail_m accHdr0 accRest0
    hv_tot hv_lag hv_ld0 hv_ld hmem_len hmem_v hTail
  let K_big := Csum58 * Q_big
  let A_arr := arrayWidthBound ctx_p L + memWidthBound ctx_w Mlen_br +
    arrayWidthBound ctx_w L + arrayWidthBound ctx_w N + s.length + u.length
  have hWb4 : 4 ≤ W_base := by dsimp only [W_base]; omega
  have hDu_le_Wb : D_unit ctx_w (max B_tot B_nd) ≤ W_base := by dsimp only [W_base]; omega
  obtain ⟨hDu_p_le_w, hDu_nd_le, _⟩ := dunit_bounds grc ctx_p ctx_w B_tot B_nd rfl rfl
  obtain ⟨hW2_le_Q, hQ_le_K, _, h50, _⟩ := budget_consts58 W_base P_big Q_big K_big rfl rfl rfl hWb4
  have hAK : A_arr + 50 * K_big ≤ S_tot := by dsimp only [S_tot, A_arr]; omega
  have hct_w := (width_encode_ctrl_le hv_tot.1).trans ((ctrlWidth_le_dunit ctx_p B_tot).trans hDu_p_le_w)
  have hcn_lag_w := (width_encode_ctrl_le hv_lag.1).trans ((ctrlWidth_le_dunit ctx_w B_nd).trans hDu_nd_le)
  have hcn_ld0_w := (width_encode_ctrl_le hv_ld0.1).trans ((ctrlWidth_le_dunit ctx_w B_nd).trans hDu_nd_le)
  have hcn_ld_w := (width_encode_ctrl_le hv_ld.1).trans ((ctrlWidth_le_dunit ctx_w B_nd).trans hDu_nd_le)
  have hw_gc : (encode (grc, c_tot)).width ≤ 3 * W_base := by
    change (encode grc).width + (encode c_tot).width + 1 ≤ 3 * W_base; dsimp only [W_base]; omega
  have hpld_w : (encode ((grc, c_tot), afterLag.1)).width ≤ 5 * W_base := by
    change (encode (grc, c_tot)).width + (encode afterLag.1).width + 1 ≤ _; omega
  have hai_w : (encode ((grc, c_tot), afterLD.1)).width ≤ 5 * W_base := by
    change (encode (grc, c_tot)).width + (encode afterLD.1).width + 1 ≤ _; omega
  have hrs_lag_len : (arrayBits (afterLag.2.map encode)).length ≤ arrayWidthBound ctx_w N :=
    arrayBits_rows_length_le hv_lag.2.1 hv_lag.2.2
  have hrs_ld_len : (arrayBits (afterLD.2.map encode)).length ≤ arrayWidthBound ctx_w N :=
    arrayBits_rows_length_le hv_ld.2.1 hv_ld.2.2
  have htail_m : tail_m.length ≤ memWidthBound ctx_w Mlen_br + arrayWidthBound ctx_p L + s.length := by
    have h1 := arrayBits_mem_length_le hmem_len hmem_v
    have h2 := arrayBits_rows_length_le hv_tot.2.1 hv_tot.2.2
    simp only [tail_m, List.length_append]; omega
  have hp1 := spec_pld ((⟨grc, hok⟩, c_tot), afterLag.1) (arrayBits (afterLag.2.map encode) ++ tail_m) u
  have hp2 := unpairTag_space (encode (grc, c_tot)) (encode cn_ld0) (arrayBits (afterLag.2.map encode) ++ tail_m) u
  have hp3 := stash_space (encode (grc, c_tot)) ((encode cn_ld0).bits ++ (arrayBits (afterLag.2.map encode) ++ tail_m)) u
  have hp4 := spec_ld ctx_w N B_nd cn_ld0 afterLag.2 tail_m ((encode (grc, c_tot)).bits ++ u) hv_ld0
  have hp5 := restore_space (encode (grc, c_tot)) ((encode afterLD.1).bits ++ (arrayBits (afterLD.2.map encode) ++ tail_m)) u
  have hp6 := pairTag_space (encode (grc, c_tot)) (encode afterLD.1) (arrayBits (afterLD.2.map encode) ++ tail_m) u
  have hp7 := spec_ai ((grc, c_tot), afterLD.1) (arrayBits (afterLD.2.map encode) ++ tail_m) u
  have hpow_pld : ((encode ((grc, c_tot), afterLag.1)).width + 2) ^ k_pld ≤ Q_big :=
    pow_le_big58 rfl rfl hWb4 (by omega) (by unfold kMax58 kPT58; omega)
  have hpow_ai : ((encode ((grc, c_tot), afterLD.1)).width + 2) ^ k_ai ≤ Q_big :=
    pow_le_big58 rfl rfl hWb4 (by omega) (by unfold kMax58 kPT58; omega)
  have hpow_ld : D_unit ctx_w B_nd ^ k_ld ≤ Q_big :=
    (Nat.pow_le_pow_left hDu_nd_le k_ld).trans
      ((Nat.pow_le_pow_left (Nat.le_add_right _ 2) k_ld).trans
        (pow_le_big58 rfl rfl hWb4 (by omega) (by unfold kMax58 kVM58; omega)))
  have hCld : C_ld * D_unit ctx_w B_nd ^ k_ld ≤ K_big := Nat.mul_le_mul (by unfold Csum58; omega) hpow_ld
  have q1 := to_S S_tot hp1 (by simp only [List.length_append]; refine space_max hAK ?_ ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have q2 := to_S S_tot hp2 (by simp only [List.length_append]; refine space_max0 hAK ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have q3 := to_S S_tot hp3 (by simp only [List.length_append, Tree.bits_length]; refine space_max2 hAK ?_ ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have q4 := to_S S_tot hp4 (by simp only [List.length_append, Tree.bits_length]; refine space_addmax hAK ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have q5 := to_S S_tot hp5 (by simp only [List.length_append, Tree.bits_length]; refine space_max2 hAK ?_ ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have q6 := to_S S_tot hp6 (by simp only [List.length_append]; refine space_max0 hAK ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have q7 := to_S S_tot hp7 (by simp only [List.length_append]; refine space_max hAK ?_ ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have hseq := seq_S q1 (seq_S q2 (seq_S q3 (seq_S q4 (seq_S q5 (seq_S q6 (seq_S q7 hTail))))))
  refine hseq.mono ?_ le_rfl
  have hF5_ge1 : 1 ≤ F5 := by dsimp only [F5]; omega
  have h1F : Q_big ≤ F5 * Q_big := Nat.le_mul_of_pos_left Q_big hF5_ge1
  have hld_t : C_ld * (N + 1) ^ 1 * D_unit ctx_w B_nd ^ k_ld ≤ C_ld * F5 * Q_big := by
    rw [pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left C_ld (by dsimp only [F5]; omega)) hpow_ld
  have hdist : (C_ld + 10) * F5 * Q_big = C_ld * F5 * Q_big + 10 * (F5 * Q_big) := by
    rw [add_mul, add_mul, mul_assoc 10]
  have hZ0 : 0 ≤ F5 * Q_big := Nat.zero_le _
  linarith only [hld_t, h1F, hpow_pld, hpow_ai, hw_gc, hW2_le_Q, hdist, hZ0]

/-! ### Phase 5b1: Lagrange Interpolation (`phase5b1_runs`) -/

private lemma phase5b1_runs
    (grc : GroupRunCtx)
    (B_tot Mlen_br W_node : ℕ) (c_tot : Ctrl) (rs_tot : List Row) (mem_b1 : List RingElem)
    (s u : Word) (hdrN : NodeLoopHdr) (rs_nd : List Row)
    (M_tail : StackVM.Machine) (st_end : StackVM.Store) (t_tail : ℕ) :
    let ctx_p : RingCtx := (grc.p, grc.fRem)
    let ctx_w : RingCtx := (grc.p ^ (grc.e_w + 1), grc.fRem)
    let L := grc.K_deg + 1
    let N := grc.N
    let B_nd := max N (max grc.p (grc.p ^ grc.e_w))
    let W_base := (encode grc).width + D_unit ctx_w (max B_tot B_nd) + W_node + 4
    let P_big := (W_base + 2) ^ kOut58
    let Q_big := 4 ^ (kMax58 + 4) * P_big
    let F5 := (N + 1) ^ 3 + (L + 1) * (Mlen_br + N + L + 1) + (Mlen_br + L + N + 1)
    let S_tot := s.length + u.length + arrayWidthBound ctx_p L + memWidthBound ctx_w Mlen_br +
      arrayWidthBound ctx_w L + arrayWidthBound ctx_w N + COut58 * P_big
    let cn_lag0 := setIReg hdrN.2.2.1 5 grc.p
    let afterLag := lagrangePolyFn 0 1 2 3 (cn_lag0, rs_nd)
    let tail_m := arrayBits (mem_b1.map encode) ++ (arrayBits (rs_tot.map encode) ++ s)
    hdrN.1 = (grc, c_tot) →
    (encode hdrN).width ≤ 8 * W_base →
    ValidState ctx_p L B_tot c_tot rs_tot →
    ValidState ctx_w N B_nd hdrN.2.2.1 rs_nd →
    ValidState ctx_w N B_nd cn_lag0 rs_nd →
    ValidState ctx_w N B_nd afterLag.1 afterLag.2 →
    mem_b1.length = Mlen_br →
    (∀ e ∈ mem_b1, ValidElem ctx_w e) →
    SpaceRuns M_tail (io ((encode ((grc, c_tot), afterLag.1)).bits ++ (arrayBits (afterLag.2.map encode) ++ tail_m)) u) st_end t_tail S_tot →
    SpaceRuns
      (prepLagrangeM.seq (unpairTag.seq (stash.seq (lagrangeM.seq (restore.seq (pairTag.seq M_tail))))))
      (io ((encode hdrN).bits ++ (arrayBits (rs_nd.map encode) ++ tail_m)) u)
      st_end
      ((C_lg + 10) * F5 * Q_big + t_tail)
      S_tot := by
  intro ctx_p ctx_w L N B_nd W_base P_big Q_big F5 S_tot cn_lag0 afterLag tail_m
    hhdrN_eq hhdrN_w hv_tot hv_ndN hv_lag0 hv_lag hmem_len hmem_v hTail
  let K_big := Csum58 * Q_big
  let A_arr := arrayWidthBound ctx_p L + memWidthBound ctx_w Mlen_br +
    arrayWidthBound ctx_w L + arrayWidthBound ctx_w N + s.length + u.length
  have hWb4 : 4 ≤ W_base := by dsimp only [W_base]; omega
  have hDu_le_Wb : D_unit ctx_w (max B_tot B_nd) ≤ W_base := by dsimp only [W_base]; omega
  obtain ⟨hDu_p_le_w, hDu_nd_le, _⟩ := dunit_bounds grc ctx_p ctx_w B_tot B_nd rfl rfl
  obtain ⟨hW2_le_Q, hQ_le_K, _, h50, _⟩ := budget_consts58 W_base P_big Q_big K_big rfl rfl rfl hWb4
  have hAK : A_arr + 50 * K_big ≤ S_tot := by dsimp only [S_tot, A_arr]; omega
  have hct_w := (width_encode_ctrl_le hv_tot.1).trans ((ctrlWidth_le_dunit ctx_p B_tot).trans hDu_p_le_w)
  have hcn_lag0_w := (width_encode_ctrl_le hv_lag0.1).trans ((ctrlWidth_le_dunit ctx_w B_nd).trans hDu_nd_le)
  have hcn_lag_w := (width_encode_ctrl_le hv_lag.1).trans ((ctrlWidth_le_dunit ctx_w B_nd).trans hDu_nd_le)
  have hw_gc : (encode (grc, c_tot)).width ≤ 3 * W_base := by
    change (encode grc).width + (encode c_tot).width + 1 ≤ 3 * W_base; dsimp only [W_base]; omega
  have hrs_nd_len : (arrayBits (rs_nd.map encode)).length ≤ arrayWidthBound ctx_w N :=
    arrayBits_rows_length_le hv_ndN.2.1 hv_ndN.2.2
  have hrs_lag_len : (arrayBits (afterLag.2.map encode)).length ≤ arrayWidthBound ctx_w N :=
    arrayBits_rows_length_le hv_lag.2.1 hv_lag.2.2
  have htail_m : tail_m.length ≤ memWidthBound ctx_w Mlen_br + arrayWidthBound ctx_p L + s.length := by
    have h1 := arrayBits_mem_length_le hmem_len hmem_v
    have h2 := arrayBits_rows_length_le hv_tot.2.1 hv_tot.2.2
    simp only [tail_m, List.length_append]; omega
  have hp1 := spec_plg hdrN (arrayBits (rs_nd.map encode) ++ tail_m) u
  have hplg_eq : (hdrN.1, setIReg hdrN.2.2.1 5 hdrN.1.1.p) = ((grc, c_tot), cn_lag0) := by
    rw [hhdrN_eq]
  rw [hplg_eq] at hp1
  have hp2 := unpairTag_space (encode (grc, c_tot)) (encode cn_lag0) (arrayBits (rs_nd.map encode) ++ tail_m) u
  have hp3 := stash_space (encode (grc, c_tot)) ((encode cn_lag0).bits ++ (arrayBits (rs_nd.map encode) ++ tail_m)) u
  have hp4 := spec_lg ctx_w N B_nd cn_lag0 rs_nd tail_m ((encode (grc, c_tot)).bits ++ u) hv_lag0
  have hp5 := restore_space (encode (grc, c_tot)) ((encode afterLag.1).bits ++ (arrayBits (afterLag.2.map encode) ++ tail_m)) u
  have hp6 := pairTag_space (encode (grc, c_tot)) (encode afterLag.1) (arrayBits (afterLag.2.map encode) ++ tail_m) u
  have hpow_plg : ((encode hdrN).width + 2) ^ k_plg ≤ Q_big :=
    pow_le_big58 rfl rfl hWb4 (by omega) (by unfold kMax58 kPT58; omega)
  have hpow_lg : D_unit ctx_w B_nd ^ k_lg ≤ Q_big :=
    (Nat.pow_le_pow_left hDu_nd_le k_lg).trans
      ((Nat.pow_le_pow_left (Nat.le_add_right _ 2) k_lg).trans
        (pow_le_big58 rfl rfl hWb4 (by omega) (by unfold kMax58 kVM58; omega)))
  have hClg : C_lg * D_unit ctx_w B_nd ^ k_lg ≤ K_big := Nat.mul_le_mul (by unfold Csum58; omega) hpow_lg
  have q1 := to_S S_tot hp1 (by simp only [List.length_append]; refine space_max hAK ?_ ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have q2 := to_S S_tot hp2 (by simp only [List.length_append]; refine space_max0 hAK ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have q3 := to_S S_tot hp3 (by simp only [List.length_append, Tree.bits_length]; refine space_max2 hAK ?_ ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have q4 := to_S S_tot hp4 (by simp only [List.length_append, Tree.bits_length]; refine space_addmax hAK ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have q5 := to_S S_tot hp5 (by simp only [List.length_append, Tree.bits_length]; refine space_max2 hAK ?_ ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have q6 := to_S S_tot hp6 (by simp only [List.length_append]; refine space_max0 hAK ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have hseq := seq_S q1 (seq_S q2 (seq_S q3 (seq_S q4 (seq_S q5 (seq_S q6 hTail)))))
  refine hseq.mono ?_ le_rfl
  have hF5_ge1 : 1 ≤ F5 := by dsimp only [F5]; omega
  have h1F : Q_big ≤ F5 * Q_big := Nat.le_mul_of_pos_left Q_big hF5_ge1
  have hlg_t : C_lg * (N + 1) ^ 3 * D_unit ctx_w B_nd ^ k_lg ≤ C_lg * F5 * Q_big :=
    Nat.mul_le_mul (Nat.mul_le_mul_left C_lg (by dsimp only [F5]; omega)) hpow_lg
  have hdist : (C_lg + 10) * F5 * Q_big = C_lg * F5 * Q_big + 10 * (F5 * Q_big) := by
    rw [add_mul, add_mul, mul_assoc 10]
  have hZ0 : 0 ≤ F5 * Q_big := Nat.zero_le _
  linarith only [hlg_t, h1F, hpow_plg, hw_gc, hW2_le_Q, hdist, hZ0]

/-! ### Phase 5a: Discard `rs_work` underneath `rs_node` (`phase5a_runs`) -/

private lemma phase5a_runs
    (grc : GroupRunCtx)
    (B_tot Mlen_br W_node : ℕ) (c_tot : Ctrl) (rs_tot : List Row)
    (rs_nd rs_wkN : List Row) (mem_b1 : List RingElem) (s u : Word) (hdrN : NodeLoopHdr)
    (M_tail : StackVM.Machine) (st_end : StackVM.Store) (t_tail : ℕ) :
    let ctx_p : RingCtx := (grc.p, grc.fRem)
    let ctx_w : RingCtx := (grc.p ^ (grc.e_w + 1), grc.fRem)
    let L := grc.K_deg + 1
    let N := grc.N
    let B_nd := max N (max grc.p (grc.p ^ grc.e_w))
    let W_base := (encode grc).width + D_unit ctx_w (max B_tot B_nd) + W_node + 4
    let P_big := (W_base + 2) ^ kOut58
    let Q_big := 4 ^ (kMax58 + 4) * P_big
    let F5 := (N + 1) ^ 3 + (L + 1) * (Mlen_br + N + L + 1) + (Mlen_br + L + N + 1)
    let S_tot := s.length + u.length + arrayWidthBound ctx_p L + memWidthBound ctx_w Mlen_br +
      arrayWidthBound ctx_w L + arrayWidthBound ctx_w N + COut58 * P_big
    let tail_m := arrayBits (mem_b1.map encode) ++ (arrayBits (rs_tot.map encode) ++ s)
    (encode hdrN).width ≤ 8 * W_base →
    ValidState ctx_p L B_tot c_tot rs_tot →
    rs_nd.length = N →
    (∀ r ∈ rs_nd, ValidRow ctx_w r) →
    rs_wkN.length = L →
    (∀ r ∈ rs_wkN, ValidRow ctx_w r) →
    mem_b1.length = Mlen_br →
    (∀ e ∈ mem_b1, ValidElem ctx_w e) →
    SpaceRuns M_tail (io ((encode hdrN).bits ++ (arrayBits (rs_nd.map encode) ++ tail_m)) u) st_end t_tail S_tot →
    SpaceRuns
      (hideArrM.seq (stash.seq (discardArrayMachine.seq (restore.seq (showArrM.seq M_tail)))))
      (io ((encode hdrN).bits ++ (arrayBits (rs_nd.map encode) ++ (arrayBits (rs_wkN.map encode) ++ tail_m))) u)
      st_end
      (10 * F5 * Q_big + t_tail)
      S_tot := by
  intro ctx_p ctx_w L N B_nd W_base P_big Q_big F5 S_tot tail_m
    hhdrN_w hv_tot hrs_nd_len_eq hrs_nd_v hrs_wk_len_eq hrs_wk_v hmem_len hmem_v hTail
  let K_big := Csum58 * Q_big
  let A_arr := arrayWidthBound ctx_p L + memWidthBound ctx_w Mlen_br +
    arrayWidthBound ctx_w L + arrayWidthBound ctx_w N + s.length + u.length
  have hWb4 : 4 ≤ W_base := by dsimp only [W_base]; omega
  have hDu_le_Wb : D_unit ctx_w (max B_tot B_nd) ≤ W_base := by dsimp only [W_base]; omega
  obtain ⟨hW2_le_Q, hQ_le_K, _, h50, _⟩ := budget_consts58 W_base P_big Q_big K_big rfl rfl rfl hWb4
  have hAK : A_arr + 50 * K_big ≤ S_tot := by dsimp only [S_tot, A_arr]; omega
  have hrw := rowWidth_le_dunit ctx_w (max B_tot B_nd)
  have harr_nd : N * (2 * rowWidthBound ctx_w + 1) + 1 = arrayWidthBound ctx_w N := rfl
  have harr_wk : L * (2 * rowWidthBound ctx_w + 1) + 1 = arrayWidthBound ctx_w L := rfl
  have hrs_nd_len : (arrayBits (rs_nd.map encode)).length ≤ arrayWidthBound ctx_w N :=
    arrayBits_rows_length_le hrs_nd_len_eq hrs_nd_v
  have hrs_wk_len : (arrayBits (rs_wkN.map encode)).length ≤ arrayWidthBound ctx_w L :=
    arrayBits_rows_length_le hrs_wk_len_eq hrs_wk_v
  have htail_m : tail_m.length ≤ memWidthBound ctx_w Mlen_br + arrayWidthBound ctx_p L + s.length := by
    have h1 := arrayBits_mem_length_le hmem_len hmem_v
    have h2 := arrayBits_rows_length_le hv_tot.2.1 hv_tot.2.2
    simp only [tail_m, List.length_append]; omega
  let u_ndN := arrayBits (rs_nd.map encode).reverse ++ u
  have hundN_len : u_ndN.length ≤ arrayWidthBound ctx_w N + u.length := by
    simp only [u_ndN, List.length_append, arrayBits_reverse_length]; omega
  have hp1 := hideArrM_space (encode hdrN) (rs_nd.map encode) (arrayBits (rs_wkN.map encode) ++ tail_m) u
    (8 * W_base) (rowWidthBound ctx_w) hhdrN_w
    (fun t ht => by obtain ⟨rw0, hrw0, rfl⟩ := List.mem_map.mp ht; exact width_encode_row_le (hrs_nd_v rw0 hrw0))
  rw [List.length_map, hrs_nd_len_eq] at hp1
  have hp2 := stash_space (encode hdrN) (arrayBits (rs_wkN.map encode) ++ tail_m) u_ndN
  have hp3 := discardArray_space (rs_wkN.map encode) tail_m ((encode hdrN).bits ++ u_ndN) (rowWidthBound ctx_w)
    (fun t ht => by obtain ⟨rw0, hrw0, rfl⟩ := List.mem_map.mp ht; exact width_encode_row_le (hrs_wk_v rw0 hrw0))
  rw [List.length_map, hrs_wk_len_eq] at hp3
  have hp4 := restore_space (encode hdrN) tail_m u_ndN
  have hp5 := showArrM_space (encode hdrN) (rs_nd.map encode) tail_m u
    (8 * W_base) (rowWidthBound ctx_w) hhdrN_w
    (fun t ht => by obtain ⟨rw0, hrw0, rfl⟩ := List.mem_map.mp ht; exact width_encode_row_le (hrs_nd_v rw0 hrw0))
  rw [List.length_map, hrs_nd_len_eq] at hp5
  have q1 := to_S S_tot hp1 (by simp only [List.length_append]; rw [harr_nd]; refine space_max3 hAK ?_ ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have q2 := to_S S_tot hp2 (by simp only [List.length_append]; refine space_max2 hAK ?_ ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have q3 := to_S S_tot hp3 (by simp only [List.length_append, Tree.bits_length]; rw [harr_wk]; refine space_max2 hAK ?_ ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have q4 := to_S S_tot hp4 (by refine space_max2 hAK ?_ ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have q5 := to_S S_tot hp5 (by rw [harr_nd]; refine space_max3 hAK ?_ ?_ ?_ <;> (try dsimp only [A_arr]) <;> omega)
  have hseq := seq_S q1 (seq_S q2 (seq_S q3 (seq_S q4 (seq_S q5 hTail))))
  refine hseq.mono ?_ le_rfl
  have hF5_ge1 : 1 ≤ F5 := by dsimp only [F5]; omega
  have h1F : Q_big ≤ F5 * Q_big := Nat.le_mul_of_pos_left Q_big hF5_ge1
  have hlin_N : N * (6 * rowWidthBound ctx_w + 6) ≤ F5 * Q_big :=
    Nat.mul_le_mul (by dsimp only [F5]; omega) (by omega)
  have hlin_L : L * (6 * rowWidthBound ctx_w + 5) ≤ F5 * Q_big :=
    Nat.mul_le_mul (by dsimp only [F5]; omega) (by omega)
  have h10 : 10 * F5 * Q_big = 10 * (F5 * Q_big) := by rw [mul_assoc]
  have hZ0 : 0 ≤ F5 * Q_big := Nat.zero_le _
  linarith only [hlin_N, hlin_L, h1F, hhdrN_w, hW2_le_Q, h10, hZ0]

/-! ### Stitched `SpaceRuns` & Exported `TwoZoneProg.Runs` Theorem (`grpPhase58_runs`) -/

private lemma postNodeLoop_spaceRuns
    (grc : GroupRunCtx) (hok : grc.Ok)
    (B_tot Mlen_br : ℕ) (c_tot : Ctrl) (rs_tot : List Row) (mem_br : List RingElem)
    (s u : Word) (W_node : ℕ) :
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
    let ndN : ℕ × (Ctrl × List Row) × MemState :=
      (nodeEvalWriteStepFn grc)^[N] (0, (c_node0, rs_node0), st_b1)
    let hdrN : NodeLoopHdr := ((grc, c_tot), (ndN.1, (ndN.2.1.1, ndN.2.2.1)))
    let restN : Word :=
      arrayBits (ndN.2.1.2.map encode) ++
        (arrayBits (ndN.2.2.2.1.map encode) ++ (arrayBits (ndN.2.2.2.2.map encode) ++ s_rsTot))
    let res := runGroupFn grc c_tot rs_tot mem_br
    ValidMemState ctx_p L B_tot Mlen_br (c_tot, rs_tot, mem_br) →
    grc.K_deg ≤ B_tot →
    SpaceRuns postNodeLoopM
      (io ((encode hdrN).bits ++ restN) u)
      (io ((encode res.1).bits ++ (arrayBits (res.2.2.map encode) ++ (arrayBits (res.2.1.map encode) ++ s))) u)
      (COut58 * ((N + 1) ^ 3 + (L + 1) * (Mlen_br + N + L + 1) + (Mlen_br + L + N + 1)) * (W_base + 2) ^ kOut58)
      (s.length + u.length + arrayWidthBound ctx_p L + memWidthBound ctx_w Mlen_br +
        arrayWidthBound ctx_w L + arrayWidthBound ctx_w N + COut58 * (W_base + 2) ^ kOut58) := by
  intro ctx_p ctx_w L N B_nd W_base c_work0 rs_work0 st_b1 c_node0 rs_node0 s_rsTot ndN hdrN restN res hv hK_Btot
  obtain ⟨hN_eq, hv_ndN, hv_wkN⟩ := ndAt_N_valid grc hok B_tot Mlen_br c_tot rs_tot mem_br hv
  obtain ⟨hv_lag0, hv_lag, hv_ld0, hv_ld, hld_col2_p, hacc_inv⟩ :=
    postNode_acc_valid grc hok B_tot Mlen_br c_tot rs_tot mem_br ndN.2.1.1 ndN.2.1.2 hv hK_Btot hv_ndN
  obtain ⟨hDu_p_le_w, hDu_nd_le, hDu_tot_le⟩ := dunit_bounds grc ctx_p ctx_w B_tot B_nd rfl rfl
  have hN_sz : grc.N.size ≤ D_unit ctx_w (max B_tot B_nd) := by
    have h1 : grc.N ≤ max B_tot B_nd := (le_max_left _ _).trans (le_max_right _ _)
    have h2 := Nat.size_le_size h1
    unfold D_unit ctrlWidthBound numIRegs; omega
  have hhdrN_w : (encode hdrN).width ≤ 8 * W_base := by
    have hct : (encode c_tot).width ≤ D_unit ctx_w (max B_tot B_nd) :=
      (width_encode_ctrl_le hv.1.1).trans ((ctrlWidth_le_dunit ctx_p B_tot).trans hDu_p_le_w)
    have hcn : (encode ndN.2.1.1).width ≤ D_unit ctx_w (max B_tot B_nd) :=
      (width_encode_ctrl_le hv_ndN.1).trans ((ctrlWidth_le_dunit ctx_w B_nd).trans hDu_nd_le)
    have hcw : (encode ndN.2.2.1).width ≤ D_unit ctx_w (max B_tot B_nd) :=
      (width_encode_ctrl_le hv_wkN.1.1).trans ((ctrlWidth_le_dunit ctx_w B_tot).trans hDu_tot_le)
    change ((encode grc).width + (encode c_tot).width + 1) +
      ((encode ndN.1).width + ((encode ndN.2.1.1).width + (encode ndN.2.2.1).width + 1) + 1) + 1 ≤ 8 * W_base
    rw [hN_eq, width_encode_nat]; dsimp only [W_base]; omega
  let cn_lag0 := setIReg ndN.2.1.1 5 grc.p
  let afterLag := lagrangePolyFn 0 1 2 3 (cn_lag0, ndN.2.1.2)
  let cn_ld0 := setIReg (setIReg (setIReg afterLag.1 5 grc.p) 6 (grc.p ^ grc.e_w)) 7 grc.dInv
  let afterLD := lateDivFn 2 (cn_ld0, afterLag.2)
  have h5d := phase5d_runs grc hok B_tot Mlen_br W_node c_tot rs_tot ndN.2.2.2.2 s u afterLD
    hv_ld hv_wkN.2.1 hv_wkN.2.2.1 (hacc_inv L le_rfl)
  have h5c := accLoop_runs grc hok B_tot Mlen_br W_node c_tot rs_tot ndN.2.2.2.2 s u afterLD
    hK_Btot hv_ld hld_col2_p hv_wkN.2.1 hv_wkN.2.2.1 hacc_inv
  have h5cd := seq_S h5c h5d
  have h5b2 := phase5b2_runs grc hok B_tot Mlen_br W_node c_tot rs_tot ndN.2.2.2.2 s u afterLag
    _ _ _ hv.1 hv_lag hv_ld0 hv_ld hv_wkN.2.1 hv_wkN.2.2.1 h5cd
  have h5b1 := phase5b1_runs grc B_tot Mlen_br W_node c_tot rs_tot ndN.2.2.2.2 s u hdrN ndN.2.1.2
    _ _ _ rfl hhdrN_w hv.1 hv_ndN hv_lag0 hv_lag hv_wkN.2.1 hv_wkN.2.2.1 h5b2
  have h5a := phase5a_runs grc B_tot Mlen_br W_node c_tot rs_tot ndN.2.1.2 ndN.2.2.2.1 ndN.2.2.2.2
    s u hdrN _ _ _ hhdrN_w hv.1 hv_ndN.2.1 hv_ndN.2.2 hv_wkN.1.2.1 hv_wkN.1.2.2 hv_wkN.2.1 hv_wkN.2.2.1 h5b1
  have hres_eq : res = ((accPolyStepFn^[L] (0, afterLD, (c_tot, rs_tot))).2.2.1,
      (accPolyStepFn^[L] (0, afterLD, (c_tot, rs_tot))).2.2.2, ndN.2.2.2.2.map (rModP grc.p)) := rfl
  rw [hres_eq]
  refine h5a.mono ?_ le_rfl
  set F5 := (N + 1) ^ 3 + (L + 1) * (Mlen_br + N + L + 1) + (Mlen_br + L + N + 1)
  set P_big := (W_base + 2) ^ kOut58
  set Q_big := 4 ^ (kMax58 + 4) * P_big
  have h220 : C_lg + C_ld + C_rd + C_ad + 220 = 10 + ((C_lg + 10) + ((C_ld + 10) + ((C_rd + C_ad + 70) + 120))) := by omega
  have hsum : 10 * F5 * Q_big + ((C_lg + 10) * F5 * Q_big +
      ((C_ld + 10) * F5 * Q_big + ((C_rd + C_ad + 70) * F5 * Q_big + 120 * F5 * Q_big))) =
      (C_lg + C_ld + C_rd + C_ad + 220) * (F5 * Q_big) := by
    rw [h220]
    simp only [add_mul, mul_assoc]
  have hle1 : (C_lg + C_ld + C_rd + C_ad + 220) * (F5 * Q_big) ≤ (50 * Csum58) * (F5 * Q_big) :=
    Nat.mul_le_mul_right _ (by have hcs : C_lg + C_ld + C_rd + C_ad + 500 = Csum58 := rfl; omega)
  -- `COut58` stays folded: `budget_consts58` already bounds `COut58 * P_big` from below.
  have hle2 : (50 * Csum58) * (F5 * Q_big) ≤ COut58 * F5 * P_big := by
    have hWb4 : 4 ≤ W_base := by dsimp only [W_base]; omega
    obtain ⟨_, _, _, h50, _⟩ := budget_consts58 W_base P_big Q_big (Csum58 * Q_big) rfl rfl rfl hWb4
    calc (50 * Csum58) * (F5 * Q_big) = (50 * (Csum58 * Q_big)) * F5 := by ring
      _ ≤ (COut58 * P_big) * F5 := Nat.mul_le_mul_right _ h50
      _ = COut58 * F5 * P_big := by ring
  omega

/-- Standalone `TwoZoneProg.Runs` theorem for Phases 5–8 (`postNodeLoopM`) of `runGroupProg`. -/
theorem grpPhase58_runs :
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
        let ndN : ℕ × (Ctrl × List Row) × MemState :=
          (nodeEvalWriteStepFn grc)^[N] (0, (c_node0, rs_node0), st_b1)
        let hdrN : NodeLoopHdr := ((grc, c_tot), (ndN.1, (ndN.2.1.1, ndN.2.2.1)))
        let restN : Word :=
          arrayBits (ndN.2.1.2.map encode) ++
            (arrayBits (ndN.2.2.2.1.map encode) ++ (arrayBits (ndN.2.2.2.2.map encode) ++ s_rsTot))
        let res := runGroupFn grc c_tot rs_tot mem_br
        ValidMemState ctx_p L B_tot Mlen_br (c_tot, rs_tot, mem_br) →
        grc.K_deg ≤ B_tot →
        (TwoZoneProg.liftR (inner := innerMachine) postNodeLoopM).Runs
          (s.length + u.length + arrayWidthBound ctx_p L + memWidthBound ctx_w Mlen_br +
            arrayWidthBound ctx_w L + arrayWidthBound ctx_w N + C * (W_base + 2) ^ k)
          L_node
          (max S0_node (C * (W_base + 2) ^ k))
          (io ((encode hdrN).bits ++ restN) u) (io [] [])
          (io ((encode res.1).bits ++ (arrayBits (res.2.2.map encode) ++ (arrayBits (res.2.1.map encode) ++ s))) u) (io [] [])
          (C * ((N + 1) ^ 3 + (L + 1) * (Mlen_br + N + L + 1) + (Mlen_br + L + N + 1)) * (W_base + 2) ^ k) 0 := by
  refine ⟨COut58, kOut58, fun grc hok B_tot Mlen_br c_tot rs_tot mem_br s u W_node L_node S0_node hv hK_Btot => ?_⟩
  have hraw := postNodeLoop_spaceRuns grc hok B_tot Mlen_br c_tot rs_tot mem_br s u W_node hv hK_Btot
  exact (TwoZoneProg.liftR_runs (inner := innerMachine) (l := io [] []) (L₀ := L_node) hraw).mono
    le_rfl le_rfl (by rw [width_io_two]; exact Nat.zero_le _) le_rfl le_rfl

end Phase58

end Sqrt12.OuterQueryGroupVM

#print axioms Sqrt12.OuterQueryGroupVM.grpPhase58_runs
