import Sqrt12.OuterParams
import Mathlib.Tactic

/-!
# Inner-Call Budgets & `NodeInput` Width Bounds (`OuterBudgets`)

Splits the inner-call resource and width bounds from `OuterParams` into modular,
low-memory helper theorems:
1. `innerCall_psl_and_jw`: proves `inp.Valid`, `primeSearchLimit ≤ overhead 950 n`,
   `massBits ≤ 110000 * n`, `(jwScaleRadices inp).prod ≤ overhead 64 n * n^(d n / 2)`,
   and `inp.padLen ≤ overhead 7128 n`.
2. `innerCall_width_bases_aff`: proves `(encode inp.bases).width ≤ overhead 120 n`,
   `(encode inp.affIntervals).width ≤ overhead 120 n`, and `(encode inp.fRem).width ≤ overhead 62 n`.
3. `innerCall_width_sign_qt`: proves `(encode inp.signConst).width + (encode inp.signLin).width ≤ overhead 120 n`
   and `(encode inp.quadTables).width ≤ overhead 910 n`.
4. `outer_innerCall_budgets`: assembles `(encode inp).width ≤ overhead C_W n`,
   `innerSpace inp ≤ overhead C_S0 n`, and `innerTime inp ≤ overhead C_L0 n * nodeTime n`.
-/

namespace Sqrt12.OuterBudgets

open Finset Filter Real BigOperators Polynomial
open ECSolve ECSolve.Primary ECSolve.TraceCRT.BinaryPT
open ECIdentity.Rate ECIdentity.Search ECIdentity.Residue
open SqrtTwelveRate
open Sqrt12.PTKit Sqrt12.ParamsPT Sqrt12.NodeTypes Sqrt12.QuadFormBuild
open Sqrt12.GroupLayout Sqrt12.NodeInputBridge Sqrt12.SphereGroupExp
open Sqrt12.SphereGroupBridge Sqrt12.SphereRecovery Sqrt12.CurveNetBridge Sqrt12.CurveNetBridgePT
open Sqrt12.CurveSetupPT Sqrt12.BranchPrepPT Sqrt12.ChartSeedLinear
open Sqrt12.TateSphereBridge Sqrt12.EllipticNetSphere Sqrt12.SphereSearch
open Sqrt12.SphereSearchPT Sqrt12.SphereSearchEquiv Sqrt12.InnerMachine
open Sqrt12.InnerStepPT Sqrt12.JointWindows Sqrt12.JointWindowPT Sqrt12.NodeEval Sqrt12.ExplicitDenom
open Sqrt12.ModularShell Sqrt12.ShellWeightPT Sqrt12.PadicLift
open Sqrt12.OuterParams

section Helpers

private lemma width_encode_int_le (z : ℤ) : (encode z).width ≤ z.natAbs.size + 5 := by
  have h1 : |z| ≤ (2 : ℤ) ^ z.natAbs.size := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (Nat.lt_size_self z.natAbs).le
  exact ECSolve.Integral.width_int_of_bound h1

private lemma width_encode_quadForm_le (dim B_sz : ℕ) (q : QuadFormData)
    (hl : q.lin.length ≤ dim) (hd_l : q.diagC2.length ≤ dim) (hc_l : q.cross.length ≤ dim)
    (hcr_l : ∀ r ∈ q.cross, r.length ≤ dim)
    (hcb : q.const.natAbs.size ≤ B_sz)
    (hlb : ∀ x ∈ q.lin, x.natAbs.size ≤ B_sz)
    (hdb : ∀ x ∈ q.diagC2, x.natAbs.size ≤ B_sz)
    (hcrb : ∀ r ∈ q.cross, ∀ x ∈ r, x.natAbs.size ≤ B_sz) :
    (encode q).width ≤ (dim + 2) ^ 2 * (B_sz + 8) + 20 := by
  have hw_c : (encode q.const).width ≤ B_sz + 5 := (width_encode_int_le q.const).trans (by omega)
  have hw_l : (encode q.lin).width ≤ dim * (B_sz + 6) + 1 :=
    (width_encode_list_le q.lin (w := B_sz + 5) (fun x hx => (width_encode_int_le x).trans (by have := hlb x hx; omega))).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right (B_sz + 5 + 1) hl) 1)
  have hw_d : (encode q.diagC2).width ≤ dim * (B_sz + 6) + 1 :=
    (width_encode_list_le q.diagC2 (w := B_sz + 5) (fun x hx => (width_encode_int_le x).trans (by have := hdb x hx; omega))).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right (B_sz + 5 + 1) hd_l) 1)
  have hw_cr : (encode q.cross).width ≤ dim * (dim * (B_sz + 6) + 2) + 1 := by
    refine (width_encode_list_le q.cross (w := dim * (B_sz + 6) + 1) (fun r hr => ?_)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right (dim * (B_sz + 6) + 1 + 1) hc_l) 1)
    exact (width_encode_list_le r (w := B_sz + 5) (fun x hx => (width_encode_int_le x).trans (by have := hcrb r hr x hx; omega))).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right (B_sz + 5 + 1) (hcr_l r hr)) 1)
  have hq_enc : (encode q).width = ((encode q.const).width + (encode q.lin).width + 1) +
      ((encode q.diagC2).width + (encode q.cross).width + 1) + 1 := rfl
  rw [hq_enc]
  have hexp : (dim + 2) ^ 2 * (B_sz + 8) =
      dim * (dim * (B_sz + 6) + 2) + 2 * (dim * (B_sz + 6)) + (B_sz + 5) +
      2 * dim ^ 2 + 2 * dim * (B_sz + 9) + 3 * B_sz + 27 := by ring
  omega

private lemma clog_le_sqrt_of_ge_900 {n : ℕ} (hn : 900 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ √(n : ℝ) := by
  have hsq30 : (30 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn
  have hnsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by positivity)
  have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  have h2sq : (n : ℝ) ≤ (2 : ℝ) ^ (√(n : ℝ) - 1) := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 2)]
    have harg : (0 : ℝ) ≤ (√(n : ℝ) - 1) * Real.log 2 :=
      mul_nonneg (by linarith only [hsq30]) (by linarith only [hlog2])
    have h4 := Real.sum_le_exp_of_nonneg harg 4
    simp [Finset.sum_range_succ, Nat.factorial] at h4
    have hlb : 0.65 * √(n : ℝ) ≤ (√(n : ℝ) - 1) * Real.log 2 := by
      have h1 : 0.65 * √(n : ℝ) ≤ 0.69 * (√(n : ℝ) - 1) := by linarith only [hsq30]
      have h2 : 0.69 * (√(n : ℝ) - 1) ≤ Real.log 2 * (√(n : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right hlog2 (by linarith only [hsq30])
      linarith only [h1, h2]
    have hcub : (0.65 * √(n : ℝ)) ^ 3 / 6 ≤ ((√(n : ℝ) - 1) * Real.log 2) ^ 3 / 6 := by
      have := pow_le_pow_left₀ (by positivity) hlb 3; linarith only [this]
    have hnsq3 : (0.65 * √(n : ℝ)) ^ 3 / 6 = (0.274625 / 6) * √(n : ℝ) * (n : ℝ) := by
      have : √(n : ℝ) ^ 3 = √(n : ℝ) * (n : ℝ) := by
        calc √(n : ℝ) ^ 3 = √(n : ℝ) * (√(n : ℝ) * √(n : ℝ)) := by ring
          _ = √(n : ℝ) * (n : ℝ) := by rw [hnsq]
      linear_combination (0.274625 / 6) * this
    have hn_le_cub : (n : ℝ) ≤ (0.65 * √(n : ℝ)) ^ 3 / 6 := by
      rw [hnsq3]
      have h1 : (1 : ℝ) ≤ (0.274625 / 6) * √(n : ℝ) := by linarith only [hsq30]
      have := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) n)
      linarith only [this]
    have hsq_nn : (0 : ℝ) ≤ ((√(n : ℝ) - 1) * Real.log 2) ^ 2 / 2 := by positivity
    linarith only [h4, hcub, hn_le_cub, harg, hsq_nn]
  have hceil : Nat.clog 2 n ≤ Nat.floor (√(n : ℝ)) := by
    apply Nat.clog_le_of_le_pow
    have hfl : √(n : ℝ) - 1 ≤ (Nat.floor (√(n : ℝ)) : ℝ) := by
      have := Nat.lt_floor_add_one (√(n : ℝ)); linarith
    have h2 : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.floor (√(n : ℝ)) : ℕ) := by
      rw [← Real.rpow_natCast]
      exact h2sq.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hfl)
    exact_mod_cast h2
  exact (by exact_mod_cast hceil : (Nat.clog 2 n : ℝ) ≤ (Nat.floor (√(n : ℝ)) : ℝ)).trans
    (Nat.floor_le (Real.sqrt_nonneg _))

private lemma Y_pow_four_le_of_ge_900 {n : ℕ} (hn : 900 ≤ n) :
    ((SqrtTwelveRate.Y n : ℝ) ^ 4) ≤ (2 : ℝ) ^ (10 * √(n : ℝ) * √(Nat.clog 2 n : ℝ)) := by
  have hn4 : 4 ≤ n := by omega
  have hn1 : 1 < n := by omega
  have hsq30 : (30 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn
  have hB := B_le_overhead hn1
  have hg := g_le_sqrt_log hn4
  have hcl1 : (1 : ℝ) ≤ √(Nat.clog 2 n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num
    have hlt : 2 ^ 0 < n := by omega
    have h1 : 0 < Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hlt
    exact_mod_cast h1
  have hBg : (SqrtTwelveRate.Y n : ℝ) ≤ (2 : ℝ) ^ ((√(n : ℝ) + 3) * (2 * √(Nat.clog 2 n : ℝ))) := by
    unfold SqrtTwelveRate.Y
    rw [Nat.cast_pow]
    calc (SqrtTwelveRate.B n : ℝ) ^ (SqrtTwelveRate.g n)
        ≤ ((2 : ℝ) ^ (√(n : ℝ) + 3)) ^ (SqrtTwelveRate.g n) := pow_le_pow_left₀ (Nat.cast_nonneg _) hB _
      _ = (2 : ℝ) ^ ((√(n : ℝ) + 3) * (SqrtTwelveRate.g n : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ ≤ (2 : ℝ) ^ ((√(n : ℝ) + 3) * (2 * √(Nat.clog 2 n : ℝ))) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  calc (SqrtTwelveRate.Y n : ℝ) ^ 4
      ≤ ((2 : ℝ) ^ ((√(n : ℝ) + 3) * (2 * √(Nat.clog 2 n : ℝ)))) ^ 4 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hBg 4
    _ = (2 : ℝ) ^ (4 * (√(n : ℝ) + 3) * (2 * √(Nat.clog 2 n : ℝ))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
    _ ≤ (2 : ℝ) ^ (10 * √(n : ℝ) * √(Nat.clog 2 n : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hlin : 4 * (√(n : ℝ) + 3) * 2 ≤ 10 * √(n : ℝ) := by linarith only [hsq30]
        have hmul := mul_le_mul_of_nonneg_right hlin (Real.sqrt_nonneg (Nat.clog 2 n : ℝ))
        linarith only [hmul]

private lemma width_encode_poly_le {n m M₀ : ℕ} (hn : 900 ≤ n) (hm_le_n : m ≤ n)
    (hM0_size_ov : ((max M₀ 1).size : ℝ) ≤ overhead 56 n)
    (l : List ℕ) (hl : l.length ≤ m) (hlt : ∀ x ∈ l, x < M₀) :
    ((encode l).width : ℝ) ≤ overhead 62 n := by
  have hn4 : 4 ≤ n := by omega
  have h2_ov : (2 : ℝ) ≤ overhead 1 n := two_le_overhead le_rfl (by omega)
  have hM0_w : ∀ x : ℕ, x < M₀ → (encode x).width ≤ (max M₀ 1).size + 2 := fun x hx => by
    rw [width_encode_nat]
    have : x ≤ max M₀ 1 := hx.le.trans (le_max_left _ _)
    have := Nat.size_le_size this; omega
  have hw := width_encode_list_le l (w := (max M₀ 1).size + 2) (fun x hx => hM0_w x (hlt x hx))
  have hw_nat : (encode l).width ≤ n * ((max M₀ 1).size + 3) + 1 :=
    hw.trans (Nat.add_le_add_right (Nat.mul_le_mul_right ((max M₀ 1).size + 2 + 1) (hl.trans hm_le_n)) 1)
  have hw_r : ((encode l).width : ℝ) ≤ (n : ℝ) * (((max M₀ 1).size : ℝ) + 3) + 1 := by exact_mod_cast hw_nat
  have hn4_ov : (n : ℝ) ≤ overhead 4 n := nat_le_overhead_four (by omega)
  have h1o : (3 : ℝ) ≤ overhead 56 n := (nat_const_le_overhead hn4 (by decide)).trans (overhead_mono (by norm_num))
  have h1_61 : (1 : ℝ) ≤ overhead 61 n := one_le_overhead (by norm_num)
  calc ((encode l).width : ℝ) ≤ overhead 4 n * (2 * overhead 56 n) + 1 := by
        have := mul_le_mul hn4_ov (show ((max M₀ 1).size : ℝ) + 3 ≤ 2 * overhead 56 n by linarith)
          (by positivity) (overhead_pos _ _).le
        linarith
    _ ≤ overhead 4 n * (overhead 1 n * overhead 56 n) + 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2_ov (overhead_pos _ _).le) (overhead_pos _ _).le) le_rfl
    _ = overhead 61 n + 1 := by rw [← mul_assoc, overhead_mul, overhead_mul]; norm_num
    _ ≤ 2 * overhead 61 n := by linarith
    _ ≤ overhead 1 n * overhead 61 n := mul_le_mul_of_nonneg_right h2_ov (overhead_pos _ _).le
    _ = overhead 62 n := by rw [overhead_mul]; norm_num

private lemma width_encode_list_real {α : Type} [Pack α] {B : ℝ} (l : List α)
    (hl : ∀ x ∈ l, ((encode x).width : ℝ) ≤ B) :
    ((encode l).width : ℝ) ≤ (l.length : ℝ) * (B + 1) + 1 := by
  induction l with
  | nil =>
    have h0 : (encode ([] : List α)).width = 1 := rfl
    rw [h0]; simp
  | cons x rest ih =>
    have hw : (encode (x :: rest)).width = (encode x).width + (encode rest).width + 1 := rfl
    rw [hw, List.length_cons]; push_cast
    have h1 := hl x List.mem_cons_self
    have h2 := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    linarith

end Helpers

/-! ## Part 1: `primeSearchLimit`, `massBits`, `jwScaleRadices`, and `padLen` -/

set_option maxRecDepth 1024 in
set_option maxHeartbeats 1200000 in
private lemma innerCall_psl_and_jw
    {q p e_w m : ℕ} (hq : 2 ≤ q) (hn : 900 ≤ bits q) (hp : p.Prime) (hm : 1 ≤ m)
    (hpm : p ^ m = q) (hew : (e_w : ℝ) ≤ overhead 50 (bits q))
    (G : GroupSpec)
    (hk₀ : G.k₀ ≤ SqrtTwelveRate.a (bits q))
    (hh₀ : G.h₀ ≤ 4 * SqrtTwelveRate.d (bits q))
    (hσ : G.σ.length ≤ SqrtTwelveRate.d (bits q))
    (hg_eq : G.g = SqrtTwelveRate.g (bits q))
    (hA_eq : G.A = SqrtTwelveRate.A (bits q))
    (hK_eq : G.K_deg = outerKDeg (bits q))
    (hJ : G.J_sh ≤ SqrtTwelveRate.a (bits q) * (SqrtTwelveRate.B (bits q)) ^ 2)
    (hV_eq : G.V_top = outerVTop (bits q))
    (hb_le : ∀ ν : Fin G.σ.length, (G.b_cone.getD ν.val 1) ^ 2 ≤ G.K_deg)
    {fRem constPoly : List ℕ}
    (hf_len : fRem.length = m) (hf_lt : ∀ x ∈ fRem, x < p ^ (e_w + 1))
    (hc_len : constPoly.length ≤ m) (hc_lt : ∀ c ∈ constPoly, c < p ^ (e_w + 1))
    {basePairs : List (List ℕ × List ℕ × QuadFormData)}
    (hbp_len : basePairs.length = (univBasisQF G.dim).length)
    (hb_len : ∀ bp ∈ basePairs, bp.1.length ≤ m ∧ bp.2.1.length ≤ m)
    (hb_lt : ∀ bp ∈ basePairs, (∀ c ∈ bp.1, c < p ^ (e_w + 1)) ∧ (∀ c ∈ bp.2.1, c < p ^ (e_w + 1)))
    (hb_qf : ∀ bp ∈ basePairs, bp.2.2 ∈ univBasisQF G.dim)
    (τ : Fin G.σ.length → Bool) :
    let n := bits q
    let M₀ := p ^ (e_w + 1)
    let inp := buildNodeInput G p e_w m fRem constPoly basePairs τ
    inp.Valid ∧
    m ≤ n ∧ p.size ≤ n ∧ ((max M₀ 1).size : ℝ) ≤ overhead 56 n ∧
    (inp.primeSearchLimit : ℝ) ≤ overhead 950 n ∧
    (inp.massBits : ℝ) ≤ 110000 * (n : ℝ) ∧
    (inp.quadTables.length : ℝ) ≤ 6 * √(n : ℝ) ∧
    ((jwScaleRadices inp).prod : ℝ) ≤ overhead 64 n * (n : ℝ) ^ ((SqrtTwelveRate.d n : ℝ) / 2) ∧
    (inp.padLen : ℝ) ≤ overhead 7128 n := by
  intro n M₀ inp0
  have hn16 : 16 ≤ n := by omega
  have hn4 : 4 ≤ n := by omega
  have hn1 : 1 < n := by omega
  have hsq30 : (30 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn
  have h2_ov : (2 : ℝ) ≤ overhead 1 n := two_le_overhead le_rfl (by omega)
  have hg1 : 1 ≤ G.g := by
    rw [hg_eq]; unfold SqrtTwelveRate.g
    have ha1 := a_ge_one hn1; have hd1 := tuning.dim_pos hn1
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hValid : inp0.Valid :=
    buildNodeInput_valid G hg1 hp hm hf_len hf_lt hc_len hc_lt hb_len hb_lt
      (fun bp hbp z hz => univBasisQF_abs_le G.dim (G.boundC M₀) hz (hb_qf bp hbp)) τ
  have hinp_M0 : inp0.M₀ = M₀ := rfl
  have hinp_m : inp0.m = m := rfl
  have hinp_dim : inp0.dim = G.dim := rfl
  have hinp_qt : inp0.quadTables = G.quadTables M₀ := rfl
  have hinp_aff : inp0.affIntervals = G.affIntervals (G.boundC M₀) τ := rfl
  have hinp_C : inp0.boundC = G.boundC M₀ := rfl
  have hinp_teb : inp0.totalExpBound = 1 + 3 * basePairs.length * ((max (G.boundC M₀) 1) ^ 2 + 1) := rfl
  have hinp_mass : inp0.massBoundB = G.massBoundB M₀ := rfl
  have hinp_padLen : inp0.padLen =
      max (2 ^ (4 * inp0.maxGaussDim))
        (max inp0.totalExpBound (max inp0.dim (max inp0.primeSearchLimit inp0.jwBoxBound))) := rfl
  generalize h_inp_eq : inp0 = inp at hValid hinp_M0 hinp_m hinp_dim hinp_qt hinp_aff hinp_C hinp_teb hinp_mass hinp_padLen ⊢
  clear h_inp_eq inp0
  obtain ⟨hmaxC, hC_ov, hJ0_ov, _, _⟩ :=
    sphereGroup_nodeCount_le_overhead (M₀ := M₀) hn16 G hk₀ hh₀ hσ hg_eq hA_eq hK_eq hJ hV_eq
  have hdim : (G.dim : ℝ) ≤ 120 * √(n : ℝ) := groupDim_le_overhead hn4 G hk₀ hh₀ hσ hg_eq
  have hm_le_n : m ≤ n := by
    have h2m : 2 ^ m ≤ q := by rw [← hpm]; exact Nat.pow_le_pow_left hp.two_le m
    have hq_lt : q < 2 ^ n := by have := two_mul_q_succ_lt_two_pow_bits hq; dsimp only [n]; omega
    exact ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h2m hq_lt)).le
  have hp_size_le : p.size ≤ n := by
    have hp_le : p ≤ q := by rw [← hpm]; exact Nat.le_self_pow (by omega) p
    have h1 : p < 2 ^ n := lt_of_le_of_lt hp_le (by have := two_mul_q_succ_lt_two_pow_bits hq; dsimp only [n]; omega)
    exact Nat.size_le.mpr h1
  have hM0_size : (max M₀ 1).size ≤ (e_w + 1) * n := by
    have hM0_pos : 1 ≤ M₀ := Nat.one_le_pow _ _ hp.pos
    rw [max_eq_left hM0_pos]
    have hlt : M₀ < 2 ^ ((e_w + 1) * n) := by
      dsimp only [M₀]
      have h1 : p < 2 ^ n := lt_of_lt_of_le (Nat.lt_size_self p) (Nat.pow_le_pow_right (by decide) hp_size_le)
      calc p ^ (e_w + 1) < (2 ^ n) ^ (e_w + 1) := Nat.pow_lt_pow_left h1 (by omega)
        _ = 2 ^ ((e_w + 1) * n) := by rw [← pow_mul, mul_comm]
    exact Nat.size_le.mpr hlt
  have hM0_size_ov : ((max M₀ 1).size : ℝ) ≤ overhead 56 n := by
    have h1 : ((max M₀ 1).size : ℝ) ≤ ((e_w : ℝ) + 1) * (n : ℝ) := by exact_mod_cast hM0_size
    have hn4_ov : (n : ℝ) ≤ overhead 4 n := nat_le_overhead_four (by omega)
    have h1o : (1 : ℝ) ≤ overhead 50 n := one_le_overhead (by norm_num)
    calc ((max M₀ 1).size : ℝ) ≤ (2 * overhead 50 n) * overhead 4 n :=
          h1.trans (mul_le_mul (by linarith) hn4_ov (Nat.cast_nonneg _) (by positivity [overhead_pos 50 n]))
      _ ≤ (overhead 1 n * overhead 50 n) * overhead 4 n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2_ov (overhead_pos _ _).le) (overhead_pos _ _).le
      _ = overhead 55 n := by rw [overhead_mul, overhead_mul]; norm_num
      _ ≤ overhead 56 n := overhead_mono (by norm_num)
  have hnsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by positivity)
  have h900 : (900 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq_le_n : √(n : ℝ) ≤ (n : ℝ) / 30 := by
    have hmul := mul_le_mul_of_nonneg_right hsq30 (Real.sqrt_nonneg (n : ℝ))
    linarith only [hmul, hnsq]
  have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by linarith only [h900]
    simpa [sq] using mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) n)
  have hpsl_ov : (inp.primeSearchLimit : ℝ) ≤ overhead 950 n := by
    have hr0_le : basePairs.length ≤ 15000 * n := by
      rw [hbp_len]
      have h1 := univBasisQF_length_le G.dim
      have hdim_sq : (G.dim : ℝ) ^ 2 ≤ 14400 * (n : ℝ) := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg _) hdim 2
        rw [mul_pow, Real.sq_sqrt (by positivity)] at this; linarith
      have hdim_le_n : (G.dim : ℝ) ≤ 4 * (n : ℝ) := by linarith only [hdim, hsq_le_n]
      have : ((univBasisQF G.dim).length : ℝ) ≤ 15000 * (n : ℝ) := by
        have h1' : ((univBasisQF G.dim).length : ℝ) ≤ 1 + 2 * (G.dim : ℝ) + (G.dim : ℝ) ^ 2 := by
          have : (univBasisQF G.dim).length ≤ 1 + 2 * G.dim + G.dim ^ 2 := by simpa [sq] using h1
          exact_mod_cast this
        linarith only [h1', hdim_le_n, hdim_sq, h900]
      exact_mod_cast this
    have hteb : (inp.totalExpBound : ℝ) ≤ overhead 870 n := by
      rw [hinp_teb]
      have h3r : (3 * basePairs.length : ℝ) ≤ overhead 16 n := by
        have h1 : (3 * basePairs.length : ℝ) ≤ 45000 * (n : ℝ) := by
          have : (basePairs.length : ℝ) ≤ 15000 * (n : ℝ) := by exact_mod_cast hr0_le
          linarith
        have h45k : (45000 : ℝ) ≤ overhead 12 n := by
          have : (45000 : ℝ) ≤ (2 : ℝ) ^ (16 : ℝ) := by norm_num
          exact this.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
        exact h1.trans ((mul_le_mul h45k (nat_le_overhead_four (by omega)) (by positivity) (overhead_pos _ _).le).trans_eq
          (by rw [overhead_mul]; norm_num))
      have h1o : (1 : ℝ) ≤ overhead 868 n := one_le_overhead (by norm_num)
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      calc (1 : ℝ) + 3 * (basePairs.length : ℝ) * (((max (G.boundC M₀) 1) ^ 2 + 1 : ℕ) : ℝ)
          ≤ 1 + overhead 16 n * overhead 852 n := by
            have := mul_le_mul h3r hJ0_ov (Nat.cast_nonneg _) (overhead_pos _ _).le
            linarith
        _ = 1 + overhead 868 n := by rw [overhead_mul]; norm_num
        _ ≤ 2 * overhead 868 n := by linarith
        _ ≤ overhead 1 n * overhead 868 n := mul_le_mul_of_nonneg_right h2_ov (overhead_pos _ _).le
        _ = overhead 869 n := by rw [overhead_mul]; norm_num
        _ ≤ overhead 870 n := overhead_mono (by norm_num)
    have hdeg_ov : (inp.degBound : ℝ) ≤ overhead 874 n := by
      unfold NodeInput.degBound
      have hm1 : ((inp.m - 1 : ℕ) : ℝ) ≤ overhead 4 n := by
        rw [hinp_m]
        have h : ((m - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show m - 1 ≤ n by omega)
        exact h.trans (nat_le_overhead_four (by omega))
      rw [Nat.cast_mul]
      calc ((inp.m - 1 : ℕ) : ℝ) * (inp.totalExpBound : ℝ)
          ≤ overhead 4 n * overhead 870 n := mul_le_mul hm1 hteb (Nat.cast_nonneg _) (overhead_pos _ _).le
        _ = overhead 874 n := by rw [overhead_mul]; norm_num
    have hcbb_ov : (inp.coeffBoundBits : ℝ) ≤ overhead 935 n := by
      unfold NodeInput.coeffBoundBits
      have hmM0 : ((max (inp.m * inp.M₀) 1).size : ℝ) ≤ overhead 58 n := by
        rw [hinp_m, hinp_M0]
        have hle : max (m * M₀) 1 ≤ n * max M₀ 1 := by
          have h1 : 1 ≤ M₀ := Nat.one_le_pow _ _ hp.pos
          rw [max_eq_left h1, max_eq_left (Nat.mul_pos hm h1)]
          exact Nat.mul_le_mul_right M₀ hm_le_n
        have hsz : (max (m * M₀) 1).size ≤ n.size + (max M₀ 1).size := by
          refine (Nat.size_le_size hle).trans (Nat.size_le.mpr ?_)
          calc n * max M₀ 1 < 2 ^ n.size * 2 ^ (max M₀ 1).size :=
                Nat.mul_lt_mul'' (Nat.lt_size_self n) (Nat.lt_size_self (max M₀ 1))
            _ = 2 ^ (n.size + (max M₀ 1).size) := (pow_add 2 _ _).symm
        have hnsz : (n.size : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.size_le.mpr Nat.lt_two_pow_self
        have h1 : ((max (m * M₀) 1).size : ℝ) ≤ overhead 4 n + overhead 56 n := by
          have : ((max (m * M₀) 1).size : ℝ) ≤ (n.size : ℝ) + ((max M₀ 1).size : ℝ) := by exact_mod_cast hsz
          linarith [nat_le_overhead_four (n := n) (by omega)]
        have h4_56 : overhead 4 n ≤ overhead 56 n := overhead_mono (by norm_num)
        calc ((max (m * M₀) 1).size : ℝ)
            ≤ 2 * overhead 56 n := by linarith
          _ ≤ overhead 1 n * overhead 56 n := mul_le_mul_of_nonneg_right h2_ov (overhead_pos _ _).le
          _ = overhead 57 n := by rw [overhead_mul]; norm_num
          _ ≤ overhead 58 n := overhead_mono (by norm_num)
      have ht1 : (inp.dim : ℝ) * ((2 * inp.boundC + 1).size : ℝ) ≤ overhead 435 n := by
        rw [hinp_dim, hinp_C]
        have hsz : ((2 * G.boundC M₀ + 1).size : ℝ) ≤ 2 * (G.boundC M₀ : ℝ) + 1 := by
          have := Nat.size_le.mpr (Nat.lt_two_pow_self (n := 2 * G.boundC M₀ + 1))
          exact_mod_cast this
        have hdim_ov : (G.dim : ℝ) ≤ overhead 8 n := by
          have h120 : (120 : ℝ) ≤ overhead 5 n := nat_const_le_overhead hn4 (by decide)
          exact hdim.trans (((mul_le_mul h120 (sqrt_le_overhead_two hn4) (Real.sqrt_nonneg _) (overhead_pos _ _).le).trans_eq
            (overhead_mul 5 2 n)).trans (overhead_mono (by norm_num)))
        have h1o : (1 : ℝ) ≤ overhead 425 n := one_le_overhead (by norm_num)
        have h3 : (3 : ℝ) ≤ overhead 2 n := by
          have := pow_le_pow_left₀ (by norm_num) h2_ov 2; rw [overhead_pow] at this; norm_num at this; linarith
        calc (G.dim : ℝ) * ((2 * G.boundC M₀ + 1).size : ℝ)
            ≤ overhead 8 n * (3 * overhead 425 n) :=
              mul_le_mul hdim_ov (by linarith) (Nat.cast_nonneg _) (overhead_pos _ _).le
          _ ≤ overhead 8 n * (overhead 2 n * overhead 425 n) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (overhead_pos _ _).le) (overhead_pos _ _).le
          _ = overhead 435 n := by rw [← mul_assoc, overhead_mul, overhead_mul]; norm_num
      have ht2 : (inp.quadTables.length : ℝ) * ((max inp.M₀ 1).size : ℝ) ≤ overhead 62 n := by
        rw [hinp_qt, hinp_M0]
        have hql : ((G.quadTables M₀).length : ℝ) ≤ overhead 6 n := by
          rw [G.quadTables_length, hg_eq]
          have ha := a_le_two_sqrt hn1
          have hg1' : (SqrtTwelveRate.g n : ℝ) ≤ (SqrtTwelveRate.a n : ℝ) + 1 := by
            have hd1 : (1 : ℝ) ≤ (SqrtTwelveRate.d n : ℝ) := by exact_mod_cast tuning.dim_pos hn1
            have hlt : (SqrtTwelveRate.g n : ℝ) < (SqrtTwelveRate.a n : ℝ) / (SqrtTwelveRate.d n : ℝ) + 1 :=
              Nat.ceil_lt_add_one (by positivity)
            linarith [div_le_self (Nat.cast_nonneg (α := ℝ) (SqrtTwelveRate.a n)) hd1]
          push_cast
          have h6 : (6 : ℝ) ≤ overhead 4 n := by
            unfold overhead
            calc (6 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) := by norm_num
              _ ≤ (2 : ℝ) ^ (4 * √(n : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          calc 2 * (SqrtTwelveRate.g n : ℝ) + 2 ≤ 6 * √(n : ℝ) := by linarith
            _ ≤ overhead 4 n * overhead 2 n := mul_le_mul h6 (sqrt_le_overhead_two hn4) (Real.sqrt_nonneg _) (overhead_pos _ _).le
            _ = overhead 6 n := by rw [overhead_mul]; norm_num
        exact (mul_le_mul hql hM0_size_ov (Nat.cast_nonneg _) (overhead_pos _ _).le).trans_eq
          (by rw [overhead_mul]; norm_num)
      have ht3 : (inp.totalExpBound : ℝ) * ((max (inp.m * inp.M₀) 1).size : ℝ) ≤ overhead 928 n :=
        (mul_le_mul hteb hmM0 (Nat.cast_nonneg _) (overhead_pos _ _).le).trans_eq
          (by rw [overhead_mul]; norm_num)
      have h1o : (2 : ℝ) ≤ overhead 928 n := h2_ov.trans (overhead_mono (by norm_num))
      have h4o : (4 : ℝ) ≤ overhead 2 n := by
        have := pow_le_pow_left₀ (by norm_num) h2_ov 2; rw [overhead_pow] at this; norm_num at this; exact this
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      calc (2 : ℝ) + (inp.dim : ℝ) * ((2 * inp.boundC + 1).size : ℝ) +
            (inp.quadTables.length : ℝ) * ((max inp.M₀ 1).size : ℝ) +
            (inp.totalExpBound : ℝ) * ((max (inp.m * inp.M₀) 1).size : ℝ)
          ≤ 4 * overhead 928 n := by
            have := ht1.trans (overhead_mono (show (435:ℝ) ≤ 928 by norm_num))
            have := ht2.trans (overhead_mono (show (62:ℝ) ≤ 928 by norm_num))
            linarith
        _ ≤ overhead 2 n * overhead 928 n := mul_le_mul_of_nonneg_right h4o (overhead_pos _ _).le
        _ = overhead 930 n := by rw [overhead_mul]; norm_num
        _ ≤ overhead 935 n := overhead_mono (by norm_num)
    unfold NodeInput.primeSearchLimit
    dsimp only
    set L := max inp.degBound 2 + 1 + (inp.coeffBoundBits + 1)
    have hL_ov : (L : ℝ) ≤ overhead 938 n := by
      have hmax : ((max inp.degBound 2 : ℕ) : ℝ) ≤ overhead 935 n := by
        rw [Nat.cast_max, Nat.cast_ofNat]
        exact max_le (hdeg_ov.trans (overhead_mono (by norm_num))) (h2_ov.trans (overhead_mono (by norm_num)))
      have h2o : (2 : ℝ) ≤ overhead 935 n := h2_ov.trans (overhead_mono (by norm_num))
      have h3o : (3 : ℝ) ≤ overhead 2 n := by
        have := pow_le_pow_left₀ (by norm_num) h2_ov 2; rw [overhead_pow] at this; norm_num at this; linarith
      dsimp only [L]
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_one]
      calc ((max inp.degBound 2 : ℕ) : ℝ) + 1 + ((inp.coeffBoundBits : ℝ) + 1)
          ≤ 3 * overhead 935 n := by linarith
        _ ≤ overhead 2 n * overhead 935 n := mul_le_mul_of_nonneg_right h3o (overhead_pos _ _).le
        _ = overhead 937 n := by rw [overhead_mul]; norm_num
        _ ≤ overhead 938 n := overhead_mono (by norm_num)
    have hLsz : ((1 + L.size : ℕ) : ℝ) ≤ overhead 5 n := by
      have hcl : L.size ≤ Nat.clog 2 (L + 1) := by
        apply Nat.size_le.mpr; have h := Nat.le_pow_clog (by decide : 1 < 2) (L + 1); omega
      have hcl_r : (Nat.clog 2 (L + 1) : ℝ) ≤ 938 * √(n : ℝ) + 3 := by
        have hL1 : ((L + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (938 * √(n : ℝ) + 1) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one]
          have h1o : (1 : ℝ) ≤ overhead 938 n := one_le_overhead (by norm_num)
          push_cast; unfold overhead at hL_ov h1o; linarith
        have hceil : Nat.clog 2 (L + 1) ≤ Nat.ceil (938 * √(n : ℝ) + 1) := by
          apply Nat.clog_le_of_le_pow
          have : ((L + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil (938 * √(n : ℝ) + 1) : ℕ) := by
            rw [← Real.rpow_natCast]
            exact hL1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _))
          exact_mod_cast this
        have h1 : (Nat.clog 2 (L + 1) : ℝ) ≤ (Nat.ceil (938 * √(n : ℝ) + 1) : ℝ) := by exact_mod_cast hceil
        have h2 := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 938 * √(n : ℝ) + 1 by positivity)
        linarith
      have h1000 : (1000 : ℝ) ≤ overhead 3 n := by
        have : (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℝ) := by norm_num
        exact this.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
      push_cast
      have hcl' : (L.size : ℝ) ≤ (Nat.clog 2 (L + 1) : ℝ) := by exact_mod_cast hcl
      calc 1 + (L.size : ℝ) ≤ 1000 * √(n : ℝ) := by linarith
        _ ≤ overhead 3 n * overhead 2 n := mul_le_mul h1000 (sqrt_le_overhead_two hn4) (Real.sqrt_nonneg _) (overhead_pos _ _).le
        _ = overhead 5 n := by rw [overhead_mul]; norm_num
    have h16 : (16 : ℝ) ≤ overhead 2 n := by
      have : (16 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ) := by norm_num
      exact this.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    have hLsz' : (1 : ℝ) + (L.size : ℝ) ≤ overhead 5 n := by
      rw [Nat.cast_add, Nat.cast_one] at hLsz; exact hLsz
    have hcast_psl : ((16 * L * (1 + L.size) : ℕ) : ℝ) = 16 * (L : ℝ) * (1 + (L.size : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]; congr 1; rw [Nat.cast_add, Nat.cast_one]
    rw [hcast_psl]
    have h16L : 16 * (L : ℝ) ≤ overhead 2 n * overhead 938 n :=
      mul_le_mul h16 hL_ov (Nat.cast_nonneg L) (overhead_pos 2 n).le
    have hLsz0 : (0 : ℝ) ≤ 1 + (L.size : ℝ) := add_nonneg zero_le_one (Nat.cast_nonneg L.size)
    calc 16 * (L : ℝ) * (1 + (L.size : ℝ))
        ≤ overhead 2 n * overhead 938 n * overhead 5 n :=
          mul_le_mul h16L hLsz' hLsz0 (mul_nonneg (overhead_pos 2 n).le (overhead_pos 938 n).le)
      _ = overhead 945 n := by rw [overhead_mul, overhead_mul]; norm_num
      _ ≤ overhead 950 n := overhead_mono (by norm_num)
  have hpsl_sz : ((inp.primeSearchLimit + 1).size : ℝ) ≤ 952 * √(n : ℝ) := by
    have hcl : (inp.primeSearchLimit + 1).size ≤ Nat.clog 2 (inp.primeSearchLimit + 2) := by
      apply Nat.size_le.mpr; have := Nat.le_pow_clog (by decide : 1 < 2) (inp.primeSearchLimit + 2); omega
    have h1o : (2 : ℝ) ≤ overhead 950 n := h2_ov.trans (overhead_mono (by norm_num))
    have hL2 : ((inp.primeSearchLimit + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (950 * √(n : ℝ) + 1) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]; push_cast; unfold overhead at hpsl_ov h1o; linarith
    have hceil : Nat.clog 2 (inp.primeSearchLimit + 2) ≤ Nat.ceil (950 * √(n : ℝ) + 1) := by
      apply Nat.clog_le_of_le_pow
      have : ((inp.primeSearchLimit + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil (950 * √(n : ℝ) + 1) : ℕ) := by
        rw [← Real.rpow_natCast]
        exact hL2.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _))
      exact_mod_cast this
    have h1 : ((inp.primeSearchLimit + 1).size : ℝ) ≤ (Nat.ceil (950 * √(n : ℝ) + 1) : ℝ) := by
      exact_mod_cast hcl.trans hceil
    have h2 := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 950 * √(n : ℝ) + 1 by positivity)
    linarith
  have hmb_le : (inp.massBits : ℝ) ≤ 110000 * (n : ℝ) := by
    unfold NodeInput.massBits; rw [hinp_mass]; unfold GroupSpec.massBoundB
    have hsz_pow' : ((3 + 2 * (2 * G.g + 1) * G.maxCutoffPlusOne M₀) ^ G.dim).size ≤
        G.dim * (3 + 2 * (2 * G.g + 1) * G.maxCutoffPlusOne M₀).size + 1 := by
      by_cases hd0 : G.dim = 0
      · simp [hd0]
      · exact (Nat.size_le.mpr (by
          calc (3 + 2 * (2 * G.g + 1) * G.maxCutoffPlusOne M₀) ^ G.dim
              < (2 ^ (3 + 2 * (2 * G.g + 1) * G.maxCutoffPlusOne M₀).size) ^ G.dim :=
                Nat.pow_lt_pow_left (Nat.lt_size_self _) hd0
            _ = 2 ^ (G.dim * (3 + 2 * (2 * G.g + 1) * G.maxCutoffPlusOne M₀).size) := by rw [← pow_mul, mul_comm])).trans
          (Nat.le_succ _)
    have hbase_ov : ((3 + 2 * (2 * G.g + 1) * G.maxCutoffPlusOne M₀ : ℕ) : ℝ) ≤ overhead 836 n := by
      have hg_ov : ((2 * G.g + 1 : ℕ) : ℝ) ≤ overhead 4 n := by
        have ha := a_le_two_sqrt hn1
        have hg1' : (SqrtTwelveRate.g n : ℝ) ≤ (SqrtTwelveRate.a n : ℝ) + 1 := by
          have hd1 : (1 : ℝ) ≤ (SqrtTwelveRate.d n : ℝ) := by exact_mod_cast tuning.dim_pos hn1
          have hlt : (SqrtTwelveRate.g n : ℝ) < (SqrtTwelveRate.a n : ℝ) / (SqrtTwelveRate.d n : ℝ) + 1 :=
            Nat.ceil_lt_add_one (by positivity)
          linarith [div_le_self (Nat.cast_nonneg (α := ℝ) (SqrtTwelveRate.a n)) hd1]
        rw [hg_eq]; push_cast
        have h6 : (6 : ℝ) ≤ overhead 2 n := by
          have : (6 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) := by norm_num
          exact this.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
        calc 2 * (SqrtTwelveRate.g n : ℝ) + 1 ≤ 6 * √(n : ℝ) := by linarith
          _ ≤ overhead 2 n * overhead 2 n := mul_le_mul h6 (sqrt_le_overhead_two hn4) (Real.sqrt_nonneg _) (overhead_pos _ _).le
          _ = overhead 4 n := by rw [overhead_mul]; norm_num
      have h1o : (3 : ℝ) ≤ overhead 834 n := (nat_const_le_overhead hn4 (by decide)).trans (overhead_mono (by norm_num))
      have h3o : (3 : ℝ) ≤ overhead 2 n := by
        have := pow_le_pow_left₀ (by norm_num) h2_ov 2; rw [overhead_pow] at this; norm_num at this; linarith
      push_cast; rw [mul_assoc]
      calc 3 + 2 * ((2 * (G.g : ℝ) + 1) * (G.maxCutoffPlusOne M₀ : ℝ))
          ≤ 3 + 2 * (overhead 4 n * overhead 830 n) := by
            have := mul_le_mul hg_ov hmaxC (Nat.cast_nonneg _) (overhead_pos _ _).le
            push_cast at this; linarith
        _ = 3 + 2 * overhead 834 n := by rw [overhead_mul]; norm_num
        _ ≤ 3 * overhead 834 n := by linarith
        _ ≤ overhead 2 n * overhead 834 n := mul_le_mul_of_nonneg_right h3o (overhead_pos _ _).le
        _ = overhead 836 n := by rw [overhead_mul]; norm_num
    have hbase_sz : ((3 + 2 * (2 * G.g + 1) * G.maxCutoffPlusOne M₀).size : ℝ) ≤ 838 * √(n : ℝ) := by
      have hcl : (3 + 2 * (2 * G.g + 1) * G.maxCutoffPlusOne M₀).size ≤
          Nat.clog 2 (3 + 2 * (2 * G.g + 1) * G.maxCutoffPlusOne M₀ + 1) := by
        apply Nat.size_le.mpr
        have := Nat.le_pow_clog (by decide : 1 < 2) (3 + 2 * (2 * G.g + 1) * G.maxCutoffPlusOne M₀ + 1); omega
      have h1o : (1 : ℝ) ≤ overhead 836 n := one_le_overhead (by norm_num)
      have hL1 : ((3 + 2 * (2 * G.g + 1) * G.maxCutoffPlusOne M₀ + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (836 * √(n : ℝ) + 1) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]; push_cast at hbase_ov ⊢; unfold overhead at hbase_ov h1o; linarith
      have hceil : Nat.clog 2 (3 + 2 * (2 * G.g + 1) * G.maxCutoffPlusOne M₀ + 1) ≤ Nat.ceil (836 * √(n : ℝ) + 1) := by
        apply Nat.clog_le_of_le_pow
        have : ((3 + 2 * (2 * G.g + 1) * G.maxCutoffPlusOne M₀ + 1 : ℕ) : ℝ) ≤
            (2 : ℝ) ^ (Nat.ceil (836 * √(n : ℝ) + 1) : ℕ) := by
          rw [← Real.rpow_natCast]
          exact hL1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _))
        exact_mod_cast this
      have h1 : ((3 + 2 * (2 * G.g + 1) * G.maxCutoffPlusOne M₀).size : ℝ) ≤ (Nat.ceil (836 * √(n : ℝ) + 1) : ℝ) := by
        exact_mod_cast hcl.trans hceil
      have h2 := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 836 * √(n : ℝ) + 1 by positivity)
      linarith
    have hcast : (((3 + 2 * (2 * G.g + 1) * G.maxCutoffPlusOne M₀) ^ G.dim).size : ℝ) ≤
        (G.dim : ℝ) * ((3 + 2 * (2 * G.g + 1) * G.maxCutoffPlusOne M₀).size : ℝ) + 1 := by exact_mod_cast hsz_pow'
    have hmul := mul_le_mul hdim hbase_sz (Nat.cast_nonneg _) (by positivity)
    have hprod_eq : 120 * √(n : ℝ) * (838 * √(n : ℝ)) = 100560 * (n : ℝ) := by linear_combination 100560 * hnsq
    linarith
  have hqt_len : (inp.quadTables.length : ℝ) ≤ 6 * √(n : ℝ) := by
    rw [hinp_qt, G.quadTables_length, hg_eq]
    have ha := a_le_two_sqrt hn1
    have hg1' : (SqrtTwelveRate.g n : ℝ) ≤ (SqrtTwelveRate.a n : ℝ) + 1 := by
      have hd1 : (1 : ℝ) ≤ (SqrtTwelveRate.d n : ℝ) := by exact_mod_cast tuning.dim_pos hn1
      have hlt : (SqrtTwelveRate.g n : ℝ) < (SqrtTwelveRate.a n : ℝ) / (SqrtTwelveRate.d n : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      linarith [div_le_self (Nat.cast_nonneg (α := ℝ) (SqrtTwelveRate.a n)) hd1]
    push_cast; linarith
  have hwinM_le : (inp.windowPrecM : ℝ) ≤ 4000000 * (n : ℝ) ^ 2 := by
    have hp0 : (inp.outerP0 : ℝ) ≤ 100 * (n : ℝ) := by unfold NodeInput.outerP0; push_cast; linarith
    have hpf : (inp.outerPf : ℝ) ≤ 120000 * (n : ℝ) := by
      unfold NodeInput.outerPf; push_cast
      have hmul := mul_le_mul hqt_len hpsl_sz (Nat.cast_nonneg _) (by positivity)
      have heq : 6 * √(n : ℝ) * (952 * √(n : ℝ)) = 5712 * (n : ℝ) := by linear_combination 5712 * hnsq
      linarith
    have hlogNf : (inp.outerLogNf : ℝ) ≤ 6000 * (n : ℝ) := by
      unfold NodeInput.outerLogNf
      have hterm : ∀ t ∈ inp.quadTables, ((8 * inp.quadTables.length * (t.cutoff + 1)).size : ℝ) ≤ 836 * √(n : ℝ) := by
        intro t ht
        have hcut : ((t.cutoff + 1 : ℕ) : ℝ) ≤ overhead 830 n := by
          have h1 : ((t.cutoff + 1 : ℕ) : ℝ) ≤ (G.maxCutoffPlusOne M₀ : ℝ) := by
            exact_mod_cast G.cutoff_plus_one_le_max M₀ (hinp_qt ▸ ht)
          exact h1.trans hmaxC
        have h8h : ((8 * inp.quadTables.length : ℕ) : ℝ) ≤ overhead 4 n := by
          have h48 : (48 : ℝ) ≤ overhead 2 n := by
            have : (48 : ℝ) ≤ (2 : ℝ) ^ (6 : ℝ) := by norm_num
            exact this.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
          push_cast
          calc 8 * (inp.quadTables.length : ℝ) ≤ 48 * √(n : ℝ) := by linarith
            _ ≤ overhead 2 n * overhead 2 n := mul_le_mul h48 (sqrt_le_overhead_two hn4) (Real.sqrt_nonneg _) (overhead_pos _ _).le
            _ = overhead 4 n := by rw [overhead_mul]; norm_num
        have hval : ((8 * inp.quadTables.length * (t.cutoff + 1) : ℕ) : ℝ) ≤ overhead 834 n := by
          push_cast at h8h hcut ⊢
          calc (8 * (inp.quadTables.length : ℝ)) * ((t.cutoff : ℝ) + 1)
              ≤ overhead 4 n * overhead 830 n := mul_le_mul h8h hcut (by positivity) (overhead_pos _ _).le
            _ = overhead 834 n := by rw [overhead_mul]; norm_num
        have hcl : (8 * inp.quadTables.length * (t.cutoff + 1)).size ≤
            Nat.clog 2 (8 * inp.quadTables.length * (t.cutoff + 1) + 1) := by
          apply Nat.size_le.mpr
          have := Nat.le_pow_clog (by decide : 1 < 2) (8 * inp.quadTables.length * (t.cutoff + 1) + 1); omega
        have h1o : (1 : ℝ) ≤ overhead 834 n := one_le_overhead (by norm_num)
        have hL1 : ((8 * inp.quadTables.length * (t.cutoff + 1) + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (834 * √(n : ℝ) + 1) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one]; push_cast at hval ⊢; unfold overhead at hval h1o; linarith
        have hceil : Nat.clog 2 (8 * inp.quadTables.length * (t.cutoff + 1) + 1) ≤ Nat.ceil (834 * √(n : ℝ) + 1) := by
          apply Nat.clog_le_of_le_pow
          have : ((8 * inp.quadTables.length * (t.cutoff + 1) + 1 : ℕ) : ℝ) ≤
              (2 : ℝ) ^ (Nat.ceil (834 * √(n : ℝ) + 1) : ℕ) := by
            rw [← Real.rpow_natCast]
            exact hL1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _))
          exact_mod_cast this
        have h1 : ((8 * inp.quadTables.length * (t.cutoff + 1)).size : ℝ) ≤ (Nat.ceil (834 * √(n : ℝ) + 1) : ℝ) := by
          exact_mod_cast hcl.trans hceil
        have h2 := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 834 * √(n : ℝ) + 1 by positivity)
        linarith
      have hsum : (((inp.quadTables.map fun t => (8 * inp.quadTables.length * (t.cutoff + 1)).size).sum : ℕ) : ℝ) ≤
          (inp.quadTables.length : ℝ) * (836 * √(n : ℝ)) := by
        have hgen : ∀ l : List QuadTableData, (∀ t ∈ l, t ∈ inp.quadTables) →
            ((l.map fun t => (8 * inp.quadTables.length * (t.cutoff + 1)).size).sum : ℝ) ≤ (l.length : ℝ) * (836 * √(n : ℝ)) := by
          intro l hl; induction l with
          | nil => simp
          | cons t rest ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
            have h1 := hterm t (hl t List.mem_cons_self)
            have h2 := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
            linarith
        exact hgen inp.quadTables (fun _ h => h)
      have hmul := mul_le_mul_of_nonneg_right hqt_len (show (0:ℝ) ≤ 836 * √(n : ℝ) by positivity)
      have heq : 6 * √(n : ℝ) * (836 * √(n : ℝ)) = 5016 * (n : ℝ) := by linear_combination 5016 * hnsq
      linarith
    have hlogWf : (inp.outerLogWf : ℝ) ≤ 3700000 * (n : ℝ) ^ 2 := by
      unfold NodeInput.outerLogWf
      have hterm : ∀ t ∈ inp.quadTables,
          (((t.cutoff + 1).size + 5 * inp.outerPf + (inp.primeSearchLimit + 1).size : ℕ) : ℝ) ≤ 600100 * (n : ℝ) := by
        intro t ht
        have hcut : ((t.cutoff + 1 : ℕ) : ℝ) ≤ overhead 830 n := by
          have h1 : ((t.cutoff + 1 : ℕ) : ℝ) ≤ (G.maxCutoffPlusOne M₀ : ℝ) := by
            exact_mod_cast G.cutoff_plus_one_le_max M₀ (hinp_qt ▸ ht)
          exact h1.trans hmaxC
        have hcl : (t.cutoff + 1).size ≤ Nat.clog 2 (t.cutoff + 2) := by
          apply Nat.size_le.mpr; have := Nat.le_pow_clog (by decide : 1 < 2) (t.cutoff + 2); omega
        have h1o : (1 : ℝ) ≤ overhead 830 n := one_le_overhead (by norm_num)
        have hL1 : ((t.cutoff + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (830 * √(n : ℝ) + 1) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one]; push_cast at hcut ⊢; unfold overhead at hcut h1o; linarith
        have hceil : Nat.clog 2 (t.cutoff + 2) ≤ Nat.ceil (830 * √(n : ℝ) + 1) := by
          apply Nat.clog_le_of_le_pow
          have : ((t.cutoff + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil (830 * √(n : ℝ) + 1) : ℕ) := by
            rw [← Real.rpow_natCast]
            exact hL1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _))
          exact_mod_cast this
        have hcsz : ((t.cutoff + 1).size : ℝ) ≤ 832 * √(n : ℝ) := by
          have h1 : ((t.cutoff + 1).size : ℝ) ≤ (Nat.ceil (830 * √(n : ℝ) + 1) : ℝ) := by exact_mod_cast hcl.trans hceil
          have h2 := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 830 * √(n : ℝ) + 1 by positivity)
          linarith
        push_cast; linarith
      have hsum : (((inp.quadTables.map fun t => (t.cutoff + 1).size + 5 * inp.outerPf + (inp.primeSearchLimit + 1).size).sum : ℕ) : ℝ) ≤
          (inp.quadTables.length : ℝ) * (600100 * (n : ℝ)) := by
        have hgen : ∀ l : List QuadTableData, (∀ t ∈ l, t ∈ inp.quadTables) →
            ((l.map fun t => (t.cutoff + 1).size + 5 * inp.outerPf + (inp.primeSearchLimit + 1).size).sum : ℝ) ≤
            (l.length : ℝ) * (600100 * (n : ℝ)) := by
          intro l hl; induction l with
          | nil => simp
          | cons t rest ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
            have h1 := hterm t (hl t List.mem_cons_self)
            have h2 := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
            rw [Nat.cast_add, Nat.cast_add] at h1; linarith
        exact hgen inp.quadTables (fun _ h => h)
      have hmul := mul_le_mul_of_nonneg_right hqt_len (show (0:ℝ) ≤ 600100 * (n : ℝ) by positivity)
      have hqt_n : 6 * √(n : ℝ) ≤ (n : ℝ) := by linarith only [hsq_le_n]
      have hmul2 : (6 * √(n : ℝ)) * (600100 * (n : ℝ)) ≤ (n : ℝ) * (600100 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hqt_n (by positivity)
      have hlin : (n : ℝ) * (600100 * (n : ℝ)) = 600100 * (n : ℝ) ^ 2 := by ring
      linarith only [hsum, hmul, hmul2, hlin]
    unfold NodeInput.windowPrecM; push_cast
    linarith only [hp0, hpf, hlogNf, hlogWf, hmb_le, hn_sq, h900]
  have haff_len_le : inp.affIntervals.length ≤ SqrtTwelveRate.d n := by
    rw [hinp_aff]; unfold GroupSpec.affIntervals; simpa using hσ
  have hd_le_n : (SqrtTwelveRate.d n : ℝ) ≤ 4 * √(n : ℝ) := d_le_four_sqrt hn4
  have hd_aff_r : (inp.affIntervals.length : ℝ) ≤ 4 * √(n : ℝ) :=
    (by exact_mod_cast haff_len_le : (inp.affIntervals.length : ℝ) ≤ (SqrtTwelveRate.d n : ℝ)).trans hd_le_n
  have hn2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by linarith only [h900])
  have h4sq : 4 * √(n : ℝ) ≤ (n : ℝ) ^ 2 := by linarith only [hsq_le_n, hn_sq]
  have hT_le : (jwT inp : ℝ) ≤ 4200000 * (n : ℝ) ^ 2 := by
    unfold jwT; push_cast
    linarith only [hwinM_le, hmb_le, hn_sq, hd_aff_r, h4sq, hn2_ge1]
  have hclog_ge10 : 10 ≤ Nat.clog 2 n := by
    have hlt : 2 ^ 9 < n := by omega
    have h1 : 9 < Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hlt
    omega
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
    exact_mod_cast hn1
  have hclog_le_log : (Nat.clog 2 n : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := by
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n := Nat.pow_pred_clog_lt_self 2 hn1
    have h1 : ((Nat.clog 2 n - 1 : ℕ) : ℝ) < Real.logb 2 (n : ℝ) := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity), Real.rpow_natCast]
      exact_mod_cast hlt
    rw [Nat.cast_sub (by omega), Nat.cast_one] at h1
    linarith only [h1, hlog_ge1]
  have hA0_le : (jwA0 inp : ℝ) ≤ (2 : ℝ) ^ (3 * (Nat.clog 2 n : ℝ)) := by
    rw [jwA0_eq_cutoff]; unfold ECIdentity.HalfGrid.cutoff
    have h4T : 4 * jwT inp ≤ 2 ^ (25 + 2 * Nat.clog 2 n) := by
      have hn_cl_r : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 n) := by exact_mod_cast Nat.le_pow_clog (by decide) n
      have h1 : (4 * jwT inp : ℝ) ≤ (2 : ℝ) ^ (25 + 2 * Nat.clog 2 n) := by
        rw [pow_add, pow_mul]
        have h25 : (16800000 : ℝ) ≤ (2 : ℝ) ^ 25 := by norm_num
        have hsq : (n : ℝ) ^ 2 ≤ ((2 : ℝ) ^ Nat.clog 2 n) ^ 2 := pow_le_pow_left₀ (by positivity) hn_cl_r 2
        have h22 : ((2 : ℝ) ^ 2) ^ Nat.clog 2 n = ((2 : ℝ) ^ Nat.clog 2 n) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
        rw [h22]
        have hmul := mul_le_mul h25 hsq (sq_nonneg _) (by positivity)
        linarith only [hT_le, hmul]
      exact_mod_cast h1
    have hcl_4T : Nat.clog 2 (4 * jwT inp) ≤ 25 + 2 * Nat.clog 2 n := Nat.clog_le_of_le_pow h4T
    have hexp : (Nat.clog 2 (4 * jwT inp) + 1) / 2 ≤ 3 * Nat.clog 2 n := by omega
    have hpow_r : ((2 ^ ((Nat.clog 2 (4 * jwT inp) + 1) / 2) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((3 * Nat.clog 2 n : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hpow_r
  have hiv_bound := sphereGroup_affInterval_len_le (M₀ := M₀) hn16 G hk₀ hh₀ hσ hg_eq hA_eq hK_eq hJ hV_eq hb_le τ
  have hY4_le := Y_pow_four_le_of_ge_900 hn
  have hcl_le_sqrt := clog_le_sqrt_of_ge_900 hn
  have hlv_le : ∀ iv ∈ inp.affIntervals,
      (jwLevelAt inp iv.len : ℝ) ≤ 1020 * √(n : ℝ) * √(Nat.clog 2 n : ℝ) := by
    intro iv hiv
    have hcl1 : (1 : ℝ) ≤ √(Nat.clog 2 n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast (show 1 ≤ Nat.clog 2 n by omega)
    have hiv' := hiv_bound iv (hinp_aff ▸ hiv)
    have hprod : ((2 * jwA0 inp * iv.len : ℕ) : ℝ) ≤ (2 : ℝ) ^ (1016 * √(n : ℝ) * √(Nat.clog 2 n : ℝ)) := by
      push_cast
      calc (2 : ℝ) * (jwA0 inp : ℝ) * (iv.len : ℝ)
          ≤ (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (3 * (Nat.clog 2 n : ℝ)) *
              ((2 : ℝ) ^ (1000 * √(n : ℝ)) * (2 : ℝ) ^ (10 * √(n : ℝ) * √(Nat.clog 2 n : ℝ))) := by
            have h1 := mul_le_mul (by norm_num : (2:ℝ) ≤ (2:ℝ)^(1:ℝ)) hA0_le (Nat.cast_nonneg _) (by positivity)
            have h2 := hiv'.trans (mul_le_mul_of_nonneg_left hY4_le (overhead_pos _ _).le)
            exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ (1 + 3 * (Nat.clog 2 n : ℝ) + 1000 * √(n : ℝ) + 10 * √(n : ℝ) * √(Nat.clog 2 n : ℝ)) := by
            rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (1016 * √(n : ℝ) * √(Nat.clog 2 n : ℝ)) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            have h1 : (1 : ℝ) ≤ √(n : ℝ) * √(Nat.clog 2 n : ℝ) :=
              (show (1 : ℝ) ≤ √(n : ℝ) by linarith only [hsq30]).trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) hcl1)
            have h2 : 3 * (Nat.clog 2 n : ℝ) ≤ 3 * √(n : ℝ) * √(Nat.clog 2 n : ℝ) := by
              have ha := mul_le_mul_of_nonneg_left hcl_le_sqrt (show (0:ℝ) ≤ 3 by norm_num)
              have hb := le_mul_of_one_le_right (show (0:ℝ) ≤ 3 * √(n : ℝ) by positivity) hcl1
              linarith only [ha, hb]
            have h3 : 1000 * √(n : ℝ) ≤ 1000 * √(n : ℝ) * √(Nat.clog 2 n : ℝ) :=
              le_mul_of_one_le_right (show (0:ℝ) ≤ 1000 * √(n : ℝ) by positivity) hcl1
            linarith only [h1, h2, h3]
    have hcl_lv : jwLevelAt inp iv.len ≤ Nat.clog 2 (2 * jwA0 inp * iv.len + 1) := by
      unfold jwLevelAt; apply Nat.size_le.mpr; have := Nat.le_pow_clog (by decide : 1 < 2) (2 * jwA0 inp * iv.len + 1); omega
    have hL1 : ((2 * jwA0 inp * iv.len + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (1016 * √(n : ℝ) * √(Nat.clog 2 n : ℝ) + 1) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]; push_cast at hprod ⊢
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (1016 * √(n : ℝ) * √(Nat.clog 2 n : ℝ)) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      linarith
    have hceil : Nat.clog 2 (2 * jwA0 inp * iv.len + 1) ≤ Nat.ceil (1016 * √(n : ℝ) * √(Nat.clog 2 n : ℝ) + 1) := by
      apply Nat.clog_le_of_le_pow
      have : ((2 * jwA0 inp * iv.len + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil (1016 * √(n : ℝ) * √(Nat.clog 2 n : ℝ) + 1) : ℕ) := by
        rw [← Real.rpow_natCast]
        exact hL1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _))
      exact_mod_cast this
    have h1 : (jwLevelAt inp iv.len : ℝ) ≤ (Nat.ceil (1016 * √(n : ℝ) * √(Nat.clog 2 n : ℝ) + 1) : ℝ) := by
      exact_mod_cast hcl_lv.trans hceil
    have h2 := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 1016 * √(n : ℝ) * √(Nat.clog 2 n : ℝ) + 1 by positivity)
    have h3 : (2 : ℝ) ≤ 4 * √(n : ℝ) * √(Nat.clog 2 n : ℝ) := by
      have h1 : (2 : ℝ) ≤ 4 * √(n : ℝ) := by linarith only [hsq30]
      exact h1.trans (le_mul_of_one_le_right (by positivity) hcl1)
    linarith only [h1, h2, h3]
  have hjwScale_le : ((jwScaleRadices inp).prod : ℝ) ≤
      overhead 64 n * (n : ℝ) ^ ((SqrtTwelveRate.d n : ℝ) / 2) := by
    have hfac : ∀ iv ∈ inp.affIntervals, ((1 + 2 * jwLevelAt inp iv.len : ℕ) : ℝ) ≤ 4096 * ECIdentity.Rate.scale n := by
      intro iv hiv
      have hlv := hlv_le iv hiv
      have hrt_cl : √(Nat.clog 2 n : ℝ) ≤ 2 * √(Real.logb 2 (n : ℝ)) := by
        calc √(Nat.clog 2 n : ℝ) ≤ √(2 * Real.logb 2 (n : ℝ)) := Real.sqrt_le_sqrt hclog_le_log
          _ = √2 * √(Real.logb 2 (n : ℝ)) := Real.sqrt_mul (by norm_num) _
          _ ≤ 2 * √(Real.logb 2 (n : ℝ)) := by
              have h2 : √(2 : ℝ) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
              exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
      have hsc_eq : ECIdentity.Rate.scale n = √(n : ℝ) * √(Real.logb 2 (n : ℝ)) := by
        unfold ECIdentity.Rate.scale; exact Real.sqrt_mul (by positivity) _
      have hlog1 : (1 : ℝ) ≤ √(Real.logb 2 (n : ℝ)) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact hlog_ge1
      have hsc1 : (30 : ℝ) ≤ ECIdentity.Rate.scale n := by
        rw [hsc_eq]; exact hsq30.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) hlog1)
      push_cast
      have hmul : 1020 * √(n : ℝ) * √(Nat.clog 2 n : ℝ) ≤ 2040 * ECIdentity.Rate.scale n := by
        rw [hsc_eq]
        have := mul_le_mul_of_nonneg_left hrt_cl (show (0:ℝ) ≤ 1020 * √(n : ℝ) by positivity)
        linarith only [this]
      linarith only [hlv, hmul, hsc1]
    have hprod_le : ((jwScaleRadices inp).prod : ℝ) ≤ (4096 * ECIdentity.Rate.scale n) ^ inp.affIntervals.length := by
      unfold jwScaleRadices
      have hgen : ∀ l : List AffIntervalData, (∀ iv ∈ l, iv ∈ inp.affIntervals) →
          (((l.map fun iv => 1 + 2 * jwLevelAt inp iv.len).prod : ℕ) : ℝ) ≤ (4096 * ECIdentity.Rate.scale n) ^ l.length := by
        intro l hl; induction l with
        | nil => simp
        | cons iv rest ih =>
          simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_mul, pow_succ']
          exact mul_le_mul (hfac iv (hl iv List.mem_cons_self)) (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
            (by positivity) (by unfold ECIdentity.Rate.scale; positivity)
      exact hgen inp.affIntervals (fun _ h => h)
    have hbase1 : (1 : ℝ) ≤ 4096 * ECIdentity.Rate.scale n := by
      have hsc : (1 : ℝ) ≤ ECIdentity.Rate.scale n := by
        unfold ECIdentity.Rate.scale; rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num
        exact (show (1 : ℝ) ≤ (n : ℝ) by linarith only [h900]).trans
          (le_mul_of_one_le_right (Nat.cast_nonneg _) hlog_ge1)
      linarith only [hsc]
    have hpow_mono := pow_le_pow_right₀ hbase1 haff_len_le
    have hspd := JointWindows.scale_pow_dim_le (C₀ := 4096) (by norm_num) hn4
    have hlog4096 : Real.logb 2 (4096 : ℝ) = 12 := by
      have : (4096 : ℝ) = (2 : ℝ) ^ (12 : ℕ) := by norm_num
      rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
    rw [hlog4096] at hspd; norm_num at hspd
    exact hprod_le.trans (hpow_mono.trans hspd)
  have hjwBox_r : (inp.jwBoxBound : ℝ) ≤ 4e24 * (n : ℝ) ^ 4 := by
    have hlogNG_le : (jwLogNG inp : ℝ) ≤ 300 * (n : ℝ) ^ 2 := by
      unfold jwLogNG
      have hterm' : ∀ iv ∈ inp.affIntervals, ((1 + 2 * jwLevelAt inp iv.len).size : ℝ) ≤ 2042 * (n : ℝ) := by
        intro iv hiv
        have hlv := hlv_le iv hiv
        have hsz : (1 + 2 * jwLevelAt inp iv.len).size ≤ 1 + 2 * jwLevelAt inp iv.len :=
          Nat.size_le.mpr Nat.lt_two_pow_self
        have hrt_n : √(Nat.clog 2 n : ℝ) ≤ √(n : ℝ) := Real.sqrt_le_sqrt (hcl_le_sqrt.trans (by linarith only [hsq_le_n, h900]))
        have hcast : ((1 + 2 * jwLevelAt inp iv.len).size : ℝ) ≤ 1 + 2 * (jwLevelAt inp iv.len : ℝ) := by
          exact_mod_cast hsz
        have hmul : √(n : ℝ) * √(Nat.clog 2 n : ℝ) ≤ (n : ℝ) := by
          calc √(n : ℝ) * √(Nat.clog 2 n : ℝ) ≤ √(n : ℝ) * √(n : ℝ) := mul_le_mul_of_nonneg_left hrt_n (Real.sqrt_nonneg _)
            _ = (n : ℝ) := hnsq
        linarith only [hcast, hlv, hmul, h900]
      have hsum : (((inp.affIntervals.map fun iv => (1 + 2 * jwLevelAt inp iv.len).size).sum : ℕ) : ℝ) ≤
          (inp.affIntervals.length : ℝ) * (2042 * (n : ℝ)) := by
        have hgen : ∀ l : List AffIntervalData, (∀ iv ∈ l, iv ∈ inp.affIntervals) →
            ((l.map fun iv => (1 + 2 * jwLevelAt inp iv.len).size).sum : ℝ) ≤ (l.length : ℝ) * (2042 * (n : ℝ)) := by
          intro l hl; induction l with
          | nil => simp
          | cons iv rest ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
            have h1 := hterm' iv (hl iv List.mem_cons_self)
            have h2 := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
            linarith only [h1, h2]
        exact hgen inp.affIntervals (fun _ h => h)
      have hmul1 := mul_le_mul_of_nonneg_right hd_aff_r (show (0:ℝ) ≤ 2042 * (n : ℝ) by positivity)
      have hmul2 := mul_le_mul_of_nonneg_right hsq_le_n (show (0:ℝ) ≤ 4 * 2042 * (n : ℝ) by positivity)
      have hsq_eq : (n : ℝ) / 30 * (4 * 2042 * (n : ℝ)) = (4 * 2042 / 30) * (n : ℝ) ^ 2 := by ring
      have hmul_eq : 4 * √(n : ℝ) * (2042 * (n : ℝ)) = √(n : ℝ) * (4 * 2042 * (n : ℝ)) := by ring
      have hn2_nn : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
      linarith only [hsum, hmul1, hmul2, hsq_eq, hmul_eq, hn2_nn]
    rw [JointWindowPT.jwBoxBound_eq inp, Nat.cast_max]
    have hn4_ge_n2 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by
      have := mul_le_mul_of_nonneg_left hn2_ge1 (sq_nonneg (n : ℝ)); linarith only [this]
    have hLam : (jwLambda inp : ℝ) ≤ 4200000 * (n : ℝ) ^ 2 := by
      unfold jwLambda; push_cast
      linarith only [hwinM_le, hmb_le, hn_sq, hlogNG_le, hd_aff_r, h4sq, hn2_ge1]
    have hL0 : (jwL0 inp : ℝ) ≤ 4400000000 * (n : ℝ) ^ 2 := by
      unfold jwL0; push_cast; linarith only [hLam]
    have hR : (jwR inp : ℝ) ≤ 72000000000 * (n : ℝ) ^ 2 := by
      unfold jwR; push_cast
      linarith only [hL0, hmb_le, hn_sq, hd_aff_r, h4sq, hn2_ge1]
    have hJgrid : (jwJGrid inp : ℝ) ≤ 4.2e22 * (n : ℝ) ^ 4 := by
      unfold jwJGrid; push_cast
      have hsq : (jwR inp : ℝ) * (jwR inp : ℝ) ≤ (72000000000 * (n : ℝ) ^ 2) * (72000000000 * (n : ℝ) ^ 2) :=
        mul_le_mul hR hR (Nat.cast_nonneg _) (by positivity)
      have hmul_eq : (72000000000 * (n : ℝ) ^ 2) * (72000000000 * (n : ℝ) ^ 2) = 5.184e21 * (n : ℝ) ^ 4 := by ring
      have hassoc : 8 * (jwR inp : ℝ) * (jwR inp : ℝ) = 8 * ((jwR inp : ℝ) * (jwR inp : ℝ)) := by ring
      have hn4_nn : (0 : ℝ) ≤ (n : ℝ) ^ 4 := by positivity
      linarith only [hsq, hmul_eq, hassoc, hn4_nn]
    have h8J_sz : ((8 * jwJGrid inp).size : ℝ) ≤ 5 * (n : ℝ) := by
      have h8J : ((8 * jwJGrid inp : ℕ) : ℝ) < (2 : ℝ) ^ (5 * n) := by
        have h1 : (8 * (jwJGrid inp : ℝ)) ≤ 3.4e23 * (n : ℝ) ^ 4 := by
          have hn4_nn : (0 : ℝ) ≤ (n : ℝ) ^ 4 := by positivity
          linarith only [hJgrid, hn4_nn]
        have h2 : (3.4e23 : ℝ) * (n : ℝ) ^ 4 < (2 : ℝ) ^ (5 * n) := by
          have h2n_r : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
          have h4n : (n : ℝ) ^ 4 < ((2 : ℝ) ^ n) ^ 4 := pow_lt_pow_left₀ h2n_r (by positivity) (by decide)
          have h80 : (3.4e23 : ℝ) < (2 : ℝ) ^ 80 := by norm_num
          have hmul : (3.4e23 : ℝ) * (n : ℝ) ^ 4 < (2 : ℝ) ^ 80 * ((2 : ℝ) ^ n) ^ 4 :=
            mul_lt_mul'' h80 h4n (by norm_num) (by positivity)
          have hpow : (2 : ℝ) ^ 80 * ((2 : ℝ) ^ n) ^ 4 ≤ (2 : ℝ) ^ (5 * n) := by
            rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
          linarith only [hmul, hpow]
        push_cast at h1 ⊢; linarith only [h1, h2]
      exact_mod_cast Nat.size_le.mpr (by exact_mod_cast h8J)
    have hL1 : (jwL1 inp : ℝ) ≤ 6e11 * (n : ℝ) ^ 2 := by
      unfold jwL1; push_cast
      have hmul : (inp.affIntervals.length : ℝ) * ((8 * jwJGrid inp).size : ℝ) ≤ (4 * √(n : ℝ)) * (5 * (n : ℝ)) :=
        mul_le_mul hd_aff_r h8J_sz (Nat.cast_nonneg _) (by positivity)
      have hle : (4 * √(n : ℝ)) * (5 * (n : ℝ)) ≤ (n : ℝ) ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_right hsq_le_n (show (0:ℝ) ≤ 20 * (n : ℝ) by positivity)
        have h2 : (4 * √(n : ℝ)) * (5 * (n : ℝ)) = √(n : ℝ) * (20 * (n : ℝ)) := by ring
        have h3 : (n : ℝ) / 30 * (20 * (n : ℝ)) = (2 / 3) * (n : ℝ) ^ 2 := by ring
        have hn2_nn : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
        linarith only [h1, h2, h3, hn2_nn]
      linarith only [hL0, hmb_le, hn_sq, hmul, hle, hn2_ge1]
    have hA : (jwA inp : ℝ) ≤ 3e24 * (n : ℝ) ^ 4 := by
      unfold jwA; push_cast; linarith only [hJgrid, hL1, hn4_ge_n2]
    refine max_le ?_ ?_
    · have hn4_nn : (0 : ℝ) ≤ (n : ℝ) ^ 4 := by positivity
      linarith only [hJgrid, hn4_nn]
    · push_cast; linarith only [hA, hL1, hn4_ge_n2]
  have hjwBox_lt : 2 * inp.jwBoxBound < 2 ^ (13 * Nat.clog 2 n) := by
    have hn_cl : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 n) := by exact_mod_cast Nat.le_pow_clog (by decide) n
    have h13 : (n : ℝ) ^ 13 ≤ (2 : ℝ) ^ (13 * Nat.clog 2 n) := by
      rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ (by positivity) hn_cl 13
    have h9 : (8e24 : ℝ) < (n : ℝ) ^ 9 := by
      have : (900 : ℝ) ^ 9 ≤ (n : ℝ) ^ 9 := pow_le_pow_left₀ (by norm_num) h900 9
      have : (8e24 : ℝ) < (900 : ℝ) ^ 9 := by norm_num
      linarith
    have hmul : (8e24 : ℝ) * (n : ℝ) ^ 4 < (n : ℝ) ^ 9 * (n : ℝ) ^ 4 :=
      mul_lt_mul_of_pos_right h9 (by positivity)
    have hpow13 : (n : ℝ) ^ 9 * (n : ℝ) ^ 4 = (n : ℝ) ^ 13 := by ring
    have h2b : ((2 * inp.jwBoxBound : ℕ) : ℝ) < ((2 ^ (13 * Nat.clog 2 n) : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast h2b
  have hgauss_ov : ((2 ^ (4 * inp.maxGaussDim) : ℕ) : ℝ) ≤ overhead 7128 n := by
    have h := maxGaussDim_pow_le_overhead (n := n) (C_j := 13) hn16 (by decide) inp (hinp_dim ▸ hdim) haff_len_le hjwBox_lt
    norm_num at h
    simpa [Nat.cast_pow, Nat.cast_ofNat] using h
  have hpadLen_ov : (inp.padLen : ℝ) ≤ overhead 7128 n := by
    have hteb_ov : (inp.totalExpBound : ℝ) ≤ overhead 7128 n := by
      have h1 : (inp.totalExpBound : ℝ) ≤ (inp.primeSearchLimit : ℝ) := by
        have hm1 : 1 ≤ inp.m := hinp_m ▸ hm
        have hM1 : 1 ≤ inp.M₀ := hinp_M0 ▸ Nat.one_le_pow _ _ hp.pos
        have hmM_sz : 1 ≤ (max (inp.m * inp.M₀) 1).size := Nat.size_pos.mpr (by omega)
        have hle : inp.totalExpBound ≤ inp.totalExpBound * (max (inp.m * inp.M₀) 1).size :=
          Nat.le_mul_of_pos_right _ hmM_sz
        have hle2 : inp.totalExpBound ≤ inp.primeSearchLimit := by
          unfold NodeInput.primeSearchLimit NodeInput.coeffBoundBits; dsimp only
          have hsz1 : 1 ≤ 1 + (max inp.degBound 2 + 1 + (2 + inp.dim * (2 * inp.boundC + 1).size +
            inp.quadTables.length * (max inp.M₀ 1).size + inp.totalExpBound * (max (inp.m * inp.M₀) 1).size + 1)).size := by omega
          set L0 := max inp.degBound 2 + 1 + (2 + inp.dim * (2 * inp.boundC + 1).size +
            inp.quadTables.length * (max inp.M₀ 1).size + inp.totalExpBound * (max (inp.m * inp.M₀) 1).size + 1)
          have hL : inp.totalExpBound ≤ L0 := by dsimp only [L0]; omega
          exact hL.trans ((Nat.le_mul_of_pos_left L0 (by decide : 0 < 16)).trans (Nat.le_mul_of_pos_right _ hsz1))
        exact_mod_cast hle2
      exact h1.trans (hpsl_ov.trans (overhead_mono (by norm_num)))
    have hdim_ov : (inp.dim : ℝ) ≤ overhead 7128 n := by
      rw [hinp_dim]
      have h120 : (120 : ℝ) ≤ overhead 5 n := nat_const_le_overhead hn4 (by decide)
      exact hdim.trans (((mul_le_mul h120 (sqrt_le_overhead_two hn4) (Real.sqrt_nonneg _) (overhead_pos _ _).le).trans_eq
        (overhead_mul 5 2 n)).trans (overhead_mono (by norm_num)))
    have hjw_ov : (inp.jwBoxBound : ℝ) ≤ overhead 7128 n := by
      have hn4_ov : (n : ℝ) ^ 4 ≤ overhead 16 n := by
        calc (n : ℝ) ^ 4 ≤ (overhead 4 n) ^ 4 := pow_le_pow_left₀ (by positivity) (nat_le_overhead_four (by omega)) 4
          _ = overhead 16 n := by rw [overhead_pow]; norm_num
      have h4e24 : (4e24 : ℝ) ≤ overhead 3 n := by
        have : (4e24 : ℝ) ≤ (2 : ℝ) ^ (82 : ℝ) := by norm_num
        exact this.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
      exact hjwBox_r.trans (((mul_le_mul h4e24 hn4_ov (by positivity) (overhead_pos _ _).le).trans_eq
        (overhead_mul 3 16 n)).trans (overhead_mono (by norm_num)))
    rw [hinp_padLen]; simp only [Nat.cast_max]
    exact max_le hgauss_ov (max_le hteb_ov (max_le hdim_ov (max_le (hpsl_ov.trans (overhead_mono (by norm_num))) hjw_ov)))
  exact ⟨hValid, hm_le_n, hp_size_le, hM0_size_ov, hpsl_ov, hmb_le, hqt_len, hjwScale_le, hpadLen_ov⟩

/-! ## Part 2: Widths of `bases` and `affIntervals` -/

private lemma innerCall_width_bases_aff
    {n m M₀ : ℕ} (hn : 900 ≤ n) (hm_le_n : m ≤ n)
    (hM0_size_ov : ((max M₀ 1).size : ℝ) ≤ overhead 56 n)
    (G : GroupSpec)
    (hk₀ : G.k₀ ≤ SqrtTwelveRate.a n)
    (hh₀ : G.h₀ ≤ 4 * SqrtTwelveRate.d n)
    (hσ : G.σ.length ≤ SqrtTwelveRate.d n)
    (hg_eq : G.g = SqrtTwelveRate.g n)
    (hA_eq : G.A = SqrtTwelveRate.A n)
    (hK_eq : G.K_deg = outerKDeg n)
    (hJ : G.J_sh ≤ SqrtTwelveRate.a n * (SqrtTwelveRate.B n) ^ 2)
    (hV_eq : G.V_top = outerVTop n)
    (hb_le : ∀ ν : Fin G.σ.length, (G.b_cone.getD ν.val 1) ^ 2 ≤ G.K_deg)
    {constPoly : List ℕ} (hc_len : constPoly.length ≤ m) (hc_lt : ∀ c ∈ constPoly, c < M₀)
    {basePairs : List (List ℕ × List ℕ × QuadFormData)}
    (hbp_len : basePairs.length = (univBasisQF G.dim).length)
    (hb_len : ∀ bp ∈ basePairs, bp.1.length ≤ m ∧ bp.2.1.length ≤ m)
    (hb_lt : ∀ bp ∈ basePairs, (∀ c ∈ bp.1, c < M₀) ∧ (∀ c ∈ bp.2.1, c < M₀))
    (hb_qf : ∀ bp ∈ basePairs, bp.2.2 ∈ univBasisQF G.dim)
    (τ : Fin G.σ.length → Bool) :
    ((encode (buildShiftedBases G.dim ((max (G.boundC M₀) 1) ^ 2 + 1) constPoly basePairs)).width : ℝ) ≤ overhead 120 n ∧
    ((encode (G.affIntervals (G.boundC M₀) τ)).width : ℝ) ≤ overhead 120 n := by
  have hn16 : 16 ≤ n := by omega
  have hn4 : 4 ≤ n := by omega
  have hsq30 : (30 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn
  have h2_ov : (2 : ℝ) ≤ overhead 1 n := two_le_overhead le_rfl (by omega)
  have hnsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by positivity)
  have h900 : (900 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq_le_n : √(n : ℝ) ≤ (n : ℝ) / 30 := by
    have hmul := mul_le_mul_of_nonneg_right hsq30 (Real.sqrt_nonneg (n : ℝ))
    linarith only [hmul, hnsq]
  obtain ⟨_, _, hJ0_ov, _, _⟩ :=
    sphereGroup_nodeCount_le_overhead (M₀ := M₀) hn16 G hk₀ hh₀ hσ hg_eq hA_eq hK_eq hJ hV_eq
  have hdim : (G.dim : ℝ) ≤ 120 * √(n : ℝ) := groupDim_le_overhead hn4 G hk₀ hh₀ hσ hg_eq
  have hiv_bound := sphereGroup_affInterval_len_le (M₀ := M₀) hn16 G hk₀ hh₀ hσ hg_eq hA_eq hK_eq hJ hV_eq hb_le τ
  have hY4_le := Y_pow_four_le_of_ge_900 hn
  have hcl_le_sqrt := clog_le_sqrt_of_ge_900 hn
  have huniv_entry : ∀ q ∈ univBasisQF G.dim,
      q.lin.length ≤ G.dim ∧ q.diagC2.length ≤ G.dim ∧ q.cross.length ≤ G.dim ∧
      (∀ r ∈ q.cross, r.length ≤ G.dim) ∧
      q.const.natAbs ≤ 1 ∧ (∀ x ∈ q.lin, x.natAbs ≤ 1) ∧ (∀ x ∈ q.diagC2, x.natAbs ≤ 1) ∧
      (∀ r ∈ q.cross, ∀ x ∈ r, x.natAbs ≤ 1) := by
    intro q hq_mem
    unfold univBasisQF at hq_mem
    simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hq_mem
    rcases hq_mem with ((rfl | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, ⟨j, rfl⟩⟩
    · refine ⟨by simp [quadConst], by simp [quadConst], by simp [quadConst], fun r hr => by simp [quadConst] at hr; simp [hr],
        by simp [quadConst], fun x hx => by simp [quadConst] at hx; simp [hx], fun x hx => by simp [quadConst] at hx; simp [hx],
        fun r hr x hx => by simp [quadConst] at hr; rcases hr with ⟨_, rfl⟩; simp at hx; simp [hx]⟩
    · refine ⟨by simp [basisLinQF], by simp [basisLinQF], by simp [basisLinQF], fun r hr => by simp [basisLinQF] at hr; simp [hr],
        by simp [basisLinQF], fun x hx => by simp [basisLinQF, List.mem_ofFn] at hx; obtain ⟨k, rfl⟩ := hx; split_ifs <;> decide,
        fun x hx => by simp [basisLinQF] at hx; simp [hx],
        fun r hr x hx => by simp [basisLinQF] at hr; rcases hr with ⟨_, rfl⟩; simp at hx; simp [hx]⟩
    · refine ⟨by simp [basisDiagC2QF], by simp [basisDiagC2QF], by simp [basisDiagC2QF], fun r hr => by simp [basisDiagC2QF] at hr; simp [hr],
        by simp [basisDiagC2QF], fun x hx => by simp [basisDiagC2QF] at hx; simp [hx],
        fun x hx => by simp [basisDiagC2QF, List.mem_ofFn] at hx; obtain ⟨k, rfl⟩ := hx; split_ifs <;> decide,
        fun r hr x hx => by simp [basisDiagC2QF] at hr; rcases hr with ⟨_, rfl⟩; simp at hx; simp [hx]⟩
    · refine ⟨by simp [basisCrossQF], by simp [basisCrossQF], by simp [basisCrossQF],
        fun r hr => by simp [basisCrossQF, List.mem_ofFn] at hr; obtain ⟨k, rfl⟩ := hr; simp,
        by simp [basisCrossQF], fun x hx => by simp [basisCrossQF] at hx; simp [hx], fun x hx => by simp [basisCrossQF] at hx; simp [hx],
        fun r hr x hx => by
          simp [basisCrossQF, List.mem_ofFn] at hr; obtain ⟨k, rfl⟩ := hr
          simp [List.mem_ofFn] at hx; obtain ⟨l, rfl⟩ := hx; split_ifs <;> decide⟩
  have hJ0_sz : (((max (G.boundC M₀) 1) ^ 2 + 2).size : ℝ) ≤ 855 * √(n : ℝ) := by
    have h1o : (2 : ℝ) ≤ overhead 852 n := h2_ov.trans (overhead_mono (by norm_num))
    have hL : (((max (G.boundC M₀) 1) ^ 2 + 3 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (852 * √(n : ℝ) + 1) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]; push_cast at hJ0_ov ⊢; unfold overhead at hJ0_ov h1o; linarith
    have hcl : ((max (G.boundC M₀) 1) ^ 2 + 2).size ≤ Nat.clog 2 ((max (G.boundC M₀) 1) ^ 2 + 3) := by
      apply Nat.size_le.mpr; have := Nat.le_pow_clog (by decide : 1 < 2) ((max (G.boundC M₀) 1) ^ 2 + 3); omega
    have hceil : Nat.clog 2 ((max (G.boundC M₀) 1) ^ 2 + 3) ≤ Nat.ceil (852 * √(n : ℝ) + 1) := by
      apply Nat.clog_le_of_le_pow
      have : (((max (G.boundC M₀) 1) ^ 2 + 3 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil (852 * √(n : ℝ) + 1) : ℕ) := by
        rw [← Real.rpow_natCast]
        exact hL.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _))
      exact_mod_cast this
    have h1 : (((max (G.boundC M₀) 1) ^ 2 + 2).size : ℝ) ≤ (Nat.ceil (852 * √(n : ℝ) + 1) : ℝ) := by
      exact_mod_cast hcl.trans hceil
    have h2 := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 852 * √(n : ℝ) + 1 by positivity)
    linarith
  have hbases_w : ((encode (buildShiftedBases G.dim ((max (G.boundC M₀) 1) ^ 2 + 1) constPoly basePairs)).width : ℝ) ≤ overhead 120 n := by
    set J₀ := (max (G.boundC M₀) 1) ^ 2 + 1
    have hbt_w : ∀ bt ∈ buildShiftedBases G.dim J₀ constPoly basePairs, ((encode bt).width : ℝ) ≤ overhead 100 n := by
      intro bt hbt
      have hbt_enc : (encode bt).width = (encode bt.poly).width + (encode bt.exp).width + 1 := rfl
      have hpoly_bt : ((encode bt.poly).width : ℝ) ≤ overhead 62 n := by
        unfold buildShiftedBases at hbt
        simp only [List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at hbt
        rcases hbt with rfl | ⟨bp, hbp, rfl | rfl⟩
        · exact width_encode_poly_le hn hm_le_n hM0_size_ov constPoly hc_len hc_lt
        · exact width_encode_poly_le hn hm_le_n hM0_size_ov bp.1 (hb_len bp hbp).1 (hb_lt bp hbp).1
        · exact width_encode_poly_le hn hm_le_n hM0_size_ov bp.2.1 (hb_len bp hbp).2 (hb_lt bp hbp).2
      have hexp_bt : (encode bt.exp).width ≤ (G.dim + 2) ^ 2 * ((J₀ + 1).size + 8) + 20 := by
        unfold buildShiftedBases at hbt
        simp only [List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at hbt
        rcases hbt with rfl | ⟨bp, hbp, rfl | rfl⟩
        · refine width_encode_quadForm_le G.dim (J₀ + 1).size _ (by simp [quadConst]) (by simp [quadConst]) (by simp [quadConst])
            (fun r hr => by simp [quadConst] at hr; simp [hr])
            (by simp [quadConst]; exact Nat.size_pos.mpr (by omega)) (fun x hx => by simp [quadConst] at hx; simp [hx])
            (fun x hx => by simp [quadConst] at hx; simp [hx])
            (fun r hr x hx => by simp [quadConst] at hr; rcases hr with ⟨_, rfl⟩; simp at hx; simp [hx])
        · obtain ⟨_, _, _, _, hcb, hlb, hdb, hcrb⟩ := huniv_entry bp.2.2 (hb_qf bp hbp)
          refine width_encode_quadForm_le G.dim (J₀ + 1).size _ (by simp [quadAdd]) (by simp [quadAdd]) (by simp [quadAdd])
            (fun r hr => by simp [quadAdd, List.mem_ofFn] at hr; obtain ⟨_, rfl⟩ := hr; simp)
            (by
              change (bp.2.2.const + (J₀ : ℤ)).natAbs.size ≤ (J₀ + 1).size
              exact Nat.size_le_size (by have := Int.natAbs_add_le bp.2.2.const (J₀ : ℤ); simp at this; omega))
            (fun x hx => by
              simp only [quadAdd, quadConst, List.mem_ofFn] at hx; obtain ⟨i, rfl⟩ := hx
              have hget : (List.replicate G.dim (0 : ℤ)).getD i.val 0 = 0 := by simp [List.getD_eq_getElem?_getD, i.isLt]
              rw [hget, add_zero]
              by_cases hi : i.val < bp.2.2.lin.length
              · rw [List.getD_eq_getElem _ _ hi]; exact Nat.size_le_size (le_trans (hlb _ (List.getElem_mem hi)) (by omega))
              · rw [List.getD_eq_default _ _ (Nat.not_lt.mp hi)]; simp)
            (fun x hx => by
              simp only [quadAdd, quadConst, List.mem_ofFn] at hx; obtain ⟨i, rfl⟩ := hx
              have hget : (List.replicate G.dim (0 : ℤ)).getD i.val 0 = 0 := by simp [List.getD_eq_getElem?_getD, i.isLt]
              rw [hget, add_zero]
              by_cases hi : i.val < bp.2.2.diagC2.length
              · rw [List.getD_eq_getElem _ _ hi]; exact Nat.size_le_size (le_trans (hdb _ (List.getElem_mem hi)) (by omega))
              · rw [List.getD_eq_default _ _ (Nat.not_lt.mp hi)]; simp)
            (fun r hr x hx => by
              simp only [quadAdd, quadConst, List.mem_ofFn] at hr; obtain ⟨i, rfl⟩ := hr
              simp only [List.mem_ofFn] at hx; obtain ⟨j, rfl⟩ := hx
              have hget : ((List.replicate G.dim (List.replicate G.dim (0 : ℤ))).getD i.val []).getD j.val 0 = 0 := by
                simp [List.getD_eq_getElem?_getD, i.isLt, j.isLt]
              rw [hget, add_zero]
              by_cases hi : i.val < bp.2.2.cross.length
              · rw [List.getD_eq_getElem _ _ hi]
                by_cases hj : j.val < (bp.2.2.cross[i.val]'hi).length
                · rw [List.getD_eq_getElem _ _ hj]
                  exact Nat.size_le_size (le_trans (hcrb _ (List.getElem_mem hi) _ (List.getElem_mem hj)) (by omega))
                · rw [List.getD_eq_default _ _ (Nat.not_lt.mp hj)]; simp
              · rw [List.getD_eq_default _ _ (Nat.not_lt.mp hi)]; simp)
        · refine width_encode_quadForm_le G.dim (J₀ + 1).size _ (by simp [quadConst]) (by simp [quadConst]) (by simp [quadConst])
            (fun r hr => by simp [quadConst] at hr; simp [hr])
            (by simpa [quadConst] using Nat.size_le_size (show J₀ ≤ J₀ + 1 by omega))
            (fun x hx => by simp [quadConst] at hx; simp [hx])
            (fun x hx => by simp [quadConst] at hx; simp [hx])
            (fun r hr x hx => by simp [quadConst] at hr; rcases hr with ⟨_, rfl⟩; simp at hx; simp [hx])
      have hexp_ov : ((encode bt.exp).width : ℝ) ≤ overhead 62 n := by
        have h1 : ((encode bt.exp).width : ℝ) ≤ ((G.dim : ℝ) + 2) ^ 2 * (((J₀ + 1).size : ℝ) + 8) + 20 := by
          exact_mod_cast hexp_bt
        have hd2 : (G.dim : ℝ) + 2 ≤ 121 * √(n : ℝ) := by linarith
        have hd2_sq : ((G.dim : ℝ) + 2) ^ 2 ≤ 15000 * (n : ℝ) := by
          have h2 := pow_le_pow_left₀ (by positivity) hd2 2
          have h3 : (121 * √(n : ℝ)) ^ 2 = 14641 * (n : ℝ) := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
          linarith only [h2, h3, h900]
        have hj_sz : ((J₀ + 1).size : ℝ) + 8 ≤ 856 * √(n : ℝ) := by linarith only [hJ0_sz, hsq30]
        have hmul := mul_le_mul hd2_sq hj_sz (by positivity) (by positivity)
        have hpoly_n : ((encode bt.exp).width : ℝ) ≤ 1.3e7 * (n : ℝ) ^ 2 := by
          have hsq1 := mul_le_mul_of_nonneg_left hsq_le_n (show (0:ℝ) ≤ 15000 * (n : ℝ) * 856 by positivity)
          have hmul_eq : 15000 * (n : ℝ) * (856 * √(n : ℝ)) = 15000 * (n : ℝ) * 856 * √(n : ℝ) := by ring
          have hsq_eq : 15000 * (n : ℝ) * 856 * ((n : ℝ) / 30) = 428000 * (n : ℝ) ^ 2 := by ring
          have hn2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by linarith only [h900])
          linarith only [h1, hmul, hsq1, hmul_eq, hsq_eq, hn2_ge1]
        have hn2_ov : (n : ℝ) ^ 2 ≤ overhead 8 n := by
          calc (n : ℝ) ^ 2 ≤ (overhead 4 n) ^ 2 := pow_le_pow_left₀ (by positivity) (nat_le_overhead_four (by omega)) 2
            _ = overhead 8 n := by rw [overhead_pow]; norm_num
        have h13m : (1.3e7 : ℝ) ≤ overhead 2 n := by
          have : (1.3e7 : ℝ) ≤ (2 : ℝ) ^ (24 : ℝ) := by norm_num
          exact this.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
        exact hpoly_n.trans (((mul_le_mul h13m hn2_ov (by positivity) (overhead_pos _ _).le).trans_eq
          (overhead_mul 2 8 n)).trans (overhead_mono (by norm_num)))
      have h1o : (1 : ℝ) ≤ overhead 62 n := one_le_overhead (by norm_num)
      have h3o : (3 : ℝ) ≤ overhead 2 n := by
        have := pow_le_pow_left₀ (by norm_num) h2_ov 2; rw [overhead_pow] at this; norm_num at this; linarith
      rw [hbt_enc]; push_cast
      calc ((encode bt.poly).width : ℝ) + ((encode bt.exp).width : ℝ) + 1
          ≤ 3 * overhead 62 n := by linarith
        _ ≤ overhead 2 n * overhead 62 n := mul_le_mul_of_nonneg_right h3o (overhead_pos _ _).le
        _ = overhead 64 n := by rw [overhead_mul]; norm_num
        _ ≤ overhead 100 n := overhead_mono (by norm_num)
    have hlen_bases : ((buildShiftedBases G.dim J₀ constPoly basePairs).length : ℝ) ≤ 30001 * (n : ℝ) := by
      have hl : (buildShiftedBases G.dim J₀ constPoly basePairs).length = 1 + 2 * basePairs.length := by
        unfold buildShiftedBases; simp [List.length_flatMap]; omega
      rw [hl, hbp_len]
      have h1 := univBasisQF_length_le G.dim
      have hdim_sq : (G.dim : ℝ) ^ 2 ≤ 14400 * (n : ℝ) := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg _) hdim 2
        rw [mul_pow, Real.sq_sqrt (by positivity)] at this; linarith
      have : ((univBasisQF G.dim).length : ℝ) ≤ 15000 * (n : ℝ) := by
        have h1' : ((univBasisQF G.dim).length : ℝ) ≤ 1 + 2 * (G.dim : ℝ) + (G.dim : ℝ) ^ 2 := by
          have : (univBasisQF G.dim).length ≤ 1 + 2 * G.dim + G.dim ^ 2 := by simpa [sq] using h1
          exact_mod_cast this
        linarith only [h1', hdim, hsq_le_n, hdim_sq, h900]
      push_cast; linarith
    have hb_sum := width_encode_list_real (buildShiftedBases G.dim J₀ constPoly basePairs) hbt_w
    have h30k : (30001 : ℝ) * (n : ℝ) ≤ overhead 10 n := by
      have h1 : (30001 : ℝ) ≤ overhead 2 n := by
        have : (30001 : ℝ) ≤ (2 : ℝ) ^ (15 : ℝ) := by norm_num
        exact this.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
      exact ((mul_le_mul h1 (nat_le_overhead_four (by omega)) (by positivity) (overhead_pos _ _).le).trans_eq
        (overhead_mul 2 4 n)).trans (overhead_mono (by norm_num))
    have h1o : (1 : ℝ) ≤ overhead 100 n := one_le_overhead (by norm_num)
    have h1_111 : (1 : ℝ) ≤ overhead 111 n := one_le_overhead (by norm_num)
    calc ((encode (buildShiftedBases G.dim J₀ constPoly basePairs)).width : ℝ)
        ≤ overhead 10 n * (2 * overhead 100 n) + 1 := by
          have := mul_le_mul (hlen_bases.trans h30k) (show overhead 100 n + 1 ≤ 2 * overhead 100 n by linarith)
            (by positivity) (overhead_pos _ _).le
          linarith
      _ ≤ overhead 10 n * (overhead 1 n * overhead 100 n) + 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2_ov (overhead_pos _ _).le) (overhead_pos _ _).le) le_rfl
      _ = overhead 111 n + 1 := by rw [← mul_assoc, overhead_mul, overhead_mul]; norm_num
      _ ≤ 2 * overhead 111 n := by linarith
      _ ≤ overhead 1 n * overhead 111 n := mul_le_mul_of_nonneg_right h2_ov (overhead_pos _ _).le
      _ = overhead 112 n := by rw [overhead_mul]; norm_num
      _ ≤ overhead 120 n := overhead_mono (by norm_num)
  have haff_w : ((encode (G.affIntervals (G.boundC M₀) τ)).width : ℝ) ≤ overhead 120 n := by
    have hiv_w : ∀ iv ∈ G.affIntervals (G.boundC M₀) τ, ((encode iv).width : ℝ) ≤ overhead 60 n := by
      intro iv hiv
      have hiv_len := hiv_bound iv hiv
      have hiv_sz : (iv.len.size : ℝ) ≤ 1020 * (n : ℝ) := by
        have h1 : (iv.len : ℝ) < (2 : ℝ) ^ (1020 * n) := by
          have hrt_n : √(Nat.clog 2 n : ℝ) ≤ √(n : ℝ) := Real.sqrt_le_sqrt (hcl_le_sqrt.trans (by linarith only [hsq_le_n, h900]))
          have hmul : √(n : ℝ) * √(Nat.clog 2 n : ℝ) ≤ (n : ℝ) := by
            calc √(n : ℝ) * √(Nat.clog 2 n : ℝ) ≤ √(n : ℝ) * √(n : ℝ) := mul_le_mul_of_nonneg_left hrt_n (Real.sqrt_nonneg _)
              _ = (n : ℝ) := hnsq
          have hprod := hiv_len.trans (mul_le_mul_of_nonneg_left hY4_le (overhead_pos _ _).le)
          calc (iv.len : ℝ) ≤ (2 : ℝ) ^ (1000 * √(n : ℝ)) * (2 : ℝ) ^ (10 * √(n : ℝ) * √(Nat.clog 2 n : ℝ)) := hprod
            _ = (2 : ℝ) ^ (1000 * √(n : ℝ) + 10 * √(n : ℝ) * √(Nat.clog 2 n : ℝ)) := by rw [← Real.rpow_add (by norm_num)]
            _ < (2 : ℝ) ^ ((1020 * n : ℕ) : ℝ) := by
                apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num); push_cast; linarith only [hsq_le_n, hmul, h900]
            _ = (2 : ℝ) ^ (1020 * n) := Real.rpow_natCast _ _
        exact_mod_cast Nat.size_le.mpr (by exact_mod_cast h1)
      have hiv_struct : iv.lo = 0 ∧ iv.coeffs.length = G.dim ∧
          iv.const.natAbs ≤ iv.len ∧ ∀ x ∈ iv.coeffs, x.natAbs ≤ iv.len := by
        unfold GroupSpec.affIntervals at hiv
        rw [List.mem_ofFn] at hiv
        obtain ⟨ν, rfl⟩ := hiv
        have hC1 : 1 ≤ G.boundC M₀ := by unfold GroupSpec.boundC; omega
        have haff_form_ok : ∀ a : AffForm, a.coeffs.length = G.dim →
            let iv0 : AffIntervalData := ⟨a.const, a.coeffs, 0, affAbsBound G.dim (G.boundC M₀) a⟩
            iv0.lo = 0 ∧ iv0.coeffs.length = G.dim ∧
            iv0.const.natAbs ≤ iv0.len ∧ ∀ x ∈ iv0.coeffs, x.natAbs ≤ iv0.len := by
          intro a ha_len
          dsimp only
          refine ⟨rfl, ha_len, by unfold affAbsBound; omega, fun x hx => ?_⟩
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
          have hi' : i < G.dim := by omega
          have hmem_range : (a.coeffs.getD i 0).natAbs ∈ (List.range G.dim).map fun j => (a.coeffs.getD j 0).natAbs :=
            List.mem_map.mpr ⟨i, List.mem_range.mpr hi', rfl⟩
          have hle_sum := List.le_sum_of_mem hmem_range
          have hget : a.coeffs.getD i 0 = a.coeffs[i]'hi := List.getD_eq_getElem _ _ hi
          rw [hget] at hle_sum
          unfold affAbsBound
          have hmul : (a.coeffs[i]'hi).natAbs ≤ G.boundC M₀ * ((List.range G.dim).map fun j => (a.coeffs.getD j 0).natAbs).sum :=
            hle_sum.trans (Nat.le_mul_of_pos_left _ hC1)
          omega
        unfold GroupSpec.coneAffInterval
        apply haff_form_ok
        cases hsc : G.σ[ν.val]? with
        | none => simp [affConst]
        | some sc =>
          cases sc with
          | front => simp [affSub]
          | middle j => simp [affSub]
          | back => cases τ ν <;> simp [affSub]
      obtain ⟨hlo0, hclen, hc_le, hcs_le⟩ := hiv_struct
      have hw_c : (encode iv.const).width ≤ iv.len.size + 5 := (width_encode_int_le iv.const).trans (by have := Nat.size_le_size hc_le; omega)
      have hw_cs : (encode iv.coeffs).width ≤ G.dim * (iv.len.size + 6) + 1 :=
        (width_encode_list_le iv.coeffs (w := iv.len.size + 5) (fun x hx =>
          (width_encode_int_le x).trans (by have := Nat.size_le_size (hcs_le x hx); omega))).trans (by rw [hclen])
      have hw_lo : (encode iv.lo).width ≤ 5 := by rw [hlo0]; exact (width_encode_int_le 0).trans (by simp)
      have hw_ln : (encode iv.len).width = iv.len.size + 1 := width_encode_nat _
      have hiv_enc : (encode iv).width = ((encode iv.const).width + (encode iv.coeffs).width + 1) +
          ((encode iv.lo).width + (encode iv.len).width + 1) + 1 := rfl
      have htot_nat : (encode iv).width ≤ (G.dim + 2) * (iv.len.size + 6) + 15 := by
        have hexp : (G.dim + 2) * (iv.len.size + 6) = G.dim * (iv.len.size + 6) + 2 * (iv.len.size + 6) := by ring
        omega
      have htot_r : ((encode iv).width : ℝ) ≤ ((G.dim : ℝ) + 2) * ((iv.len.size : ℝ) + 6) + 15 := by exact_mod_cast htot_nat
      have hpoly : ((encode iv).width : ℝ) ≤ 130000 * (n : ℝ) ^ 2 := by
        have hd2 : (G.dim : ℝ) + 2 ≤ 121 * √(n : ℝ) := by linarith only [hdim, hsq30]
        have hsz2 : (iv.len.size : ℝ) + 6 ≤ 1021 * (n : ℝ) := by linarith only [hiv_sz, h900]
        have hmul := mul_le_mul hd2 hsz2 (by positivity) (by positivity)
        have hsq1 := mul_le_mul_of_nonneg_right hsq_le_n (show (0:ℝ) ≤ 121 * 1021 * (n : ℝ) by positivity)
        have h1 : 121 * √(n : ℝ) * (1021 * (n : ℝ)) = √(n : ℝ) * (121 * 1021 * (n : ℝ)) := by ring
        have h2 : (n : ℝ) / 30 * (121 * 1021 * (n : ℝ)) = (121 * 1021 / 30) * (n : ℝ) ^ 2 := by ring
        have hn2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by linarith only [h900])
        linarith only [htot_r, hmul, hsq1, h1, h2, hn2_ge1]
      have hn2_ov : (n : ℝ) ^ 2 ≤ overhead 8 n := by
        calc (n : ℝ) ^ 2 ≤ (overhead 4 n) ^ 2 := pow_le_pow_left₀ (by positivity) (nat_le_overhead_four (by omega)) 2
          _ = overhead 8 n := by rw [overhead_pow]; norm_num
      have h130k : (130000 : ℝ) ≤ overhead 2 n := by
        have : (130000 : ℝ) ≤ (2 : ℝ) ^ (18 : ℝ) := by norm_num
        exact this.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
      exact hpoly.trans (((mul_le_mul h130k hn2_ov (by positivity) (overhead_pos _ _).le).trans_eq
        (overhead_mul 2 8 n)).trans (overhead_mono (by norm_num)))
    have hsum := width_encode_list_real (G.affIntervals (G.boundC M₀) τ) hiv_w
    have haff_len_le : (G.affIntervals (G.boundC M₀) τ).length ≤ SqrtTwelveRate.d n := by
      unfold GroupSpec.affIntervals; simpa using hσ
    have hd_le_n : (SqrtTwelveRate.d n : ℝ) ≤ 4 * √(n : ℝ) := d_le_four_sqrt hn4
    have hd' : ((G.affIntervals (G.boundC M₀) τ).length : ℝ) ≤ overhead 4 n :=
      ((by exact_mod_cast haff_len_le : _ ≤ (SqrtTwelveRate.d n : ℝ)).trans hd_le_n).trans
        (by have h4 : (4 : ℝ) ≤ overhead 2 n := by
              have := pow_le_pow_left₀ (by norm_num) h2_ov 2; rw [overhead_pow] at this; norm_num at this; exact this
            exact (mul_le_mul h4 (sqrt_le_overhead_two hn4) (Real.sqrt_nonneg _) (overhead_pos _ _).le).trans_eq
              (by rw [overhead_mul]; norm_num))
    have h1o : (1 : ℝ) ≤ overhead 60 n := one_le_overhead (by norm_num)
    have h1_65 : (1 : ℝ) ≤ overhead 65 n := one_le_overhead (by norm_num)
    calc ((encode (G.affIntervals (G.boundC M₀) τ)).width : ℝ)
        ≤ overhead 4 n * (2 * overhead 60 n) + 1 := by
          have := mul_le_mul hd' (show overhead 60 n + 1 ≤ 2 * overhead 60 n by linarith) (by positivity) (overhead_pos _ _).le
          linarith
      _ ≤ overhead 4 n * (overhead 1 n * overhead 60 n) + 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2_ov (overhead_pos _ _).le) (overhead_pos _ _).le) le_rfl
      _ = overhead 65 n + 1 := by rw [← mul_assoc, overhead_mul, overhead_mul]; norm_num
      _ ≤ 2 * overhead 65 n := by linarith
      _ ≤ overhead 1 n * overhead 65 n := mul_le_mul_of_nonneg_right h2_ov (overhead_pos _ _).le
      _ = overhead 66 n := by rw [overhead_mul]; norm_num
      _ ≤ overhead 120 n := overhead_mono (by norm_num)
  exact ⟨hbases_w, haff_w⟩

/-! ## Part 3: Widths of `signAff` and `quadTables` -/

set_option maxHeartbeats 1200000 in
private lemma innerCall_width_sign_qt
    {n M₀ : ℕ} (hn : 900 ≤ n) (hM0_pos : 1 ≤ M₀)
    (hM0_size_ov : ((max M₀ 1).size : ℝ) ≤ overhead 56 n)
    (G : GroupSpec)
    (hk₀ : G.k₀ ≤ SqrtTwelveRate.a n)
    (hh₀ : G.h₀ ≤ 4 * SqrtTwelveRate.d n)
    (hσ : G.σ.length ≤ SqrtTwelveRate.d n)
    (hg_eq : G.g = SqrtTwelveRate.g n)
    (hA_eq : G.A = SqrtTwelveRate.A n)
    (hK_eq : G.K_deg = outerKDeg n)
    (hJ : G.J_sh ≤ SqrtTwelveRate.a n * (SqrtTwelveRate.B n) ^ 2)
    (hV_eq : G.V_top = outerVTop n)
    (τ : Fin G.σ.length → Bool) :
    ((encode (G.signAff τ).const).width : ℝ) + ((encode (G.signAff τ).coeffs).width : ℝ) ≤ overhead 120 n ∧
    ((encode (G.quadTables M₀)).width : ℝ) ≤ overhead 910 n := by
  have hn16 : 16 ≤ n := by omega
  have hn4 : 4 ≤ n := by omega
  have hn1 : 1 < n := by omega
  have hsq30 : (30 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn
  have h2_ov : (2 : ℝ) ≤ overhead 1 n := two_le_overhead le_rfl (by omega)
  have hnsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by positivity)
  have h900 : (900 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq_le_n : √(n : ℝ) ≤ (n : ℝ) / 30 := by
    have hmul := mul_le_mul_of_nonneg_right hsq30 (Real.sqrt_nonneg (n : ℝ))
    linarith only [hmul, hnsq]
  have hg1 : 1 ≤ G.g := by
    rw [hg_eq]; unfold SqrtTwelveRate.g
    have ha1 := a_ge_one hn1; have hd1 := tuning.dim_pos hn1
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨hmaxC, _, _, _, _⟩ :=
    sphereGroup_nodeCount_le_overhead (M₀ := M₀) hn16 G hk₀ hh₀ hσ hg_eq hA_eq hK_eq hJ hV_eq
  have hdim : (G.dim : ℝ) ≤ 120 * √(n : ℝ) := groupDim_le_overhead hn4 G hk₀ hh₀ hσ hg_eq
  have hd_le_n : (SqrtTwelveRate.d n : ℝ) ≤ 4 * √(n : ℝ) := d_le_four_sqrt hn4
  have hY4_le := Y_pow_four_le_of_ge_900 hn
  have hcl_le_sqrt := clog_le_sqrt_of_ge_900 hn
  have hsign_w : ((encode (G.signAff τ).const).width : ℝ) + ((encode (G.signAff τ).coeffs).width : ℝ) ≤ overhead 120 n := by
    set sgn := G.signAff τ
    have hsgn_len : sgn.coeffs.length = G.dim := by
      dsimp only [sgn]; unfold GroupSpec.signAff
      have hfold1 : ∀ (l : List ℕ) (init : AffForm), init.coeffs.length = G.dim →
          (l.foldl (fun acc μ => affAdd G.dim acc (G.coordAff μ)) init).coeffs.length = G.dim := by
        intro l; induction l with
        | nil => intro _ hi; exact hi
        | cons _ _ ih => intro _ _; exact ih _ (by simp [affAdd])
      have hfold2 : ∀ (l : List (Fin G.σ.length)) (init : AffForm), init.coeffs.length = G.dim →
          (l.foldl (fun acc ν =>
            let (lA, nuA, _) := G.coneTripleAff ν.val
            let extra := if τ ν then affConst G.dim 1 else affZero G.dim
            affAdd G.dim acc (affAdd G.dim (affAdd G.dim lA nuA) extra)) init).coeffs.length = G.dim := by
        intro l; induction l with
        | nil => intro _ hi; exact hi
        | cons _ _ ih => intro _ _; exact ih _ (by simp [affAdd])
      exact hfold2 _ _ (hfold1 _ _ (by simp [affZero]))
    obtain ⟨z, hz, hz_eq⟩ := affAbsBound_eq_evalZ_max G.dim 1 sgn
    have hA_even : Even G.A := by
      rw [hA_eq]; unfold SqrtTwelveRate.A
      have hB5 := B_ge_five hn1
      have hk1 : SqrtTwelveRate.k n ≠ 0 := by
        intro h0; unfold SqrtTwelveRate.B SqrtTwelveRate.A at hB5; rw [h0] at hB5; norm_num at hB5
      exact Even.pow_of_ne_zero even_two hk1
    have hY_eq : (G.B : ℝ) ^ G.g = (SqrtTwelveRate.Y n : ℝ) := by
      unfold GroupSpec.B SqrtTwelveRate.Y SqrtTwelveRate.B; rw [hA_eq, hg_eq]; push_cast; rfl
    have hY1 : (1 : ℝ) ≤ (SqrtTwelveRate.Y n : ℝ) := by
      exact_mod_cast Nat.one_le_pow _ _ (by have := B_ge_five hn1; omega)
    have hcoord_z : ∀ c (hc : c < G.numCoords), |(G.coordAff c).evalZ G.dim z| ≤ (2 : ℤ) ^ (50 * n) := by
      intro c hc
      have hbd := coordAff_abs_le G hc hz
      have hL_le : (G.coords[c]'hc).levels ≤ 2 * G.g := by
        have hmem : G.coords[c]'hc ∈ List.replicate G.h₀ (⟨G.g, false⟩ : CoordInfo) ++ G.σ.flatMap (coneCoords G.g) :=
          List.getElem_mem hc
        simp only [List.mem_append, List.mem_replicate, List.mem_flatMap] at hmem
        rcases hmem with ⟨_, h⟩ | ⟨sc, _, hsc⟩
        · rw [h]; dsimp only; omega
        · cases sc with
          | front =>
            simp [coneCoords] at hsc
            rcases hsc with h | h
            · rw [h]; dsimp only; omega
            · rw [h]
          | middle j =>
            simp [coneCoords] at hsc; have := j.isLt
            rcases hsc with h | h | h <;> (rw [h]; dsimp only; omega)
          | back =>
            simp [coneCoords] at hsc
            rw [hsc]; dsimp only; omega
      have hBpow : ((G.B : ℤ) ^ (G.coords[c]'hc).levels : ℝ) ≤ (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
        have h1 : (G.B : ℝ) ^ (G.coords[c]'hc).levels ≤ (G.B : ℝ) ^ (2 * G.g) :=
          pow_le_pow_right₀ (by unfold GroupSpec.B; exact_mod_cast (by omega : 1 ≤ G.A ^ 2 + 1)) hL_le
        rw [mul_comm, pow_mul, hY_eq] at h1; simpa using h1
      have hY2_le : (SqrtTwelveRate.Y n : ℝ) ^ 2 ≤ (SqrtTwelveRate.Y n : ℝ) ^ 4 := by
        have hY2_ge : (1 : ℝ) ≤ (SqrtTwelveRate.Y n : ℝ) ^ 2 := one_le_pow₀ hY1
        have := le_mul_of_one_le_right (sq_nonneg (SqrtTwelveRate.Y n : ℝ)) hY2_ge
        linarith only [this]
      have hrt_n : √(Nat.clog 2 n : ℝ) ≤ √(n : ℝ) := Real.sqrt_le_sqrt (hcl_le_sqrt.trans (by linarith only [hsq_le_n, h900]))
      have hmul_rt : √(n : ℝ) * √(Nat.clog 2 n : ℝ) ≤ (n : ℝ) := by
        calc √(n : ℝ) * √(Nat.clog 2 n : ℝ) ≤ √(n : ℝ) * √(n : ℝ) := mul_le_mul_of_nonneg_left hrt_n (Real.sqrt_nonneg _)
          _ = (n : ℝ) := hnsq
      have hY4_n : (SqrtTwelveRate.Y n : ℝ) ^ 4 ≤ (2 : ℝ) ^ (10 * n) := by
        calc (SqrtTwelveRate.Y n : ℝ) ^ 4
            ≤ (2 : ℝ) ^ ((10 * n : ℕ) : ℝ) :=
              hY4_le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith only [hmul_rt]))
          _ = (2 : ℝ) ^ (10 * n) := Real.rpow_natCast _ _
      have hg_le_n : (G.g : ℝ) ≤ 3 * √(n : ℝ) := by
        rw [hg_eq]
        have ha := a_le_two_sqrt hn1
        have hd1 : (1 : ℝ) ≤ (SqrtTwelveRate.d n : ℝ) := by exact_mod_cast tuning.dim_pos hn1
        have hlt : (SqrtTwelveRate.g n : ℝ) < (SqrtTwelveRate.a n : ℝ) / (SqrtTwelveRate.d n : ℝ) + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have hdiv := div_le_self (Nat.cast_nonneg (α := ℝ) (SqrtTwelveRate.a n)) hd1
        linarith only [ha, hlt, hdiv, hsq30]
      have hA_le : (G.A : ℝ) ≤ overhead 3 n := by
        rw [hA_eq]
        have hAB : SqrtTwelveRate.A n ≤ SqrtTwelveRate.B n := by
          unfold SqrtTwelveRate.B
          exact (Nat.le_self_pow (by decide) _).trans (Nat.le_succ _)
        exact (by exact_mod_cast hAB : (SqrtTwelveRate.A n : ℝ) ≤ (SqrtTwelveRate.B n : ℝ)).trans (B_le_overhead_three hn4)
      have hbd_r : (|(G.coordAff c).evalZ G.dim z| : ℝ) ≤ (2 : ℝ) ^ (50 * n) := by
        have h1 : (|(G.coordAff c).evalZ G.dim z| : ℝ) ≤
            ((G.g + 2 : ℕ) : ℝ) * ((G.A + 2 : ℕ) : ℝ) * ((1 + 2 : ℕ) : ℝ) * ((2 * G.g + 3 : ℕ) : ℝ) *
              (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
          have h0 : (|(G.coordAff c).evalZ G.dim z| : ℝ) ≤
              (((G.g : ℤ) + 2) * ((G.A : ℤ) + 2) * ((1 : ℤ) + 2) * (2 * (G.g : ℤ) + 3) * (G.B : ℤ) ^ (G.coords[c]'hc).levels : ℝ) := by
            exact_mod_cast hbd
          have h0' : (|(G.coordAff c).evalZ G.dim z| : ℝ) ≤
              ((G.g + 2 : ℕ) : ℝ) * ((G.A + 2 : ℕ) : ℝ) * ((1 + 2 : ℕ) : ℝ) * ((2 * G.g + 3 : ℕ) : ℝ) *
                ((G.B : ℤ) ^ (G.coords[c]'hc).levels : ℝ) := by
            push_cast at h0 ⊢; linarith only [h0]
          exact h0'.trans (mul_le_mul_of_nonneg_left hBpow (by positivity))
        have hpref : ((G.g + 2 : ℕ) : ℝ) * ((G.A + 2 : ℕ) : ℝ) * ((1 + 2 : ℕ) : ℝ) * ((2 * G.g + 3 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (40 * n) := by
          have h1o : (2 : ℝ) ≤ overhead 3 n := h2_ov.trans (overhead_mono (by norm_num))
          have hA2 : ((G.A + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (5 * √(n : ℝ)) := by
            push_cast
            calc (G.A : ℝ) + 2 ≤ 2 * overhead 3 n := by linarith
              _ ≤ overhead 1 n * overhead 3 n := mul_le_mul_of_nonneg_right h2_ov (overhead_pos _ _).le
              _ = overhead 4 n := by rw [overhead_mul]; norm_num
              _ ≤ overhead 5 n := overhead_mono (by norm_num)
          have hg_fac : ((G.g + 2 : ℕ) : ℝ) * 3 * ((2 * G.g + 3 : ℕ) : ℝ) ≤ 100 * (n : ℝ) := by
            push_cast
            have h1' : (G.g : ℝ) + 2 ≤ 4 * √(n : ℝ) := by linarith
            have h2' : 2 * (G.g : ℝ) + 3 ≤ 7 * √(n : ℝ) := by linarith
            have := mul_le_mul h1' h2' (by positivity) (by positivity)
            have : 4 * √(n : ℝ) * (7 * √(n : ℝ)) = 28 * (n : ℝ) := by linear_combination 28 * hnsq
            linarith
          have h100n : 100 * (n : ℝ) ≤ (2 : ℝ) ^ (6 * √(n : ℝ)) := by
            have h100 : (100 : ℝ) ≤ overhead 2 n := by
              have : (100 : ℝ) ≤ (2 : ℝ) ^ (7 : ℝ) := by norm_num
              exact this.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
            exact (mul_le_mul h100 (nat_le_overhead_four (by omega)) (by positivity) (overhead_pos _ _).le).trans_eq
              (by rw [overhead_mul]; norm_num; rfl)
          have hprod := mul_le_mul hg_fac hA2 (by positivity) (by positivity)
          have hcomb : 100 * (n : ℝ) * (2 : ℝ) ^ (5 * √(n : ℝ)) ≤ (2 : ℝ) ^ (11 * √(n : ℝ)) := by
            calc _ ≤ (2 : ℝ) ^ (6 * √(n : ℝ)) * (2 : ℝ) ^ (5 * √(n : ℝ)) := mul_le_mul_of_nonneg_right h100n (by positivity)
              _ = (2 : ℝ) ^ (11 * √(n : ℝ)) := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring
          have hle40 : (2 : ℝ) ^ (11 * √(n : ℝ)) ≤ (2 : ℝ) ^ (40 * n) := by
            calc (2 : ℝ) ^ (11 * √(n : ℝ)) ≤ (2 : ℝ) ^ ((40 * n : ℕ) : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith only [hsq_le_n, h900])
              _ = (2 : ℝ) ^ (40 * n) := Real.rpow_natCast _ _
          have hrw : ((G.g + 2 : ℕ) : ℝ) * ((G.A + 2 : ℕ) : ℝ) * ((1 + 2 : ℕ) : ℝ) * ((2 * G.g + 3 : ℕ) : ℝ) =
              (((G.g + 2 : ℕ) : ℝ) * 3 * ((2 * G.g + 3 : ℕ) : ℝ)) * ((G.A + 2 : ℕ) : ℝ) := by push_cast; ring
          rw [hrw]; linarith
        calc (|(G.coordAff c).evalZ G.dim z| : ℝ)
            ≤ (2 : ℝ) ^ (40 * n) * (2 : ℝ) ^ (10 * n) :=
              h1.trans (mul_le_mul hpref (hY2_le.trans hY4_n) (sq_nonneg _) (by positivity))
          _ = (2 : ℝ) ^ (50 * n) := by rw [← pow_add]; congr 1; omega
      exact_mod_cast hbd_r
    have hsgn_z : |sgn.evalZ G.dim z| ≤ ((G.h₀ + 3 * G.σ.length : ℕ) : ℤ) * ((2 : ℤ) ^ (50 * n) + 2) := by
      dsimp only [sgn]; unfold GroupSpec.signAff
      have hfold_ord : ∀ m (hm : m ≤ G.h₀) (init : AffForm),
          |((List.range m).foldl (fun acc μ => affAdd G.dim acc (G.coordAff μ)) init).evalZ G.dim z| ≤
            |init.evalZ G.dim z| + (m : ℤ) * ((2 : ℤ) ^ (50 * n) + 2) := by
        intro m hm init
        induction m generalizing init with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, affAdd_evalZ]
          have h1 := abs_add_le (((List.range m).foldl (fun acc μ => affAdd G.dim acc (G.coordAff μ)) init).evalZ G.dim z)
            ((G.coordAff m).evalZ G.dim z)
          have h2 := ih (by omega) init
          have hm_nc : m < G.numCoords := by unfold GroupSpec.numCoords GroupSpec.coords; simp; omega
          have h3 := hcoord_z m hm_nc
          push_cast; linarith
      have hord := hfold_ord G.h₀ le_rfl (affZero G.dim)
      rw [affZero_evalZ, abs_zero, zero_add] at hord
      have hcone_term : ∀ ν : Fin G.σ.length,
          let (lA, nuA, _) := G.coneTripleAff ν.val
          let extra := if τ ν then affConst G.dim 1 else affZero G.dim
          |(affAdd G.dim (affAdd G.dim lA nuA) extra).evalZ G.dim z| ≤ 3 * ((2 : ℤ) ^ (50 * n) + 2) := by
        intro ν; dsimp only; rw [affAdd_evalZ, affAdd_evalZ]
        have hex : |(if τ ν then affConst G.dim 1 else affZero G.dim).evalZ G.dim z| ≤ 1 := by split_ifs <;> simp
        set c0 := G.coneCoordStart ν.val
        have htake_eq : G.coords =
            (List.replicate G.h₀ (⟨G.g, false⟩ : CoordInfo) ++ (G.σ.take ν.val).flatMap (coneCoords G.g)) ++
            (coneCoords G.g (G.σ[ν.val]'ν.isLt) ++ (G.σ.drop (ν.val + 1)).flatMap (coneCoords G.g)) := by
          unfold GroupSpec.coords
          have hsp : G.σ = G.σ.take ν.val ++ (G.σ[ν.val]'ν.isLt :: G.σ.drop (ν.val + 1)) := by
            rw [← List.drop_eq_getElem_cons ν.isLt, List.take_append_drop]
          conv_lhs => rw [hsp, List.flatMap_append, List.flatMap_cons]
          simp only [List.append_assoc]
        have hpre_len : (List.replicate G.h₀ (⟨G.g, false⟩ : CoordInfo) ++ (G.σ.take ν.val).flatMap (coneCoords G.g)).length = c0 := by
          simp [c0, GroupSpec.coneCoordStart, List.length_flatMap]
        have hlt_c : ∀ k < (coneCoords G.g (G.σ[ν.val]'ν.isLt)).length, c0 + k < G.numCoords := fun k hk => by
          unfold GroupSpec.numCoords; rw [htake_eq, List.length_append, hpre_len, List.length_append]; omega
        have htri : G.coneTripleAff ν.val =
            match G.σ[ν.val]'ν.isLt with
            | .front => (G.frontLAff c0, affZero G.dim, affSub G.dim (G.coordAff (c0 + 1)) (affScale G.dim (G.b_cone.getD ν.val 1 : ℤ) (G.frontLAff c0)))
            | .middle _ => (G.coordAff c0, G.coordAff (c0 + 1), G.coordAff (c0 + 2))
            | .back => (G.coordAff c0, G.coordAff (c0 + 1), G.coordAff (c0 + 2)) := by
          unfold GroupSpec.coneTripleAff; rw [List.getElem?_eq_getElem ν.isLt]; cases G.σ[ν.val]'ν.isLt <;> rfl
        rw [htri]
        have h2p : (0 : ℤ) ≤ (2 : ℤ) ^ (50 * n) := by positivity
        cases hsc : G.σ[ν.val]'ν.isLt with
        | front =>
          dsimp only; rw [affZero_evalZ, add_zero]
          have hc0 : c0 < G.numCoords := hlt_c 0 (by simp [hsc, coneCoords])
          have hfront_info : G.coords[c0]'hc0 = ⟨G.g, true⟩ := by
            have h1 : G.coords[c0]'hc0 =
                ((List.replicate G.h₀ (⟨G.g, false⟩ : CoordInfo) ++ (G.σ.take ν.val).flatMap (coneCoords G.g)) ++
                  (coneCoords G.g (G.σ[ν.val]'ν.isLt) ++ (G.σ.drop (ν.val + 1)).flatMap (coneCoords G.g)))[c0]'(by rw [← htake_eq]; exact hc0) := by
              congr 1
            rw [h1, List.getElem_append_right (by rw [hpre_len])]
            simp only [hpre_len, Nat.sub_self]
            have h0lt : 0 < (coneCoords G.g (G.σ[ν.val]'ν.isLt)).length := by simp [hsc, coneCoords]
            rw [List.getElem_append_left h0lt]; simp [hsc, coneCoords]
          have hspec := G.frontLAff_spec hA_even hc0 (by rw [hfront_info]) (by rw [hfront_info]; exact hg1) z
          have h0 := hcoord_z c0 hc0
          have hfl : |(G.frontLAff c0).evalZ G.dim z| ≤ (2 : ℤ) ^ (50 * n) + 1 := by
            rw [abs_le] at h0 ⊢; constructor <;> omega
          have := abs_add_le ((G.frontLAff c0).evalZ G.dim z) ((if τ ν then affConst G.dim 1 else affZero G.dim).evalZ G.dim z)
          linarith
        | middle j =>
          dsimp only
          have h0 := hcoord_z c0 (hlt_c 0 (by simp [hsc, coneCoords]))
          have h1 := hcoord_z (c0 + 1) (hlt_c 1 (by simp [hsc, coneCoords]))
          have htri1 := abs_add_le ((G.coordAff c0).evalZ G.dim z + (G.coordAff (c0 + 1)).evalZ G.dim z)
            ((if τ ν then affConst G.dim 1 else affZero G.dim).evalZ G.dim z)
          have htri2 := abs_add_le ((G.coordAff c0).evalZ G.dim z) ((G.coordAff (c0 + 1)).evalZ G.dim z)
          linarith
        | back =>
          dsimp only
          have h0 := hcoord_z c0 (hlt_c 0 (by simp [hsc, coneCoords]))
          have h1 := hcoord_z (c0 + 1) (hlt_c 1 (by simp [hsc, coneCoords]))
          have htri1 := abs_add_le ((G.coordAff c0).evalZ G.dim z + (G.coordAff (c0 + 1)).evalZ G.dim z)
            ((if τ ν then affConst G.dim 1 else affZero G.dim).evalZ G.dim z)
          have htri2 := abs_add_le ((G.coordAff c0).evalZ G.dim z) ((G.coordAff (c0 + 1)).evalZ G.dim z)
          linarith
      have hfold_cone : ∀ (l : List (Fin G.σ.length)) (init : AffForm),
          |(l.foldl (fun acc ν =>
            let (lA, nuA, _) := G.coneTripleAff ν.val
            let extra := if τ ν then affConst G.dim 1 else affZero G.dim
            affAdd G.dim acc (affAdd G.dim (affAdd G.dim lA nuA) extra)) init).evalZ G.dim z| ≤
            |init.evalZ G.dim z| + (3 * l.length : ℤ) * ((2 : ℤ) ^ (50 * n) + 2) := by
        intro l; induction l with
        | nil => intro init; simp
        | cons ν rest ih =>
          intro init
          simp only [List.foldl_cons, List.length_cons]
          have h1 := ih (affAdd G.dim init (affAdd G.dim (affAdd G.dim (G.coneTripleAff ν.val).1 (G.coneTripleAff ν.val).2.1)
            (if τ ν then affConst G.dim 1 else affZero G.dim)))
          rw [affAdd_evalZ] at h1
          have h2 := abs_add_le (init.evalZ G.dim z)
            ((affAdd G.dim (affAdd G.dim (G.coneTripleAff ν.val).1 (G.coneTripleAff ν.val).2.1)
              (if τ ν then affConst G.dim 1 else affZero G.dim)).evalZ G.dim z)
          have h3 := hcone_term ν
          have hring : (3 * ((rest.length : ℤ) + 1)) * ((2 : ℤ) ^ (50 * n) + 2) =
              (3 * (rest.length : ℤ)) * ((2 : ℤ) ^ (50 * n) + 2) + 3 * ((2 : ℤ) ^ (50 * n) + 2) := by ring
          dsimp only at h1 h2 h3 ⊢
          push_cast at h1 ⊢; linarith only [h1, h2, h3, hring]
      have hfin := hfold_cone (List.finRange G.σ.length)
        ((List.range G.h₀).foldl (fun acc μ => affAdd G.dim acc (G.coordAff μ)) (affZero G.dim))
      rw [List.length_finRange] at hfin
      have hring : (((G.h₀ + 3 * G.σ.length : ℕ) : ℤ)) * ((2 : ℤ) ^ (50 * n) + 2) =
          (G.h₀ : ℤ) * ((2 : ℤ) ^ (50 * n) + 2) + (3 * (G.σ.length : ℤ)) * ((2 : ℤ) ^ (50 * n) + 2) := by push_cast; ring
      linarith only [hfin, hord, hring]
    have hsgn_bound : affAbsBound G.dim 1 sgn < 2 ^ (52 * n) := by
      have hlen_le : G.h₀ + 3 * G.σ.length ≤ 7 * SqrtTwelveRate.d n := by omega
      have h7d : (G.h₀ + 3 * G.σ.length : ℝ) ≤ 28 * √(n : ℝ) := by
        have : (G.h₀ + 3 * G.σ.length : ℝ) ≤ 7 * (SqrtTwelveRate.d n : ℝ) := by exact_mod_cast hlen_le
        linarith
      have h28 : 28 * √(n : ℝ) < (2 : ℝ) ^ n := by
        have h1 : 28 * √(n : ℝ) ≤ (n : ℝ) := by linarith only [hsq_le_n]
        have h2 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
        linarith
      have h1 : (affAbsBound G.dim 1 sgn : ℝ) ≤ (G.h₀ + 3 * G.σ.length : ℝ) * ((2 : ℝ) ^ (50 * n) + 2) + 1 := by
        have hz_le : (affAbsBound G.dim 1 sgn : ℤ) ≤ ((G.h₀ + 3 * G.σ.length : ℕ) : ℤ) * ((2 : ℤ) ^ (50 * n) + 2) + 1 := by
          linarith only [hz_eq, hsgn_z]
        exact_mod_cast hz_le
      have h2 : (affAbsBound G.dim 1 sgn : ℝ) < (2 : ℝ) ^ (52 * n) := by
        have h2_50 : (2 : ℝ) ≤ (2 : ℝ) ^ (50 * n) := by
          simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ 50 * n by omega)
        have hmul : (G.h₀ + 3 * G.σ.length : ℝ) * ((2 : ℝ) ^ (50 * n) + 2) < (2 : ℝ) ^ n * (2 * (2 : ℝ) ^ (50 * n)) := by
          have h2p : (2 : ℝ) ^ (50 * n) + 2 ≤ 2 * (2 : ℝ) ^ (50 * n) := by linarith
          calc _ ≤ (28 * √(n : ℝ)) * (2 * (2 : ℝ) ^ (50 * n)) := mul_le_mul h7d h2p (by positivity) (by positivity)
            _ < (2 : ℝ) ^ n * (2 * (2 : ℝ) ^ (50 * n)) := mul_lt_mul_of_pos_right h28 (by positivity)
        have h2n_ge : (2 : ℝ) ^ n * (2 * (2 : ℝ) ^ (50 * n)) + 1 ≤ (2 : ℝ) ^ (52 * n) := by
          have h1' : (2 : ℝ) ^ n * (2 * (2 : ℝ) ^ (50 * n)) = (2 : ℝ) ^ (51 * n + 1) := by
            rw [mul_comm 2, ← mul_assoc, ← pow_add, ← pow_succ]; congr 1; omega
          rw [h1']
          have hle : (2 : ℝ) ^ (51 * n + 1) + 1 ≤ (2 : ℝ) ^ (51 * n + 2) := by
            conv_rhs => rw [show 51 * n + 2 = (51 * n + 1) + 1 by omega, pow_succ]
            have : (1 : ℝ) ≤ (2 : ℝ) ^ (51 * n + 1) := one_le_pow₀ (by norm_num); linarith
          exact hle.trans (pow_le_pow_right₀ (by norm_num) (by omega))
        linarith
      exact_mod_cast h2
    have hsgn_sz : (affAbsBound G.dim 1 sgn).size ≤ 52 * n := Nat.size_le.mpr hsgn_bound
    have hw_sc : (encode sgn.const).width ≤ 52 * n + 5 :=
      (width_encode_int_le sgn.const).trans (by
        have : sgn.const.natAbs ≤ affAbsBound G.dim 1 sgn := by unfold affAbsBound; omega
        have := Nat.size_le_size this; omega)
    have hw_sl : (encode sgn.coeffs).width ≤ G.dim * (52 * n + 6) + 1 :=
      (width_encode_list_le sgn.coeffs (w := 52 * n + 5) (fun x hx => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        have hi' : i < G.dim := by omega
        have hmem_range : (sgn.coeffs.getD i 0).natAbs ∈ (List.range G.dim).map fun j => (sgn.coeffs.getD j 0).natAbs :=
          List.mem_map.mpr ⟨i, List.mem_range.mpr hi', rfl⟩
        have hle_sum := List.le_sum_of_mem hmem_range
        rw [List.getD_eq_getElem _ _ hi] at hle_sum
        have : (sgn.coeffs[i]'hi).natAbs ≤ affAbsBound G.dim 1 sgn := by unfold affAbsBound; omega
        have := Nat.size_le_size this
        exact (width_encode_int_le _).trans (by omega))).trans (by rw [hsgn_len])
    have htot : ((encode sgn.const).width : ℝ) + ((encode sgn.coeffs).width : ℝ) ≤ 7000 * (n : ℝ) ^ 2 := by
      have h1 : ((encode sgn.const).width : ℝ) + ((encode sgn.coeffs).width : ℝ) ≤
          (52 * (n : ℝ) + 5) + (G.dim : ℝ) * (52 * (n : ℝ) + 6) + 1 := by
        have : (encode sgn.const).width + (encode sgn.coeffs).width ≤
            (52 * n + 5) + G.dim * (52 * n + 6) + 1 := by omega
        exact_mod_cast this
      have hmul := mul_le_mul hdim (le_refl (52 * (n : ℝ) + 6)) (by positivity) (by positivity)
      have hsq1 := mul_le_mul_of_nonneg_right hsq_le_n (show (0:ℝ) ≤ 120 * (52 * (n : ℝ) + 6) by positivity)
      have h1' : 120 * √(n : ℝ) * (52 * (n : ℝ) + 6) = √(n : ℝ) * (120 * (52 * (n : ℝ) + 6)) := by ring
      have h2' : (n : ℝ) / 30 * (120 * (52 * (n : ℝ) + 6)) = 208 * (n : ℝ) ^ 2 + 24 * (n : ℝ) := by ring
      have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        simpa [sq] using mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ n by linarith only [h900]) (Nat.cast_nonneg (α := ℝ) n)
      have hn2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by linarith only [h900])
      linarith only [h1, hmul, hsq1, h1', h2', hn_sq, hn2_ge1]
    have hn2_ov : (n : ℝ) ^ 2 ≤ overhead 8 n := by
      calc (n : ℝ) ^ 2 ≤ (overhead 4 n) ^ 2 := pow_le_pow_left₀ (by positivity) (nat_le_overhead_four (by omega)) 2
        _ = overhead 8 n := by rw [overhead_pow]; norm_num
    have h7k : (7000 : ℝ) ≤ overhead 2 n := by
      have : (7000 : ℝ) ≤ (2 : ℝ) ^ (13 : ℝ) := by norm_num
      exact this.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    exact htot.trans (((mul_le_mul h7k hn2_ov (by positivity) (overhead_pos _ _).le).trans_eq
      (overhead_mul 2 8 n)).trans (overhead_mono (by norm_num)))
  have hqt_w : ((encode (G.quadTables M₀)).width : ℝ) ≤ overhead 910 n := by
    have hqt_len : ((G.quadTables M₀).length : ℝ) ≤ 6 * √(n : ℝ) := by
      rw [G.quadTables_length, hg_eq]
      have ha := a_le_two_sqrt hn1
      have hg1' : (SqrtTwelveRate.g n : ℝ) ≤ (SqrtTwelveRate.a n : ℝ) + 1 := by
        have hd1 : (1 : ℝ) ≤ (SqrtTwelveRate.d n : ℝ) := by exact_mod_cast tuning.dim_pos hn1
        have hlt : (SqrtTwelveRate.g n : ℝ) < (SqrtTwelveRate.a n : ℝ) / (SqrtTwelveRate.d n : ℝ) + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        linarith [div_le_self (Nat.cast_nonneg (α := ℝ) (SqrtTwelveRate.a n)) hd1]
      push_cast; linarith
    have hqt_one : ∀ t ∈ G.quadTables M₀, ((encode t).width : ℝ) ≤ overhead 900 n := by
      intro t ht
      have hcut_ov : ((t.cutoff + 1 : ℕ) : ℝ) ≤ overhead 830 n := by
        have h1 : ((t.cutoff + 1 : ℕ) : ℝ) ≤ (G.maxCutoffPlusOne M₀ : ℝ) := by
          exact_mod_cast G.cutoff_plus_one_le_max M₀ ht
        exact h1.trans hmaxC
      have hw_wts : ((encode t.weights).width : ℝ) ≤ overhead 890 n := by
        have hw_len : t.weights.length = t.cutoff + 1 := G.quadTables_weights_len M₀ t ht
        have hw_bd : ∀ w ∈ t.weights, |w| ≤ (M₀ : ℤ) := G.quadTables_weights_bound hM0_pos t ht
        have hw_list := width_encode_list_le t.weights (w := (max M₀ 1).size + 5) (fun w hw => by
          have h1 := hw_bd w hw
          have h2 : w.natAbs ≤ max M₀ 1 := by
            have : (w.natAbs : ℤ) ≤ (M₀ : ℤ) := by rwa [← Int.abs_eq_natAbs]
            exact (Int.ofNat_le.mp this).trans (le_max_left _ _)
          exact (width_encode_int_le w).trans (by have := Nat.size_le_size h2; omega))
        rw [hw_len] at hw_list
        have hw_r : ((encode t.weights).width : ℝ) ≤ ((t.cutoff + 1 : ℕ) : ℝ) * (((max M₀ 1).size : ℝ) + 6) + 1 := by
          exact_mod_cast hw_list
        have h1o : (6 : ℝ) ≤ overhead 56 n := (nat_const_le_overhead hn4 (by decide)).trans (overhead_mono (by norm_num))
        have h1_887 : (1 : ℝ) ≤ overhead 887 n := one_le_overhead (by norm_num)
        calc ((encode t.weights).width : ℝ)
            ≤ overhead 830 n * (2 * overhead 56 n) + 1 := by
              have := mul_le_mul hcut_ov (show ((max M₀ 1).size : ℝ) + 6 ≤ 2 * overhead 56 n by linarith)
                (by positivity) (overhead_pos _ _).le
              linarith
          _ ≤ overhead 830 n * (overhead 1 n * overhead 56 n) + 1 :=
              add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2_ov (overhead_pos _ _).le) (overhead_pos _ _).le) le_rfl
          _ = overhead 887 n + 1 := by rw [← mul_assoc, overhead_mul, overhead_mul]; norm_num
          _ ≤ 2 * overhead 887 n := by linarith
          _ ≤ overhead 1 n * overhead 887 n := mul_le_mul_of_nonneg_right h2_ov (overhead_pos _ _).le
          _ = overhead 888 n := by rw [overhead_mul]; norm_num
          _ ≤ overhead 890 n := overhead_mono (by norm_num)
      have hw_cut : ((encode t.cutoff).width : ℝ) ≤ overhead 890 n := by
        rw [width_encode_nat]
        have hle : ((t.cutoff.size + 1 : ℕ) : ℝ) ≤ ((t.cutoff + 1 : ℕ) : ℝ) := by
          have := Nat.size_le.mpr (Nat.lt_two_pow_self (n := t.cutoff))
          exact_mod_cast (show t.cutoff.size + 1 ≤ t.cutoff + 1 by omega)
        exact hle.trans (hcut_ov.trans (overhead_mono (show (830 : ℝ) ≤ 890 by norm_num)))
      have hw_qf : ((encode t.qForm).width : ℝ) ≤ overhead 890 n := by
        have haffVar_bd : ∀ idx, (affVar G.dim idx).const.natAbs ≤ 1 ∧ ∀ i, ((affVar G.dim idx).coeffs.getD i 0).natAbs ≤ 2 := fun idx =>
          ⟨by simp [affVar], fun i => by
            by_cases hi : i < G.dim
            · simp [affVar, List.getD_eq_getElem?_getD, hi]; split_ifs <;> decide
            · simp [affVar, List.getD_eq_getElem?_getD, hi]⟩
        have heffV_bd : ∀ c lv, (G.effVAff c lv).const.natAbs ≤ 1 ∧ ∀ i, ((G.effVAff c lv).coeffs.getD i 0).natAbs ≤ 3 + G.dim := by
          intro c lv
          unfold GroupSpec.effVAff
          cases hinfo : G.coords[c]? with
          | none =>
            refine ⟨by simp [affZero], fun i => ?_⟩
            by_cases hi : i < G.dim
            · simp [affZero, List.getD_eq_getElem?_getD, hi]
            · simp [affZero, List.getD_eq_getElem?_getD, hi]
          | some info =>
            dsimp only
            split_ifs with hf
            · have hfold_bd : ∀ (l : List ℕ) (init : AffForm) (B : ℕ),
                  init.const.natAbs ≤ 1 → (∀ i, (init.coeffs.getD i 0).natAbs ≤ B) →
                  (l.foldl (fun acc j => affSub G.dim acc (affVar G.dim (G.digitVVar c (j + 1)))) init).const.natAbs ≤ 1 ∧
                  ∀ i, ((l.foldl (fun acc j => affSub G.dim acc (affVar G.dim (G.digitVVar c (j + 1)))) init).coeffs.getD i 0).natAbs ≤ B + l.length := by
                intro l; induction l with
                | nil => intro init B h1 h2; exact ⟨h1, fun i => by simpa using h2 i⟩
                | cons j rest ih =>
                  intro init B h1 h2
                  simp only [List.foldl_cons, List.length_cons]
                  have hstep := ih (affSub G.dim init (affVar G.dim (G.digitVVar c (j + 1)))) (B + 1)
                    (by simpa [affSub, affVar] using h1)
                    (fun i => by
                      by_cases hi : i < G.dim
                      · simp only [affSub]
                        rw [List.getD_eq_getElem _ _ (by simp [hi])]; simp only [List.getElem_ofFn]
                        have h1' := Int.natAbs_sub_le (init.coeffs.getD i 0) ((affVar G.dim (G.digitVVar c (j + 1))).coeffs.getD i 0)
                        have h2' := h2 i
                        have h3' : ((affVar G.dim (G.digitVVar c (j + 1))).coeffs.getD i 0).natAbs ≤ 1 := by
                          simp only [affVar]; rw [List.getD_eq_getElem _ _ (by simp [hi])]; simp only [List.getElem_ofFn]
                          split_ifs <;> decide
                        omega
                      · simp [affSub, List.getD_eq_getElem?_getD, hi])
                  exact ⟨hstep.1, fun i => by have := hstep.2 i; omega⟩
              have hinit_c : (affSub G.dim (affAdd G.dim (affConst G.dim 1) (affScale G.dim 2 (affVar G.dim (G.digitVVar c 0))))
                  (affVar G.dim (G.topVar c))).const.natAbs ≤ 1 := by simp [affSub, affAdd, affConst, affScale, affVar]
              have hinit_cf : ∀ i, ((affSub G.dim (affAdd G.dim (affConst G.dim 1) (affScale G.dim 2 (affVar G.dim (G.digitVVar c 0))))
                  (affVar G.dim (G.topVar c))).coeffs.getD i 0).natAbs ≤ 3 := fun i => by
                by_cases hi : i < G.dim
                · simp only [affSub, affAdd, affConst, affScale, affVar, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, ↓reduceDIte,
                    Option.getD_some, List.getElem?_replicate]
                  split_ifs <;> decide
                · simp [affSub, List.getD_eq_getElem?_getD, hi]
              have hres := hfold_bd (List.range (info.levels - 1)) _ 3 hinit_c hinit_cf
              have hlev_le : info.levels ≤ G.dim := by
                have hmem : info ∈ G.coords := by
                  obtain ⟨hc, hget⟩ := List.getElem?_eq_some_iff.mp hinfo; rw [← hget]; exact List.getElem_mem hc
                have hle : info.levels ≤ (G.coords.map CoordInfo.levels).sum :=
                  List.le_sum_of_mem (List.mem_map.mpr ⟨info, hmem, rfl⟩)
                unfold GroupSpec.dim GroupSpec.totalDigitPairs; omega
              exact ⟨hres.1, fun i => by have := hres.2 i; rw [List.length_range] at this; omega⟩
            · exact ⟨(haffVar_bd _).1, fun i => by have := (haffVar_bd (G.digitVVar c lv)).2 i; omega⟩
        have hqf_entry_bd : ∀ (a : AffForm), a.const.natAbs ≤ 1 → (∀ i, (a.coeffs.getD i 0).natAbs ≤ 3 + G.dim) →
            let q := affSqToQuad G.dim a
            q.const.natAbs ≤ 4 * (G.dim + 4) ^ 2 ∧
            (∀ i, (q.lin.getD i 0).natAbs ≤ 4 * (G.dim + 4) ^ 2) ∧
            (∀ i, (q.diagC2.getD i 0).natAbs ≤ 4 * (G.dim + 4) ^ 2) ∧
            (∀ i j, ((q.cross.getD i []).getD j 0).natAbs ≤ 4 * (G.dim + 4) ^ 2) := by
          intro a hc ha
          have hsq : (G.dim + 4) * (G.dim + 4) = (G.dim + 4) ^ 2 := by ring
          have h1_sq : 1 ≤ (G.dim + 4) ^ 2 := by rw [← hsq]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
          have hd_sq : (3 + G.dim) * (3 + G.dim) ≤ (G.dim + 4) ^ 2 := by rw [← hsq]; exact Nat.mul_le_mul (by omega) (by omega)
          have h1d_sq : 1 * (3 + G.dim) ≤ (G.dim + 4) ^ 2 := by rw [← hsq]; exact Nat.mul_le_mul (by omega) (by omega)
          refine ⟨by change (a.const * a.const).natAbs ≤ _; rw [Int.natAbs_mul]; have := Nat.mul_le_mul hc hc; omega,
            fun i => by
              by_cases hi : i < G.dim
              · simp only [affSqToQuad, affMulToQuad]; rw [List.getD_eq_getElem _ _ (by simp [hi])]; simp only [List.getElem_ofFn]
                have h1 := Int.natAbs_add_le (a.const * a.coeffs.getD i 0 + a.const * a.coeffs.getD i 0) (a.coeffs.getD i 0 * a.coeffs.getD i 0)
                have h2 := Int.natAbs_add_le (a.const * a.coeffs.getD i 0) (a.const * a.coeffs.getD i 0)
                simp only [Int.natAbs_mul] at h1 h2; have hai := ha i
                have hm1 := (Nat.mul_le_mul hc hai).trans h1d_sq; have hm2 := (Nat.mul_le_mul hai hai).trans hd_sq; omega
              · simp [affSqToQuad, affMulToQuad, List.getD_eq_getElem?_getD, hi],
            fun i => by
              by_cases hi : i < G.dim
              · simp only [affSqToQuad, affMulToQuad]; rw [List.getD_eq_getElem _ _ (by simp [hi])]; simp only [List.getElem_ofFn]
                simp only [Int.natAbs_mul]; have hai := ha i
                have h2n : (2 : ℤ).natAbs = 2 := rfl
                rw [h2n, mul_assoc]; have hm := (Nat.mul_le_mul hai hai).trans hd_sq; omega
              · simp [affSqToQuad, affMulToQuad, List.getD_eq_getElem?_getD, hi],
            fun i j => by
              by_cases hi : i < G.dim
              · by_cases hj : j < G.dim
                · simp only [affSqToQuad, affMulToQuad]
                  have hrow : ((List.ofFn fun u : Fin G.dim => List.ofFn fun v : Fin G.dim =>
                      if u.val < v.val then a.coeffs.getD u.val 0 * a.coeffs.getD v.val 0 + a.coeffs.getD v.val 0 * a.coeffs.getD u.val 0 else 0).getD i []) =
                      List.ofFn fun v : Fin G.dim =>
                        if i < v.val then a.coeffs.getD i 0 * a.coeffs.getD v.val 0 + a.coeffs.getD v.val 0 * a.coeffs.getD i 0 else 0 := by
                    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]
                  rw [hrow, List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_ofFn]; dsimp only
                  split_ifs
                  · have h1 := Int.natAbs_add_le (a.coeffs.getD i 0 * a.coeffs.getD j 0) (a.coeffs.getD j 0 * a.coeffs.getD i 0)
                    simp only [Int.natAbs_mul] at h1; have hai := ha i; have haj := ha j
                    have hm1 := (Nat.mul_le_mul hai haj).trans hd_sq; have hm2 := (Nat.mul_le_mul haj hai).trans hd_sq; omega
                  · simp
                · simp [affSqToQuad, affMulToQuad, List.getD_eq_getElem?_getD, hi, hj]
              · simp [affSqToQuad, affMulToQuad, List.getD_eq_getElem?_getD, hi]⟩
        have hsum_gen : ∀ (qs : List QuadFormData) (M : ℕ),
            (∀ q ∈ qs, q.const.natAbs ≤ M ∧ (∀ i, (q.lin.getD i 0).natAbs ≤ M) ∧
              (∀ i, (q.diagC2.getD i 0).natAbs ≤ M) ∧ (∀ i j, ((q.cross.getD i []).getD j 0).natAbs ≤ M)) →
            let S := quadSum G.dim qs
            S.lin.length ≤ G.dim ∧ S.diagC2.length ≤ G.dim ∧ S.cross.length ≤ G.dim ∧
            (∀ r ∈ S.cross, r.length ≤ G.dim) ∧
            S.const.natAbs ≤ M * qs.length ∧ (∀ x ∈ S.lin, x.natAbs ≤ M * qs.length) ∧
            (∀ x ∈ S.diagC2, x.natAbs ≤ M * qs.length) ∧ (∀ r ∈ S.cross, ∀ x ∈ r, x.natAbs ≤ M * qs.length) := by
          intro qs M hqs
          unfold quadSum
          suffices hgen : ∀ (l : List QuadFormData) (init : QuadFormData) (B : ℕ),
              init.lin.length ≤ G.dim → init.diagC2.length ≤ G.dim → init.cross.length ≤ G.dim →
              (∀ r ∈ init.cross, r.length ≤ G.dim) →
              init.const.natAbs ≤ B → (∀ i, (init.lin.getD i 0).natAbs ≤ B) →
              (∀ i, (init.diagC2.getD i 0).natAbs ≤ B) → (∀ i j, ((init.cross.getD i []).getD j 0).natAbs ≤ B) →
              (∀ q ∈ l, q.const.natAbs ≤ M ∧ (∀ i, (q.lin.getD i 0).natAbs ≤ M) ∧
                (∀ i, (q.diagC2.getD i 0).natAbs ≤ M) ∧ (∀ i j, ((q.cross.getD i []).getD j 0).natAbs ≤ M)) →
              let S := l.foldl (quadAdd G.dim) init
              S.lin.length ≤ G.dim ∧ S.diagC2.length ≤ G.dim ∧ S.cross.length ≤ G.dim ∧
              (∀ r ∈ S.cross, r.length ≤ G.dim) ∧
              S.const.natAbs ≤ B + M * l.length ∧ (∀ i, (S.lin.getD i 0).natAbs ≤ B + M * l.length) ∧
              (∀ i, (S.diagC2.getD i 0).natAbs ≤ B + M * l.length) ∧
              (∀ i j, ((S.cross.getD i []).getD j 0).natAbs ≤ B + M * l.length) by
            have hres := hgen qs (quadZero G.dim) 0 (by simp [quadZero]) (by simp [quadZero]) (by simp [quadZero])
              (fun r hr => by simp [quadZero] at hr; simp [hr]) (by simp [quadZero])
              (fun i => by by_cases hi : i < G.dim <;> simp [quadZero, List.getD_eq_getElem?_getD, hi])
              (fun i => by by_cases hi : i < G.dim <;> simp [quadZero, List.getD_eq_getElem?_getD, hi])
              (fun i j => by
                by_cases hi : i < G.dim
                · by_cases hj : j < G.dim <;> simp [quadZero, List.getD_eq_getElem?_getD, hi, hj]
                · simp [quadZero, List.getD_eq_getElem?_getD, hi]) hqs
            obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hres
            refine ⟨h1, h2, h3, h4, by omega,
              fun x hx => by
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
                have hi' := h6 i; rw [List.getD_eq_getElem _ _ hi] at hi'; omega,
              fun x hx => by
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
                have hi' := h7 i; rw [List.getD_eq_getElem _ _ hi] at hi'; omega,
              fun r hr x hx => by
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
                have hij := h8 i j; rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hij; omega⟩
          intro l; induction l with
          | nil =>
            intro init B h1 h2 h3 h4 h5 h6 h7 h8 _
            simp only [List.foldl_nil, List.length_nil, mul_zero, add_zero]
            exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
          | cons q rest ih =>
            intro init B h1 h2 h3 h4 h5 h6 h7 h8 hl
            obtain ⟨hcq, hlq, hdq, hcrq⟩ := hl q List.mem_cons_self
            simp only [List.foldl_cons, List.length_cons]
            have hres := ih (quadAdd G.dim init q) (B + M)
              (by simp [quadAdd]) (by simp [quadAdd]) (by simp [quadAdd])
              (fun r hr => by simp [quadAdd, List.mem_ofFn] at hr; obtain ⟨_, rfl⟩ := hr; simp)
              (by change (init.const + q.const).natAbs ≤ B + M; have := Int.natAbs_add_le init.const q.const; omega)
              (fun i => by
                by_cases hi : i < G.dim
                · simp only [quadAdd]; rw [List.getD_eq_getElem _ _ (by simp [hi])]; simp only [List.getElem_ofFn]
                  have := Int.natAbs_add_le (init.lin.getD i 0) (q.lin.getD i 0); have := h6 i; have := hlq i; omega
                · simp [quadAdd, List.getD_eq_getElem?_getD, hi])
              (fun i => by
                by_cases hi : i < G.dim
                · simp only [quadAdd]; rw [List.getD_eq_getElem _ _ (by simp [hi])]; simp only [List.getElem_ofFn]
                  have := Int.natAbs_add_le (init.diagC2.getD i 0) (q.diagC2.getD i 0); have := h7 i; have := hdq i; omega
                · simp [quadAdd, List.getD_eq_getElem?_getD, hi])
              (fun i j => by
                by_cases hi : i < G.dim
                · by_cases hj : j < G.dim
                  · simp only [quadAdd]
                    have hrow : ((List.ofFn fun u : Fin G.dim => List.ofFn fun v : Fin G.dim =>
                        (init.cross.getD u.val []).getD v.val 0 + (q.cross.getD u.val []).getD v.val 0).getD i []) =
                        List.ofFn fun v : Fin G.dim =>
                          (init.cross.getD i []).getD v.val 0 + (q.cross.getD i []).getD v.val 0 := by
                      rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]
                    rw [hrow, List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_ofFn]; dsimp only
                    have := Int.natAbs_add_le ((init.cross.getD i []).getD j 0) ((q.cross.getD i []).getD j 0)
                    have := h8 i j; have := hcrq i j; omega
                  · simp [quadAdd, List.getD_eq_getElem?_getD, hi, hj]
                · simp [quadAdd, List.getD_eq_getElem?_getD, hi])
              (fun r hr => hl r (List.mem_cons_of_mem _ hr))
            have hlen_eq : B + M + M * rest.length = B + M * (rest.length + 1) := by ring
            simpa only [hlen_eq] using hres
        have hq_all : t.qForm.lin.length ≤ G.dim ∧ t.qForm.diagC2.length ≤ G.dim ∧ t.qForm.cross.length ≤ G.dim ∧
            (∀ r ∈ t.qForm.cross, r.length ≤ G.dim) ∧
            t.qForm.const.natAbs ≤ 8 * (G.dim + 4) ^ 3 ∧
            (∀ x ∈ t.qForm.lin, x.natAbs ≤ 8 * (G.dim + 4) ^ 3) ∧
            (∀ x ∈ t.qForm.diagC2, x.natAbs ≤ 8 * (G.dim + 4) ^ 3) ∧
            (∀ r ∈ t.qForm.cross, ∀ x ∈ r, x.natAbs ≤ 8 * (G.dim + 4) ^ 3) := by
          unfold GroupSpec.quadTables at ht
          simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_range] at ht
          have hle_mul : ∀ k ≤ 2 * (G.dim + 4), 4 * (G.dim + 4) ^ 2 * k ≤ 8 * (G.dim + 4) ^ 3 := fun k hk => by
            calc 4 * (G.dim + 4) ^ 2 * k ≤ 4 * (G.dim + 4) ^ 2 * (2 * (G.dim + 4)) := Nat.mul_le_mul_left _ hk
              _ = 8 * (G.dim + 4) ^ 3 := by ring
          rcases ht with (rfl | ⟨lev, _, rfl⟩) | rfl
          · have hres := hsum_gen ((List.range G.k₀).map fun i => affSqToQuad G.dim (affVar G.dim i)) (4 * (G.dim + 4) ^ 2)
              (fun q hq_m => by
                rw [List.mem_map] at hq_m; obtain ⟨i, _, rfl⟩ := hq_m
                exact hqf_entry_bd _ (haffVar_bd i).1 (fun j => by have := (haffVar_bd i).2 j; omega))
            have hl : ((List.range G.k₀).map fun i => affSqToQuad G.dim (affVar G.dim i)).length ≤ 2 * (G.dim + 4) := by
              simp; unfold GroupSpec.dim; omega
            have hmb := hle_mul _ hl
            exact ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2.1.trans hmb,
              fun x hx => (hres.2.2.2.2.2.1 x hx).trans hmb,
              fun x hx => (hres.2.2.2.2.2.2.1 x hx).trans hmb,
              fun r hr x hx => (hres.2.2.2.2.2.2.2 r hr x hx).trans hmb⟩
          · have hres := hsum_gen ((G.activeAtLevel lev).flatMap fun c =>
                [affSqToQuad G.dim (G.effVAff c lev), affSqToQuad G.dim (G.effWAff c lev)]) (4 * (G.dim + 4) ^ 2)
              (fun q hq_m => by
                simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hq_m
                obtain ⟨c, _, rfl | rfl⟩ := hq_m
                · exact hqf_entry_bd _ (heffV_bd c lev).1 (fun j => by have := (heffV_bd c lev).2 j; omega)
                · unfold GroupSpec.effWAff
                  exact hqf_entry_bd _ (haffVar_bd _).1 (fun j => by have := (haffVar_bd (G.digitWVar c lev)).2 j; omega))
            have hl : ((G.activeAtLevel lev).flatMap fun c =>
                [affSqToQuad G.dim (G.effVAff c lev), affSqToQuad G.dim (G.effWAff c lev)]).length ≤ 2 * (G.dim + 4) := by
              simp only [List.length_flatMap, List.length_cons, List.length_nil]
              have hact : (G.activeAtLevel lev).length ≤ G.numCoords := by
                unfold GroupSpec.activeAtLevel; exact (List.length_filter_le _ _).trans (by simp)
              have hnc_dim : G.numCoords ≤ G.dim := by unfold GroupSpec.dim; omega
              have hsum2 : ((G.activeAtLevel lev).map fun _ => 2).sum = 2 * (G.activeAtLevel lev).length := by
                simp [List.sum_replicate, mul_comm]
              rw [show (0 + 1 + 1 : ℕ) = 2 from rfl, hsum2]; omega
            have hmb := hle_mul _ hl
            exact ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2.1.trans hmb,
              fun x hx => (hres.2.2.2.2.2.1 x hx).trans hmb,
              fun x hx => (hres.2.2.2.2.2.2.1 x hx).trans hmb,
              fun r hr x hx => (hres.2.2.2.2.2.2.2 r hr x hx).trans hmb⟩
          · have hres := hsum_gen ((List.range G.numCoords).map fun c => affSqToQuad G.dim (affVar G.dim (G.topVar c))) (4 * (G.dim + 4) ^ 2)
              (fun q hq_m => by
                rw [List.mem_map] at hq_m; obtain ⟨c, _, rfl⟩ := hq_m
                exact hqf_entry_bd _ (haffVar_bd _).1 (fun j => by have := (haffVar_bd (G.topVar c)).2 j; omega))
            have hl : ((List.range G.numCoords).map fun c => affSqToQuad G.dim (affVar G.dim (G.topVar c))).length ≤ 2 * (G.dim + 4) := by
              simp; unfold GroupSpec.dim; omega
            have hmb := hle_mul _ hl
            exact ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2.1.trans hmb,
              fun x hx => (hres.2.2.2.2.2.1 x hx).trans hmb,
              fun x hx => (hres.2.2.2.2.2.2.1 x hx).trans hmb,
              fun r hr x hx => (hres.2.2.2.2.2.2.2 r hr x hx).trans hmb⟩
        have hsz_8 : (8 * (G.dim + 4) ^ 3).size ≤ n := by
          apply Nat.size_le.mpr
          have hdim_le : (G.dim : ℝ) + 4 ≤ 121 * √(n : ℝ) := by linarith
          have hcub : (8 : ℝ) * ((G.dim : ℝ) + 4) ^ 3 ≤ 8 * (121 * √(n : ℝ)) ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdim_le 3) (by norm_num)
          have hle_n : 8 * (121 * √(n : ℝ)) ^ 3 < (2 : ℝ) ^ n := by
            have h3 : (121 * √(n : ℝ)) ^ 3 ≤ 121 ^ 3 * (n : ℝ) ^ 2 := by
              have hrt : √(n : ℝ) ^ 3 ≤ (n : ℝ) ^ 2 := by
                have h1 : √(n : ℝ) ^ 3 = √(n : ℝ) * (n : ℝ) := by
                  calc √(n : ℝ) ^ 3 = √(n : ℝ) * (√(n : ℝ) * √(n : ℝ)) := by ring
                    _ = √(n : ℝ) * (n : ℝ) := by rw [hnsq]
                rw [h1]
                have hrt_le_n : √(n : ℝ) ≤ (n : ℝ) := by linarith only [hsq_le_n, h900]
                simpa [sq] using mul_le_mul_of_nonneg_right hrt_le_n (Nat.cast_nonneg (α := ℝ) n)
              rw [mul_pow]; exact mul_le_mul_of_nonneg_left hrt (by positivity)
            have hn2_lt : 8 * 121 ^ 3 * (n : ℝ) ^ 2 < (2 : ℝ) ^ n := by
              have h2n : n < 2 ^ (n / 3) := by
                have haux : ∀ k : ℕ, 4 ≤ k → 3 * k + 2 < 2 ^ k := by
                  intro k hk; induction k with
                  | zero => omega
                  | succ k ih =>
                    by_cases hk4 : 4 ≤ k
                    · have := ih hk4; rw [pow_succ]; omega
                    · have : k = 3 := by omega
                      subst this; decide
                have := haux (n / 3) (by omega); omega
              have h2n_r : (n : ℝ) < (2 : ℝ) ^ (n / 3) := by exact_mod_cast h2n
              have hsq_lt : (n : ℝ) ^ 2 < ((2 : ℝ) ^ (n / 3)) ^ 2 := pow_lt_pow_left₀ h2n_r (by positivity) (by decide)
              have h40 : (8 * 121 ^ 3 : ℝ) < (2 : ℝ) ^ 40 := by norm_num
              have hmul := mul_lt_mul'' h40 hsq_lt (by positivity) (by positivity)
              have hpow : (2 : ℝ) ^ 40 * ((2 : ℝ) ^ (n / 3)) ^ 2 ≤ (2 : ℝ) ^ n := by
                rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
              linarith
            linarith
          have : ((8 * (G.dim + 4) ^ 3 : ℕ) : ℝ) < ((2 ^ n : ℕ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        have hqf_nat := width_encode_quadForm_le G.dim n t.qForm hq_all.1 hq_all.2.1 hq_all.2.2.1 hq_all.2.2.2.1
          ((Nat.size_le_size hq_all.2.2.2.2.1).trans hsz_8)
          (fun x hx => (Nat.size_le_size (hq_all.2.2.2.2.2.1 x hx)).trans hsz_8)
          (fun x hx => (Nat.size_le_size (hq_all.2.2.2.2.2.2.1 x hx)).trans hsz_8)
          (fun r hr x hx => (Nat.size_le_size (hq_all.2.2.2.2.2.2.2 r hr x hx)).trans hsz_8)
        have hqf_r : ((encode t.qForm).width : ℝ) ≤ ((G.dim : ℝ) + 2) ^ 2 * ((n : ℝ) + 8) + 20 := by exact_mod_cast hqf_nat
        have hd2_sq : ((G.dim : ℝ) + 2) ^ 2 ≤ 15000 * (n : ℝ) := by
          have hd2 : (G.dim : ℝ) + 2 ≤ 121 * √(n : ℝ) := by linarith only [hdim, hsq30]
          have h1 := pow_le_pow_left₀ (by positivity) hd2 2
          have h2 : (121 * √(n : ℝ)) ^ 2 = 14641 * (n : ℝ) := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
          linarith only [h1, h2, h900]
        have hpoly : ((encode t.qForm).width : ℝ) ≤ 20000 * (n : ℝ) ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_right hd2_sq (show (0:ℝ) ≤ (n : ℝ) + 8 by positivity)
          have hexp : 15000 * (n : ℝ) * ((n : ℝ) + 8) = 15000 * (n : ℝ) ^ 2 + 120000 * (n : ℝ) := by ring
          have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 / 900 := by
            have := mul_le_mul_of_nonneg_right h900 (Nat.cast_nonneg (α := ℝ) n)
            have hsq : (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 := (sq _).symm
            linarith only [this, hsq]
          have hn2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by linarith only [h900])
          linarith only [hqf_r, hmul, hexp, hn_sq, hn2_ge1]
        have hn2_ov : (n : ℝ) ^ 2 ≤ overhead 8 n := by
          calc (n : ℝ) ^ 2 ≤ (overhead 4 n) ^ 2 := pow_le_pow_left₀ (by positivity) (nat_le_overhead_four (by omega)) 2
            _ = overhead 8 n := by rw [overhead_pow]; norm_num
        have h20k : (20000 : ℝ) ≤ overhead 2 n := by
          have : (20000 : ℝ) ≤ (2 : ℝ) ^ (15 : ℝ) := by norm_num
          exact this.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
        exact hpoly.trans (((mul_le_mul h20k hn2_ov (by positivity) (overhead_pos _ _).le).trans_eq
          (overhead_mul 2 8 n)).trans (overhead_mono (show (2 + 8 : ℝ) ≤ 890 by norm_num)))
      have ht_enc : (encode t).width = (encode t.qForm).width + ((encode t.cutoff).width + (encode t.weights).width + 1) + 1 := rfl
      have h1o : (2 : ℝ) ≤ overhead 890 n := h2_ov.trans (overhead_mono (by norm_num))
      have h4o : (4 : ℝ) ≤ overhead 2 n := by
        have := pow_le_pow_left₀ (by norm_num) h2_ov 2; rw [overhead_pow] at this; norm_num at this; exact this
      rw [ht_enc]; push_cast
      calc ((encode t.qForm).width : ℝ) + (((encode t.cutoff).width : ℝ) + ((encode t.weights).width : ℝ) + 1) + 1
          ≤ 4 * overhead 890 n := by linarith
        _ ≤ overhead 2 n * overhead 890 n := mul_le_mul_of_nonneg_right h4o (overhead_pos _ _).le
        _ = overhead 892 n := by rw [overhead_mul]; norm_num
        _ ≤ overhead 900 n := overhead_mono (by norm_num)
    have hsum := width_encode_list_real (G.quadTables M₀) hqt_one
    have hqt_ov : ((G.quadTables M₀).length : ℝ) ≤ overhead 4 n := by
      have h6 : (6 : ℝ) ≤ overhead 2 n := by
        have : (6 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) := by norm_num
        exact this.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
      exact hqt_len.trans ((mul_le_mul h6 (sqrt_le_overhead_two hn4) (Real.sqrt_nonneg _) (overhead_pos _ _).le).trans_eq
        (by rw [overhead_mul]; norm_num))
    have h1o : (1 : ℝ) ≤ overhead 900 n := one_le_overhead (by norm_num)
    have h1_905 : (1 : ℝ) ≤ overhead 905 n := one_le_overhead (by norm_num)
    calc ((encode (G.quadTables M₀)).width : ℝ)
        ≤ overhead 4 n * (2 * overhead 900 n) + 1 := by
          have := mul_le_mul hqt_ov (show overhead 900 n + 1 ≤ 2 * overhead 900 n by linarith) (by positivity) (overhead_pos _ _).le
          linarith
      _ ≤ overhead 4 n * (overhead 1 n * overhead 900 n) + 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2_ov (overhead_pos _ _).le) (overhead_pos _ _).le) le_rfl
      _ = overhead 905 n + 1 := by rw [← mul_assoc, overhead_mul, overhead_mul]; norm_num
      _ ≤ 2 * overhead 905 n := by linarith
      _ ≤ overhead 1 n * overhead 905 n := mul_le_mul_of_nonneg_right h2_ov (overhead_pos _ _).le
      _ = overhead 906 n := by rw [overhead_mul]; norm_num
      _ ≤ overhead 910 n := overhead_mono (by norm_num)
  exact ⟨hsign_w, hqt_w⟩

/-! ## Part 4: Unified Inner-Call Budgets Theorem -/

/-- Unified inner-call budgets for ANY valid sphere-group `NodeInput` built from `G` and `e_w ≤ overhead 50 n`!
Proves:
1. `inp.Valid`,
2. `(encode inp).width ≤ overhead C_W n`,
3. `innerSpace inp ≤ overhead C_S0 n`,
4. `innerTime inp ≤ overhead C_L0 n * nodeTime n`! -/
theorem outer_innerCall_budgets :
    ∃ N_min : ℕ, 900 ≤ N_min ∧ ∃ C_W C_S0 C_L0 : ℝ, 0 ≤ C_W ∧ 0 ≤ C_S0 ∧ 0 ≤ C_L0 ∧
    ∀ {q p e_w m : ℕ}, 2 ≤ q → N_min ≤ bits q → p.Prime → 1 ≤ m →
      p ^ m = q → (e_w : ℝ) ≤ overhead 50 (bits q) →
      ∀ (G : GroupSpec),
      G.k₀ ≤ SqrtTwelveRate.a (bits q) →
      G.h₀ ≤ 4 * SqrtTwelveRate.d (bits q) →
      G.σ.length ≤ SqrtTwelveRate.d (bits q) →
      G.g = SqrtTwelveRate.g (bits q) →
      G.A = SqrtTwelveRate.A (bits q) →
      G.K_deg = outerKDeg (bits q) →
      G.J_sh ≤ SqrtTwelveRate.a (bits q) * (SqrtTwelveRate.B (bits q)) ^ 2 →
      G.V_top = outerVTop (bits q) →
      (∀ ν : Fin G.σ.length, (G.b_cone.getD ν.val 1) ^ 2 ≤ G.K_deg) →
      ∀ {fRem constPoly : List ℕ},
      fRem.length = m → (∀ x ∈ fRem, x < p ^ (e_w + 1)) →
      constPoly.length ≤ m → (∀ c ∈ constPoly, c < p ^ (e_w + 1)) →
      ∀ {basePairs : List (List ℕ × List ℕ × QuadFormData)},
      basePairs.length = (univBasisQF G.dim).length →
      (∀ bp ∈ basePairs, bp.1.length ≤ m ∧ bp.2.1.length ≤ m) →
      (∀ bp ∈ basePairs, (∀ c ∈ bp.1, c < p ^ (e_w + 1)) ∧ (∀ c ∈ bp.2.1, c < p ^ (e_w + 1))) →
      (∀ bp ∈ basePairs, bp.2.2 ∈ univBasisQF G.dim) →
      ∀ (τ : Fin G.σ.length → Bool),
      let n := bits q
      let inp := buildNodeInput G p e_w m fRem constPoly basePairs τ
      inp.Valid ∧
      ((encode inp).width : ℝ) ≤ overhead C_W n ∧
      (innerSpace inp : ℝ) ≤ overhead C_S0 n ∧
      (innerTime inp : ℝ) ≤ overhead C_L0 n * nodeTime n := by
  obtain ⟨K_sp, hK_sp⟩ := innerSpace_poly
  obtain ⟨K_tm, hK_tm⟩ := innerTime_bound
  let C_W : ℝ := 7200
  let C_S0 : ℝ := (C_W + 2) * (K_sp : ℝ) + 1
  let C_L0 : ℝ := (C_W + 2) * (K_tm : ℝ) + 1350 + 64
  refine ⟨900, le_rfl, C_W, C_S0, C_L0, by positivity, by positivity, by positivity, ?_⟩
  intro q p e_w m hq hn hp hm hpm hew G hk₀ hh₀ hσ hg_eq hA_eq hK_eq hJ hV_eq hb_le fRem constPoly hf_len hf_lt hc_len hc_lt basePairs hbp_len hb_len hb_lt hb_qf τ n inp0
  have hn16 : 16 ≤ n := by omega
  have hn4 : 4 ≤ n := by omega
  have hsq30 : (30 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn
  have h2_ov : (2 : ℝ) ≤ overhead 1 n := two_le_overhead le_rfl (by omega)
  set M₀ := p ^ (e_w + 1)
  have hM0_pos : 1 ≤ M₀ := Nat.one_le_pow _ _ hp.pos
  obtain ⟨hValid, hm_le_n, hp_size_le, hM0_size_ov, hpsl_ov, hmb_le, _, hjwScale_le, hpadLen_ov⟩ :=
    innerCall_psl_and_jw hq hn hp hm hpm hew G hk₀ hh₀ hσ hg_eq hA_eq hK_eq hJ hV_eq hb_le
      hf_len hf_lt hc_len hc_lt hbp_len hb_len hb_lt hb_qf τ
  obtain ⟨hbases_w, haff_w⟩ :=
    innerCall_width_bases_aff hn hm_le_n hM0_size_ov G hk₀ hh₀ hσ hg_eq hA_eq hK_eq hJ hV_eq hb_le
      hc_len hc_lt hbp_len hb_len hb_lt hb_qf τ
  obtain ⟨hsign_w, hqt_w⟩ :=
    innerCall_width_sign_qt hn hM0_pos hM0_size_ov G hk₀ hh₀ hσ hg_eq hA_eq hK_eq hJ hV_eq τ
  obtain ⟨_, hC_ov, _, _, _⟩ :=
    sphereGroup_nodeCount_le_overhead (M₀ := M₀) hn16 G hk₀ hh₀ hσ hg_eq hA_eq hK_eq hJ hV_eq
  have hdim : (G.dim : ℝ) ≤ 120 * √(n : ℝ) := groupDim_le_overhead hn4 G hk₀ hh₀ hσ hg_eq
  have hf_w : ((encode fRem).width : ℝ) ≤ overhead 62 n :=
    width_encode_poly_le hn hm_le_n hM0_size_ov fRem hf_len.le hf_lt
  have hinp_p : inp0.p = p := rfl
  have hinp_e : inp0.e = e_w + 1 := rfl
  have hinp_M0 : inp0.M₀ = M₀ := rfl
  have hinp_m : inp0.m = m := rfl
  have hinp_fRem : inp0.fRem = fRem := rfl
  have hinp_dim : inp0.dim = G.dim := rfl
  have hinp_bases : inp0.bases = buildShiftedBases G.dim ((max (G.boundC M₀) 1) ^ 2 + 1) constPoly basePairs := rfl
  have hinp_signC : inp0.signConst = (G.signAff τ).const := rfl
  have hinp_signL : inp0.signLin = (G.signAff τ).coeffs := rfl
  have hinp_qt : inp0.quadTables = G.quadTables M₀ := rfl
  have hinp_aff : inp0.affIntervals = G.affIntervals (G.boundC M₀) τ := rfl
  have hinp_C : inp0.boundC = G.boundC M₀ := rfl
  have hinp_pad : inp0.pad = List.replicate inp0.padLen false := rfl
  have hinp_freq : innerFreqRadices inp0 = (G.quadTables M₀).map fun t => 8 * (G.quadTables M₀).length * (t.cutoff + 1) := rfl
  change inp0.Valid at hValid
  change (inp0.primeSearchLimit : ℝ) ≤ overhead 950 n at hpsl_ov
  change (inp0.massBits : ℝ) ≤ 110000 * (n : ℝ) at hmb_le
  change ((jwScaleRadices inp0).prod : ℝ) ≤ overhead 64 n * (n : ℝ) ^ ((SqrtTwelveRate.d n : ℝ) / 2) at hjwScale_le
  change (inp0.padLen : ℝ) ≤ overhead 7128 n at hpadLen_ov
  generalize h_inp_eq : inp0 = inp at hValid hpsl_ov hmb_le hjwScale_le hpadLen_ov hinp_p hinp_e hinp_M0 hinp_m hinp_fRem hinp_dim hinp_bases hinp_signC hinp_signL hinp_qt hinp_aff hinp_C hinp_pad hinp_freq ⊢
  clear h_inp_eq inp0
  have hwidth_ov : ((encode inp).width : ℝ) ≤ overhead C_W n := by
    have hnat_w : ∀ k : ℕ, (encode k).width = k.size + 1 := width_encode_nat
    have hpad_w : ((encode inp.pad).width : ℝ) ≤ overhead 7132 n := by
      have hw := (width_encode_bool_list inp.pad).2
      have hlen : inp.pad.length = inp.padLen := by rw [hinp_pad]; exact List.length_replicate
      rw [hlen] at hw
      have hw_r : ((encode inp.pad).width : ℝ) ≤ 4 * (inp.padLen : ℝ) + 1 := by exact_mod_cast hw
      have h1o : (1 : ℝ) ≤ overhead 7128 n := one_le_overhead (by norm_num)
      have h5o : (5 : ℝ) ≤ overhead 4 n := by
        have : (5 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ) := by norm_num
        exact this.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hsq30]))
      calc ((encode inp.pad).width : ℝ)
          ≤ 5 * overhead 7128 n := by linarith
        _ ≤ overhead 4 n * overhead 7128 n := mul_le_mul_of_nonneg_right h5o (overhead_pos _ _).le
        _ = overhead 7132 n := by rw [overhead_mul]; norm_num
    have hscalars_w :
        ((encode inp.p).width : ℝ) + ((encode inp.e).width : ℝ) + ((encode inp.M₀).width : ℝ) +
        ((encode inp.m).width : ℝ) + ((encode inp.fRem).width : ℝ) + ((encode inp.dim).width : ℝ) +
        ((encode inp.boundC).width : ℝ) + ((encode inp.totalExpBound).width : ℝ) +
        ((encode inp.massBoundB).width : ℝ) + ((encode inp.padLen).width : ℝ) ≤ overhead 7132 n := by
      have hp_w : ((encode inp.p).width : ℝ) ≤ (n : ℝ) + 1 := by rw [hinp_p, hnat_w]; exact_mod_cast Nat.add_le_add_right hp_size_le 1
      have he_w : ((encode inp.e).width : ℝ) ≤ overhead 50 n + 2 := by
        rw [hinp_e, hnat_w]; push_cast
        have hle : (e_w + 1).size ≤ e_w + 1 := Nat.size_le.mpr Nat.lt_two_pow_self
        have h1 : ((e_w + 1).size : ℝ) ≤ (e_w : ℝ) + 1 := by exact_mod_cast hle
        linarith
      have hM0_w' : ((encode inp.M₀).width : ℝ) ≤ overhead 56 n + 1 := by
        rw [hinp_M0, hnat_w]; push_cast
        have hle : M₀.size ≤ (max M₀ 1).size := Nat.size_le_size (le_max_left _ _)
        have h1 : (M₀.size : ℝ) ≤ ((max M₀ 1).size : ℝ) := by exact_mod_cast hle
        linarith
      have hm_w : ((encode inp.m).width : ℝ) ≤ (n : ℝ) + 1 := by
        rw [hinp_m, hnat_w]; have hle : m.size ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self
        exact_mod_cast (show m.size + 1 ≤ n + 1 by omega)
      have hf_w' : ((encode inp.fRem).width : ℝ) ≤ overhead 62 n := hinp_fRem ▸ hf_w
      have hdim_w : ((encode inp.dim).width : ℝ) ≤ 120 * √(n : ℝ) + 1 := by
        rw [hinp_dim, hnat_w]; push_cast
        have hle : G.dim.size ≤ G.dim := Nat.size_le.mpr Nat.lt_two_pow_self
        have h1 : (G.dim.size : ℝ) ≤ (G.dim : ℝ) := by exact_mod_cast hle
        linarith
      have hC_w : ((encode inp.boundC).width : ℝ) ≤ overhead 425 n + 1 := by
        rw [hinp_C, hnat_w]; push_cast
        have hle : (G.boundC M₀).size ≤ G.boundC M₀ := Nat.size_le.mpr Nat.lt_two_pow_self
        have h1 : ((G.boundC M₀).size : ℝ) ≤ (G.boundC M₀ : ℝ) := by exact_mod_cast hle
        linarith
      have hteb_w : ((encode inp.totalExpBound).width : ℝ) ≤ overhead 950 n + 1 := by
        rw [hnat_w]; push_cast
        have hle : inp.totalExpBound.size ≤ inp.totalExpBound := Nat.size_le.mpr Nat.lt_two_pow_self
        have hle2 : inp.totalExpBound ≤ inp.primeSearchLimit := by
          unfold NodeInput.primeSearchLimit NodeInput.coeffBoundBits; dsimp only
          have hM1 : 1 ≤ inp.M₀ := hinp_M0 ▸ hM0_pos
          have hm1 : 1 ≤ inp.m := hinp_m ▸ hm
          have hmM_sz : 1 ≤ (max (inp.m * inp.M₀) 1).size := Nat.size_pos.mpr (by omega)
          have h1 : inp.totalExpBound ≤ inp.totalExpBound * (max (inp.m * inp.M₀) 1).size := Nat.le_mul_of_pos_right _ hmM_sz
          have hsz1 : 1 ≤ 1 + (max inp.degBound 2 + 1 + (2 + inp.dim * (2 * inp.boundC + 1).size +
            inp.quadTables.length * (max inp.M₀ 1).size + inp.totalExpBound * (max (inp.m * inp.M₀) 1).size + 1)).size := by omega
          set L0 := max inp.degBound 2 + 1 + (2 + inp.dim * (2 * inp.boundC + 1).size +
            inp.quadTables.length * (max inp.M₀ 1).size + inp.totalExpBound * (max (inp.m * inp.M₀) 1).size + 1)
          have hL : inp.totalExpBound ≤ L0 := by dsimp only [L0]; omega
          exact hL.trans ((Nat.le_mul_of_pos_left L0 (by decide : 0 < 16)).trans (Nat.le_mul_of_pos_right _ hsz1))
        have h1 : (inp.totalExpBound.size : ℝ) ≤ (inp.primeSearchLimit : ℝ) := by exact_mod_cast hle.trans hle2
        linarith
      have hmass_w : ((encode inp.massBoundB).width : ℝ) ≤ 110000 * (n : ℝ) + 1 := by
        rw [hnat_w]; exact_mod_cast (by linarith : (inp.massBits : ℝ) + 1 ≤ 110000 * (n : ℝ) + 1)
      have hpl_w : ((encode inp.padLen).width : ℝ) ≤ overhead 7128 n + 1 := by
        rw [hnat_w]; push_cast
        have hle : inp.padLen.size ≤ inp.padLen := Nat.size_le.mpr Nat.lt_two_pow_self
        have h1 : (inp.padLen.size : ℝ) ≤ (inp.padLen : ℝ) := by exact_mod_cast hle
        linarith
      have h110k : 110000 * (n : ℝ) ≤ overhead 7128 n := by
        have h1 : (110000 : ℝ) ≤ overhead 2 n := by
          have : (110000 : ℝ) ≤ (2 : ℝ) ^ (17 : ℝ) := by norm_num
          exact this.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
        exact ((mul_le_mul h1 (nat_le_overhead_four (by omega)) (by positivity) (overhead_pos _ _).le).trans_eq
          (overhead_mul 2 4 n)).trans (overhead_mono (by norm_num))
      have h1o : (1 : ℝ) ≤ overhead 7128 n := one_le_overhead (by norm_num)
      have hn_le := (nat_le_overhead_four (by omega)).trans (overhead_mono (show (4:ℝ) ≤ 7128 by norm_num))
      have h50 := overhead_mono (n := n) (show (50:ℝ) ≤ 7128 by norm_num)
      have h56 := overhead_mono (n := n) (show (56:ℝ) ≤ 7128 by norm_num)
      have h62 := overhead_mono (n := n) (show (62:ℝ) ≤ 7128 by norm_num)
      have h425 := overhead_mono (n := n) (show (425:ℝ) ≤ 7128 by norm_num)
      have h950 := overhead_mono (n := n) (show (950:ℝ) ≤ 7128 by norm_num)
      have h16o : (16 : ℝ) ≤ overhead 4 n := by
        have : (16 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ) := by norm_num
        exact this.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
      have hdim_r : 120 * √(n : ℝ) ≤ overhead 7128 n := by
        have h120 : (120 : ℝ) ≤ overhead 5 n := nat_const_le_overhead hn4 (by decide)
        exact ((mul_le_mul h120 (sqrt_le_overhead_two hn4) (Real.sqrt_nonneg _) (overhead_pos _ _).le).trans_eq
          (overhead_mul 5 2 n)).trans (overhead_mono (by norm_num))
      have hsum : ((encode inp.p).width : ℝ) + ((encode inp.e).width : ℝ) + ((encode inp.M₀).width : ℝ) +
          ((encode inp.m).width : ℝ) + ((encode inp.fRem).width : ℝ) + ((encode inp.dim).width : ℝ) +
          ((encode inp.boundC).width : ℝ) + ((encode inp.totalExpBound).width : ℝ) +
          ((encode inp.massBoundB).width : ℝ) + ((encode inp.padLen).width : ℝ) ≤ 16 * overhead 7128 n := by
        linarith
      exact hsum.trans ((mul_le_mul_of_nonneg_right h16o (overhead_pos _ _).le).trans_eq (by rw [overhead_mul]; norm_num))
    have henc_inp : (encode inp).width =
        ((encode inp.p).width + (encode inp.e).width + (encode inp.M₀).width + (encode inp.m).width + 3) +
        ((encode inp.fRem).width + (encode inp.dim).width + (encode inp.bases).width + (encode inp.signConst).width + 3) + 1 +
        (((encode inp.signLin).width + (encode inp.quadTables).width + (encode inp.affIntervals).width + (encode inp.boundC).width + 3) +
         ((encode inp.totalExpBound).width + (encode inp.massBoundB).width + (encode inp.padLen).width + (encode inp.pad).width + 3) + 1) + 1 := by
      have h0 : (encode inp).width =
          ((((encode inp.p).width + ((encode inp.e).width + ((encode inp.M₀).width + (encode inp.m).width + 1) + 1) + 1) +
            ((encode inp.fRem).width + ((encode inp.dim).width + ((encode inp.bases).width + (encode inp.signConst).width + 1) + 1) + 1) + 1) +
           (((encode inp.signLin).width + ((encode inp.quadTables).width + ((encode inp.affIntervals).width + (encode inp.boundC).width + 1) + 1) + 1) +
            ((encode inp.totalExpBound).width + ((encode inp.massBoundB).width + ((encode inp.padLen).width + (encode inp.pad).width + 1) + 1) + 1) + 1) + 1) := rfl
      omega
    have h1o : (15 : ℝ) ≤ overhead 7132 n := (nat_const_le_overhead hn4 (by decide)).trans (overhead_mono (by norm_num))
    have h8o : (8 : ℝ) ≤ overhead 68 n := (nat_const_le_overhead hn4 (by decide)).trans (overhead_mono (by norm_num))
    have h120 := overhead_mono (n := n) (show (120:ℝ) ≤ 7132 by norm_num)
    have h910 := overhead_mono (n := n) (show (910:ℝ) ≤ 7132 by norm_num)
    have hbases_w' : ((encode inp.bases).width : ℝ) ≤ overhead 120 n := hinp_bases ▸ hbases_w
    have haff_w' : ((encode inp.affIntervals).width : ℝ) ≤ overhead 120 n := hinp_aff ▸ haff_w
    have hsign_w' : ((encode inp.signConst).width : ℝ) + ((encode inp.signLin).width : ℝ) ≤ overhead 120 n := by
      rw [hinp_signC, hinp_signL]; exact hsign_w
    have hqt_w' : ((encode inp.quadTables).width : ℝ) ≤ overhead 910 n := hinp_qt ▸ hqt_w
    rw [henc_inp]; push_cast
    calc _ ≤ 8 * overhead 7132 n := by linarith
      _ ≤ overhead 68 n * overhead 7132 n := mul_le_mul_of_nonneg_right h8o (overhead_pos _ _).le
      _ = overhead C_W n := by rw [overhead_mul]; dsimp only [C_W]; norm_num
  have hW2_ov : ((encode inp).width + 2 : ℝ) ≤ overhead (C_W + 2) n := by
    have h2' : (2 : ℝ) ≤ overhead C_W n := h2_ov.trans (overhead_mono (by dsimp only [C_W]; norm_num))
    calc ((encode inp).width : ℝ) + 2 ≤ 2 * overhead C_W n := by linarith
      _ ≤ overhead 2 n * overhead C_W n :=
          mul_le_mul_of_nonneg_right (h2_ov.trans (overhead_mono (by norm_num))) (overhead_pos _ _).le
      _ = overhead (C_W + 2) n := by rw [overhead_mul]; congr 1; ring
  have hSp : (innerSpace inp : ℝ) ≤ overhead C_S0 n := by
    have h1 : (innerSpace inp : ℝ) ≤ (((encode inp).width + 2 : ℕ) : ℝ) ^ K_sp := by
      exact_mod_cast hK_sp inp hValid
    push_cast at h1
    calc (innerSpace inp : ℝ) ≤ (overhead (C_W + 2) n) ^ K_sp :=
          h1.trans (pow_le_pow_left₀ (by positivity) hW2_ov K_sp)
      _ = overhead ((C_W + 2) * (K_sp : ℝ)) n := overhead_pow _ _ _
      _ ≤ overhead C_S0 n := overhead_mono (by dsimp only [C_S0]; linarith)
  have hTm : (innerTime inp : ℝ) ≤ overhead C_L0 n * nodeTime n := by
    have h1 : (innerTime inp : ℝ) ≤
        (((encode inp).width : ℝ) + 2) ^ K_tm *
        ((innerFreqRadices inp).prod : ℝ) * ((jwScaleRadices inp).prod : ℝ) := by
      have h0 : (innerTime inp : ℝ) ≤
          ((((encode inp).width + 2) ^ K_tm * (innerFreqRadices inp).prod * (jwScaleRadices inp).prod : ℕ) : ℝ) := by
        exact_mod_cast hK_tm inp hValid
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using h0
    have hW_pow : (((encode inp).width : ℝ) + 2) ^ K_tm ≤ overhead ((C_W + 2) * (K_tm : ℝ)) n := by
      calc _ ≤ (overhead (C_W + 2) n) ^ K_tm := pow_le_pow_left₀ (by positivity) hW2_ov K_tm
        _ = overhead ((C_W + 2) * (K_tm : ℝ)) n := overhead_pow _ _ _
    have hfreq : ((innerFreqRadices inp).prod : ℝ) ≤ overhead 1350 n * (SqrtTwelveRate.Y n : ℝ) ^ 4 := by
      have hV_ov : ((G.V_top + 1 : ℕ) : ℝ) ≤ overhead 830 n := by rw [hV_eq]; exact outerVTop_le_overhead hn4
      have hf := NodeInputBridge.freq_prod_le_overhead_Y4 hn16 G M₀ hh₀ hσ hg_eq hA_eq hJ hV_ov
      rw [hinp_freq]
      exact hf.trans (mul_le_mul_of_nonneg_right (overhead_mono (by norm_num)) (by positivity))
    have hloops := NodeEval.lemma_10_3_inner_loops hfreq hjwScale_le (Nat.cast_nonneg _)
    calc (innerTime inp : ℝ)
        ≤ overhead ((C_W + 2) * (K_tm : ℝ)) n * (((innerFreqRadices inp).prod : ℝ) * ((jwScaleRadices inp).prod : ℝ)) := by
          rw [mul_assoc] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right hW_pow (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      _ ≤ overhead ((C_W + 2) * (K_tm : ℝ)) n * (overhead (1350 + 64) n * nodeTime n) :=
          mul_le_mul_of_nonneg_left hloops (overhead_pos _ _).le
      _ = overhead C_L0 n * nodeTime n := by
          rw [← mul_assoc, overhead_mul]; congr 1; dsimp only [C_L0]; ring
  exact ⟨hValid, hwidth_ov, hSp, hTm⟩

end Sqrt12.OuterBudgets
