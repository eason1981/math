import Sqrt12.OuterPrepPT
import Mathlib.Tactic

/-!
# Outer Group Enumeration, Canonical Lifted Nodes, & `D_w` Factoring (`OuterGroupPT`)

Provides the four core combinatorial & arithmetic subroutines needed by `OuterQueryVM`,
each with exact algebraic specifications and `BinaryPT.P` proofs:

1. **Slope-choice enumeration (`decodeSectorCodes`, `decodeSectorFn`, `sectorChoicesCount_le_overhead`)**:
   Bijects `idx < (g + 2) ^ len` with `σ : Fin len → SectorChoice g`, proving
   `((g n + 2) ^ len : ℝ) ≤ overhead 20 n` for `len ≤ d n`.
2. **Sign-choice bitmask enumeration (`decodeTauMask`, `tauMaskValidCodes`, `sum_validTaus_eq_mask`)**:
   Bijects `mask < 2 ^ len` with `τ : Fin len → Bool`, filtering to `G.validTaus`,
   with `(2 ^ d n : ℝ) ≤ overhead 4 n`.
3. **Canonical base-`p` lifted nonzero interpolation nodes (`nodeDigits`, `nodeElem_isUnit`,
   `nodeElem_reduce_inj`, `P_nodeDigits`)**:
   Maps `r ∈ {0, ..., N - 1}` (when `N + 1 ≤ p ^ m`) to the base-`p` expansion of `r + 1`,
   giving `N` units in `LiftedRing p e_w fLift` with pairwise distinct nonzero reductions mod `f`,
   ready for `PadicLift.section7_interpolate_then_divide`.
4. **Cleared shell denominator factoring (`powModBin`, `stripFactor`, `computeDwFactor`)**:
   Computes `D_w = p ^ e_w * D'` with `¬ p ∣ D'`, `(D' : ZMod p) * (dInv : ZMod p) = 1`,
   and `(e_w : ℝ) ≤ overhead 50 n` in `BinaryPT.P` on `X_pad`.
-/

namespace Sqrt12.OuterGroupPT

open Finset BigOperators Polynomial Real
open ECSolve ECSolve.TraceCRT.BinaryPT
open ECIdentity.Sector ECIdentity.Rate
open SqrtTwelveRate
open Sqrt12.PTKit Sqrt12.ParamsPT Sqrt12.GroupLayout Sqrt12.ShellWeightPT
open Sqrt12.TateSphereBridge Sqrt12.NodeEval
open Sqrt12.SphereGroupBridge Sqrt12.SphereRecovery Sqrt12.PadicLift
open Sqrt12.OuterParams Sqrt12.OuterBudgets Sqrt12.OuterPrepPT

/-! ## Section 1: Slope-Choice Enumeration (`SectorChoice g`) -/

section SlopeEnum

/-- Encode a `SectorChoice g` as a natural number in `{0, ..., g + 1}`:
`0 = .front`, `j + 1 = .middle j`, `g + 1 = .back`. -/
def encodeSectorCode (g : ℕ) : SectorChoice g → ℕ
  | .front => 0
  | .middle j => j.val + 1
  | .back => g + 1

/-- Decode a natural number into `SectorChoice g`. -/
def decodeSectorCode (g code : ℕ) : SectorChoice g :=
  if code = 0 then .front
  else if h : code - 1 < g then .middle ⟨code - 1, h⟩
  else .back

theorem encodeSectorCode_lt (g : ℕ) (sc : SectorChoice g) : encodeSectorCode g sc < g + 2 := by
  cases sc with
  | front => simp [encodeSectorCode]
  | middle j => exact Nat.lt_trans (Nat.add_lt_add_right j.isLt 1) (Nat.lt_succ_self _)
  | back => simp [encodeSectorCode]

theorem decodeSectorCode_encodeSectorCode (g : ℕ) (sc : SectorChoice g) :
    decodeSectorCode g (encodeSectorCode g sc) = sc := by
  cases sc with
  | front => simp [encodeSectorCode, decodeSectorCode]
  | middle j =>
    have hj := j.isLt
    simp [encodeSectorCode, decodeSectorCode, hj]
  | back =>
    simp [encodeSectorCode, decodeSectorCode]

theorem encodeSectorCode_decodeSectorCode {g code : ℕ} (h : code < g + 2) :
    encodeSectorCode g (decodeSectorCode g code) = code := by
  unfold decodeSectorCode
  split_ifs with h0 h1
  · simp [encodeSectorCode, h0]
  · simp [encodeSectorCode]; omega
  · simp [encodeSectorCode]; omega

theorem decodeSectorCode_eq_front_iff {g code : ℕ} (h : code < g + 2) :
    decodeSectorCode g code = .front ↔ code = 0 := by
  constructor
  · intro hfr
    have := congrArg (encodeSectorCode g) hfr
    rw [encodeSectorCode_decodeSectorCode h] at this
    simpa [encodeSectorCode] using this
  · rintro rfl; simp [decodeSectorCode]

/-- Base-`(g + 2)` digit list of length `len` for `idx`. -/
def decodeSectorCodes (g len idx : ℕ) : List ℕ :=
  List.ofFn fun ν : Fin len => (idx / (g + 2) ^ ν.val) % (g + 2)

/-- Decoded slope list `List (SectorChoice g)` of length `len`. -/
def decodeSectorList (g len idx : ℕ) : List (SectorChoice g) :=
  (decodeSectorCodes g len idx).map (decodeSectorCode g)

/-- Decoded slope tuple `Fin len → SectorChoice g`. -/
def decodeSectorFn (g len idx : ℕ) : Fin len → SectorChoice g :=
  fun ν => decodeSectorCode g ((idx / (g + 2) ^ ν.val) % (g + 2))

theorem decodeSectorList_eq_ofFn (g len idx : ℕ) :
    decodeSectorList g len idx = List.ofFn (decodeSectorFn g len idx) := by
  unfold decodeSectorList decodeSectorCodes decodeSectorFn
  rw [List.map_ofFn]; rfl

theorem decodeSectorCodes_length (g len idx : ℕ) :
    (decodeSectorCodes g len idx).length = len := by
  simp [decodeSectorCodes]

theorem decodeSectorList_length (g len idx : ℕ) :
    (decodeSectorList g len idx).length = len := by
  simp [decodeSectorList, decodeSectorCodes]

theorem decodeSectorCodes_lt {g len idx : ℕ} :
    ∀ c ∈ decodeSectorCodes g len idx, c < g + 2 := by
  intro c hc
  simp only [decodeSectorCodes, List.mem_ofFn] at hc
  obtain ⟨ν, rfl⟩ := hc
  exact Nat.mod_lt _ (by omega)

/-- Base-`b` digit encoding `Fin len → ℕ` into `< b ^ len`. -/
private def baseEncode (b : ℕ) : ∀ {len : ℕ}, (Fin len → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, f => f 0 + b * baseEncode b (fun i => f i.succ)

private theorem baseEncode_lt {b : ℕ} (hb : 0 < b) :
    ∀ {len : ℕ} (f : Fin len → ℕ), (∀ i, f i < b) → baseEncode b f < b ^ len
  | 0, _, _ => by simp [baseEncode]
  | n + 1, f, hf => by
    simp only [baseEncode, pow_succ']
    have h0 := hf 0
    have hrec := baseEncode_lt hb (fun i : Fin n => f i.succ) (fun i => hf i.succ)
    have hmul : b * (baseEncode b (fun i : Fin n => f i.succ) + 1) ≤ b * b ^ n :=
      Nat.mul_le_mul_left b hrec
    rw [Nat.mul_add, mul_one] at hmul
    omega

private theorem baseEncode_digit {b : ℕ} (hb : 0 < b) :
    ∀ {len : ℕ} (f : Fin len → ℕ) (_ : ∀ i, f i < b) (i : Fin len),
      (baseEncode b f / b ^ i.val) % b = f i
  | 0, _, _, i => i.elim0
  | n + 1, f, hf, i => by
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.val_zero, pow_zero, Nat.div_one, baseEncode]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
    · intro j
      simp only [Fin.val_succ, pow_succ', baseEncode]
      rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (hf 0), zero_add]
      exact baseEncode_digit hb (fun k => f k.succ) (fun k => hf k.succ) j

private theorem baseEncode_decode {b : ℕ} (hb : 0 < b) :
    ∀ {len : ℕ} {idx : ℕ} (_ : idx < b ^ len),
      baseEncode b (fun i : Fin len => (idx / b ^ i.val) % b) = idx
  | 0, idx, h => by simp only [pow_zero] at h; simp [baseEncode]; omega
  | n + 1, idx, h => by
    simp only [baseEncode, Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ, pow_succ']
    have hdiv_lt : idx / b < b ^ n := by
      rw [Nat.div_lt_iff_lt_mul hb]
      simpa [pow_succ', mul_comm] using h
    have hshift : (fun i : Fin n => (idx / (b * b ^ i.val)) % b) =
        (fun i : Fin n => ((idx / b) / b ^ i.val) % b) := by
      funext i; rw [Nat.div_div_eq_div_mul]
    rw [hshift, baseEncode_decode hb hdiv_lt, Nat.mod_add_div]

/-- Exact bijection between `Fin ((g + 2) ^ len)` and `Fin len → SectorChoice g`. -/
def sectorChoiceEquiv (g len : ℕ) : Fin ((g + 2) ^ len) ≃ (Fin len → SectorChoice g) where
  toFun idx := decodeSectorFn g len idx.val
  invFun σ := ⟨baseEncode (g + 2) (fun ν => encodeSectorCode g (σ ν)),
    baseEncode_lt (by omega) _ (fun ν => encodeSectorCode_lt g (σ ν))⟩
  left_inv idx := by
    apply Fin.ext
    dsimp only [decodeSectorFn]
    have hfun : (fun ν : Fin len => encodeSectorCode g (decodeSectorCode g ((idx.val / (g + 2) ^ ν.val) % (g + 2)))) =
        (fun ν : Fin len => (idx.val / (g + 2) ^ ν.val) % (g + 2)) := by
      funext ν; exact encodeSectorCode_decodeSectorCode (Nat.mod_lt _ (by omega))
    rw [hfun]
    exact baseEncode_decode (by omega) idx.isLt
  right_inv σ := by
    funext ν
    dsimp only [decodeSectorFn]
    rw [baseEncode_digit (by omega) _ (fun i => encodeSectorCode_lt g (σ i)) ν]
    exact decodeSectorCode_encodeSectorCode g (σ ν)

/-- Sum over all slope choices `σ : Fin len → SectorChoice g` equals the `Finset.range` sum over `idx < (g + 2) ^ len`. -/
theorem sum_sectorChoices_eq_range {M : Type*} [AddCommMonoid M] (g len : ℕ)
    (F : (Fin len → SectorChoice g) → M) :
    (∑ σ : Fin len → SectorChoice g, F σ) =
      ∑ idx ∈ Finset.range ((g + 2) ^ len), F (decodeSectorFn g len idx) := by
  rw [← (sectorChoiceEquiv g len).sum_comp]
  dsimp only [sectorChoiceEquiv, Equiv.coe_fn_mk]
  rw [Fin.sum_univ_eq_sum_range (fun idx => F (decodeSectorFn g len idx))]

/-- Asymptotic count bound: `((g n + 2) ^ len : ℝ) ≤ overhead 20 n` for `n ≥ 900` and `len ≤ d n`! -/
theorem sectorChoicesCount_le_overhead {n len : ℕ} (hn : 900 ≤ n) (hlen : len ≤ SqrtTwelveRate.d n) :
    (((SqrtTwelveRate.g n + 2) ^ len : ℕ) : ℝ) ≤ overhead 20 n := by
  have hn4 : 4 ≤ n := by omega
  have hn1 : 1 < n := by omega
  have hsq30 : (30 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn
  have hlog_ge9 : (9 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    have h512 : (2 : ℝ) ^ (9 : ℝ) = 512 := by norm_num
    rw [h512]; exact_mod_cast (show 512 ≤ n by omega)
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by linarith only [hlog_ge9]
  have hlog_pos : (0 : ℝ) < Real.logb 2 (n : ℝ) := by linarith only [hlog_ge9]
  have hrt_log_ge3 : (3 : ℝ) ≤ √(Real.logb 2 (n : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) hlog_pos.le]; norm_num; exact hlog_ge9
  have hcl_ge1 : 1 ≤ Nat.clog 2 n := by
    have : 2 ^ 0 < n := by omega
    exact (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr this
  have hclog_le_log : (Nat.clog 2 n : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := by
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n := Nat.pow_pred_clog_lt_self 2 hn1
    have h1 : ((Nat.clog 2 n - 1 : ℕ) : ℝ) < Real.logb 2 (n : ℝ) := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity), Real.rpow_natCast]
      exact_mod_cast hlt
    rw [Nat.cast_sub hcl_ge1, Nat.cast_one] at h1
    linarith only [h1, hlog_ge1]
  have hrt_cl : √(Nat.clog 2 n : ℝ) ≤ 2 * √(Real.logb 2 (n : ℝ)) := by
    calc √(Nat.clog 2 n : ℝ) ≤ √(2 * Real.logb 2 (n : ℝ)) := Real.sqrt_le_sqrt hclog_le_log
      _ = √2 * √(Real.logb 2 (n : ℝ)) := Real.sqrt_mul (by norm_num) _
      _ ≤ 2 * √(Real.logb 2 (n : ℝ)) := by
          have h2 : √(2 : ℝ) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
          exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
  have hg2_le : ((SqrtTwelveRate.g n + 2 : ℕ) : ℝ) ≤ 4 * √(Real.logb 2 (n : ℝ)) := by
    have hg := g_le_sqrt_log hn4
    push_cast; linarith only [hg, hrt_cl, hrt_log_ge3]
  have hlog_g2 : Real.logb 2 ((SqrtTwelveRate.g n + 2 : ℕ) : ℝ) ≤ 2 + 2 * √(Real.logb 2 (n : ℝ)) := by
    have h1 : Real.logb 2 ((SqrtTwelveRate.g n + 2 : ℕ) : ℝ) ≤ Real.logb 2 (4 * √(Real.logb 2 (n : ℝ))) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hg2_le
    have h4 : Real.logb 2 (4 : ℝ) = 2 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
    have hsplit : Real.logb 2 (4 * √(Real.logb 2 (n : ℝ))) = 2 + Real.logb 2 (Real.logb 2 (n : ℝ)) / 2 := by
      rw [Real.logb_mul (by norm_num) (by positivity), h4, Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos hlog_pos]
      ring
    have hll := JointWindows.log₂_log₂_le hn1
    linarith only [h1, hsplit, hll]
  have hd_le : (SqrtTwelveRate.d n : ℝ) ≤ 4 * √(n : ℝ) / √(Real.logb 2 (n : ℝ)) + 1 := by
    have h1 : (SqrtTwelveRate.d n : ℝ) < √12 * raw n + 1 :=
      Nat.ceil_lt_add_one (by unfold raw; positivity)
    have h12 : √(12 : ℝ) ≤ 4 := by have := SqrtTwelveRate.below_four; linarith
    have hlog_le_cl : Real.logb 2 (n : ℝ) ≤ (Nat.clog 2 n : ℝ) := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast]
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
    have hraw : raw n ≤ √(n : ℝ) / √(Real.logb 2 (n : ℝ)) := by
      unfold raw
      rw [Real.sqrt_div (Nat.cast_nonneg n)]
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hlog_pos)
        (Real.sqrt_le_sqrt hlog_le_cl)
    have hmul : √12 * raw n ≤ 4 * √(n : ℝ) / √(Real.logb 2 (n : ℝ)) := by
      calc √12 * raw n ≤ 4 * raw n := mul_le_mul_of_nonneg_right h12 (by unfold raw; positivity)
        _ ≤ 4 * (√(n : ℝ) / √(Real.logb 2 (n : ℝ))) := mul_le_mul_of_nonneg_left hraw (by norm_num)
        _ = 4 * √(n : ℝ) / √(Real.logb 2 (n : ℝ)) := by ring
    linarith only [h1, hmul]
  have hlen_r : (len : ℝ) ≤ 4 * √(n : ℝ) / √(Real.logb 2 (n : ℝ)) + 1 :=
    (by exact_mod_cast hlen : (len : ℝ) ≤ (SqrtTwelveRate.d n : ℝ)).trans hd_le
  have hlog_base_nn : 0 ≤ Real.logb 2 ((SqrtTwelveRate.g n + 2 : ℕ) : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ SqrtTwelveRate.g n + 2 by omega))
  have hrt_log_le_sqrt : √(Real.logb 2 (n : ℝ)) ≤ 2 * √(n : ℝ) := by
    have h1 := JointWindows.log₂_le_four_sqrt n
    have h2 : √(Real.logb 2 (n : ℝ)) ≤ Real.logb 2 (n : ℝ) := by
      rw [Real.sqrt_le_left hlog_pos.le]; nlinarith only [hlog_ge1]
    have h3 : √(Real.logb 2 (n : ℝ)) ≤ √(4 * √(n : ℝ)) := Real.sqrt_le_sqrt h1
    have h4 : √(4 * √(n : ℝ)) ≤ 2 * √(n : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      have : (1 : ℝ) ≤ √(n : ℝ) := by linarith only [hsq30]
      nlinarith only [this]
    exact h3.trans h4
  have hexp : (len : ℝ) * Real.logb 2 ((SqrtTwelveRate.g n + 2 : ℕ) : ℝ) ≤ 20 * √(n : ℝ) := by
    have hmul := mul_le_mul hlen_r hlog_g2 hlog_base_nn (by positivity)
    have hterm1 : (4 * √(n : ℝ) / √(Real.logb 2 (n : ℝ))) * (2 + 2 * √(Real.logb 2 (n : ℝ))) ≤ 11 * √(n : ℝ) := by
      have hdiv : 4 * √(n : ℝ) / √(Real.logb 2 (n : ℝ)) * (2 * √(Real.logb 2 (n : ℝ))) = 8 * √(n : ℝ) := by
        field_simp [ne_of_gt (Real.sqrt_pos.mpr hlog_pos)]
        ring
      have hdiv2 : 4 * √(n : ℝ) / √(Real.logb 2 (n : ℝ)) * 2 ≤ 3 * √(n : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (Real.sqrt_pos.mpr hlog_pos)]
        have := mul_le_mul_of_nonneg_left hrt_log_ge3 (show (0 : ℝ) ≤ 3 * √(n : ℝ) by positivity)
        linarith only [this, Real.sqrt_nonneg (n : ℝ)]
      linarith only [hdiv, hdiv2]
    have hterm2 : 1 * (2 + 2 * √(Real.logb 2 (n : ℝ))) ≤ 9 * √(n : ℝ) := by
      linarith only [hrt_log_le_sqrt, hsq30]
    have hsplit : (4 * √(n : ℝ) / √(Real.logb 2 (n : ℝ)) + 1) * (2 + 2 * √(Real.logb 2 (n : ℝ))) =
        (4 * √(n : ℝ) / √(Real.logb 2 (n : ℝ))) * (2 + 2 * √(Real.logb 2 (n : ℝ))) +
        1 * (2 + 2 * √(Real.logb 2 (n : ℝ))) := by ring
    linarith only [hmul, hsplit, hterm1, hterm2]
  have hbase_pos : (0 : ℝ) < ((SqrtTwelveRate.g n + 2 : ℕ) : ℝ) := by positivity
  calc (((SqrtTwelveRate.g n + 2) ^ len : ℕ) : ℝ)
      = ((SqrtTwelveRate.g n + 2 : ℕ) : ℝ) ^ (len : ℝ) := by rw [Nat.cast_pow, Real.rpow_natCast]
    _ = ((2 : ℝ) ^ Real.logb 2 ((SqrtTwelveRate.g n + 2 : ℕ) : ℝ)) ^ (len : ℝ) := by
        rw [Real.rpow_logb (by norm_num) (by norm_num) hbase_pos]
    _ = (2 : ℝ) ^ ((len : ℝ) * Real.logb 2 ((SqrtTwelveRate.g n + 2 : ℕ) : ℝ)) := by
        rw [← Real.rpow_mul (by norm_num), mul_comm]
    _ ≤ overhead 20 n := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

/-- `BinaryPT.P` computability of `decodeSectorCodes g len idx` when `len` is `Small X`. -/
theorem P_decodeSectorCodes {I : Type} {X : I → Tree} {g len idx : I → ℕ}
    (hg : P X g) (hlen : P X len) (hslen : Small X len) (hidx : P X idx) :
    P X (fun i => decodeSectorCodes (g i) (len i) (idx i)) := by
  -- Compute by iterative division `idx := idx / (g + 2)` in `len` steps!
  have haux : ∀ (b l x : ℕ),
      decodeSectorCodes (b - 2) l x =
        (if 2 ≤ b then
          ((List.range l).foldl (fun (acc : ℕ × List ℕ) _ => (acc.1 / b, acc.2 ++ [acc.1 % b])) (x, [])).2
        else decodeSectorCodes (b - 2) l x) := by
    intro b l x; split_ifs with hb
    · have hb_eq : b - 2 + 2 = b := by omega
      have hfold : ∀ (k : ℕ) (y : ℕ) (pref : List ℕ),
          ((List.range k).foldl (fun (acc : ℕ × List ℕ) _ => (acc.1 / b, acc.2 ++ [acc.1 % b])) (y, pref)) =
            (y / b ^ k, pref ++ List.ofFn fun ν : Fin k => (y / b ^ ν.val) % b) := by
        intro k; induction k with
        | zero => intro y pref; simp
        | succ k ih =>
          intro y pref
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
          dsimp only
          apply Prod.ext
          · dsimp only; rw [Nat.div_div_eq_div_mul, pow_succ]
          · dsimp only; rw [List.append_assoc, List.ofFn_succ', List.concat_eq_append]
            simp only [Fin.val_castSucc, Fin.val_last]
      rw [hfold, List.nil_append]
      unfold decodeSectorCodes; simp only [hb_eq]
    · rfl
  have hbase : P X (fun i => g i + 2) := hg.nadd (P.const X 2)
  have hstep := (hlen.range hslen).foldl_of_step (hidx.pair (P.const X ([] : List ℕ)))
    (f := fun i (acc : ℕ × List ℕ) (_ : ℕ) => (acc.1 / (g i + 2), acc.2 ++ [acc.1 % (g i + 2)]))
    (by
      intro J Y σ hσ _ _ _ hacc _
      exact (hacc.fst.ndiv (hbase.pull hσ)).pair
        (hacc.snd.append ((hacc.fst.nmod (hbase.pull hσ)).cons (P.const Y []))))
    (by
      obtain ⟨m, hm⟩ := ((hidx.bitSize.add (Small.const X 4)).add
        (hslen.mul (hidx.bitSize.add (Small.const X 6)))).add (Small.const X 10)
      refine ⟨m, fun i j hj => ?_⟩
      have hfold_val : ∀ k,
          ((List.range k).foldl (fun (acc : ℕ × List ℕ) _ => (acc.1 / (g i + 2), acc.2 ++ [acc.1 % (g i + 2)])) (idx i, [])) =
            (idx i / (g i + 2) ^ k, List.ofFn fun ν : Fin k => (idx i / (g i + 2) ^ ν.val) % (g i + 2)) := by
        intro k
        have h := haux (g i + 2) k (idx i)
        simp only [Nat.add_sub_cancel, show 2 ≤ g i + 2 by omega, ↓reduceIte] at h
        have hfst : ∀ l, ((List.range l).foldl (fun (acc : ℕ × List ℕ) _ => (acc.1 / (g i + 2), acc.2 ++ [acc.1 % (g i + 2)])) (idx i, [])).1 = idx i / (g i + 2) ^ l := by
          intro l; induction l with
          | zero => simp
          | succ l ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; dsimp only; rw [ih, Nat.div_div_eq_div_mul, pow_succ]
        exact Prod.ext (hfst k) h.symm
      rw [List.take_range]
      have hmin : min j (len i) ≤ len i := Nat.min_le_right _ _
      rw [hfold_val (min j (len i))]
      have hw1 : (encode (idx i / (g i + 2) ^ min j (len i))).width ≤ (idx i).size + 1 := by
        rw [width_encode_nat]; exact Nat.succ_le_succ (Nat.size_le_size (Nat.div_le_self _ _))
      have hw2 : (encode (List.ofFn fun ν : Fin (min j (len i)) => (idx i / (g i + 2) ^ ν.val) % (g i + 2))).width ≤
          min j (len i) * ((idx i).size + 2) + 1 := by
        refine (width_encode_list_le _ (w := (idx i).size + 1) (fun x hx => ?_)).trans (by simp)
        simp only [List.mem_ofFn] at hx; obtain ⟨ν, rfl⟩ := hx
        rw [width_encode_nat]
        exact Nat.succ_le_succ (Nat.size_le_size ((Nat.mod_le _ _).trans (Nat.div_le_self _ _)))
      have hpair : (encode (idx i / (g i + 2) ^ min j (len i),
          List.ofFn fun ν : Fin (min j (len i)) => (idx i / (g i + 2) ^ ν.val) % (g i + 2))).width =
          (encode (idx i / (g i + 2) ^ min j (len i))).width +
          (encode (List.ofFn fun ν : Fin (min j (len i)) => (idx i / (g i + 2) ^ ν.val) % (g i + 2))).width + 1 := rfl
      rw [hpair]
      have hmi := hm i; dsimp only at hmi
      have hmul : min j (len i) * ((idx i).size + 2) ≤ len i * ((idx i).size + 6) :=
        Nat.mul_le_mul hmin (by omega)
      omega)
  exact hstep.snd.congr fun i => by
    have h := haux (g i + 2) (len i) (idx i)
    simp only [Nat.add_sub_cancel, show 2 ≤ g i + 2 by omega, ↓reduceIte] at h
    exact h.symm

end SlopeEnum

/-! ## Section 2: Sign-Choice Bitmask Enumeration (`G.validTaus`) -/

section TauEnum

/-- Decode bitmask `mask < 2 ^ len` into `τ : Fin len → Bool`. -/
def decodeTauMask (len mask : ℕ) : Fin len → Bool :=
  fun ν => mask.testBit ν.val

/-- Check if bitmask `mask` is valid for slope code list `σCodes` (no `.front` code `0` has bit `true`). -/
def tauMaskValidCodes (σCodes : List ℕ) (mask : ℕ) : Bool :=
  (List.range σCodes.length).all fun ν => !((σCodes.getD ν 0 == 0) && mask.testBit ν)

private def maskEncode : ∀ {len : ℕ}, (Fin len → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, τ => (if τ 0 then 1 else 0) + 2 * maskEncode (fun i => τ i.succ)

private theorem maskEncode_lt : ∀ {len : ℕ} (τ : Fin len → Bool), maskEncode τ < 2 ^ len
  | 0, _ => by simp [maskEncode]
  | n + 1, τ => by
    simp only [maskEncode, pow_succ']
    have hrec := maskEncode_lt (fun i : Fin n => τ i.succ)
    cases τ 0 <;> simp <;> omega

private theorem maskEncode_testBit : ∀ {len : ℕ} (τ : Fin len → Bool) (i : Fin len),
    (maskEncode τ).testBit i.val = τ i
  | 0, _, i => i.elim0
  | n + 1, τ, i => by
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.val_zero, maskEncode, Nat.testBit_zero]
      cases τ 0 <;> simp [Nat.add_mul_mod_self_left]
    · intro j
      simp only [Fin.val_succ, maskEncode, Nat.testBit_succ]
      have hdiv : ((if τ 0 then 1 else 0) + 2 * maskEncode fun k : Fin n => τ k.succ) / 2 =
          maskEncode (fun k : Fin n => τ k.succ) := by
        cases τ 0
        · simp
        · simp; omega
      rw [hdiv]
      exact maskEncode_testBit (fun k => τ k.succ) j

private theorem maskEncode_decode : ∀ {len mask : ℕ}, mask < 2 ^ len →
    maskEncode (decodeTauMask len mask) = mask
  | 0, mask, h => by simp only [pow_zero] at h; simp [maskEncode]; omega
  | n + 1, mask, h => by
    simp only [maskEncode, decodeTauMask, Fin.val_zero, Fin.val_succ, Nat.testBit_zero, Nat.testBit_succ]
    have hdiv_lt : mask / 2 < 2 ^ n := by rw [pow_succ'] at h; omega
    have hrec := maskEncode_decode (len := n) (mask := mask / 2) hdiv_lt
    unfold decodeTauMask at hrec
    rw [hrec]
    have hmod : mask % 2 = 0 ∨ mask % 2 = 1 := by omega
    rcases hmod with hm | hm <;> simp [hm] <;> omega

/-- Exact bijection between `Fin (2 ^ len)` and `Fin len → Bool`. -/
def tauMaskEquiv (len : ℕ) : Fin (2 ^ len) ≃ (Fin len → Bool) where
  toFun m := decodeTauMask len m.val
  invFun τ := ⟨maskEncode τ, maskEncode_lt τ⟩
  left_inv m := Fin.ext (maskEncode_decode m.isLt)
  right_inv τ := by funext ν; exact maskEncode_testBit τ ν

theorem tauMaskValidCodes_iff (G : GroupSpec) (σCodes : List ℕ)
    (hlen : σCodes.length = G.σ.length)
    (hlt : ∀ c ∈ σCodes, c < G.g + 2)
    (heq : G.σ = σCodes.map (decodeSectorCode G.g)) (mask : ℕ) :
    tauMaskValidCodes σCodes mask = true ↔ decodeTauMask G.σ.length mask ∈ G.validTaus := by
  unfold tauMaskValidCodes GroupSpec.validTaus
  simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_eq_false_iff_ne, Finset.mem_filter, Finset.mem_univ, true_and, decodeTauMask]
  constructor
  · intro hall ν hfr
    have hν : ν.val < σCodes.length := by omega
    have hget : G.σ[ν.val]'ν.isLt = decodeSectorCode G.g (σCodes[ν.val]'hν) := by
      simp [heq]
    rw [hget, decodeSectorCode_eq_front_iff (hlt _ (List.getElem_mem hν))] at hfr
    have h1 := hall ν.val hν
    rw [List.getD_eq_getElem _ _ hν] at h1
    rcases h1 with hne | hf
    · exact absurd hfr hne
    · exact hf
  · intro hall ν hν
    by_cases h0 : σCodes.getD ν 0 = 0
    · right
      have hν' : ν < G.σ.length := by omega
      rw [List.getD_eq_getElem _ _ hν] at h0
      have hfr : G.σ[ν]'hν' = .front := by
        simp [heq, h0, decodeSectorCode]
      exact hall ⟨ν, hν'⟩ hfr
    · exact Or.inl h0

/-- Exact sum over `τ ∈ G.validTaus` rewritten as a `Finset.range (2 ^ G.σ.length)` bitmask loop. -/
theorem sum_validTaus_eq_mask {M : Type*} [AddCommMonoid M] (G : GroupSpec)
    (σCodes : List ℕ) (hlen : σCodes.length = G.σ.length)
    (hlt : ∀ c ∈ σCodes, c < G.g + 2) (heq : G.σ = σCodes.map (decodeSectorCode G.g))
    (F : (Fin G.σ.length → Bool) → M) :
    (∑ τ ∈ G.validTaus, F τ) =
      ∑ mask ∈ Finset.range (2 ^ G.σ.length),
        if tauMaskValidCodes σCodes mask then F (decodeTauMask G.σ.length mask) else 0 := by
  have hfilt : G.validTaus = Finset.univ.filter (fun τ => τ ∈ G.validTaus) := by
    ext τ; simp
  rw [hfilt, Finset.sum_filter, ← (tauMaskEquiv G.σ.length).sum_comp]
  dsimp only [tauMaskEquiv, Equiv.coe_fn_mk]
  refine (Fin.sum_univ_eq_sum_range (fun mask =>
    if decodeTauMask G.σ.length mask ∈ G.validTaus then F (decodeTauMask G.σ.length mask) else 0)
    (2 ^ G.σ.length)).trans ?_
  refine Finset.sum_congr rfl fun mask _ => ?_
  by_cases hv : tauMaskValidCodes σCodes mask = true
  · rw [if_pos hv, if_pos ((tauMaskValidCodes_iff G σCodes hlen hlt heq mask).mp hv)]
  · rw [if_neg hv, if_neg (mt (tauMaskValidCodes_iff G σCodes hlen hlt heq mask).mpr hv)]

theorem two_pow_d_le_overhead {n : ℕ} (hn : 4 ≤ n) :
    ((2 ^ SqrtTwelveRate.d n : ℕ) : ℝ) ≤ overhead 4 n := by
  have hd := d_le_four_sqrt hn
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hd

/-- `BinaryPT.P` computability of `tauMaskValidCodes σCodes mask`. -/
theorem P_tauMaskValidCodes {I : Type} {X : I → Tree} {σCodes : I → List ℕ} {mask : I → ℕ}
    (hσ : P X σCodes) (hmask : P X mask) :
    P X (fun i => tauMaskValidCodes (σCodes i) (mask i)) := by
  unfold tauMaskValidCodes
  have hbit : ∀ {J : Type} {Y : J → Tree} {τ : J → I} (_ : TraceCRT.BinaryPT.Sub X Y τ)
      {ν : J → ℕ} (_ : ∀ j, ν j ∈ List.range (σCodes (τ j)).length),
      P Y ν → P Y (fun j => !(((σCodes (τ j)).getD (ν j) 0 == 0) && (mask (τ j)).testBit (ν j))) := by
    intro J Y τ hτ ν hν_mem hν
    have hν_sm : Small Y ν := (hσ.length_small.pull hτ).mono fun j => (List.mem_range.mp (hν_mem j)).le
    have hget : P Y (fun j => (σCodes (τ j)).getD (ν j) 0) :=
      ((hσ.pull hτ).get? hν).getD (P.const Y 0) |>.congr fun j => (List.getD_eq_getElem?_getD).symm
    have htb : P Y (fun j => (mask (τ j)).testBit (ν j)) := by
      -- `mask.testBit ν = ((mask / 2 ^ ν) % 2 == 1)`!
      have hpow : P Y (fun j => 2 ^ (ν j)) := (P.const Y 2).npow hν hν_sm
      exact (((hmask.pull hτ).ndiv hpow).nmod (P.const Y 2)).eq (P.const Y 1) |>.congr fun j => by
        simp [Nat.testBit_eq_decide_div_mod_eq]
    exact ((hget.eq (P.const Y 0)).band htb).bnot
  have hmap := (hσ.length.range hσ.length_small).map
    (f := fun i ν => !(((σCodes i).getD ν 0 == 0) && (mask i).testBit ν))
    fun {J Y τ} hτ ν hν_mem hν => hbit hτ hν_mem hν
  refine hmap.foldl_of_step (P.const X true) (f := fun _ a b => a && b)
    (by intro _ _ _ _ _ _ _ ha hb; exact ha.band hb)
    ⟨2, fun i _ _ => by
      have hw : ∀ b : Bool, (encode b).width ≤ 3 := fun b => by cases b <;> decide
      have hsq : 4 ≤ ((X i).width + 2) ^ 2 := Nat.pow_le_pow_left (by omega : 2 ≤ (X i).width + 2) 2
      exact (hw _).trans (by omega)⟩ |>.congr fun i => by
    suffices ∀ l : List Bool, l.foldl (fun a b => a && b) true = l.all id by
      rw [this, List.all_map]; rfl
    intro l; induction l with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.foldl_cons, Bool.true_and, List.all_cons, id_eq]
      cases b
      · simp only [Bool.false_and]
        clear ih; induction bs with
        | nil => rfl
        | cons _ _ ih2 => simpa using ih2
      · simpa using ih

end TauEnum

/-! ## Section 3: Canonical Base-`p` Lifted Nonzero Interpolation Nodes -/

section CanonicalNodes

/-- Base-`p` digit expansion of `r + 1` of length `m`. -/
def nodeDigits (p m r : ℕ) : List ℕ :=
  List.ofFn fun i : Fin m => ((r + 1) / p ^ i.val) % p

theorem nodeDigits_length (p m r : ℕ) : (nodeDigits p m r).length = m := by
  simp [nodeDigits]

theorem nodeDigits_lt {p m r : ℕ} (hp : 0 < p) : ∀ d ∈ nodeDigits p m r, d < p := by
  intro d hd
  simp only [nodeDigits, List.mem_ofFn] at hd
  obtain ⟨i, rfl⟩ := hd
  exact Nat.mod_lt _ hp

theorem nodeDigits_lt_pow {p e_w m r : ℕ} (hp : 0 < p) :
    ∀ d ∈ nodeDigits p m r, d < p ^ (e_w + 1) := fun d hd =>
  (nodeDigits_lt hp d hd).trans_le (Nat.le_self_pow (by omega) p)

theorem nodeDigits_inj {p m r₁ r₂ : ℕ} (hp : 0 < p)
    (h1 : r₁ + 1 < p ^ m) (h2 : r₂ + 1 < p ^ m)
    (heq : nodeDigits p m r₁ = nodeDigits p m r₂) : r₁ = r₂ := by
  have hfun : (fun i : Fin m => ((r₁ + 1) / p ^ i.val) % p) =
      (fun i : Fin m => ((r₂ + 1) / p ^ i.val) % p) := by
    funext i
    have h := congrArg (fun l => l.getD i.val 0) heq
    simp only [nodeDigits, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some] at h
    exact h
  have h1' := baseEncode_decode hp h1
  have h2' := baseEncode_decode hp h2
  rw [hfun] at h1'
  omega

theorem nodeDigits_ne_zero {p m r : ℕ} (hp : 0 < p) (hr : r + 1 < p ^ m) :
    ∃ i : Fin m, (nodeDigits p m r).getD i.val 0 ≠ 0 := by
  by_contra hall
  push Not at hall
  have h0 : (fun i : Fin m => ((r + 1) / p ^ i.val) % p) = fun _ => 0 := by
    funext i
    have h := hall i
    simp only [nodeDigits, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some] at h
    exact h
  have h1 := baseEncode_decode hp hr
  rw [h0] at h1
  have hzero : ∀ k, baseEncode p (fun _ : Fin k => 0) = 0 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => simp [baseEncode, ih]
  rw [hzero] at h1
  omega

/-- Lifted ring element represented by `nodeDigits p m r`. -/
noncomputable def nodeElem {p e_w : ℕ} (fLift : (ZMod (p ^ (e_w + 1)))[X]) (m r : ℕ) :
    LiftedRing p e_w fLift :=
  AdjoinRoot.mk fLift (NodeTypes.listToPolyZMod (p ^ (e_w + 1)) (nodeDigits p m r))

private lemma listToPolyZMod_coeff (M₀ : ℕ) (cs : List ℕ) (k : ℕ) :
    (NodeTypes.listToPolyZMod M₀ cs).coeff k = ((cs.getD k 0 : ℕ) : ZMod M₀) := by
  unfold NodeTypes.listToPolyZMod
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k < cs.length
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hne; simp [Polynomial.coeff_monomial, hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
  · rw [Finset.sum_eq_zero, List.getD_eq_default _ _ (Nat.not_lt.mp hk), Nat.cast_zero]
    intro b hb
    have hlt : b < cs.length := Finset.mem_range.mp hb
    have hne : b ≠ k := by omega
    simp [Polynomial.coeff_monomial, hne]

private lemma listToPolyZMod_map_redCoeff (p e_w : ℕ) (cs : List ℕ) :
    (NodeTypes.listToPolyZMod (p ^ (e_w + 1)) cs).map (redCoeff p e_w) =
      NodeTypes.listToPolyZMod p cs := by
  ext k
  rw [Polynomial.coeff_map, listToPolyZMod_coeff, listToPolyZMod_coeff, map_natCast]

private lemma listToPolyZMod_natDegree_lt {p : ℕ} [Fact p.Prime] {cs : List ℕ} {m : ℕ}
    (hlen : cs.length = m) :
    (NodeTypes.listToPolyZMod p cs).degree < (m : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro k hk
  rw [listToPolyZMod_coeff, List.getD_eq_default _ _ (by omega), Nat.cast_zero]

private lemma adjoinRoot_mk_eq_iff_of_deg_lt {K : Type*} [Field K] {f : K[X]}
    {P Q : K[X]} (hP : P.degree < f.degree) (hQ : Q.degree < f.degree) :
    AdjoinRoot.mk f P = AdjoinRoot.mk f Q ↔ P = Q := by
  constructor
  · intro h
    have hdvd : f ∣ (P - Q) := by
      rw [← AdjoinRoot.mk_eq_zero, map_sub, sub_eq_zero]; exact h
    by_contra hne
    have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_sub : (P - Q).degree < f.degree := lt_of_le_of_lt (Polynomial.degree_sub_le P Q) (max_lt hP hQ)
    have hle := Polynomial.degree_le_of_dvd hdvd hsub_ne
    exact not_lt_of_ge hle hdeg_sub
  · rintro rfl; rfl

theorem nodeElem_reduce_ne_zero {p e_w m r : ℕ} [Fact p.Prime]
    {fLift : (ZMod (p ^ (e_w + 1)))[X]} {f : (ZMod p)[X]}
    (hlift : fLift.map (redCoeff p e_w) = f) (hf_ne : f ≠ 0) (hdeg : f.natDegree = m)
    (hr : r + 1 < p ^ m) :
    reduce hlift (nodeElem fLift m r) ≠ 0 := by
  unfold nodeElem
  rw [reduce_mk, listToPolyZMod_map_redCoeff]
  have hdeg_f : f.degree = (m : WithBot ℕ) := by rw [Polynomial.degree_eq_natDegree hf_ne, hdeg]
  have hP_deg : (NodeTypes.listToPolyZMod p (nodeDigits p m r)).degree < f.degree := by
    rw [hdeg_f]; exact listToPolyZMod_natDegree_lt (nodeDigits_length p m r)
  have h0_deg : (0 : (ZMod p)[X]).degree < f.degree := by rw [Polynomial.degree_zero, hdeg_f]; exact WithBot.bot_lt_coe m
  intro h0
  rw [← map_zero (AdjoinRoot.mk f), adjoinRoot_mk_eq_iff_of_deg_lt hP_deg h0_deg] at h0
  obtain ⟨i, hi⟩ := nodeDigits_ne_zero (Fact.out : p.Prime).pos hr
  have hc := congrArg (fun P => P.coeff i.val) h0
  rw [listToPolyZMod_coeff, Polynomial.coeff_zero] at hc
  have hlt_p : (nodeDigits p m r).getD i.val 0 < p := by
    rw [List.getD_eq_getElem _ _ (by simp [nodeDigits_length, i.isLt])]
    exact nodeDigits_lt (Fact.out : p.Prime).pos _ (List.getElem_mem _)
  have hdvd : p ∣ (nodeDigits p m r).getD i.val 0 := (ZMod.natCast_eq_zero_iff _ _).mp hc
  exact hi (Nat.eq_zero_of_dvd_of_lt hdvd hlt_p)

theorem nodeElem_isUnit {p e_w m r : ℕ} [Fact p.Prime]
    {fLift : (ZMod (p ^ (e_w + 1)))[X]} {f : (ZMod p)[X]}
    (hfLift : fLift.Monic) (hlift : fLift.map (redCoeff p e_w) = f)
    [Fact (Irreducible f)] (hdeg : f.natDegree = m) (hr : r + 1 < p ^ m) :
    IsUnit (nodeElem fLift m r) :=
  isUnit_of_reduce_ne_zero hfLift hlift
    (nodeElem_reduce_ne_zero hlift (Fact.out : Irreducible f).ne_zero hdeg hr)

theorem nodeElem_reduce_inj {p e_w m N : ℕ} [Fact p.Prime]
    {fLift : (ZMod (p ^ (e_w + 1)))[X]} {f : (ZMod p)[X]}
    (hlift : fLift.map (redCoeff p e_w) = f) (hf_ne : f ≠ 0) (hdeg : f.natDegree = m)
    (hN : N < p ^ m) :
    Function.Injective (fun r : Fin N => reduce hlift (nodeElem fLift m r.val)) := by
  intro r₁ r₂ heq
  apply Fin.ext
  unfold nodeElem at heq
  dsimp only at heq
  rw [reduce_mk, reduce_mk, listToPolyZMod_map_redCoeff, listToPolyZMod_map_redCoeff] at heq
  have hdeg_f : f.degree = (m : WithBot ℕ) := by rw [Polynomial.degree_eq_natDegree hf_ne, hdeg]
  have h1_deg : (NodeTypes.listToPolyZMod p (nodeDigits p m r₁.val)).degree < f.degree := by
    rw [hdeg_f]; exact listToPolyZMod_natDegree_lt (nodeDigits_length p m r₁.val)
  have h2_deg : (NodeTypes.listToPolyZMod p (nodeDigits p m r₂.val)).degree < f.degree := by
    rw [hdeg_f]; exact listToPolyZMod_natDegree_lt (nodeDigits_length p m r₂.val)
  rw [adjoinRoot_mk_eq_iff_of_deg_lt h1_deg h2_deg] at heq
  have hdig : nodeDigits p m r₁.val = nodeDigits p m r₂.val := by
    apply List.ext_getElem (by simp [nodeDigits_length])
    intro k hk1 hk2
    have hc := congrArg (fun P => P.coeff k) heq
    rw [listToPolyZMod_coeff, listToPolyZMod_coeff, List.getD_eq_getElem _ _ hk1, List.getD_eq_getElem _ _ hk2] at hc
    have hlt1 := nodeDigits_lt (Fact.out : p.Prime).pos _ (List.getElem_mem hk1)
    have hlt2 := nodeDigits_lt (Fact.out : p.Prime).pos _ (List.getElem_mem hk2)
    have hmod1 : (nodeDigits p m r₁.val)[k]'hk1 % p = (nodeDigits p m r₂.val)[k]'hk2 % p := by
      have := congrArg ZMod.val hc
      simpa [ZMod.val_natCast] using this
    rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod1
  exact nodeDigits_inj (Fact.out : p.Prime).pos (by omega) (by omega) hdig

/-- `BinaryPT.P` computability of `nodeDigits p m r` when `m` is `Small X` and `0 < p`. -/
theorem P_nodeDigits {I : Type} {X : I → Tree} {p m r : I → ℕ}
    (hp : P X p) (hp_pos : ∀ i, 0 < p i) (hm : P X m) (hsm : Small X m) (hr : P X r) :
    P X (fun i => nodeDigits (p i) (m i) (r i)) := by
  have hfold_eq : ∀ (b k x : ℕ), 0 < b →
      ((List.range k).foldl (fun (acc : ℕ × List ℕ) _ => (acc.1 / b, acc.2 ++ [acc.1 % b])) (x, [])).2 =
        List.ofFn fun ν : Fin k => (x / b ^ ν.val) % b := by
    intro b k x _
    suffices ∀ (l : ℕ) (y : ℕ) (pref : List ℕ),
        ((List.range l).foldl (fun (acc : ℕ × List ℕ) _ => (acc.1 / b, acc.2 ++ [acc.1 % b])) (y, pref)) =
          (y / b ^ l, pref ++ List.ofFn fun ν : Fin l => (y / b ^ ν.val) % b) by
      simpa using congrArg Prod.snd (this k x [])
    intro l; induction l with
    | zero => intro y pref; simp
    | succ l ih =>
      intro y pref
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      dsimp only
      apply Prod.ext
      · dsimp only; rw [Nat.div_div_eq_div_mul, pow_succ]
      · dsimp only; rw [List.append_assoc, List.ofFn_succ', List.concat_eq_append]
        simp only [Fin.val_castSucc, Fin.val_last]
  have hr1 := hr.nadd (P.const X 1)
  have hstep := (hm.range hsm).foldl_of_step (hr1.pair (P.const X ([] : List ℕ)))
    (f := fun i (acc : ℕ × List ℕ) (_ : ℕ) => (acc.1 / p i, acc.2 ++ [acc.1 % p i]))
    (by
      intro J Y σ hσ _ _ _ hacc _
      exact (hacc.fst.ndiv (hp.pull hσ)).pair
        (hacc.snd.append ((hacc.fst.nmod (hp.pull hσ)).cons (P.const Y []))))
    (by
      obtain ⟨M, hM⟩ := ((hr1.bitSize.add (Small.const X 4)).add
        (hsm.mul (hr1.bitSize.add (Small.const X 6)))).add (Small.const X 10)
      refine ⟨M, fun i j _ => ?_⟩
      rw [List.take_range]
      have hmin : min j (m i) ≤ m i := Nat.min_le_right _ _
      have hfst : ∀ l, ((List.range l).foldl (fun (acc : ℕ × List ℕ) _ => (acc.1 / p i, acc.2 ++ [acc.1 % p i])) (r i + 1, [])).1 =
          (r i + 1) / (p i) ^ l := by
        intro l; induction l with
        | zero => simp
        | succ l ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; dsimp only; rw [ih, Nat.div_div_eq_div_mul, pow_succ]
      have hsnd := hfold_eq (p i) (min j (m i)) (r i + 1) (hp_pos i)
      have hprod_eq : ((List.range (min j (m i))).foldl (fun (acc : ℕ × List ℕ) _ => (acc.1 / p i, acc.2 ++ [acc.1 % p i])) (r i + 1, [])) =
          ((r i + 1) / (p i) ^ min j (m i), List.ofFn fun ν : Fin (min j (m i)) => ((r i + 1) / (p i) ^ ν.val) % p i) :=
        Prod.ext (hfst _) hsnd
      rw [hprod_eq]
      have hw1 : (encode ((r i + 1) / (p i) ^ min j (m i))).width ≤ (r i + 1).size + 1 := by
        rw [width_encode_nat]; exact Nat.succ_le_succ (Nat.size_le_size (Nat.div_le_self _ _))
      have hw2 : (encode (List.ofFn fun ν : Fin (min j (m i)) => ((r i + 1) / (p i) ^ ν.val) % p i)).width ≤
          min j (m i) * ((r i + 1).size + 2) + 1 := by
        refine (width_encode_list_le _ (w := (r i + 1).size + 1) (fun x hx => ?_)).trans (by simp)
        simp only [List.mem_ofFn] at hx; obtain ⟨ν, rfl⟩ := hx
        rw [width_encode_nat]
        exact Nat.succ_le_succ (Nat.size_le_size ((Nat.mod_le _ _).trans (Nat.div_le_self _ _)))
      have hpair : (encode ((r i + 1) / (p i) ^ min j (m i),
          List.ofFn fun ν : Fin (min j (m i)) => ((r i + 1) / (p i) ^ ν.val) % p i)).width =
          (encode ((r i + 1) / (p i) ^ min j (m i))).width +
          (encode (List.ofFn fun ν : Fin (min j (m i)) => ((r i + 1) / (p i) ^ ν.val) % p i)).width + 1 := rfl
      rw [hpair]
      have hMi := hM i; dsimp only at hMi
      have hmul : min j (m i) * ((r i + 1).size + 2) ≤ m i * ((r i + 1).size + 6) :=
        Nat.mul_le_mul hmin (by omega)
      omega)
  exact hstep.snd.congr fun i => (hfold_eq (p i) (m i) (r i + 1) (hp_pos i))

end CanonicalNodes

/-! ## Section 4: Binary Modular Exponentiation & `D_w` Factoring -/

section DwFactoring

/-- Binary modular exponentiation `(a ^ k) % M` in `k.size` steps (for arbitrary-size `k`, e.g. `p - 2`). -/
def powModBin (M a k : ℕ) : ℕ :=
  ((List.range k.size).foldl
    (fun (st : ℕ × ℕ × ℕ) _ =>
      let (acc, base, exp) := st
      let acc' := if exp % 2 = 1 then (acc * base) % M else acc
      (acc', (base * base) % M, exp / 2))
    (1 % M, a % M, k)).1

theorem powModBin_eq (M a k : ℕ) : powModBin M a k = (a ^ k) % M := by
  unfold powModBin
  have hinv : ∀ (steps acc base exp : ℕ),
      let st := (List.range steps).foldl
        (fun (st : ℕ × ℕ × ℕ) _ =>
          let (acc, base, exp) := st
          let acc' := if exp % 2 = 1 then (acc * base) % M else acc
          (acc', (base * base) % M, exp / 2))
        (acc, base, exp)
      (st.1 * st.2.1 ^ st.2.2) % M = (acc * base ^ exp) % M ∧
      st.2.2 = exp / 2 ^ steps := by
    intro steps; induction steps with
    | zero => intro acc base exp; simp
    | succ s ih =>
      intro acc base exp
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨h1, h2⟩ := ih acc base exp
      set st0 := (List.range s).foldl _ (acc, base, exp)
      dsimp only
      refine ⟨?_, by rw [h2, Nat.div_div_eq_div_mul, pow_succ]⟩
      have hdiv_mod : st0.2.2 = 2 * (st0.2.2 / 2) + st0.2.2 % 2 := (Nat.div_add_mod _ 2).symm
      by_cases hodd : st0.2.2 % 2 = 1
      · rw [if_pos hodd]
        calc ((st0.1 * st0.2.1) % M * ((st0.2.1 * st0.2.1) % M) ^ (st0.2.2 / 2)) % M
            = (st0.1 * st0.2.1 * (st0.2.1 * st0.2.1) ^ (st0.2.2 / 2)) % M := by
              rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
          _ = (st0.1 * st0.2.1 ^ (2 * (st0.2.2 / 2) + 1)) % M := by
              congr 1; rw [pow_add, pow_one, pow_mul, sq]; ring
          _ = (st0.1 * st0.2.1 ^ st0.2.2) % M := by rw [← hodd, ← hdiv_mod]
          _ = (acc * base ^ exp) % M := h1
      · rw [if_neg hodd]
        have heven : st0.2.2 % 2 = 0 := by omega
        calc (st0.1 * ((st0.2.1 * st0.2.1) % M) ^ (st0.2.2 / 2)) % M
            = (st0.1 * (st0.2.1 * st0.2.1) ^ (st0.2.2 / 2)) % M := by
              rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
          _ = (st0.1 * st0.2.1 ^ (2 * (st0.2.2 / 2))) % M := by
              congr 1; rw [pow_mul, sq]
          _ = (st0.1 * st0.2.1 ^ st0.2.2) % M := by rw [← add_zero (2 * _), ← heven, ← hdiv_mod]
          _ = (acc * base ^ exp) % M := h1
  obtain ⟨h1, h2⟩ := hinv k.size (1 % M) (a % M) k
  have hzero : k / 2 ^ k.size = 0 := Nat.div_eq_of_lt (Nat.lt_size_self k)
  rw [h2, hzero, pow_zero, mul_one] at h1
  have hlt_M : ∀ (steps acc base exp : ℕ), 0 < M → acc < M →
      ((List.range steps).foldl
        (fun (st : ℕ × ℕ × ℕ) _ =>
          let (acc, base, exp) := st
          let acc' := if exp % 2 = 1 then (acc * base) % M else acc
          (acc', (base * base) % M, exp / 2))
        (acc, base, exp)).1 < M := by
    intro steps; induction steps with
    | zero => intro _ _ _ _ ha; exact ha
    | succ s ih =>
      intro acc base exp hM ha
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have h0 := ih acc base exp hM ha
      dsimp only; split_ifs
      · exact Nat.mod_lt _ hM
      · exact h0
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [Nat.mod_zero] at h1 ⊢
    -- Actually `powModBin 0 a k` isn't needed for `M = 0`, wait: `Nat.mod_zero` makes `h1` give `st.1 = 1 * a ^ k`!
    simpa using h1
  · rw [Nat.mod_eq_of_lt (hlt_M k.size (1 % M) (a % M) k hM (Nat.mod_lt _ hM))] at h1
    rw [h1, Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, one_mul]

/-- Fermat inverse mod prime `p`: `(D' : ZMod p) * (powModBin p D' (p - 2) : ZMod p) = 1` when `¬ p ∣ D'`. -/
theorem powModBin_inv_zmod {p D' : ℕ} [Fact p.Prime] (hnd : ¬ p ∣ D') :
    (D' : ZMod p) * (powModBin p D' (p - 2) : ZMod p) = 1 := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hne : (D' : ZMod p) ≠ 0 := by
    intro h0; exact hnd ((ZMod.natCast_eq_zero_iff D' p).mp h0)
  rw [powModBin_eq]
  have hcast : (((D' ^ (p - 2)) % p : ℕ) : ZMod p) = (D' : ZMod p) ^ (p - 2) := by
    rw [ZMod.natCast_mod, Nat.cast_pow]
  rw [hcast, ← pow_succ', show p - 2 + 1 = p - 1 by omega]
  exact ZMod.pow_card_sub_one_eq_one hne

/-- `BinaryPT.P` computability of `powModBin M a k` when `0 < M`. -/
theorem P_powModBin {I : Type} {X : I → Tree} {M a k : I → ℕ}
    (hM : P X M) (hM_pos : ∀ i, 0 < M i) (ha : P X a) (hk : P X k) :
    P X (fun i => powModBin (M i) (a i) (k i)) := by
  unfold powModBin
  have hinit : P X (fun i => (1 % M i, (a i % M i, k i))) :=
    ((P.const X 1).nmod hM).pair ((ha.nmod hM).pair hk)
  have hfold := (hk.size.range hk.bitSize).foldl_of_step hinit
    (f := fun i (st : ℕ × ℕ × ℕ) (_ : ℕ) =>
      let acc' := if st.2.2 % 2 = 1 then (st.1 * st.2.1) % M i else st.1
      (acc', (st.2.1 * st.2.1) % M i, st.2.2 / 2))
    (by
      intro J Y σ hσ j' _ _ hst _
      have hcond := (hst.snd.snd.nmod (P.const Y 2)).eq (P.const Y 1)
      have hacc' := hcond.ite ((hst.fst.nmul hst.snd.fst).nmod (hM.pull hσ)) hst.fst
      have hbase' := (hst.snd.fst.nmul hst.snd.fst).nmod (hM.pull hσ)
      have hexp' := hst.snd.snd.ndiv (P.const Y 2)
      exact hacc'.pair (hbase'.pair hexp'))
    (by
      obtain ⟨B, hB⟩ := ((hM.bitSize.add hM.bitSize).add hk.bitSize).add (Small.const X 12)
      refine ⟨B, fun i j _ => ?_⟩
      have hbd : ∀ s,
          let st := (List.range s).foldl
            (fun (st : ℕ × ℕ × ℕ) _ =>
              let acc' := if st.2.2 % 2 = 1 then (st.1 * st.2.1) % M i else st.1
              (acc', (st.2.1 * st.2.1) % M i, st.2.2 / 2))
            (1 % M i, a i % M i, k i)
          st.1 < M i ∧ st.2.1 < M i ∧ st.2.2 ≤ k i := by
        intro s; induction s with
        | zero => exact ⟨Nat.mod_lt _ (hM_pos i), Nat.mod_lt _ (hM_pos i), le_rfl⟩
        | succ s ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          obtain ⟨h1, h2, h3⟩ := ih; dsimp only
          refine ⟨?_, Nat.mod_lt _ (hM_pos i), (Nat.div_le_self _ _).trans h3⟩
          split_ifs
          · exact Nat.mod_lt _ (hM_pos i)
          · exact h1
      rw [List.take_range]
      obtain ⟨h1, h2, h3⟩ := hbd (min j (k i).size)
      set st := (List.range (min j (k i).size)).foldl _ (1 % M i, a i % M i, k i)
      have hw : (encode st).width = (encode st.1).width + ((encode st.2.1).width + (encode st.2.2).width + 1) + 1 := rfl
      rw [hw, width_encode_nat, width_encode_nat, width_encode_nat]
      have hs1 := Nat.size_le_size h1.le
      have hs2 := Nat.size_le_size h2.le
      have hs3 := Nat.size_le_size h3
      have hBi := hB i; dsimp only at hBi; omega)
  exact hfold.fst

/-- Strip all factors of `p` from `x` in `x.size` steps, returning `(e, D')` with `x = p^e * D'` and `¬ p ∣ D'`. -/
def stripFactor (p x : ℕ) : ℕ × ℕ :=
  (List.range x.size).foldl
    (fun (st : ℕ × ℕ) _ =>
      if 1 < p ∧ st.2 % p = 0 then (st.1 + 1, st.2 / p) else st)
    (0, x)

theorem stripFactor_spec {p x : ℕ} (hp : p.Prime) (hx : 0 < x) :
    let (e, d) := stripFactor p x
    x = p ^ e * d ∧ ¬ p ∣ d ∧ 0 < d ∧ e ≤ x.size := by
  unfold stripFactor
  have hinv : ∀ s,
      let st := (List.range s).foldl
        (fun (st : ℕ × ℕ) _ => if 1 < p ∧ st.2 % p = 0 then (st.1 + 1, st.2 / p) else st) (0, x)
      x = p ^ st.1 * st.2 ∧ 0 < st.2 ∧ st.1 ≤ s ∧ (¬ p ∣ st.2 ∨ st.1 = s) := by
    intro s; induction s with
    | zero => simp [hx]
    | succ s ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨h1, h2, h3, h4⟩ := ih
      set st0 := (List.range s).foldl _ (0, x)
      dsimp only
      split_ifs with hdiv
      · obtain ⟨_, hmod⟩ := hdiv
        have hdvd : p ∣ st0.2 := Nat.dvd_of_mod_eq_zero hmod
        have hpos' : 0 < st0.2 / p := Nat.div_pos (Nat.le_of_dvd h2 hdvd) hp.pos
        refine ⟨?_, hpos', by omega, ?_⟩
        · rw [pow_succ, mul_assoc, Nat.mul_div_cancel' hdvd]; exact h1
        · rcases h4 with hnd | heq
          · exact absurd hdvd hnd
          · exact Or.inr (by omega)
      · have hnd : ¬ p ∣ st0.2 := fun hd => hdiv ⟨hp.one_lt, Nat.mod_eq_zero_of_dvd hd⟩
        exact ⟨h1, h2, by omega, Or.inl hnd⟩
  obtain ⟨h1, h2, h3, h4⟩ := hinv x.size
  refine ⟨h1, ?_, h2, h3⟩
  rcases h4 with hnd | heq
  · exact hnd
  · exfalso
    have hpow : 2 ^ x.size ≤ p ^ x.size := Nat.pow_le_pow_left hp.two_le x.size
    have hle : p ^ x.size ≤ x := by
      set st := (List.range x.size).foldl
        (fun (st : ℕ × ℕ) _ => if 1 < p ∧ st.2 % p = 0 then (st.1 + 1, st.2 / p) else st) (0, x)
      have : p ^ x.size * 1 ≤ p ^ x.size * st.2 := Nat.mul_le_mul_left _ h2
      rw [mul_one, ← heq, ← h1] at this
      rw [← heq]; exact this
    have hlt := Nat.lt_size_self x
    omega

theorem P_stripFactor {I : Type} {X : I → Tree} {p x : I → ℕ}
    (hp : P X p) (hx : P X x) :
    P X (fun i => stripFactor (p i) (x i)) := by
  unfold stripFactor
  refine (hx.size.range hx.bitSize).foldl_of_step ((P.const X 0).pair hx)
    (by
      intro J Y σ hσ j' _ _ hst _
      have hcond : P Y (fun j => decide (1 < p (σ j) ∧
          ((List.take (j' j) (List.range (x (σ j)).size)).foldl
            (fun (st : ℕ × ℕ) _ => if 1 < p (σ j) ∧ st.2 % p (σ j) = 0 then (st.1 + 1, st.2 / p (σ j)) else st)
            (0, x (σ j))).2 % p (σ j) = 0)) :=
        (((P.const Y 1).nlt (hp.pull hσ)).band ((hst.snd.nmod (hp.pull hσ)).eq (P.const Y 0))).congr
          fun j => by simp
      exact hcond.ite ((hst.fst.nadd (P.const Y 1)).pair (hst.snd.ndiv (hp.pull hσ))) hst)
    (by
      obtain ⟨B, hB⟩ := (hx.bitSize.add hx.bitSize).add (Small.const X 8)
      refine ⟨B, fun i j _ => ?_⟩
      have hbd : ∀ s,
          let st := (List.range s).foldl
            (fun (st : ℕ × ℕ) _ => if 1 < p i ∧ st.2 % p i = 0 then (st.1 + 1, st.2 / p i) else st)
            (0, x i)
          st.1 ≤ s ∧ st.2 ≤ x i := by
        intro s; induction s with
        | zero => exact ⟨le_rfl, le_rfl⟩
        | succ s ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          obtain ⟨h1, h2⟩ := ih; dsimp only; split_ifs
          · exact ⟨by omega, (Nat.div_le_self _ _).trans h2⟩
          · exact ⟨by omega, h2⟩
      rw [List.take_range]
      obtain ⟨h1, h2⟩ := hbd (min j (x i).size)
      set st := (List.range (min j (x i).size)).foldl _ (0, x i)
      have hw : (encode st).width = (encode st.1).width + (encode st.2).width + 1 := rfl
      rw [hw, width_encode_nat, width_encode_nat]
      have h1' : st.1 ≤ (x i).size := h1.trans (Nat.min_le_right _ _)
      have hs1 : st.1.size ≤ (x i).size := (Nat.size_le.mpr Nat.lt_two_pow_self).trans h1'
      have hs2 := Nat.size_le_size h2
      have hBi := hB i; dsimp only at hBi; omega)

/-- Compute `(e_w, D', dInv)` for the cleared shell-weight denominator `D_w` of `G`! -/
def computeDwFactor (A g : ℕ) (activeCounts : List ℕ) (p : ℕ) : ℕ × ℕ × ℕ :=
  let D_w := ((List.range (2 * g)).map fun t => (computeShellWeights A (activeCounts.getD t 0)).1).prod
  let (e_w, D') := stripFactor p D_w
  let dInv := powModBin p D' (p - 2)
  (e_w, D', dInv)

theorem computeDwFactor_spec {n p : ℕ} [Fact p.Prime] (hn : 4 ≤ n) (G : GroupSpec)
    (hg_eq : G.g = SqrtTwelveRate.g n) (hA_eq : G.A = SqrtTwelveRate.A n)
    (hnc : G.numCoords ≤ 15 * SqrtTwelveRate.d n) :
    let activeCounts := (List.range (2 * G.g)).map fun t => (G.activeAtLevel t).length
    let (e_w, D', dInv) := computeDwFactor G.A G.g activeCounts p
    let D_w := (computedClearedShellWeights G.A (groupActive G)).totalDen (2 * G.g) 0
    D_w = p ^ e_w * D' ∧ ¬ p ∣ D' ∧ (D' : ZMod p) * (dInv : ZMod p) = 1 ∧
    (e_w : ℝ) ≤ overhead 50 n := by
  intro activeCounts
  have hDw_eq : ((List.range (2 * G.g)).map fun t => (computeShellWeights G.A (activeCounts.getD t 0)).1).prod =
      (computedClearedShellWeights G.A (groupActive G)).totalDen (2 * G.g) 0 := by
    unfold ClearedShellWeights.totalDen computedClearedShellWeights
    rw [Fin.prod_univ_eq_prod_range (fun t => (computeShellWeights G.A (groupActive G (0 + t)).card).1) (2 * G.g)]
    rw [List.prod_eq_foldl]
    have hprod_range : ∀ k (f : ℕ → ℕ), ((List.range k).map f).prod = ∏ t ∈ Finset.range k, f t := by
      intro k f; induction k with
      | zero => simp
      | succ k ih => rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
          Finset.prod_range_succ, ih]
    rw [← List.prod_eq_foldl, hprod_range]
    refine Finset.prod_congr rfl fun t ht => ?_
    have ht_lt : t < 2 * G.g := Finset.mem_range.mp ht
    dsimp only [activeCounts]
    rw [List.getD_eq_getElem _ _ (by simp [ht_lt]), List.getElem_map, List.getElem_range, zero_add]
    congr 2
    exact (groupActive_card_eq G t).symm
  dsimp only [computeDwFactor]
  rw [hDw_eq]
  set D_w := (computedClearedShellWeights G.A (groupActive G)).totalDen (2 * G.g) 0
  have hDw_pos : 0 < D_w := by
    unfold D_w ClearedShellWeights.totalDen computedClearedShellWeights
    exact Finset.prod_pos fun t _ => computeShellWeights_den_pos G.A _
  obtain ⟨hfac, hnd, _, he_le⟩ := stripFactor_spec (Fact.out : p.Prime) hDw_pos
  have hclog := sphereGroup_Dw_clog_le_overhead hn G hg_eq hA_eq hnc
  have he_ov : ((stripFactor p D_w).1 : ℝ) ≤ overhead 50 n := by
    have hsz : D_w.size ≤ Nat.clog 2 (D_w + 1) := by
      apply Nat.size_le.mpr; have := Nat.le_pow_clog (by decide : 1 < 2) (D_w + 1); omega
    exact (by exact_mod_cast he_le.trans hsz : ((stripFactor p D_w).1 : ℝ) ≤ (Nat.clog 2 (D_w + 1) : ℝ)).trans hclog
  exact ⟨hfac, hnd, powModBin_inv_zmod hnd, he_ov⟩

/-- `BinaryPT.P` computability of `computeDwFactor` when `A`, `g`, and `activeCounts` entries are `Small X` and `0 < p`. -/
theorem P_computeDwFactor {I : Type} {X : I → Tree} {A g p : I → ℕ} {activeCounts : I → List ℕ}
    (hA : P X A) (hsA : Small X A) (hg : P X g) (hsg : Small X g)
    (hac : P X activeCounts) (hsac : ∀ i, ∀ c ∈ activeCounts i, c ≤ g i * 100 + 100)
    (hp : P X p) (hp_pos : ∀ i, 0 < p i) :
    P X (fun i => computeDwFactor (A i) (g i) (activeCounts i) (p i)) := by
  have h2g : P X (fun i => 2 * g i) := (P.const X 2).nmul hg
  have hs2g : Small X (fun i => 2 * g i) := (Small.const X 2).mul hsg
  have hdens : P X (fun i => (List.range (2 * g i)).map fun t =>
      (computeShellWeights (A i) ((activeCounts i).getD t 0)).1) := by
    refine (h2g.range hs2g).map fun {J Y σ} hσ t _ ht => ?_
    have hcnt : P Y (fun j => (activeCounts (σ j)).getD (t j) 0) :=
      ((hac.pull hσ).get? ht).getD (P.const Y 0) |>.congr fun j => (List.getD_eq_getElem?_getD).symm
    have hscnt : Small Y (fun j => (activeCounts (σ j)).getD (t j) 0) := by
      refine (((hsg.pull hσ).mul (Small.const Y 100)).add (Small.const Y 100)).mono fun j => ?_
      by_cases hlt : t j < (activeCounts (σ j)).length
      · rw [List.getD_eq_getElem _ _ hlt]; exact hsac (σ j) _ (List.getElem_mem hlt)
      · rw [List.getD_eq_default _ _ (Nat.not_lt.mp hlt)]; omega
    exact (computeShellWeights_P (hA.pull hσ) (hsA.pull hσ) hcnt hscnt).fst
  have hDw : P X (fun i => ((List.range (2 * g i)).map fun t =>
      (computeShellWeights (A i) ((activeCounts i).getD t 0)).1).prod) := by
    refine hdens.foldl_of_step (P.const X 1) (f := fun _ a b => a * b)
      (by intro _ _ _ _ _ _ _ ha hb; exact ha.nmul hb) ?_ |>.congr fun i => by
        rw [List.prod_eq_foldl]
    -- Each step multiplies by an element of `hdens`, so bit-length grows by at most `max_width` per step!
    obtain ⟨_, B, hB_run⟩ := hdens
    have hB : ∀ i, (encode ((List.range (2 * g i)).map fun t =>
        (computeShellWeights (A i) ((activeCounts i).getD t 0)).1)).width ≤ ((X i).width + 2) ^ B :=
      fun i => (hB_run i).out
    refine ⟨B + 2, fun i j _ => ?_⟩
    have hprod_sz : ∀ l : List ℕ, (l.foldl (· * ·) 1).size ≤ (l.map Nat.size).sum + 1 := by
      intro l; induction l using List.reverseRecOn with
      | nil => simp
      | append_singleton l a ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
        refine Nat.size_le.mpr ?_
        calc (l.foldl (· * ·) 1) * a
            < 2 ^ (l.foldl (· * ·) 1).size * 2 ^ a.size := Nat.mul_lt_mul'' (Nat.lt_size_self _) (Nat.lt_size_self _)
          _ = 2 ^ ((l.foldl (· * ·) 1).size + a.size) := (pow_add 2 _ _).symm
          _ ≤ 2 ^ ((l.map Nat.size).sum + 1 + a.size) := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 2 ^ ((l.map Nat.size).sum + a.size + 1) := by congr 1; omega
    have hsum_w : ∀ l : List ℕ, (l.map Nat.size).sum ≤ (encode l).width := by
      intro l; induction l with
      | nil => simp [encode]
      | cons a rest ih =>
        have hw : (encode (a :: rest)).width = (encode a).width + (encode rest).width + 1 := rfl
        rw [List.map_cons, List.sum_cons, hw, width_encode_nat]; omega
    have htake_w : ∀ (l : List ℕ) (k : ℕ), ((l.take k).map Nat.size).sum ≤ (l.map Nat.size).sum := by
      intro l k
      conv_rhs => rw [← List.take_append_drop k l, List.map_append, List.sum_append]
      omega
    rw [width_encode_nat]
    set l := (List.range (2 * g i)).map fun t => (computeShellWeights (A i) ((activeCounts i).getD t 0)).1
    have h1 := (hprod_sz (l.take j)).trans (Nat.add_le_add_right ((htake_w l j).trans (hsum_w l)) 1)
    have hBi : (encode l).width ≤ ((X i).width + 2) ^ B := hB i
    have hge1 : 1 ≤ ((X i).width + 2) ^ B := Nat.one_le_pow _ _ (by omega)
    have hpow_step : ((X i).width + 2) ^ B + 2 ≤ ((X i).width + 2) ^ (B + 2) := by
      rw [pow_add]
      have h4 : 4 ≤ ((X i).width + 2) ^ 2 := Nat.pow_le_pow_left (by omega : 2 ≤ (X i).width + 2) 2
      have hmul : ((X i).width + 2) ^ B * 4 ≤ ((X i).width + 2) ^ B * ((X i).width + 2) ^ 2 :=
        Nat.mul_le_mul_left _ h4
      omega
    exact (Nat.add_le_add_right h1 1).trans (by omega)
  have hst := P_stripFactor hp hDw
  have hdInv := P_powModBin hp hp_pos hst.snd (hp.nsub (P.const X 2))
  exact hst.fst.pair (hst.snd.pair hdInv)

end DwFactoring

end Sqrt12.OuterGroupPT

#print axioms Sqrt12.OuterGroupPT.sectorChoiceEquiv
#print axioms Sqrt12.OuterGroupPT.sectorChoicesCount_le_overhead
#print axioms Sqrt12.OuterGroupPT.P_decodeSectorCodes
#print axioms Sqrt12.OuterGroupPT.sum_validTaus_eq_mask
#print axioms Sqrt12.OuterGroupPT.P_tauMaskValidCodes
#print axioms Sqrt12.OuterGroupPT.nodeElem_isUnit
#print axioms Sqrt12.OuterGroupPT.nodeElem_reduce_inj
#print axioms Sqrt12.OuterGroupPT.P_nodeDigits
#print axioms Sqrt12.OuterGroupPT.computeDwFactor_spec
#print axioms Sqrt12.OuterGroupPT.P_computeDwFactor
