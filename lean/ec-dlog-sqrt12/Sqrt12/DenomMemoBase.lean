import Sqrt12.ArrayScanVM
import Sqrt12.OuterArrayVM
import Sqrt12.CurveNetBridgePT
import Sqrt12.ExplicitDenom
import Sqrt12.TwoZoneDSL
import Sqrt12.TateSphereBridge
import Mathlib.Tactic

/-!
# Space-Bounded Outer-Stage VM Routines (`DenomMemoVM`)

Provides five self-contained, space-bounded `StackVM.Machine` realizations with exact algebraic
correctness theorems over the concrete modular lifted ring `R = (ℤ / M₀ ℤ)[X] / (f̃)`:

1. **`seriesBinPowFn` & `realizes_seriesBinPow` (+ `seriesBinPowPairFn`)**:
   Binary exponentiation `[V^e]_K` (and paired `[V^|a|]_K`, `[V^{-|a|}]_K` via `seriesInvFn`)
   in `O((e.size + 1) * (K + 1)^2 * poly(D_R + log B))` steps and `O((K + 1) * D_R + poly(D_R + log B))` space.
2. **`eulerCubeProdFn` & `realizes_eulerCubeProd`**:
   Euler product `Λ_prod K = ∏_{n ∈ range K} (1 - X^(n+1))^3` and its inverse `(Λ_prod K)⁻¹`
   mod `X^(K+1)` in `O((K + 1)^3 * poly(D_R + log B))` steps and `O((K + 1) * D_R + poly(D_R + log B))` space.
3. **`branchWeightsVM` (`branchWeightsFn` & `branchWeightsHenselFn`)**:
   Branch interpolation weights `w_br i b = (y_in i - Y_br i (!b)) * (Y_br i b - Y_br i (!b))⁻¹`
   mod `X^(K+1)` in `O((K + 1)^2 * poly(D_R + log B))` steps and `O((K + 1) * D_R + poly(D_R + log B))` space,
   satisfying `TateSphereBridge.ChainStepRecoverySpec.hw_br`.
4. **`denomCommonMemoK_VM`**:
   Memoized `CurveNetBridgePT.denomCommonMemo` over `K` (`RingElem`) via an explicit `StackVM` loop
   of `3^(s - 1)` iterations storing the `3^(s - 1) * (2 * s + 13)` DP table of `BddPair RingElem`,
   in `poly(3^s * (2 * s + 13) * D_R)` time and space, agreeing with `ExplicitDenom.denomCommon`.
5. **`denomCommonMemoSeries_VM`**:
   Memoized `CurveNetBridgePT.denomCommonMemo` over truncated power series `TruncSeries K` via a
   two-array `(ctrl, aosRows, mem)` `StackVM` architecture using `seriesMulFn` for every `bpWardStep`,
   in `C_t * (3^s * (2 * s + 13))^3 * (K + 1)^4 * poly(D_R)` time and
   `C_s * (3^s * (2 * s + 13)) * (K + 1) * poly(D_R)` space (strictly linear in both `3^s * (2 * s + 13)`
   and `K + 1`), agreeing with `ECIdentity.Uniqueness.cut R K (ExplicitDenom.denomCommon ...)`.
-/

namespace Sqrt12.DenomMemoVM

open scoped BigOperators Polynomial
open ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT ECSolve.TraceCRT.BinaryPT.StackVM
open ECSolve.TraceCRT.BinaryPT.SingleTape
open Sqrt12.TwoZoneTape Sqrt12.TwoZoneDSL Sqrt12.PTKit Sqrt12.PadicLift Sqrt12.SeriesOps
open Sqrt12.ArrayScanVM Sqrt12.OuterArrayVM
open Sqrt12.ExplicitDenom Sqrt12.CurveNetBridgePT

/-! ## Section 0: Shared Polynomial/Series & `StackVM` Utility Lemmas -/

section Utilities

/-- `SeriesOps.toPoly (truncSeries K F)` is literally `PowerSeries.trunc (K + 1) F`. -/
lemma toPoly_truncSeries_eq_trunc {R : Type*} [CommRing R] (K : ℕ) (F : PowerSeries R) :
    toPoly (truncSeries K F) = PowerSeries.trunc (K + 1) F := by
  ext n
  rw [coeff_toPoly, PowerSeries.coeff_trunc]
  split_ifs with h
  · rfl
  · rfl

/-- `toPowerSeries` of `truncSeries K F` has the same `PowerSeries.trunc (K + 1)` as `F`. -/
lemma trunc_toPowerSeries_eq_toPoly {R : Type*} [CommRing R] {K : ℕ} (f : TruncSeries R K) :
    PowerSeries.trunc (K + 1) (toPowerSeries f) = toPoly f := by
  rw [← toPoly_truncSeries_eq_trunc, truncSeries_toPowerSeries]

/-- Elementary inequality: for any `k`, `m ^ k ≤ (2 * k + 1) ^ k * 2 ^ m`. -/
lemma nat_pow_le_mul_two_pow (k m : ℕ) :
    m ^ k ≤ (2 * k + 1) ^ k * 2 ^ m := by
  by_cases hk : k = 0
  · subst hk; simp [Nat.one_le_two_pow]
  · have hq : m / k < 2 ^ (m / k) := Nat.lt_two_pow_self
    have hdiv : m ≤ k * (m / k) + k := by
      have := Nat.div_add_mod m k
      have hlt := Nat.mod_lt m (Nat.pos_of_ne_zero hk)
      omega
    have h1 : m ≤ (2 * k + 1) * 2 ^ (m / k) := by
      have hpos : 1 ≤ 2 ^ (m / k) := Nat.one_le_two_pow
      nlinarith
    have h2 : m ^ k ≤ ((2 * k + 1) * 2 ^ (m / k)) ^ k := Nat.pow_le_pow_left h1 k
    rw [mul_pow, ← pow_mul] at h2
    have hmul : (m / k) * k ≤ m := Nat.div_mul_le_self m k
    exact h2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) hmul))

/-- For every `n`, `2 ^ n.size ≤ 2 * (n + 1)`. -/
lemma two_pow_size_le (n : ℕ) : 2 ^ n.size ≤ 2 * (n + 1) := by
  cases n with
  | zero => simp
  | succ m =>
    have hpos : 0 < (m + 1).size := Nat.size_pos.mpr (Nat.succ_pos m)
    have h1 : 2 ^ ((m + 1).size - 1) ≤ m + 1 := Nat.lt_size.mp (by omega)
    have h2 : 2 ^ (m + 1).size = 2 * 2 ^ ((m + 1).size - 1) := by
      conv_lhs => rw [show (m + 1).size = ((m + 1).size - 1) + 1 by omega]
      rw [pow_succ']
    omega

/-- For any `k`, `(n.size + 1) ^ k ≤ 4 * (2 * k + 1) ^ k * (n + 1)`. -/
lemma size_succ_pow_le_mul_succ (k n : ℕ) :
    (n.size + 1) ^ k ≤ 4 * (2 * k + 1) ^ k * (n + 1) := by
  have h1 := nat_pow_le_mul_two_pow k (n.size + 1)
  have h2 : 2 ^ (n.size + 1) = 2 * 2 ^ n.size := by rw [pow_succ']
  have h3 := two_pow_size_le n
  rw [h2] at h1
  have h4 : (2 * k + 1) ^ k * (2 * 2 ^ n.size) ≤ (2 * k + 1) ^ k * (4 * (n + 1)) :=
    Nat.mul_le_mul_left _ (by omega)
  calc (n.size + 1) ^ k ≤ (2 * k + 1) ^ k * (2 * 2 ^ n.size) := h1
    _ ≤ (2 * k + 1) ^ k * (4 * (n + 1)) := h4
    _ = 4 * (2 * k + 1) ^ k * (n + 1) := by ring

/-- Generalized AoS while-loop combinator with explicit step-count function `N`. -/
theorem ctrlWhile_aos_bound {cond : Ctrl → Bool}
    (hcond : P (fun c : Ctrl => encode c) cond)
    {body : Ctrl × List Row → Ctrl × List Row} {d : ℕ}
    (hbody : Realizes body d) (hpres : ValidPres body)
    (N : Ctrl × List Row → ℕ)
    (hgo : ∀ ctx L B c rs, ValidState ctx L B c rs →
      ∀ j < N (c, rs), cond (body^[j] (c, rs)).1 = true)
    (hend : ∀ ctx L B c rs, ValidState ctx L B c rs →
      cond (body^[N (c, rs)] (c, rs)).1 = false) :
    ∃ M : StackVM.Machine, ∃ C k : ℕ,
      ∀ ctx L B c rs s u, ValidState ctx L B c rs →
        SpaceRuns M
          (io ((encode c).bits ++ (arrayBits (rs.map encode) ++ s)) u)
          (io ((encode (body^[N (c, rs)] (c, rs)).1).bits ++
               (arrayBits ((body^[N (c, rs)] (c, rs)).2.map encode) ++ s)) u)
          (C * (N (c, rs) + 1) * (L + 1) ^ d * (D_unit ctx B) ^ k)
          (arrayWidthBound ctx L + max s.length u.length + C * (D_unit ctx B) ^ k) := by
  have hpair : P (fun c : Ctrl => encode c) (fun c => (cond c, c)) := hcond.pair P_self
  obtain ⟨M_c, k_c, hM_c⟩ := P_spaceRuns_tight hpair
  obtain ⟨M_b, C_b, k_b, hM_b⟩ := hbody
  let k := max (k_c + 1) k_b
  let C := C_b + 20
  refine ⟨ArrayScanVM.ctrlWhile M_c M_b, C, k, fun ctx L B c rs s u hv => ?_⟩
  have hD : 2 ≤ D_unit ctx B := D_unit_ge_two ctx B
  have hL : 1 ≤ (L + 1) ^ d := Nat.one_le_pow d (L + 1) (Nat.succ_pos L)
  have hkc : k_c ≤ k := (Nat.le_succ k_c).trans (le_max_left _ _)
  have hkb : k_b ≤ k := le_max_right _ _
  have hD_k : D_unit ctx B ≤ D_unit ctx B ^ k :=
    Nat.le_self_pow (by omega) (D_unit ctx B)
  have hiter_valid : ∀ j, ValidState ctx L B (body^[j] (c, rs)).1 (body^[j] (c, rs)).2 := by
    intro j
    induction j with
    | zero => exact hv
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact hpres ctx L B _ _ ih
  let W_base := arrayWidthBound ctx L + max s.length u.length + (C_b + 10) * D_unit ctx B ^ k
  have hcond_run : ∀ j ≤ N (c, rs),
      SpaceRuns M_c
        (io ((encode (body^[j] (c, rs)).1).bits ++
          (arrayBits ((body^[j] (c, rs)).2.map encode) ++ s)) u)
        (io ((encode (cond (body^[j] (c, rs)).1, (body^[j] (c, rs)).1)).bits ++
          (arrayBits ((body^[j] (c, rs)).2.map encode) ++ s)) u)
        (D_unit ctx B ^ k) W_base := by
    intro j _
    have hvj := hiter_valid j
    have hcw : (encode (body^[j] (c, rs)).1).width + 2 ≤ D_unit ctx B := by
      have := width_encode_ctrl_le hvj.1; unfold D_unit; omega
    have hrs := arrayBits_rows_length_le hvj.2.1 hvj.2.2
    have hpow_c : ((encode (body^[j] (c, rs)).1).width + 2) ^ k_c ≤ D_unit ctx B ^ k :=
      (Nat.pow_le_pow_left hcw k_c).trans (Nat.pow_le_pow_right (by omega) hkc)
    refine (hM_c (body^[j] (c, rs)).1 (arrayBits ((body^[j] (c, rs)).2.map encode) ++ s) u).mono
      hpow_c ?_
    rw [List.length_append]
    have h2c : 2 * (encode (body^[j] (c, rs)).1).width ≤ 2 * D_unit ctx B := by omega
    have h10 : 4 * D_unit ctx B ^ k ≤ (C_b + 10) * D_unit ctx B ^ k :=
      Nat.mul_le_mul_right _ (by omega)
    dsimp only [W_base]; omega
  have hbody_run : ∀ j < N (c, rs),
      SpaceRuns M_b
        (io ((encode (body^[j] (c, rs)).1).bits ++
          (arrayBits ((body^[j] (c, rs)).2.map encode) ++ s)) u)
        (io ((encode (body^[j + 1] (c, rs)).1).bits ++
          (arrayBits ((body^[j + 1] (c, rs)).2.map encode) ++ s)) u)
        (C_b * (L + 1) ^ d * D_unit ctx B ^ k) W_base := by
    intro j _
    have hvj := hiter_valid j
    rw [Function.iterate_succ_apply']
    refine (hM_b ctx L B (body^[j] (c, rs)).1 (body^[j] (c, rs)).2 s u hvj).mono
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hkb)) ?_
    have := Nat.mul_le_mul (show C_b ≤ C_b + 10 by omega)
      (Nat.pow_le_pow_right (by omega : 1 ≤ D_unit ctx B) hkb)
    dsimp only [W_base]; omega
  have hloop := ctrlWhile_space M_c M_b cond
    (fun j => (body^[j] (c, rs)).1)
    (fun j => arrayBits ((body^[j] (c, rs)).2.map encode) ++ s)
    u (N (c, rs)) (D_unit ctx B ^ k) (C_b * (L + 1) ^ d * D_unit ctx B ^ k) W_base
    (hgo ctx L B c rs hv) (hend ctx L B c rs hv) hcond_run hbody_run
  refine hloop.mono ?_ ?_
  · dsimp only [C]
    have h1 : 1 ≤ (L + 1) ^ d * D_unit ctx B ^ k := Nat.mul_pos hL (by nlinarith)
    have h2 : D_unit ctx B ^ k ≤ (L + 1) ^ d * D_unit ctx B ^ k := Nat.le_mul_of_pos_left _ hL
    have hstep_le : C_b * (L + 1) ^ d * D_unit ctx B ^ k + D_unit ctx B ^ k + 6 ≤
        (C_b + 7) * (L + 1) ^ d * D_unit ctx B ^ k := by nlinarith
    have hmul : N (c, rs) * (C_b * (L + 1) ^ d * D_unit ctx B ^ k + D_unit ctx B ^ k + 6) ≤
        N (c, rs) * ((C_b + 7) * (L + 1) ^ d * D_unit ctx B ^ k) :=
      Nat.mul_le_mul_left _ hstep_le
    nlinarith
  · dsimp only [W_base, C]; nlinarith

/-- Set `sreg[k] := rOne (modSafe M₀) rem.length`. -/
def oneSRegFn (k : ℕ) (c : Ctrl) : Ctrl :=
  setSReg c k (rOne (modSafe c.1.1) c.1.2.length)

lemma validPres_oneSReg (k : ℕ) : ValidPres (fun st => (oneSRegFn k st.1, st.2)) := by
  intro ctx L B c rs hv
  refine ⟨validCtrl_setSReg hv.1 ?_, hv.2⟩
  rw [hv.1.1, modSafe_eq hv.1.2.1.1]
  exact rOne_valid hv.1.2.1.1

lemma realizes_oneSReg (k : ℕ) : Realizes (fun st => (oneSRegFn k st.1, st.2)) 0 :=
  Realizes.of_ctrl (P_setSReg P_self k
    (P_rOne (P_modSafe P_self.fst.fst) P_self.fst.snd.length P_self.fst.snd.length_small))

/-- Set `ireg[r] := getIReg c r / 2`. -/
def div2IRegFn (r : ℕ) (c : Ctrl) : Ctrl :=
  setIReg c r (getIReg c r / 2)

lemma validCtrl_div2IRegFn {ctx : RingCtx} {L B : ℕ} {c : Ctrl}
    (hc : ValidCtrl ctx L B c) {r : ℕ} (hr4 : r ≠ 4) :
    ValidCtrl ctx L B (div2IRegFn r c) := by
  refine validCtrl_setIReg hc hr4 ?_
  by_cases hr' : r < c.2.1.length
  · rw [getIReg, List.getD_eq_getElem _ _ hr']
    exact (Nat.div_le_self _ 2).trans (hc.2.2.2.2.1 _ (List.getElem_mem hr'))
  · rw [getIReg, List.getD_eq_default _ _ (Nat.le_of_not_lt hr')]
    exact Nat.zero_le B

lemma validPres_div2IReg (r : ℕ) (hr4 : r ≠ 4) :
    ValidPres (fun st => (div2IRegFn r st.1, st.2)) :=
  fun _ _ _ _ _ hv => ⟨validCtrl_div2IRegFn hv.1 hr4, hv.2⟩

lemma realizes_div2IReg (r : ℕ) : Realizes (fun st => (div2IRegFn r st.1, st.2)) 0 :=
  Realizes.of_ctrl (P_setIReg P_self r ((P_getIReg P_self r).ndiv (P.const _ 2)))

/-- Copy `ireg[src]` into `ireg[dst]`. -/
def copyIRegFn (dst src : ℕ) (c : Ctrl) : Ctrl :=
  setIReg c dst (getIReg c src)

lemma validCtrl_copyIRegFn {ctx : RingCtx} {L B : ℕ} {c : Ctrl}
    (hc : ValidCtrl ctx L B c) {dst src : ℕ} (hd4 : dst ≠ 4) :
    ValidCtrl ctx L B (copyIRegFn dst src c) := by
  refine validCtrl_setIReg hc hd4 ?_
  by_cases hs : src < c.2.1.length
  · rw [getIReg, List.getD_eq_getElem _ _ hs]
    exact hc.2.2.2.2.1 _ (List.getElem_mem hs)
  · rw [getIReg, List.getD_eq_default _ _ (Nat.le_of_not_lt hs)]
    exact Nat.zero_le B

lemma validPres_copyIReg (dst src : ℕ) (hd4 : dst ≠ 4) :
    ValidPres (fun st => (copyIRegFn dst src st.1, st.2)) :=
  fun _ _ _ _ _ hv => ⟨validCtrl_copyIRegFn hv.1 hd4, hv.2⟩

lemma realizes_copyIReg (dst src : ℕ) : Realizes (fun st => (copyIRegFn dst src st.1, st.2)) 0 :=
  Realizes.of_ctrl (P_setIReg P_self dst (P_getIReg P_self src))

/-- Compute `sreg[dst] := rHenselInv (getIReg c 5) ctx.1 ctx.2 (getSReg c src)`. -/
def henselInvSRegFn (dst src : ℕ) (c : Ctrl) : Ctrl :=
  setSReg c dst (rHenselInv (getIReg c 5) c.1.1 c.1.2 (getSReg c src))

lemma validPres_henselInvSReg (dst src : ℕ) :
    ValidPres (fun st => (henselInvSRegFn dst src st.1, st.2)) := by
  intro ctx L B c rs hv
  refine ⟨validCtrl_setSReg hv.1 ?_, hv.2⟩
  rw [hv.1.1]
  exact rHenselInv_valid hv.1.2.1.1 (getIReg c 5) (getSReg c src)

lemma realizes_henselInvSReg (dst src : ℕ) :
    Realizes (fun st => (henselInvSRegFn dst src st.1, st.2)) 0 :=
  Realizes.of_ctrl (P_setSReg P_self dst
    (P_rHenselInv (P_getIReg P_self 5) P_self.fst.fst P_self.fst.snd (P_getSReg P_self src)))

/-- `SeriesOps.binSteps e = e.size` for every `e : ℕ`. -/
lemma binSteps_eq_size (e : ℕ) : binSteps e = e.size := by
  rw [binSteps_eq_clog]
  apply le_antisymm
  · rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    have := Nat.lt_size_self e
    omega
  · rw [Nat.size_le]
    have := Nat.le_pow_clog (by decide : 1 < 2) (e + 1)
    omega

end Utilities

/-! ## Section 1: Binary Exponentiation `seriesBinPowFn` & `seriesBinPowPairFn` -/

section SeriesBinPowVM

/-- Single iteration of binary squaring on `(dst, base, eReg)`:
if `eReg % 2 = 1` then `dst := dst * base`; `base := base * base`; `eReg := eReg / 2`. -/
def seriesBinPowStepFn (dst base tmp mulScr eReg : ℕ) : Ctrl × List Row → Ctrl × List Row :=
  let mulDst := (runScanFn 1 dst tmp 0) ∘ (seriesMulFn tmp dst base mulScr)
  let condOdd : Ctrl → Bool := fun c => decide (getIReg c eReg % 2 = 1)
  let stepMul : Ctrl × List Row → Ctrl × List Row :=
    fun st => if condOdd st.1 then mulDst st else st
  let sqBase := (runScanFn 1 base tmp 0) ∘ (seriesMulFn tmp base base mulScr)
  (fun st => (div2IRegFn eReg st.1, st.2)) ∘ sqBase ∘ stepMul

/-- Binary exponentiation `slot[dst] := slot[src] ^ (getIReg c eReg) mod X^L`.
Copies `src → base` first, sets `dst := 1`, then iterates `seriesBinPowStepFn` `binSteps e` times.
Uses scratch columns `base, tmp, mulScr`, exponent register `eReg` (`eReg ∉ {0, 1, 4}`),
and `seriesMulFn` internal registers `ireg 0, 1` and `sreg 0, 1`. -/
def seriesBinPowFn (dst src base tmp mulScr eReg : ℕ) : Ctrl × List Row → Ctrl × List Row :=
  let init := (runScanFn 18 dst 1 0) ∘ (runScanFn 1 base src 0)
  let step := seriesBinPowStepFn dst base tmp mulScr eReg
  fun st =>
    let st0 := init st
    step^[binSteps (getIReg st0.1 eReg)] st0

lemma validPres_seriesBinPowStep (dst base tmp mulScr eReg : ℕ) (he4 : eReg ≠ 4) :
    ValidPres (seriesBinPowStepFn dst base tmp mulScr eReg) := by
  unfold seriesBinPowStepFn
  have hmul : ValidPres ((runScanFn 1 dst tmp 0) ∘ (seriesMulFn tmp dst base mulScr)) :=
    (ValidPres.runScan 1 dst tmp 0).compR (validPres_seriesMul tmp dst base mulScr)
  have hcond : ValidPres (fun st => if decide (getIReg st.1 eReg % 2 = 1) then
      ((runScanFn 1 dst tmp 0) ∘ (seriesMulFn tmp dst base mulScr)) st else st) := by
    intro ctx L B c rs hv
    dsimp only
    split_ifs
    · exact hmul ctx L B c rs hv
    · exact hv
  have hsq : ValidPres ((runScanFn 1 base tmp 0) ∘ (seriesMulFn tmp base base mulScr)) :=
    (ValidPres.runScan 1 base tmp 0).compR (validPres_seriesMul tmp base base mulScr)
  exact (validPres_div2IReg eReg he4).compR (hsq.compR hcond)

theorem validPres_seriesBinPow (dst src base tmp mulScr eReg : ℕ) (he4 : eReg ≠ 4) :
    ValidPres (seriesBinPowFn dst src base tmp mulScr eReg) := by
  intro ctx L B c rs hv
  unfold seriesBinPowFn
  dsimp only
  have hv0 : ValidState ctx L B
      (((runScanFn 18 dst 1 0) ∘ (runScanFn 1 base src 0)) (c, rs)).1
      (((runScanFn 18 dst 1 0) ∘ (runScanFn 1 base src 0)) (c, rs)).2 :=
    ((ValidPres.runScan 18 dst 1 0).compR (ValidPres.runScan 1 base src 0)) ctx L B c rs hv
  set st0 := ((runScanFn 18 dst 1 0) ∘ (runScanFn 1 base src 0)) (c, rs)
  have hst := validPres_seriesBinPowStep dst base tmp mulScr eReg he4
  generalize binSteps (getIReg st0.1 eReg) = n
  induction n with
  | zero => exact hv0
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hst ctx L B _ _ ih

lemma realizes_seriesBinPowStep (dst base tmp mulScr eReg : ℕ) :
    Realizes (seriesBinPowStepFn dst base tmp mulScr eReg) 2 := by
  unfold seriesBinPowStepFn
  have hmul : Realizes ((runScanFn 1 dst tmp 0) ∘ (seriesMulFn tmp dst base mulScr)) 2 :=
    Realizes.compR (Realizes.runScan 1 dst tmp 0) (realizes_seriesMul tmp dst base mulScr)
      (validPres_seriesMul tmp dst base mulScr) (by omega) (by omega)
  have hcondP : P (fun c : Ctrl => encode c) (fun c => decide (getIReg c eReg % 2 = 1)) :=
    ((P_getIReg P_self eReg).nmod (P.const _ 2)).eq (P.const _ 1)
  have hif : Realizes (fun st => if decide (getIReg st.1 eReg % 2 = 1) then
      ((runScanFn 1 dst tmp 0) ∘ (seriesMulFn tmp dst base mulScr)) st else st) 2 :=
    Realizes.ctrlIf hcondP hmul (Realizes.id.mono_deg (Nat.zero_le 2))
  have hif_p : ValidPres (fun st => if decide (getIReg st.1 eReg % 2 = 1) then
      ((runScanFn 1 dst tmp 0) ∘ (seriesMulFn tmp dst base mulScr)) st else st) := by
    intro ctx L B c rs hv
    dsimp only
    split_ifs
    · exact ((ValidPres.runScan 1 dst tmp 0).compR (validPres_seriesMul tmp dst base mulScr))
        ctx L B c rs hv
    · exact hv
  have hsq : Realizes ((runScanFn 1 base tmp 0) ∘ (seriesMulFn tmp base base mulScr)) 2 :=
    Realizes.compR (Realizes.runScan 1 base tmp 0) (realizes_seriesMul tmp base base mulScr)
      (validPres_seriesMul tmp base base mulScr) (by omega) (by omega)
  have hsq_p : ValidPres ((runScanFn 1 base tmp 0) ∘ (seriesMulFn tmp base base mulScr)) :=
    (ValidPres.runScan 1 base tmp 0).compR (validPres_seriesMul tmp base base mulScr)
  exact Realizes.compR (realizes_div2IReg eReg)
    (Realizes.compR hsq hif hif_p le_rfl le_rfl)
    (hsq_p.compR hif_p) le_rfl (by omega)

lemma seriesBinPowStepFn_eReg {dst base tmp mulScr eReg : ℕ}
    {ctx : RingCtx} {L B : ℕ} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx L B c rs)
    (he : eReg < numIRegs) (he0 : eReg ≠ 0) (he1 : eReg ≠ 1) :
    getIReg (seriesBinPowStepFn dst base tmp mulScr eReg (c, rs)).1 eReg = getIReg c eReg / 2 := by
  unfold seriesBinPowStepFn
  dsimp only [Function.comp_apply]
  have hstep1 : ValidState ctx L B
      (if decide (getIReg c eReg % 2 = 1) then
        (runScanFn 1 dst tmp 0 (seriesMulFn tmp dst base mulScr (c, rs))) else (c, rs)).1
      (if decide (getIReg c eReg % 2 = 1) then
        (runScanFn 1 dst tmp 0 (seriesMulFn tmp dst base mulScr (c, rs))) else (c, rs)).2 ∧
      getIReg (if decide (getIReg c eReg % 2 = 1) then
        (runScanFn 1 dst tmp 0 (seriesMulFn tmp dst base mulScr (c, rs))) else (c, rs)).1 eReg =
        getIReg c eReg := by
    split_ifs
    · have hv1 := validPres_seriesMul tmp dst base mulScr ctx L B c rs hv
      have hv2 := ValidPres.runScan 1 dst tmp 0 ctx L B _ _ hv1
      refine ⟨hv2, ?_⟩
      rw [runScanFn_getIReg_ne 1 dst tmp 0 hv1 he he0,
        seriesMulFn_getIReg_ne hv he he0 he1]
    · exact ⟨hv, rfl⟩
  set st1 := if decide (getIReg c eReg % 2 = 1) then
      runScanFn 1 dst tmp 0 (seriesMulFn tmp dst base mulScr (c, rs)) else (c, rs)
  have hv2 := validPres_seriesMul tmp base base mulScr ctx L B st1.1 st1.2 hstep1.1
  have hv3 := ValidPres.runScan 1 base tmp 0 ctx L B _ _ hv2
  have helen : eReg < (runScanFn 1 base tmp 0 (seriesMulFn tmp base base mulScr st1)).1.2.1.length := by
    rw [hv3.1.2.2.2.1]; exact he
  unfold div2IRegFn
  rw [getIReg_setIReg_same helen,
    runScanFn_getIReg_ne 1 base tmp 0 hv2 he he0,
    seriesMulFn_getIReg_ne hstep1.1 he he0 he1, hstep1.2]

lemma div_two_iter_pos (n j : ℕ) (hj : j < binSteps n) : 0 < n / 2 ^ j := by
  induction n using Nat.strong_induction_on generalizing j with
  | ind n ih =>
    cases n with
    | zero => simp [binSteps] at hj
    | succ m =>
      cases j with
      | zero => simp
      | succ j =>
        rw [binSteps] at hj
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        exact ih ((m + 1) / 2) (by omega) j (by omega)

lemma div_two_iter_end (n : ℕ) : n / 2 ^ binSteps n = 0 := by
  rw [binSteps_eq_size]
  exact Nat.div_eq_of_lt (Nat.lt_size_self n)

/-- Explicit `SpaceRuns` realization of `seriesBinPowFn` with time
`C * ((getIReg c eReg).size + 1) * (L + 1)^2 * (D_unit ctx B)^k` and linear-in-`L` space
`arrayWidthBound ctx L + max s.length u.length + C * (D_unit ctx B)^k`! -/
theorem seriesBinPow_spaceRuns (dst src base tmp mulScr eReg : ℕ)
    (he : eReg < numIRegs) (he0 : eReg ≠ 0) (he1 : eReg ≠ 1) (he4 : eReg ≠ 4) :
    ∃ M : StackVM.Machine, ∃ C k : ℕ,
      ∀ ctx L B c rs s u, ValidState ctx L B c rs →
        SpaceRuns M
          (io ((encode c).bits ++ (arrayBits (rs.map encode) ++ s)) u)
          (io ((encode (seriesBinPowFn dst src base tmp mulScr eReg (c, rs)).1).bits ++
               (arrayBits ((seriesBinPowFn dst src base tmp mulScr eReg (c, rs)).2.map encode) ++ s)) u)
          (C * ((getIReg c eReg).size + 1) * (L + 1) ^ 2 * (D_unit ctx B) ^ k)
          (arrayWidthBound ctx L + max s.length u.length + C * (D_unit ctx B) ^ k) := by
  let init : Ctrl × List Row → Ctrl × List Row :=
    (runScanFn 18 dst 1 0) ∘ (runScanFn 1 base src 0)
  have hinit_r : Realizes init 1 :=
    Realizes.compR (Realizes.runScan 18 dst 1 0) (Realizes.runScan 1 base src 0)
      (ValidPres.runScan 1 base src 0) le_rfl le_rfl
  have hinit_p : ValidPres init :=
    (ValidPres.runScan 18 dst 1 0).compR (ValidPres.runScan 1 base src 0)
  let step := seriesBinPowStepFn dst base tmp mulScr eReg
  have hstep_r : Realizes step 2 := realizes_seriesBinPowStep dst base tmp mulScr eReg
  have hstep_p : ValidPres step := validPres_seriesBinPowStep dst base tmp mulScr eReg he4
  have hcond_p : P (fun c : Ctrl => encode c) (fun c => decide (0 < getIReg c eReg)) :=
    (P.const _ 0).nlt (P_getIReg P_self eReg)
  have hiter_e : ∀ ctx L B c rs, ValidState ctx L B c rs →
      ∀ j, ValidState ctx L B (step^[j] (c, rs)).1 (step^[j] (c, rs)).2 ∧
        getIReg (step^[j] (c, rs)).1 eReg = getIReg c eReg / 2 ^ j := by
    intro ctx L B c rs hv j
    induction j with
    | zero => exact ⟨hv, by simp⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨hstep_p ctx L B _ _ ih.1, ?_⟩
      rw [seriesBinPowStepFn_eReg ih.1 he he0 he1, ih.2, Nat.div_div_eq_div_mul, ← pow_succ]
  obtain ⟨M_w, C_w, k_w, hM_w⟩ := ctrlWhile_aos_bound hcond_p hstep_r hstep_p
    (fun st => binSteps (getIReg st.1 eReg))
    (fun ctx L B c rs hv j hj => by
      rw [(hiter_e ctx L B c rs hv j).2, decide_eq_true_eq]
      exact div_two_iter_pos (getIReg c eReg) j hj)
    (fun ctx L B c rs hv => by
      rw [(hiter_e ctx L B c rs hv _).2, div_two_iter_end]
      rfl)
  obtain ⟨M_i, C_i, k_i, hM_i⟩ := hinit_r
  refine ⟨M_i.seq M_w, C_i + C_w, max k_i k_w, fun ctx L B c rs s u hv => ?_⟩
  have hv0 := hinit_p ctx L B c rs hv
  have he_init : getIReg (init (c, rs)).1 eReg = getIReg c eReg := by
    have hv1 := ValidPres.runScan 1 base src 0 ctx L B c rs hv
    dsimp only [init, Function.comp_apply]
    rw [runScanFn_getIReg_ne 18 dst 1 0 hv1 he he0,
      runScanFn_getIReg_ne 1 base src 0 hv he he0]
  have hr1 := hM_i ctx L B c rs s u hv
  have hr2 := hM_w ctx L B (init (c, rs)).1 (init (c, rs)).2 s u hv0
  have hD : 1 ≤ D_unit ctx B := (D_unit_ge_two ctx B).trans' (by decide)
  have hL : 1 ≤ L + 1 := Nat.succ_pos L
  have hL12 : (L + 1) ^ 1 ≤ (L + 1) ^ 2 := Nat.pow_le_pow_right hL (by decide)
  have hki : D_unit ctx B ^ k_i ≤ D_unit ctx B ^ max k_i k_w :=
    Nat.pow_le_pow_right hD (le_max_left _ _)
  have hkw : D_unit ctx B ^ k_w ≤ D_unit ctx B ^ max k_i k_w :=
    Nat.pow_le_pow_right hD (le_max_right _ _)
  have hseq := seq_space hr1 hr2
  refine hseq.mono ?_ ?_
  · rw [he_init, binSteps_eq_size]
    have h1 : C_i * (L + 1) ^ 1 * D_unit ctx B ^ k_i ≤
        C_i * ((getIReg c eReg).size + 1) * (L + 1) ^ 2 * D_unit ctx B ^ max k_i k_w := by
      have ha : C_i * (L + 1) ^ 1 ≤ C_i * ((getIReg c eReg).size + 1) * (L + 1) ^ 2 := by
        have hpos : 1 ≤ (getIReg c eReg).size + 1 := Nat.succ_pos _
        calc C_i * (L + 1) ^ 1
            = C_i * 1 * (L + 1) ^ 1 := by ring
          _ ≤ C_i * ((getIReg c eReg).size + 1) * (L + 1) ^ 2 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hpos) hL12
      exact Nat.mul_le_mul ha hki
    have h2 : C_w * ((getIReg c eReg).size + 1) * (L + 1) ^ 2 * D_unit ctx B ^ k_w ≤
        C_w * ((getIReg c eReg).size + 1) * (L + 1) ^ 2 * D_unit ctx B ^ max k_i k_w :=
      Nat.mul_le_mul_left _ hkw
    nlinarith
  · dsimp only
    have h1 : C_i * D_unit ctx B ^ k_i ≤ (C_i + C_w) * D_unit ctx B ^ max k_i k_w :=
      Nat.mul_le_mul (Nat.le_add_right _ _) hki
    have h2 : C_w * D_unit ctx B ^ k_w ≤ (C_i + C_w) * D_unit ctx B ^ max k_i k_w :=
      Nat.mul_le_mul (Nat.le_add_left _ _) hkw
    omega

/-- `seriesBinPowFn` is in `Realizes ... 2` (since `(getIReg c eReg).size + 1 ≤ D_unit ctx B`)! -/
theorem realizes_seriesBinPow (dst src base tmp mulScr eReg : ℕ)
    (he : eReg < numIRegs) (he0 : eReg ≠ 0) (he1 : eReg ≠ 1) (he4 : eReg ≠ 4) :
    Realizes (seriesBinPowFn dst src base tmp mulScr eReg) 2 := by
  obtain ⟨M, C, k, hM⟩ := seriesBinPow_spaceRuns dst src base tmp mulScr eReg he he0 he1 he4
  refine ⟨M, C, k + 1, fun ctx L B c rs s u hv => ?_⟩
  have hD : 2 ≤ D_unit ctx B := D_unit_ge_two ctx B
  have he_le_B : getIReg c eReg ≤ B := by
    have hlen : eReg < c.2.1.length := by rw [hv.1.2.2.2.1]; exact he
    rw [getIReg, List.getD_eq_getElem _ _ hlen]
    exact hv.1.2.2.2.2.1 _ (List.getElem_mem hlen)
  have hsz_le : (getIReg c eReg).size + 1 ≤ D_unit ctx B := by
    have h1 : (getIReg c eReg).size ≤ B.size := Nat.size_le_size he_le_B
    have h2 : B.size + 1 ≤ numIRegs * (B.size + 2) := by unfold numIRegs; omega
    unfold D_unit ctrlWidthBound
    omega
  refine (hM ctx L B c rs s u hv).mono ?_ ?_
  · rw [pow_succ]
    calc C * ((getIReg c eReg).size + 1) * (L + 1) ^ 2 * D_unit ctx B ^ k
        ≤ C * D_unit ctx B * (L + 1) ^ 2 * D_unit ctx B ^ k :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsz_le))
      _ = C * (L + 1) ^ 2 * (D_unit ctx B ^ k * D_unit ctx B) := by ring
  · have hpow : D_unit ctx B ^ k ≤ D_unit ctx B ^ (k + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
    have := Nat.mul_le_mul_left C hpow
    dsimp only; omega

/-- Exact agreement of `seriesBinPowFn` with `SeriesOps.seriesPow` (and frame preservation
for all untouched columns, integer registers, and scalar registers)! -/
theorem seriesBinPowFn_agrees {dst src base tmp mulScr eReg K B : ℕ}
    {ctx : RingCtx} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs) (hm : 0 < ctx.2.length)
    (hdst : dst < numSlots) (hbase : base < numSlots)
    (htmp : tmp < numSlots) (hmul : mulScr < numSlots)
    (hdb : dst ≠ base) (hdt : dst ≠ tmp) (hdm : dst ≠ mulScr)
    (hbt : base ≠ tmp) (hbm : base ≠ mulScr) (htm : tmp ≠ mulScr)
    (he : eReg < numIRegs) (he0 : eReg ≠ 0) (he1 : eReg ≠ 1) (he4 : eReg ≠ 4) :
    let fLift := ctxPoly ctx.1 ctx.2
    let res := seriesBinPowFn dst src base tmp mulScr eReg (c, rs)
    evalColSeries fLift ctx dst K res.2 =
      seriesPow (evalColSeries fLift ctx src K rs) (getIReg c eReg) ∧
    (∀ s < numSlots, s ≠ dst → s ≠ base → s ≠ tmp → s ≠ mulScr →
      evalColSeries fLift ctx s K res.2 = evalColSeries fLift ctx s K rs) ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ eReg → getIReg res.1 k = getIReg c k) ∧
    (∀ sr < numSRegs, sr ≠ 0 → sr ≠ 1 → getSReg res.1 sr = getSReg c sr) := by
  intro fLift res
  let step := seriesBinPowStepFn dst base tmp mulScr eReg
  have hstep_spec : ∀ c' rs', ValidState ctx (K + 1) B c' rs' →
      let st' := step (c', rs')
      ValidState ctx (K + 1) B st'.1 st'.2 ∧
      getIReg st'.1 eReg = getIReg c' eReg / 2 ∧
      evalColSeries fLift ctx dst K st'.2 =
        (if getIReg c' eReg % 2 = 1 then
          seriesMul (evalColSeries fLift ctx dst K rs') (evalColSeries fLift ctx base K rs')
        else evalColSeries fLift ctx dst K rs') ∧
      evalColSeries fLift ctx base K st'.2 =
        seriesMul (evalColSeries fLift ctx base K rs') (evalColSeries fLift ctx base K rs') ∧
      (∀ s < numSlots, s ≠ dst → s ≠ base → s ≠ tmp → s ≠ mulScr →
        evalColSeries fLift ctx s K st'.2 = evalColSeries fLift ctx s K rs') ∧
      (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ eReg → getIReg st'.1 k = getIReg c' k) ∧
      (∀ sr < numSRegs, sr ≠ 0 → sr ≠ 1 → getSReg st'.1 sr = getSReg c' sr) := by
    intro c' rs' hv'
    have hstep1 :
        let st1 := if decide (getIReg c' eReg % 2 = 1) then
          runScanFn 1 dst tmp 0 (seriesMulFn tmp dst base mulScr (c', rs')) else (c', rs')
        ValidState ctx (K + 1) B st1.1 st1.2 ∧
        evalColSeries fLift ctx dst K st1.2 =
          (if getIReg c' eReg % 2 = 1 then
            seriesMul (evalColSeries fLift ctx dst K rs') (evalColSeries fLift ctx base K rs')
          else evalColSeries fLift ctx dst K rs') ∧
        evalColSeries fLift ctx base K st1.2 = evalColSeries fLift ctx base K rs' ∧
        (∀ s < numSlots, s ≠ dst → s ≠ base → s ≠ tmp → s ≠ mulScr →
          evalColSeries fLift ctx s K st1.2 = evalColSeries fLift ctx s K rs') ∧
        (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → getIReg st1.1 k = getIReg c' k) ∧
        (∀ sr < numSRegs, sr ≠ 0 → sr ≠ 1 → getSReg st1.1 sr = getSReg c' sr) := by
      dsimp only
      by_cases hodd : getIReg c' eReg % 2 = 1
      · simp only [hodd, decide_true, ↓reduceIte]
        rcases hm1 : seriesMulFn tmp dst base mulScr (c', rs') with ⟨cm, rsm⟩
        rcases hc1 : runScanFn 1 dst tmp 0 (cm, rsm) with ⟨cc, rsc⟩
        obtain ⟨hvm, hirm, hsrm, hvalm, hfrm⟩ :=
          step_seriesMul hv' hm1 htmp hdst hbase hmul hdt.symm hbt.symm htm hdm.symm hbm.symm
        obtain ⟨hvc, hirc, hsrc, hfrc⟩ := step_runScan_pure hvm hc1 (by omega) (by omega)
        have hdst_eq := evalColSeries_runScan_copy hvm (a := dst) (b := tmp) (c := 0) hdst
        rw [hc1] at hdst_eq
        refine ⟨hvc, by rw [hdst_eq, hvalm],
          by rw [hfrc base hbase hdb.symm, hfrm base hbase hbt hbm],
          fun s hs hsd hsb hst hsm => by rw [hfrc s hs hsd, hfrm s hs hst hsm],
          fun k hk h0 h1 => by rw [hirc k hk h0, hirm k hk h0 h1],
          fun sr hsr h0 h1 => by rw [hsrc sr, hsrm sr hsr h0 h1]⟩
      · rw [if_neg (by simp [hodd]), if_neg hodd]
        exact ⟨hv', rfl, rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
    set st1 := if decide (getIReg c' eReg % 2 = 1) then
      runScanFn 1 dst tmp 0 (seriesMulFn tmp dst base mulScr (c', rs')) else (c', rs')
    rcases hm2 : seriesMulFn tmp base base mulScr st1 with ⟨cm2, rsm2⟩
    rcases hc2 : runScanFn 1 base tmp 0 (cm2, rsm2) with ⟨cc2, rsc2⟩
    obtain ⟨hvm2, hirm2, hsrm2, hvalm2, hfrm2⟩ :=
      step_seriesMul hstep1.1 hm2 htmp hbase hbase hmul hbt.symm hbt.symm htm hbm.symm hbm.symm
    obtain ⟨hvc2, hirc2, hsrc2, hfrc2⟩ := step_runScan_pure hvm2 hc2 (by omega) (by omega)
    have hbase_eq := evalColSeries_runScan_copy hvm2 (a := base) (b := tmp) (c := 0) hbase
    rw [hc2] at hbase_eq
    have he_len : eReg < cc2.2.1.length := by rw [hvc2.1.2.2.2.1]; exact he
    have hk_len : ∀ k < numIRegs, k < cc2.2.1.length := fun k hk => by rw [hvc2.1.2.2.2.1]; exact hk
    have hst_eq : step (c', rs') = (div2IRegFn eReg cc2, rsc2) := by
      dsimp only [step, seriesBinPowStepFn, Function.comp_apply]
      change (div2IRegFn eReg (runScanFn 1 base tmp 0 (seriesMulFn tmp base base mulScr st1)).1,
              (runScanFn 1 base tmp 0 (seriesMulFn tmp base base mulScr st1)).2) = _
      rw [hm2, hc2]
    dsimp only
    rw [hst_eq]
    refine ⟨⟨validCtrl_div2IRegFn hvc2.1 he4, hvc2.2⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold div2IRegFn
      rw [getIReg_setIReg_same he_len, hirc2 eReg he he0, hirm2 eReg he he0 he1,
        hstep1.2.2.2.2.1 eReg he he0 he1]
    · rw [hfrc2 dst hdst hdb, hfrm2 dst hdst hdt hdm, hstep1.2.1]
    · rw [hbase_eq, hvalm2, hstep1.2.2.1]
    · intro s hs hsd hsb hst hsm
      rw [hfrc2 s hs hsb, hfrm2 s hs hst hsm, hstep1.2.2.2.1 s hs hsd hsb hst hsm]
    · intro k hk h0 h1 hne
      unfold div2IRegFn
      rw [getIReg_setIReg_ne (hk_len k hk) hne, hirc2 k hk h0, hirm2 k hk h0 h1,
        hstep1.2.2.2.2.1 k hk h0 h1]
    · intro sr hsr h0 h1
      change getSReg cc2 sr = getSReg c' sr
      rw [hsrc2 sr, hsrm2 sr hsr h0 h1, hstep1.2.2.2.2.2 sr hsr h0 h1]
  have hloop : ∀ (e : ℕ) (c' : Ctrl) (rs' : List Row),
      ValidState ctx (K + 1) B c' rs' → getIReg c' eReg = e →
      let stF := step^[binSteps e] (c', rs')
      evalColSeries fLift ctx dst K stF.2 =
        (seriesPowLoop e (evalColSeries fLift ctx dst K rs')
          (evalColSeries fLift ctx base K rs')).val ∧
      (∀ s < numSlots, s ≠ dst → s ≠ base → s ≠ tmp → s ≠ mulScr →
        evalColSeries fLift ctx s K stF.2 = evalColSeries fLift ctx s K rs') ∧
      (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → k ≠ eReg → getIReg stF.1 k = getIReg c' k) ∧
      (∀ sr < numSRegs, sr ≠ 0 → sr ≠ 1 → getSReg stF.1 sr = getSReg c' sr) := by
    intro e
    induction e using Nat.strong_induction_on with
    | ind e ih =>
      intro c' rs' hv' heq
      cases e with
      | zero =>
        simp [binSteps, seriesPowLoop]
      | succ m =>
        rw [binSteps, add_comm 1, Function.iterate_succ_apply]
        rcases hst1 : step (c', rs') with ⟨c1, rs1⟩
        obtain ⟨hv1, he1', hdst1, hbase1, hfr1, hir1, hsr1⟩ := hstep_spec c' rs' hv'
        rw [hst1] at hv1 he1' hdst1 hbase1 hfr1 hir1 hsr1
        rw [heq] at he1' hdst1
        have hih := ih ((m + 1) / 2) (by omega) c1 rs1 hv1 he1'
        refine ⟨?_,
          fun s hs hsd hsb hst hsm => (hih.2.1 s hs hsd hsb hst hsm).trans (hfr1 s hs hsd hsb hst hsm),
          fun k hk h0 h1 hne => (hih.2.2.1 k hk h0 h1 hne).trans (hir1 k hk h0 h1 hne),
          fun sr hsr h0 h1 => (hih.2.2.2 sr hsr h0 h1).trans (hsr1 sr hsr h0 h1)⟩
        rw [hih.1, hdst1, hbase1]
        conv_rhs => unfold seriesPowLoop
        dsimp only
        rw [seriesMulCosted_val]
        split_ifs
        · rw [seriesMulCosted_val]
        · rfl
  rcases hs1 : runScanFn 1 base src 0 (c, rs) with ⟨c1, rs1⟩
  rcases hs2 : runScanFn 18 dst 1 0 (c1, rs1) with ⟨c2, rs2⟩
  obtain ⟨hv1, hir1, hsr1, hfr1⟩ := step_runScan_pure hv hs1 (by omega) (by omega)
  obtain ⟨hv2, hir2, hsr2, hfr2⟩ := step_runScan_pure hv1 hs2 (by omega) (by omega)
  have hbase_init : evalColSeries fLift ctx base K rs2 = evalColSeries fLift ctx src K rs := by
    have h1 := evalColSeries_runScan_copy hv (a := base) (b := src) (c := 0) hbase
    rw [hs1] at h1
    rw [hfr2 base hbase hdb.symm, h1]
  have hdst_init : evalColSeries fLift ctx dst K rs2 = seriesOne := by
    have h2 := evalColSeries_runScan_constNat hv1 (a := dst) (b := 1) (c := 0) hdst hm
    rw [hs2] at h2
    rw [h2]; simp [seriesOne]
  have he_c2 : getIReg c2 eReg = getIReg c eReg := by
    rw [hir2 eReg he he0, hir1 eReg he he0]
  have hfin := hloop (getIReg c eReg) c2 rs2 hv2 he_c2
  have hres_eq : res = step^[binSteps (getIReg c eReg)] (c2, rs2) := by
    dsimp only [res, seriesBinPowFn, Function.comp_apply, step]
    rw [hs1, hs2, he_c2]
  rw [hres_eq]
  refine ⟨?_,
    fun s hs hsd hsb hst hsm => by
      rw [hfin.2.1 s hs hsd hsb hst hsm, hfr2 s hs hsd, hfr1 s hs hsb],
    fun k hk h0 h1 hne => by
      rw [hfin.2.2.1 k hk h0 h1 hne, hir2 k hk h0, hir1 k hk h0],
    fun sr hsr h0 h1 => by
      rw [hfin.2.2.2 sr hsr h0 h1, hsr2 sr, hsr1 sr]⟩
  rw [hfin.1, hdst_init, hbase_init]
  rfl

/-- Exact agreement of `seriesBinPowFn` with `PowerSeries.trunc (K + 1) (V ^ e)` in
`AdjoinRoot (ctxPoly ctx.1 ctx.2)`. -/
theorem seriesBinPowFn_agrees_trunc {dst src base tmp mulScr eReg K B : ℕ}
    {ctx : RingCtx} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs) (hm : 0 < ctx.2.length)
    (hdst : dst < numSlots) (hbase : base < numSlots)
    (htmp : tmp < numSlots) (hmul : mulScr < numSlots)
    (hdb : dst ≠ base) (hdt : dst ≠ tmp) (hdm : dst ≠ mulScr)
    (hbt : base ≠ tmp) (hbm : base ≠ mulScr) (htm : tmp ≠ mulScr)
    (he : eReg < numIRegs) (he0 : eReg ≠ 0) (he1 : eReg ≠ 1) (he4 : eReg ≠ 4)
    (V : PowerSeries (AdjoinRoot (ctxPoly ctx.1 ctx.2)))
    (hV : evalColSeries (ctxPoly ctx.1 ctx.2) ctx src K rs = truncSeries K V) :
    toPoly (evalColSeries (ctxPoly ctx.1 ctx.2) ctx dst K
      (seriesBinPowFn dst src base tmp mulScr eReg (c, rs)).2) =
      PowerSeries.trunc (K + 1) (V ^ getIReg c eReg) := by
  have hag := (seriesBinPowFn_agrees (src := src) hv hm hdst hbase htmp hmul hdb hdt hdm hbt hbm htm he he0 he1 he4).1
  rw [hag, hV, seriesPow_agrees, toPoly_truncSeries_eq_trunc]

/-- Bundled `SpaceRuns` + algebraic correctness specification for `seriesBinPowVM`. -/
theorem seriesBinPowVM_spec (dst src base tmp mulScr eReg : ℕ)
    (hdst : dst < numSlots) (hbase : base < numSlots)
    (htmp : tmp < numSlots) (hmul : mulScr < numSlots)
    (hdb : dst ≠ base) (hdt : dst ≠ tmp) (hdm : dst ≠ mulScr)
    (hbt : base ≠ tmp) (hbm : base ≠ mulScr) (htm : tmp ≠ mulScr)
    (he : eReg < numIRegs) (he0 : eReg ≠ 0) (he1 : eReg ≠ 1) (he4 : eReg ≠ 4) :
    ∃ M : StackVM.Machine, ∃ C k : ℕ,
      (∀ ctx L B c rs s u, ValidState ctx L B c rs →
        SpaceRuns M
          (io ((encode c).bits ++ (arrayBits (rs.map encode) ++ s)) u)
          (io ((encode (seriesBinPowFn dst src base tmp mulScr eReg (c, rs)).1).bits ++
               (arrayBits ((seriesBinPowFn dst src base tmp mulScr eReg (c, rs)).2.map encode) ++ s)) u)
          (C * ((getIReg c eReg).size + 1) * (L + 1) ^ 2 * (D_unit ctx B) ^ k)
          (arrayWidthBound ctx L + max s.length u.length + C * (D_unit ctx B) ^ k)) ∧
      (∀ ctx K B c rs (V : PowerSeries (AdjoinRoot (ctxPoly ctx.1 ctx.2))),
        ValidState ctx (K + 1) B c rs → 0 < ctx.2.length →
        evalColSeries (ctxPoly ctx.1 ctx.2) ctx src K rs = truncSeries K V →
        toPoly (evalColSeries (ctxPoly ctx.1 ctx.2) ctx dst K
          (seriesBinPowFn dst src base tmp mulScr eReg (c, rs)).2) =
          PowerSeries.trunc (K + 1) (V ^ getIReg c eReg)) := by
  obtain ⟨M, C, k, hM⟩ := seriesBinPow_spaceRuns dst src base tmp mulScr eReg he he0 he1 he4
  exact ⟨M, C, k, hM, fun _ _ _ _ _ V hv hm hV =>
    seriesBinPowFn_agrees_trunc hv hm hdst hbase htmp hmul hdb hdt hdm hbt hbm htm he he0 he1 he4 V hV⟩

/-- Paired signed exponentiation: given unit `V` in `src`, its constant-term inverse in `sreg[inv0Reg]`,
and `|a|` in `ireg[eSrcReg]`, computes BOTH `slot[dstPos] = V^|a| mod X^L` and
`slot[dstNeg] = (V⁻¹)^|a| mod X^L` (using `seriesInvFn` + two `seriesBinPowFn` calls)! -/
def seriesBinPowPairFn (dstPos dstNeg src invSlot base tmp mulScr inv0Reg eSrcReg eWorkReg : ℕ) :
    Ctrl × List Row → Ctrl × List Row :=
  (seriesBinPowFn dstNeg invSlot base tmp mulScr eWorkReg) ∘
  (fun st => (copyIRegFn eWorkReg eSrcReg st.1, st.2)) ∘
  (seriesInvFn invSlot src mulScr inv0Reg) ∘
  (seriesBinPowFn dstPos src base tmp mulScr eWorkReg) ∘
  (fun st => (copyIRegFn eWorkReg eSrcReg st.1, st.2))

theorem validPres_seriesBinPowPair
    (dstPos dstNeg src invSlot base tmp mulScr inv0Reg eSrcReg eWorkReg : ℕ)
    (hew4 : eWorkReg ≠ 4) :
    ValidPres (seriesBinPowPairFn dstPos dstNeg src invSlot base tmp mulScr inv0Reg eSrcReg eWorkReg) := by
  unfold seriesBinPowPairFn
  exact (validPres_seriesBinPow dstNeg invSlot base tmp mulScr eWorkReg hew4).compR
    ((validPres_copyIReg eWorkReg eSrcReg hew4).compR
      ((validPres_seriesInv invSlot src mulScr inv0Reg).compR
        ((validPres_seriesBinPow dstPos src base tmp mulScr eWorkReg hew4).compR
          (validPres_copyIReg eWorkReg eSrcReg hew4))))

theorem realizes_seriesBinPowPair
    (dstPos dstNeg src invSlot base tmp mulScr inv0Reg eSrcReg eWorkReg : ℕ)
    (hew : eWorkReg < numIRegs) (hew0 : eWorkReg ≠ 0) (hew1 : eWorkReg ≠ 1) (hew4 : eWorkReg ≠ 4) :
    Realizes (seriesBinPowPairFn dstPos dstNeg src invSlot base tmp mulScr inv0Reg eSrcReg eWorkReg) 2 := by
  unfold seriesBinPowPairFn
  have h1 := realizes_copyIReg eWorkReg eSrcReg
  have hp1 := validPres_copyIReg eWorkReg eSrcReg hew4
  have h2 := realizes_seriesBinPow dstPos src base tmp mulScr eWorkReg hew hew0 hew1 hew4
  have hp2 := validPres_seriesBinPow dstPos src base tmp mulScr eWorkReg hew4
  have h3 := realizes_seriesInv invSlot src mulScr inv0Reg
  have hp3 := validPres_seriesInv invSlot src mulScr inv0Reg
  have h4 := realizes_copyIReg eWorkReg eSrcReg
  have hp4 := validPres_copyIReg eWorkReg eSrcReg hew4
  have h5 := realizes_seriesBinPow dstNeg invSlot base tmp mulScr eWorkReg hew hew0 hew1 hew4
  exact Realizes.compR h5
    (Realizes.compR h4
      (Realizes.compR h3
        (Realizes.compR h2 h1 hp1 (by omega) le_rfl)
        (hp2.compR hp1) le_rfl le_rfl)
      (hp3.compR (hp2.compR hp1)) le_rfl (by omega))
    (hp4.compR (hp3.compR (hp2.compR hp1))) le_rfl le_rfl

/-- Exact agreement of `seriesBinPowPairFn` with both `PowerSeries.trunc (K + 1) (V ^ |a|)` and
`PowerSeries.trunc (K + 1) ((V⁻¹) ^ |a|)` (covering `V^a` and `V^(-a)` for any `a : ℤ`)! -/
theorem seriesBinPowPairFn_agrees_zpow
    {dstPos dstNeg src invSlot base tmp mulScr inv0Reg eSrcReg eWorkReg K B : ℕ}
    {ctx : RingCtx} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs) (hm : 0 < ctx.2.length)
    (hdp : dstPos < numSlots) (hdn : dstNeg < numSlots) (hsrc : src < numSlots)
    (hinv : invSlot < numSlots) (hbase : base < numSlots) (htmp : tmp < numSlots)
    (hmul : mulScr < numSlots)
    (hdp_n : dstPos ≠ dstNeg) (hdp_s : dstPos ≠ src) (hdp_i : dstPos ≠ invSlot)
    (hdp_b : dstPos ≠ base) (hdp_t : dstPos ≠ tmp) (hdp_m : dstPos ≠ mulScr)
    (_hdn_i : dstNeg ≠ invSlot) (hdn_b : dstNeg ≠ base) (hdn_t : dstNeg ≠ tmp) (hdn_m : dstNeg ≠ mulScr)
    (hsrc_i : src ≠ invSlot) (hsrc_b : src ≠ base) (hsrc_t : src ≠ tmp) (hsrc_m : src ≠ mulScr)
    (hinv_m : invSlot ≠ mulScr) (hbt : base ≠ tmp) (hbm : base ≠ mulScr) (htm : tmp ≠ mulScr)
    (hi0 : inv0Reg < numSRegs) (hi0_0 : inv0Reg ≠ 0) (hi0_1 : inv0Reg ≠ 1)
    (hes : eSrcReg < numIRegs) (hes0 : eSrcReg ≠ 0) (hes1 : eSrcReg ≠ 1) (hes8 : eSrcReg ≠ 8)
    (hew : eWorkReg < numIRegs) (hew0 : eWorkReg ≠ 0) (hew1 : eWorkReg ≠ 1) (hew4 : eWorkReg ≠ 4)
    (hew_s : eWorkReg ≠ eSrcReg)
    (V : (PowerSeries (AdjoinRoot (ctxPoly ctx.1 ctx.2)))ˣ) (a : ℤ)
    (hV : evalColSeries (ctxPoly ctx.1 ctx.2) ctx src K rs = truncSeries K (V : PowerSeries _))
    (hinv0 : PowerSeries.constantCoeff (V : PowerSeries _) *
      evalElem (ctxPoly ctx.1 ctx.2) (getSReg c inv0Reg) = 1)
    (heq_a : getIReg c eSrcReg = a.natAbs) :
    let fLift := ctxPoly ctx.1 ctx.2
    let res := seriesBinPowPairFn dstPos dstNeg src invSlot base tmp mulScr inv0Reg eSrcReg eWorkReg (c, rs)
    toPoly (evalColSeries fLift ctx dstPos K res.2) =
      PowerSeries.trunc (K + 1) ((V : PowerSeries _) ^ a.natAbs) ∧
    toPoly (evalColSeries fLift ctx dstNeg K res.2) =
      PowerSeries.trunc (K + 1) (((V⁻¹ : (PowerSeries _)ˣ) : PowerSeries _) ^ a.natAbs) ∧
    (0 ≤ a → toPoly (evalColSeries fLift ctx dstPos K res.2) =
      PowerSeries.trunc (K + 1) (((V ^ a : (PowerSeries _)ˣ) : PowerSeries _)) ∧
      toPoly (evalColSeries fLift ctx dstNeg K res.2) =
      PowerSeries.trunc (K + 1) (((V ^ (-a) : (PowerSeries _)ˣ) : PowerSeries _))) ∧
    (a < 0 → toPoly (evalColSeries fLift ctx dstNeg K res.2) =
      PowerSeries.trunc (K + 1) (((V ^ a : (PowerSeries _)ˣ) : PowerSeries _)) ∧
      toPoly (evalColSeries fLift ctx dstPos K res.2) =
      PowerSeries.trunc (K + 1) (((V ^ (-a) : (PowerSeries _)ˣ) : PowerSeries _))) := by
  intro fLift res
  -- Step 1: copy eSrcReg → eWorkReg
  set c1 := copyIRegFn eWorkReg eSrcReg c
  have hv1 : ValidState ctx (K + 1) B c1 rs := validPres_copyIReg eWorkReg eSrcReg hew4 ctx (K + 1) B c rs hv
  have hew_len0 : eWorkReg < c.2.1.length := by rw [hv.1.2.2.2.1]; exact hew
  have hes_len0 : eSrcReg < c.2.1.length := by rw [hv.1.2.2.2.1]; exact hes
  have hc1_ew : getIReg c1 eWorkReg = a.natAbs := by
    dsimp only [c1, copyIRegFn]; rw [getIReg_setIReg_same hew_len0, heq_a]
  have hc1_es : getIReg c1 eSrcReg = a.natAbs := by
    dsimp only [c1, copyIRegFn]; rw [getIReg_setIReg_ne hes_len0 hew_s.symm, heq_a]
  have hc1_inv0 : getSReg c1 inv0Reg = getSReg c inv0Reg := rfl
  -- Step 2: seriesBinPowFn dstPos src
  rcases hp1 : seriesBinPowFn dstPos src base tmp mulScr eWorkReg (c1, rs) with ⟨c2, rs2⟩
  have hv2 := validPres_of_eq (validPres_seriesBinPow dstPos src base tmp mulScr eWorkReg hew4) hv1 hp1
  have hag1 := seriesBinPowFn_agrees (src := src) hv1 hm hdp hbase htmp hmul hdp_b hdp_t hdp_m hbt hbm htm hew hew0 hew1 hew4
  dsimp only at hag1; rw [hp1] at hag1
  have hdp_2 : evalColSeries fLift ctx dstPos K rs2 = truncSeries K ((V : PowerSeries _) ^ a.natAbs) := by
    rw [hag1.1, hV, hc1_ew, seriesPow_agrees]
  have hsrc_2 : evalColSeries fLift ctx src K rs2 = truncSeries K (V : PowerSeries _) := by
    rw [hag1.2.1 src hsrc hdp_s.symm hsrc_b hsrc_t hsrc_m, hV]
  have hc2_es : getIReg c2 eSrcReg = a.natAbs := by
    rw [hag1.2.2.1 eSrcReg hes hes0 hes1 hew_s.symm, hc1_es]
  have hc2_inv0 : getSReg c2 inv0Reg = getSReg c inv0Reg := by
    rw [hag1.2.2.2 inv0Reg hi0 hi0_0 hi0_1, hc1_inv0]
  -- Step 3: seriesInvFn invSlot src mulScr inv0Reg
  rcases hi1 : seriesInvFn invSlot src mulScr inv0Reg (c2, rs2) with ⟨c3, rs3⟩
  obtain ⟨hv3, hir3, _, hval3, hfr3⟩ :=
    step_seriesInv hv2 hi1 hinv hsrc hmul hsrc_i.symm hinv_m hsrc_m.symm hi0 hi0_0 hi0_1
  have hinv_3 : evalColSeries fLift ctx invSlot K rs3 =
      truncSeries K (((V⁻¹ : (PowerSeries _)ˣ) : PowerSeries _)) := by
    rw [hval3, hsrc_2, hc2_inv0]
    have hinv_ag := seriesInv_agrees (K := K) (V : PowerSeries _)
      (evalElem fLift (getSReg c inv0Reg)) hinv0
    dsimp only at hinv_ag
    have hunit_eq : ((PowerSeries.isUnit_iff_constantCoeff.mpr
        (IsUnit.of_mul_eq_one (evalElem fLift (getSReg c inv0Reg)) hinv0)).unit⁻¹ :
        (PowerSeries (AdjoinRoot fLift))ˣ) = V⁻¹ := by
      have hu : (PowerSeries.isUnit_iff_constantCoeff.mpr
          (IsUnit.of_mul_eq_one (evalElem fLift (getSReg c inv0Reg)) hinv0)).unit = V :=
        Units.ext (IsUnit.unit_spec _)
      rw [hu]
    rw [hunit_eq] at hinv_ag
    exact hinv_ag
  have hdp_3 : evalColSeries fLift ctx dstPos K rs3 = truncSeries K ((V : PowerSeries _) ^ a.natAbs) := by
    rw [hfr3 dstPos hdp hdp_i hdp_m, hdp_2]
  have hc3_es : getIReg c3 eSrcReg = a.natAbs := by
    rw [hir3 eSrcReg hes hes0 hes1 hes8, hc2_es]
  -- Step 4: copy eSrcReg → eWorkReg
  set c4 := copyIRegFn eWorkReg eSrcReg c3
  have hv4 : ValidState ctx (K + 1) B c4 rs3 := validPres_copyIReg eWorkReg eSrcReg hew4 ctx (K + 1) B c3 rs3 hv3
  have hew_len3 : eWorkReg < c3.2.1.length := by rw [hv3.1.2.2.2.1]; exact hew
  have hc4_ew : getIReg c4 eWorkReg = a.natAbs := by
    dsimp only [c4, copyIRegFn]; rw [getIReg_setIReg_same hew_len3, hc3_es]
  -- Step 5: seriesBinPowFn dstNeg invSlot
  rcases hp2 : seriesBinPowFn dstNeg invSlot base tmp mulScr eWorkReg (c4, rs3) with ⟨c5, rs5⟩
  have hag2 := seriesBinPowFn_agrees (src := invSlot) hv4 hm hdn hbase htmp hmul hdn_b hdn_t hdn_m hbt hbm htm hew hew0 hew1 hew4
  dsimp only at hag2; rw [hp2] at hag2
  have hres_eq : res = (c5, rs5) := by
    dsimp only [res, seriesBinPowPairFn, Function.comp_apply]
    change seriesBinPowFn dstNeg invSlot base tmp mulScr eWorkReg
        (copyIRegFn eWorkReg eSrcReg (seriesInvFn invSlot src mulScr inv0Reg
          (seriesBinPowFn dstPos src base tmp mulScr eWorkReg (c1, rs))).1,
         (seriesInvFn invSlot src mulScr inv0Reg
          (seriesBinPowFn dstPos src base tmp mulScr eWorkReg (c1, rs))).2) = (c5, rs5)
    rw [hp1, hi1]
    exact hp2
  have hpos_final : toPoly (evalColSeries fLift ctx dstPos K rs5) =
      PowerSeries.trunc (K + 1) ((V : PowerSeries _) ^ a.natAbs) := by
    rw [hag2.2.1 dstPos hdp hdp_n hdp_b hdp_t hdp_m, hdp_3, toPoly_truncSeries_eq_trunc]
  have hneg_final : toPoly (evalColSeries fLift ctx dstNeg K rs5) =
      PowerSeries.trunc (K + 1) (((V⁻¹ : (PowerSeries _)ˣ) : PowerSeries _) ^ a.natAbs) := by
    rw [hag2.1, hinv_3, hc4_ew, seriesPow_agrees, toPoly_truncSeries_eq_trunc]
  rw [hres_eq]
  refine ⟨hpos_final, hneg_final, ?_, ?_⟩
  · intro ha
    have ha_eq : a = (a.natAbs : ℤ) := by omega
    constructor
    · rw [hpos_final]; congr 1
      conv_rhs => rw [ha_eq, zpow_natCast, Units.val_pow_eq_pow_val]
    · rw [hneg_final]; congr 1
      conv_rhs => rw [ha_eq, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
  · intro ha
    have ha_eq : a = -(a.natAbs : ℤ) := by omega
    have hna_eq : -a = (a.natAbs : ℤ) := by omega
    constructor
    · rw [hneg_final]; congr 1
      conv_rhs => rw [ha_eq, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    · rw [hpos_final]; congr 1
      conv_rhs => rw [hna_eq, zpow_natCast, Units.val_pow_eq_pow_val]

end SeriesBinPowVM

/-! ## Section 2: Euler Cube Product `eulerCubeProdFn` & `realizes_eulerCubeProd` -/

section EulerCubeProdVM

/-- Right-shift `slot` by 1 position (multiplying by `X` mod `X^L`): `sreg 1 := 0; runScanFn 9 slot 1 0`. -/
def shiftRightOnceFn (slot : ℕ) : Ctrl × List Row → Ctrl × List Row :=
  (runScanFn 9 slot 1 0) ∘ (fun st => (zeroSRegFn 1 st.1, st.2))

lemma validPres_shiftRightOnce (slot : ℕ) : ValidPres (shiftRightOnceFn slot) :=
  (ValidPres.runScan 9 slot 1 0).compR (validPres_zeroSReg 1)

lemma realizes_shiftRightOnce (slot : ℕ) : Realizes (shiftRightOnceFn slot) 1 :=
  Realizes.compR (Realizes.runScan 9 slot 1 0) (realizes_zeroSReg 1) (validPres_zeroSReg 1) (by omega) le_rfl

lemma shiftRightOnceFn_getIReg_ne (slot : ℕ) {ctx : RingCtx} {L B : ℕ} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx L B c rs) {k : ℕ} (hk : k < numIRegs) (hk0 : k ≠ 0) :
    getIReg (shiftRightOnceFn slot (c, rs)).1 k = getIReg c k := by
  unfold shiftRightOnceFn
  dsimp only [Function.comp_apply]
  have hv0 := validPres_zeroSReg 1 ctx L B c rs hv
  exact runScanFn_getIReg_ne 9 slot 1 0 hv0 hk hk0

lemma evalColSeries_shiftRightOnce {slot K B : ℕ} {ctx : RingCtx} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs) (hslot : slot < numSlots) :
    evalColSeries (ctxPoly ctx.1 ctx.2) ctx slot K (shiftRightOnceFn slot (c, rs)).2 =
      truncSeries K (PowerSeries.X *
        toPowerSeries (evalColSeries (ctxPoly ctx.1 ctx.2) ctx slot K rs)) ∧
    (∀ s < numSlots, s ≠ slot →
      evalColSeries (ctxPoly ctx.1 ctx.2) ctx s K (shiftRightOnceFn slot (c, rs)).2 =
        evalColSeries (ctxPoly ctx.1 ctx.2) ctx s K rs) := by
  set fLift := ctxPoly ctx.1 ctx.2
  have hv0 := validPres_zeroSReg 1 ctx (K + 1) B c rs hv
  have hs1len : 1 < c.2.2.length := by rw [hv.1.2.2.2.2.2.2.1]; unfold numSRegs; omega
  refine ⟨?_, ?_⟩
  · funext ⟨j, hj⟩
    unfold shiftRightOnceFn
    dsimp only [Function.comp_apply, evalColSeries, truncSeries]
    rw [runScanFn_shiftRight hv0 hslot (by unfold numSRegs; omega) j hj]
    cases j with
    | zero =>
      simp only [↓reduceIte, zeroSRegFn, getSReg_setSReg_same hs1len, hv.1.1, evalElem_rZero,
        PowerSeries.coeff_zero_X_mul]
    | succ j' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, PowerSeries.coeff_succ_X_mul,
        coeff_toPowerSeries, show j' < K + 1 by omega, ↓reduceDIte]
      rfl
  · intro s hs hne
    funext ⟨j, hj⟩
    unfold shiftRightOnceFn
    dsimp only [Function.comp_apply, evalColSeries]
    exact congrArg (evalElem fLift)
      (runScanFn_readEntry_ne (op := 9) (a := slot) (b := 1) (c := 0) hv0 hj hs hne (fun h => by cases h))

/-- Shift `slot` right by `getIReg c limReg` positions (multiplying by `X^(ireg[limReg])` mod `X^L`)
using loop counter `cntReg` (`cntReg ∉ {0, 4, limReg}`). -/
def shiftRightByRegFn (slot limReg cntReg : ℕ) : Ctrl × List Row → Ctrl × List Row :=
  let step := fun st : Ctrl × List Row =>
    let st' := shiftRightOnceFn slot st
    (incIRegFn cntReg st'.1, st'.2)
  fun st =>
    let st0 := (zeroIRegFn cntReg st.1, st.2)
    step^[min (getIReg st0.1 limReg) (getIReg st0.1 4)] st0

lemma validPres_shiftRightByReg (slot limReg cntReg : ℕ) (hc4 : cntReg ≠ 4) :
    ValidPres (shiftRightByRegFn slot limReg cntReg) := by
  intro ctx L B c rs hv
  unfold shiftRightByRegFn
  dsimp only
  have hv0 : ValidState ctx L B (zeroIRegFn cntReg c) rs := ⟨validCtrl_zeroIRegFn hv.1 hc4, hv.2⟩
  have hst : ValidPres (fun st => let st' := shiftRightOnceFn slot st; (incIRegFn cntReg st'.1, st'.2)) :=
    fun ctx' L' B' c' rs' hv' =>
      let h1 := validPres_shiftRightOnce slot ctx' L' B' c' rs' hv'
      ⟨validCtrl_incIRegFn h1.1 hc4, h1.2⟩
  generalize min (getIReg (zeroIRegFn cntReg c) limReg) (getIReg (zeroIRegFn cntReg c) 4) = n
  induction n with
  | zero => exact hv0
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hst ctx L B _ _ ih

lemma realizes_shiftRightByReg (slot limReg cntReg : ℕ)
    (hlim : limReg < numIRegs) (hlim0 : limReg ≠ 0)
    (hcnt : cntReg < numIRegs) (hcnt0 : cntReg ≠ 0) (hcnt4 : cntReg ≠ 4) (hne : cntReg ≠ limReg) :
    Realizes (shiftRightByRegFn slot limReg cntReg) 2 := by
  have hz : Realizes (fun st => (zeroIRegFn cntReg st.1, st.2)) 0 :=
    Realizes.of_ctrl (P_setIReg P_self cntReg (P.const _ 0))
  have hzp : ValidPres (fun st => (zeroIRegFn cntReg st.1, st.2)) :=
    fun _ _ _ _ _ hv => ⟨validCtrl_zeroIRegFn hv.1 hcnt4, hv.2⟩
  have hinc : Realizes (fun st => (incIRegFn cntReg st.1, st.2)) 0 :=
    Realizes.of_ctrl (P_setIReg P_self cntReg
      (((P_getIReg P_self cntReg).nlt (P_getIReg P_self 4)).ite
        ((P_getIReg P_self cntReg).nadd (P.const _ 1)) (P_getIReg P_self cntReg)))
  let step : Ctrl × List Row → Ctrl × List Row := fun st =>
    let st' := shiftRightOnceFn slot st
    (incIRegFn cntReg st'.1, st'.2)
  have hstep_r : Realizes step 1 :=
    Realizes.compR hinc (realizes_shiftRightOnce slot) (validPres_shiftRightOnce slot) le_rfl (by omega)
  have hstep_p : ValidPres step := fun ctx L B c rs hv =>
    let h1 := validPres_shiftRightOnce slot ctx L B c rs hv
    ⟨validCtrl_incIRegFn h1.1 hcnt4, h1.2⟩
  let cond : Ctrl → Bool := fun c =>
    decide (getIReg c cntReg < getIReg c limReg) && decide (getIReg c cntReg < getIReg c 4)
  have hcond : P (fun c : Ctrl => encode c) cond :=
    ((P_getIReg P_self cntReg).nlt (P_getIReg P_self limReg)).band
      ((P_getIReg P_self cntReg).nlt (P_getIReg P_self 4))
  let N : Ctrl × List Row → ℕ := fun st =>
    min (getIReg st.1 limReg) (getIReg st.1 4) - getIReg st.1 cntReg
  have hiter : ∀ ctx L B c rs, ValidState ctx L B c rs →
      ∀ j ≤ N (c, rs),
        ValidState ctx L B (step^[j] (c, rs)).1 (step^[j] (c, rs)).2 ∧
        getIReg (step^[j] (c, rs)).1 cntReg = getIReg c cntReg + j ∧
        getIReg (step^[j] (c, rs)).1 limReg = getIReg c limReg := by
    intro ctx L B c rs hv j hj
    induction j with
    | zero => exact ⟨hv, by simp, rfl⟩
    | succ j ih =>
      obtain ⟨hvj, hcj, hlj⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      have h1 := validPres_shiftRightOnce slot ctx L B _ _ hvj
      have hcnt_len : cntReg < (shiftRightOnceFn slot (step^[j] (c, rs))).1.2.1.length := by
        rw [h1.1.2.2.2.1]; exact hcnt
      have hlim_len : limReg < (shiftRightOnceFn slot (step^[j] (c, rs))).1.2.1.length := by
        rw [h1.1.2.2.2.1]; exact hlim
      have h4_eq : getIReg (shiftRightOnceFn slot (step^[j] (c, rs))).1 4 = L := h1.1.2.2.2.2.2.1
      have h4_0 : getIReg c 4 = L := hv.1.2.2.2.2.2.1
      refine ⟨⟨validCtrl_incIRegFn h1.1 hcnt4, h1.2⟩, ?_, ?_⟩
      · change getIReg (incIRegFn cntReg (shiftRightOnceFn slot (step^[j] (c, rs))).1) cntReg = _
        unfold incIRegFn
        rw [getIReg_setIReg_same hcnt_len, h4_eq,
          shiftRightOnceFn_getIReg_ne slot hvj hcnt hcnt0, hcj, if_pos (by dsimp only [N] at hj; omega)]
        omega
      · change getIReg (incIRegFn cntReg (shiftRightOnceFn slot (step^[j] (c, rs))).1) limReg = _
        unfold incIRegFn
        rw [getIReg_setIReg_ne hlim_len hne.symm,
          shiftRightOnceFn_getIReg_ne slot hvj hlim hlim0, hlj]
  have hwhile := Realizes.ctrlWhile hcond hstep_r hstep_p N
    (fun ctx L B c rs hv => by
      have h4 : getIReg c 4 = L := hv.1.2.2.2.2.2.1
      dsimp only [N]; omega)
    (fun ctx L B c rs hv j hj => by
      obtain ⟨hvj, hcj, hlj⟩ := hiter ctx L B c rs hv j (Nat.le_of_lt hj)
      have h4j : getIReg (step^[j] (c, rs)).1 4 = L := hvj.1.2.2.2.2.2.1
      have h40 : getIReg c 4 = L := hv.1.2.2.2.2.2.1
      dsimp only [cond, N] at hj ⊢
      rw [hcj, hlj, h4j, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      omega)
    (fun ctx L B c rs hv => by
      obtain ⟨hvj, hcj, hlj⟩ := hiter ctx L B c rs hv (N (c, rs)) le_rfl
      have h4j : getIReg (step^[N (c, rs)] (c, rs)).1 4 = L := hvj.1.2.2.2.2.2.1
      have h40 : getIReg c 4 = L := hv.1.2.2.2.2.2.1
      dsimp only [cond, N] at hcj ⊢
      rw [hcj, hlj, h4j]
      by_cases h1 : getIReg c cntReg < getIReg c limReg ∧ getIReg c cntReg < L
      · have hmin : getIReg c cntReg + (min (getIReg c limReg) L - getIReg c cntReg) =
            min (getIReg c limReg) L := by omega
        rw [h40, hmin]
        rcases min_cases (getIReg c limReg) L with ⟨hm, _⟩ | ⟨hm, _⟩ <;> simp [hm]
      · have h0 : min (getIReg c limReg) L - getIReg c cntReg = 0 := by omega
        rw [h40, h0, add_zero]
        by_cases ha : getIReg c cntReg < getIReg c limReg
        · have hb : ¬ getIReg c cntReg < L := fun h => h1 ⟨ha, h⟩
          simp [ha, hb]
        · simp [ha])
  have hseq := hz.seq hzp hwhile
  rw [max_eq_right (Nat.zero_le _)] at hseq
  refine hseq.congr fun ctx L B c rs hv => ?_
  have hclen : cntReg < c.2.1.length := by rw [hv.1.2.2.2.1]; exact hcnt
  have h0 : getIReg (zeroIRegFn cntReg c) cntReg = 0 := getIReg_setIReg_same hclen
  simp only [Function.comp_apply, shiftRightByRegFn, N, h0, Nat.sub_zero, step]

/-- Multiply `slot[dst]` by `(1 - X^m)` where `m = getIReg c mReg` (`m < L`), using scratch `tmp`
and inner loop counter `cntReg`. -/
def mulOneSubXmFn (dst tmp mReg cntReg : ℕ) : Ctrl × List Row → Ctrl × List Row :=
  (runScanFn 4 dst dst tmp) ∘
  (shiftRightByRegFn tmp mReg cntReg) ∘
  (runScanFn 1 tmp dst 0)

/-- Compute BOTH:
- `slot[dst] := ∏_{n=0}^{K-1} (1 - X^(n+1))^3 mod X^(K+1)`, AND
- `slot[dstInv] := (∏_{n=0}^{K-1} (1 - X^(n+1))^3)⁻¹ mod X^(K+1)`
using scratch column `tmp`, loop registers `ireg 2, 3`, and scalar register `inv0Reg` (`inv0Reg ≥ 2`). -/
def eulerCubeProdFn (dst dstInv tmp inv0Reg : ℕ) : Ctrl × List Row → Ctrl × List Row :=
  let stepOnce := mulOneSubXmFn dst tmp 2 3
  let stepCube := stepOnce ∘ stepOnce ∘ stepOnce
  let buildProd := (forReg1UpFn 2 stepCube) ∘ (runScanFn 18 dst 1 0)
  (seriesInvFn dstInv dst tmp inv0Reg) ∘
  (fun st => (oneSRegFn inv0Reg st.1, st.2)) ∘
  buildProd

theorem validPres_eulerCubeProd (dst dstInv tmp inv0Reg : ℕ) :
    ValidPres (eulerCubeProdFn dst dstInv tmp inv0Reg) := by
  unfold eulerCubeProdFn mulOneSubXmFn
  have hone : ValidPres ((runScanFn 4 dst dst tmp) ∘ (shiftRightByRegFn tmp 2 3) ∘ (runScanFn 1 tmp dst 0)) :=
    (ValidPres.runScan 4 dst dst tmp).compR
      ((validPres_shiftRightByReg tmp 2 3 (by decide)).compR (ValidPres.runScan 1 tmp dst 0))
  have hcube : ValidPres (((runScanFn 4 dst dst tmp) ∘ (shiftRightByRegFn tmp 2 3) ∘ (runScanFn 1 tmp dst 0)) ∘
      ((runScanFn 4 dst dst tmp) ∘ (shiftRightByRegFn tmp 2 3) ∘ (runScanFn 1 tmp dst 0)) ∘
      ((runScanFn 4 dst dst tmp) ∘ (shiftRightByRegFn tmp 2 3) ∘ (runScanFn 1 tmp dst 0))) :=
    hone.compR (hone.compR hone)
  exact (validPres_seriesInv dstInv dst tmp inv0Reg).compR
    ((validPres_oneSReg inv0Reg).compR
      ((ValidPres.forReg1Up (by decide) hcube).compR (ValidPres.runScan 18 dst 1 0)))

/-- `eulerCubeProdFn` is in `Realizes ... 3`:
`O((K + 1)^3 * poly(D_R + log B))` steps and `O((K + 1) * D_R + poly(D_R + log B))` space! -/
theorem realizes_eulerCubeProd (dst dstInv tmp inv0Reg : ℕ) :
    Realizes (eulerCubeProdFn dst dstInv tmp inv0Reg) 3 := by
  unfold eulerCubeProdFn
  have hsh_r := realizes_shiftRightByReg tmp 2 3
    (by unfold numIRegs; omega) (by decide) (by unfold numIRegs; omega) (by decide) (by decide) (by decide)
  have hsh_p := validPres_shiftRightByReg tmp 2 3 (by decide)
  have hone_r : Realizes (mulOneSubXmFn dst tmp 2 3) 2 := by
    unfold mulOneSubXmFn
    exact Realizes.compR (Realizes.runScan 4 dst dst tmp)
      (Realizes.compR hsh_r (Realizes.runScan 1 tmp dst 0) (ValidPres.runScan 1 tmp dst 0) (by omega) le_rfl)
      (hsh_p.compR (ValidPres.runScan 1 tmp dst 0)) le_rfl (by omega)
  have hone_p : ValidPres (mulOneSubXmFn dst tmp 2 3) := by
    unfold mulOneSubXmFn
    exact (ValidPres.runScan 4 dst dst tmp).compR (hsh_p.compR (ValidPres.runScan 1 tmp dst 0))
  have hcube_r : Realizes (mulOneSubXmFn dst tmp 2 3 ∘ mulOneSubXmFn dst tmp 2 3 ∘ mulOneSubXmFn dst tmp 2 3) 2 :=
    Realizes.compR hone_r (Realizes.compR hone_r hone_r hone_p le_rfl le_rfl) (hone_p.compR hone_p) le_rfl le_rfl
  have hcube_p : ValidPres (mulOneSubXmFn dst tmp 2 3 ∘ mulOneSubXmFn dst tmp 2 3 ∘ mulOneSubXmFn dst tmp 2 3) :=
    hone_p.compR (hone_p.compR hone_p)
  have hkeep_one : ∀ ctx L B c rs, ValidState ctx L B c rs →
      getIReg (mulOneSubXmFn dst tmp 2 3 (c, rs)).1 2 = getIReg c 2 := by
    intro ctx L B c rs hv
    unfold mulOneSubXmFn shiftRightByRegFn
    dsimp only [Function.comp_apply]
    have hv1 := ValidPres.runScan 1 tmp dst 0 ctx L B c rs hv
    have h2_1 : getIReg (runScanFn 1 tmp dst 0 (c, rs)).1 2 = getIReg c 2 :=
      runScanFn_getIReg_ne 1 tmp dst 0 hv (by unfold numIRegs; omega) (by decide)
    set st1 := runScanFn 1 tmp dst 0 (c, rs)
    have h2len : 2 < st1.1.2.1.length := by rw [hv1.1.2.2.2.1]; unfold numIRegs; omega
    have h2_z : getIReg (zeroIRegFn 3 st1.1) 2 = getIReg st1.1 2 :=
      getIReg_setIReg_ne h2len (by decide)
    have hvz : ValidState ctx L B (zeroIRegFn 3 st1.1) st1.2 :=
      ⟨validCtrl_zeroIRegFn hv1.1 (by decide), hv1.2⟩
    let step := fun st : Ctrl × List Row =>
      let st' := shiftRightOnceFn tmp st; (incIRegFn 3 st'.1, st'.2)
    have hstep_keep : ∀ n,
        ValidState ctx L B (step^[n] (zeroIRegFn 3 st1.1, st1.2)).1
          (step^[n] (zeroIRegFn 3 st1.1, st1.2)).2 ∧
        getIReg (step^[n] (zeroIRegFn 3 st1.1, st1.2)).1 2 = getIReg st1.1 2 := by
      intro n
      induction n with
      | zero => exact ⟨hvz, h2_z⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        set stn := step^[n] (zeroIRegFn 3 st1.1, st1.2)
        have h1 := validPres_shiftRightOnce tmp ctx L B stn.1 stn.2 ih.1
        have h2l : 2 < (shiftRightOnceFn tmp stn).1.2.1.length := by
          rw [h1.1.2.2.2.1]; unfold numIRegs; omega
        refine ⟨⟨validCtrl_incIRegFn h1.1 (by decide), h1.2⟩, ?_⟩
        change getIReg (incIRegFn 3 (shiftRightOnceFn tmp stn).1) 2 = getIReg st1.1 2
        unfold incIRegFn
        rw [getIReg_setIReg_ne h2l (by decide),
          shiftRightOnceFn_getIReg_ne tmp ih.1 (by unfold numIRegs; omega) (by decide), ih.2]
    have hfin := hstep_keep (min (getIReg (zeroIRegFn 3 st1.1) 2) (getIReg (zeroIRegFn 3 st1.1) 4))
    rw [runScanFn_getIReg_ne 4 dst dst tmp hfin.1 (by unfold numIRegs; omega) (by decide), hfin.2, h2_1]
  have hkeep_cube : ∀ ctx L B c rs, ValidState ctx L B c rs →
      getIReg ((mulOneSubXmFn dst tmp 2 3 ∘ mulOneSubXmFn dst tmp 2 3 ∘ mulOneSubXmFn dst tmp 2 3) (c, rs)).1 2 =
        getIReg c 2 :=
    fun ctx L B =>
      keep_ireg_comp (hone_p.compR hone_p) (fun _ _ hv => hkeep_one ctx L B _ _ hv)
        (keep_ireg_comp hone_p (fun _ _ hv => hkeep_one ctx L B _ _ hv) (fun _ _ hv => hkeep_one ctx L B _ _ hv))
  have hloop_r := Realizes.forReg1Up (r := 2) (by unfold numIRegs; omega) (by decide) hcube_r hcube_p hkeep_cube
  have hloop_p := ValidPres.forReg1Up (r := 2) (by decide) hcube_p
  have hbuild_r : Realizes ((forReg1UpFn 2 (mulOneSubXmFn dst tmp 2 3 ∘ mulOneSubXmFn dst tmp 2 3 ∘
      mulOneSubXmFn dst tmp 2 3)) ∘ (runScanFn 18 dst 1 0)) 3 :=
    Realizes.compR hloop_r (Realizes.runScan 18 dst 1 0) (ValidPres.runScan 18 dst 1 0) (by omega) le_rfl
  have hbuild_p : ValidPres ((forReg1UpFn 2 (mulOneSubXmFn dst tmp 2 3 ∘ mulOneSubXmFn dst tmp 2 3 ∘
      mulOneSubXmFn dst tmp 2 3)) ∘ (runScanFn 18 dst 1 0)) :=
    hloop_p.compR (ValidPres.runScan 18 dst 1 0)
  exact Realizes.compR (realizes_seriesInv dstInv dst tmp inv0Reg)
    (Realizes.compR (realizes_oneSReg inv0Reg) hbuild_r hbuild_p le_rfl (by omega))
    ((validPres_oneSReg inv0Reg).compR hbuild_p) le_rfl (by omega)

/-- The truncated Euler cube product `∏ n ∈ Finset.range K, (1 - X^(n+1))^3` as a `PowerSeries`. -/
noncomputable def eulerCubePS (R : Type*) [CommRing R] (K : ℕ) : PowerSeries R :=
  ∏ n ∈ Finset.range K, (1 - PowerSeries.X ^ (n + 1)) ^ 3

lemma constantCoeff_eulerCubePS (R : Type*) [CommRing R] (K : ℕ) :
    PowerSeries.constantCoeff (eulerCubePS R K) = 1 := by
  unfold eulerCubePS
  rw [map_prod]
  refine Finset.prod_eq_one fun n _ => ?_
  rw [map_pow, map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (Nat.succ_ne_zero n),
    sub_zero, one_pow]

lemma isUnit_eulerCubePS (R : Type*) [CommRing R] (K : ℕ) : IsUnit (eulerCubePS R K) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_eulerCubePS]; exact isUnit_one)

lemma mulOneSubXmFn_agrees {dst tmp K B : ℕ} {ctx : RingCtx} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs)
    (hdst : dst < numSlots) (htmp : tmp < numSlots) (hdt : dst ≠ tmp)
    (hm_lt : getIReg c 2 ≤ K) :
    let fLift := ctxPoly ctx.1 ctx.2
    let st' := mulOneSubXmFn dst tmp 2 3 (c, rs)
    ValidState ctx (K + 1) B st'.1 st'.2 ∧
    getIReg st'.1 2 = getIReg c 2 ∧
    evalColSeries fLift ctx dst K st'.2 =
      truncSeries K ((1 - PowerSeries.X ^ getIReg c 2) *
        toPowerSeries (evalColSeries fLift ctx dst K rs)) := by
  set fLift := ctxPoly ctx.1 ctx.2
  set R := AdjoinRoot fLift
  set m := getIReg c 2
  rcases hs1 : runScanFn 1 tmp dst 0 (c, rs) with ⟨c1, rs1⟩
  obtain ⟨hv1, hir1, _, hfr1⟩ := step_runScan_pure hv hs1 (by omega) (by omega)
  have htmp1 : evalColSeries fLift ctx tmp K rs1 = evalColSeries fLift ctx dst K rs := by
    have h := evalColSeries_runScan_copy hv (a := tmp) (b := dst) (c := 0) htmp
    rwa [hs1] at h
  have hdst1 : evalColSeries fLift ctx dst K rs1 = evalColSeries fLift ctx dst K rs :=
    hfr1 dst hdst hdt
  have hm1 : getIReg c1 2 = m := hir1 2 (by unfold numIRegs; omega) (by decide)
  have hL1 : getIReg c1 4 = K + 1 := hv1.1.2.2.2.2.2.1
  let step := fun st : Ctrl × List Row =>
    let st' := shiftRightOnceFn tmp st; (incIRegFn 3 st'.1, st'.2)
  have h2len1 : 2 < c1.2.1.length := by rw [hv1.1.2.2.2.1]; unfold numIRegs; omega
  have h4len1 : 4 < c1.2.1.length := by rw [hv1.1.2.2.2.1]; unfold numIRegs; omega
  have hmin : min (getIReg (zeroIRegFn 3 c1) 2) (getIReg (zeroIRegFn 3 c1) 4) = m := by
    rw [zeroIRegFn, getIReg_setIReg_ne h2len1 (by decide), getIReg_setIReg_ne h4len1 (by decide),
      hm1, hL1]
    omega
  have hshift_iter : ∀ n,
      let stn := step^[n] (zeroIRegFn 3 c1, rs1)
      ValidState ctx (K + 1) B stn.1 stn.2 ∧
      getIReg stn.1 2 = m ∧
      evalColSeries fLift ctx dst K stn.2 = evalColSeries fLift ctx dst K rs ∧
      evalColSeries fLift ctx tmp K stn.2 =
        truncSeries K (PowerSeries.X ^ n * toPowerSeries (evalColSeries fLift ctx dst K rs)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨⟨validCtrl_zeroIRegFn hv1.1 (by decide), hv1.2⟩, ?_, hdst1, ?_⟩
      · dsimp only [Function.iterate_zero_apply, zeroIRegFn]
        rw [getIReg_setIReg_ne h2len1 (by decide), hm1]
      · simp [htmp1, truncSeries_toPowerSeries]
    | succ n ih =>
      obtain ⟨hvn, hm_n, hdst_n, htmp_n⟩ := ih
      rw [Function.iterate_succ_apply']
      set stn := step^[n] (zeroIRegFn 3 c1, rs1)
      have hsh_v := validPres_shiftRightOnce tmp ctx (K + 1) B stn.1 stn.2 hvn
      have hsh_ag := evalColSeries_shiftRightOnce hvn htmp
      have h2l : 2 < (shiftRightOnceFn tmp stn).1.2.1.length := by
        rw [hsh_v.1.2.2.2.1]; unfold numIRegs; omega
      refine ⟨⟨validCtrl_incIRegFn hsh_v.1 (by decide), hsh_v.2⟩, ?_, ?_, ?_⟩
      · dsimp only [step, incIRegFn]
        rw [getIReg_setIReg_ne h2l (by decide),
          shiftRightOnceFn_getIReg_ne tmp hvn (by unfold numIRegs; omega) (by decide), hm_n]
      · exact (hsh_ag.2 dst hdst hdt).trans hdst_n
      · rw [hsh_ag.1, htmp_n, truncSeries_eq_iff_cut, map_mul, cut_toPowerSeries_truncSeries,
          ← map_mul, ← mul_assoc, ← pow_succ']
  have hsh := hshift_iter m
  rcases hsh_eq : shiftRightByRegFn tmp 2 3 (c1, rs1) with ⟨c2, rs2⟩
  have hsh_id : (c2, rs2) = step^[m] (zeroIRegFn 3 c1, rs1) := by
    rw [← hsh_eq]; unfold shiftRightByRegFn; dsimp only; rw [hmin]
  rw [← hsh_id] at hsh
  rcases hs3 : runScanFn 4 dst dst tmp (c2, rs2) with ⟨c3, rs3⟩
  obtain ⟨hv3, hir3, _, _⟩ := step_runScan_pure hsh.1 hs3 (by omega) (by omega)
  have hsub := evalColSeries_runScan_sub hsh.1 (a := dst) (b := dst) (c := tmp) hdst
  rw [hs3] at hsub
  have hfinal_eq : mulOneSubXmFn dst tmp 2 3 (c, rs) = (c3, rs3) := by
    unfold mulOneSubXmFn; dsimp only [Function.comp_apply]; rw [hs1, hsh_eq, hs3]
  rw [hfinal_eq]
  refine ⟨hv3, by rw [hir3 2 (by unfold numIRegs; omega) (by decide), hsh.2.1], ?_⟩
  rw [hsub, hsh.2.2.1, hsh.2.2.2, ← truncSeries_toPowerSeries (evalColSeries fLift ctx dst K rs),
    seriesSub_agrees, truncSeries_toPowerSeries]
  congr 1; ring

/-- **Exact agreement of `eulerCubeProdFn`** with `cut R K (∏ n ∈ Finset.range K, (1 - X^(n+1))^3)`
and its unit inverse in `PowerSeries R ⧸ Ideal.span {X^(K+1)}`! -/
theorem eulerCubeProdFn_agrees {dst dstInv tmp inv0Reg K B : ℕ}
    {ctx : RingCtx} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs) (hm : 0 < ctx.2.length)
    (hdst : dst < numSlots) (hdstInv : dstInv < numSlots) (htmp : tmp < numSlots)
    (hd_i : dstInv ≠ dst) (hd_t : dstInv ≠ tmp) (ht_d : tmp ≠ dst)
    (hi0 : inv0Reg < numSRegs) (hi0_0 : inv0Reg ≠ 0) (hi0_1 : inv0Reg ≠ 1) :
    let fLift := ctxPoly ctx.1 ctx.2
    let R := AdjoinRoot fLift
    let res := eulerCubeProdFn dst dstInv tmp inv0Reg (c, rs)
    let hu := isUnit_eulerCubePS R K
    ECIdentity.Uniqueness.cut R K (toPowerSeries (evalColSeries fLift ctx dst K res.2)) =
      ECIdentity.Uniqueness.cut R K (eulerCubePS R K) ∧
    ECIdentity.Uniqueness.cut R K (toPowerSeries (evalColSeries fLift ctx dstInv K res.2)) =
      ECIdentity.Uniqueness.cut R K ((hu.unit⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) := by
  intro fLift R res hu
  let stepOnce := mulOneSubXmFn dst tmp 2 3
  let stepCube := stepOnce ∘ stepOnce ∘ stepOnce
  have hcube_ag : ∀ c' rs', ValidState ctx (K + 1) B c' rs' → getIReg c' 2 ≤ K →
      let st' := stepCube (c', rs')
      ValidState ctx (K + 1) B st'.1 st'.2 ∧
      getIReg st'.1 2 = getIReg c' 2 ∧
      evalColSeries fLift ctx dst K st'.2 =
        truncSeries K ((1 - PowerSeries.X ^ getIReg c' 2) ^ 3 *
          toPowerSeries (evalColSeries fLift ctx dst K rs')) := by
    intro c' rs' hv' hm'
    rcases h1 : mulOneSubXmFn dst tmp 2 3 (c', rs') with ⟨c1, rs1⟩
    rcases h2 : mulOneSubXmFn dst tmp 2 3 (c1, rs1) with ⟨c2, rs2⟩
    rcases h3 : mulOneSubXmFn dst tmp 2 3 (c2, rs2) with ⟨c3, rs3⟩
    have ha1 := mulOneSubXmFn_agrees hv' hdst htmp ht_d.symm hm'
    dsimp only at ha1; rw [h1] at ha1
    have ha2 := mulOneSubXmFn_agrees ha1.1 hdst htmp ht_d.symm (by rw [ha1.2.1]; exact hm')
    dsimp only at ha2; rw [h2] at ha2
    have ha3 := mulOneSubXmFn_agrees ha2.1 hdst htmp ht_d.symm (by rw [ha2.2.1, ha1.2.1]; exact hm')
    dsimp only at ha3; rw [h3] at ha3
    have hcube_eq : stepCube (c', rs') = (c3, rs3) := by
      dsimp only [stepCube, stepOnce, Function.comp_apply]; rw [h1, h2, h3]
    rw [hcube_eq]
    refine ⟨ha3.1, by rw [ha3.2.1, ha2.2.1, ha1.2.1], ?_⟩
    rw [ha3.2.2, ha2.2.2, ha1.2.2, ha2.2.1, ha1.2.1]
    rw [truncSeries_eq_iff_cut, map_mul, cut_toPowerSeries_truncSeries, map_mul,
      cut_toPowerSeries_truncSeries, ← map_mul, ← map_mul]
    have hmul3 : ∀ (a b : PowerSeries R), a * (a * (a * b)) = a ^ 3 * b := fun a b => by
      rw [pow_succ, pow_succ, pow_one, mul_assoc, mul_assoc]
    exact congrArg (ECIdentity.Uniqueness.cut R K) (hmul3 _ _)
  -- Step 1: init dst := 1
  rcases hs0 : runScanFn 18 dst 1 0 (c, rs) with ⟨c0, rs0⟩
  obtain ⟨hv0, _, _, _⟩ := step_runScan_pure hv hs0 (by omega) (by omega)
  have hdst0 : evalColSeries fLift ctx dst K rs0 = truncSeries K 1 := by
    have h := evalColSeries_runScan_constNat hv (a := dst) (b := 1) (c := 0) hdst hm
    rw [hs0] at h
    rw [h, truncSeries_one]; simp [seriesOne]
  have hL0 : getIReg c0 4 = K + 1 := hv0.1.2.2.2.2.2.1
  -- Step 2: forReg1UpFn 2 stepCube
  let loopStep : Ctrl × List Row → Ctrl × List Row := fun s =>
    let s' := stepCube s; (incIRegFn 2 s'.1, s'.2)
  have hinv : ∀ n ≤ K,
      let st := loopStep^[n] (oneIRegFn 2 c0, rs0)
      ValidState ctx (K + 1) B st.1 st.2 ∧
      getIReg st.1 2 = n + 1 ∧
      evalColSeries fLift ctx dst K st.2 = truncSeries K (eulerCubePS R n) := by
    intro n hn
    induction n with
    | zero =>
      have h2l : 2 < c0.2.1.length := by rw [hv0.1.2.2.2.1]; unfold numIRegs; omega
      refine ⟨⟨validCtrl_oneIRegFn hv0.1 (by decide), hv0.2⟩,
        by simp [oneIRegFn, getIReg_setIReg_same h2l, hL0],
        by simpa [eulerCubePS] using hdst0⟩
    | succ n ih =>
      obtain ⟨hvn, h2n, hdstn⟩ := ih (Nat.le_of_succ_le hn)
      rw [Function.iterate_succ_apply']
      set stn := loopStep^[n] (oneIRegFn 2 c0, rs0)
      rcases hsc : stepCube stn with ⟨csc, rssc⟩
      have hc_ag := hcube_ag stn.1 stn.2 hvn (by omega)
      dsimp only at hc_ag
      rw [show stepCube (stn.1, stn.2) = (csc, rssc) from hsc] at hc_ag
      have h2l : 2 < csc.2.1.length := by rw [hc_ag.1.1.2.2.2.1]; unfold numIRegs; omega
      have h4_st : getIReg csc 4 = K + 1 := hc_ag.1.1.2.2.2.2.2.1
      have hstep_eq : loopStep stn = (incIRegFn 2 csc, rssc) := by
        dsimp only [loopStep]; rw [hsc]
      rw [hstep_eq]
      refine ⟨⟨validCtrl_incIRegFn hc_ag.1.1 (by decide), hc_ag.1.2⟩, ?_, ?_⟩
      · unfold incIRegFn
        rw [getIReg_setIReg_same h2l, h4_st, hc_ag.2.1, h2n, if_pos (by omega)]
      · rw [hc_ag.2.2, h2n, hdstn, truncSeries_eq_iff_cut, map_mul, cut_toPowerSeries_truncSeries,
          ← map_mul, eulerCubePS, eulerCubePS, Finset.prod_range_succ, mul_comm]
  have hbuild := hinv K le_rfl
  rcases hbp : (forReg1UpFn 2 stepCube) (c0, rs0) with ⟨cb, rsb⟩
  have hbp_eq : (cb, rsb) = loopStep^[K] (oneIRegFn 2 c0, rs0) := by
    rw [← hbp]; unfold forReg1UpFn; simp only [hL0, Nat.add_sub_cancel, loopStep]
  rw [← hbp_eq] at hbuild
  -- Step 3: oneSRegFn inv0Reg and seriesInvFn
  set ci := oneSRegFn inv0Reg cb
  have hvi : ValidState ctx (K + 1) B ci rsb := validPres_oneSReg inv0Reg ctx (K + 1) B cb rsb hbuild.1
  have hi0_len : inv0Reg < cb.2.2.length := by rw [hbuild.1.1.2.2.2.2.2.2.1]; exact hi0
  have hinv0_val : evalElem fLift (getSReg ci inv0Reg) = 1 := by
    dsimp only [ci, oneSRegFn]
    rw [getSReg_setSReg_same hi0_len, hbuild.1.1.1, modSafe_eq hv.1.2.1.1, evalElem_rOne fLift hm]
  rcases hinv_eq : seriesInvFn dstInv dst tmp inv0Reg (ci, rsb) with ⟨cf, rsf⟩
  obtain ⟨_, _, _, hval_inv, hfr_inv⟩ :=
    step_seriesInv hvi hinv_eq hdstInv hdst htmp hd_i hd_t ht_d hi0 hi0_0 hi0_1
  have hres_eq : res = (cf, rsf) := by
    have h1 : eulerCubeProdFn dst dstInv tmp inv0Reg (c, rs) =
        seriesInvFn dstInv dst tmp inv0Reg
          (oneSRegFn inv0Reg (forReg1UpFn 2 stepCube (runScanFn 18 dst 1 0 (c, rs))).1,
           (forReg1UpFn 2 stepCube (runScanFn 18 dst 1 0 (c, rs))).2) := rfl
    change eulerCubeProdFn dst dstInv tmp inv0Reg (c, rs) = (cf, rsf)
    rw [h1, hs0, hbp]
    exact hinv_eq
  rw [hres_eq]
  refine ⟨?_, ?_⟩
  · rw [hfr_inv dst hdst hd_i.symm ht_d.symm, hbuild.2.2, cut_toPowerSeries_truncSeries]
  · rw [hval_inv, hbuild.2.2, hinv0_val]
    have h0 : PowerSeries.constantCoeff (eulerCubePS R K) * (1 : R) = 1 := by
      rw [constantCoeff_eulerCubePS, mul_one]
    have hag := seriesInv_agrees (K := K) (eulerCubePS R K) (1 : R) h0
    rw [hag, cut_toPowerSeries_truncSeries]

/-- Bundled `SpaceRuns` + exact cut agreement specification for `eulerCubeProdVM`. -/
theorem eulerCubeProdVM_spec (dst dstInv tmp inv0Reg : ℕ)
    (hdst : dst < numSlots) (hdstInv : dstInv < numSlots) (htmp : tmp < numSlots)
    (hd_i : dstInv ≠ dst) (hd_t : dstInv ≠ tmp) (ht_d : tmp ≠ dst)
    (hi0 : inv0Reg < numSRegs) (hi0_0 : inv0Reg ≠ 0) (hi0_1 : inv0Reg ≠ 1) :
    ∃ M : StackVM.Machine, ∃ C k : ℕ,
      (∀ ctx L B c rs s u, ValidState ctx L B c rs →
        SpaceRuns M
          (io ((encode c).bits ++ (arrayBits (rs.map encode) ++ s)) u)
          (io ((encode (eulerCubeProdFn dst dstInv tmp inv0Reg (c, rs)).1).bits ++
               (arrayBits ((eulerCubeProdFn dst dstInv tmp inv0Reg (c, rs)).2.map encode) ++ s)) u)
          (C * (L + 1) ^ 3 * (D_unit ctx B) ^ k)
          (arrayWidthBound ctx L + max s.length u.length + C * (D_unit ctx B) ^ k)) ∧
      (∀ ctx K B c rs, ValidState ctx (K + 1) B c rs → 0 < ctx.2.length →
        let fLift := ctxPoly ctx.1 ctx.2
        let R := AdjoinRoot fLift
        let res := eulerCubeProdFn dst dstInv tmp inv0Reg (c, rs)
        let hu := isUnit_eulerCubePS R K
        ECIdentity.Uniqueness.cut R K (toPowerSeries (evalColSeries fLift ctx dst K res.2)) =
          ECIdentity.Uniqueness.cut R K (eulerCubePS R K) ∧
        ECIdentity.Uniqueness.cut R K (toPowerSeries (evalColSeries fLift ctx dstInv K res.2)) =
          ECIdentity.Uniqueness.cut R K ((hu.unit⁻¹ : (PowerSeries R)ˣ) : PowerSeries R)) := by
  obtain ⟨M, C, k, hM⟩ := realizes_eulerCubeProd dst dstInv tmp inv0Reg
  exact ⟨M, C, k, hM, fun _ _ _ _ _ hv hm =>
    eulerCubeProdFn_agrees hv hm hdst hdstInv htmp hd_i hd_t ht_d hi0 hi0_0 hi0_1⟩

end EulerCubeProdVM

/-! ## Section 3: Branch Interpolation Weights `branchWeightsVM` -/

section BranchWeightsVM

/-- Compute branch interpolation weight
`slot[dst] := (slot[yIn] - slot[yOpp]) * (slot[yCur] - slot[yOpp])⁻¹ mod X^L`
given `(Y_cur(0) - Y_opp(0))⁻¹` in `sreg[inv0Reg]` (`inv0Reg ≥ 2`). -/
def branchWeightsFn (dst yIn yCur yOpp numSlot denSlot invSlot scr inv0Reg : ℕ) :
    Ctrl × List Row → Ctrl × List Row :=
  (seriesMulFn dst numSlot invSlot scr) ∘
  (seriesInvFn invSlot denSlot scr inv0Reg) ∘
  (runScanFn 4 denSlot yCur yOpp) ∘
  (runScanFn 4 numSlot yIn yOpp)

/-- Self-contained variant that also computes `sreg[inv0Reg] := rHenselInv p M₀ rem (denSlot[0])`
from `p = getIReg c 5`, using `ireg 2` as zero index and `sreg 0` as temporary scalar. -/
def branchWeightsHenselFn (dst yIn yCur yOpp numSlot denSlot invSlot scr inv0Reg : ℕ) :
    Ctrl × List Row → Ctrl × List Row :=
  (seriesMulFn dst numSlot invSlot scr) ∘
  (seriesInvFn invSlot denSlot scr inv0Reg) ∘
  (fun st => (henselInvSRegFn inv0Reg 0 st.1, st.2)) ∘
  (runScanFn 10 denSlot 2 0) ∘
  (fun st => (zeroIRegFn 2 st.1, st.2)) ∘
  (runScanFn 4 denSlot yCur yOpp) ∘
  (runScanFn 4 numSlot yIn yOpp)

theorem validPres_branchWeights (dst yIn yCur yOpp numSlot denSlot invSlot scr inv0Reg : ℕ) :
    ValidPres (branchWeightsFn dst yIn yCur yOpp numSlot denSlot invSlot scr inv0Reg) := by
  unfold branchWeightsFn
  exact (validPres_seriesMul dst numSlot invSlot scr).compR
    ((validPres_seriesInv invSlot denSlot scr inv0Reg).compR
      ((ValidPres.runScan 4 denSlot yCur yOpp).compR
        (ValidPres.runScan 4 numSlot yIn yOpp)))

theorem realizes_branchWeights (dst yIn yCur yOpp numSlot denSlot invSlot scr inv0Reg : ℕ) :
    Realizes (branchWeightsFn dst yIn yCur yOpp numSlot denSlot invSlot scr inv0Reg) 2 := by
  unfold branchWeightsFn
  have h1 := Realizes.runScan 4 numSlot yIn yOpp
  have hp1 := ValidPres.runScan 4 numSlot yIn yOpp
  have h2 := Realizes.runScan 4 denSlot yCur yOpp
  have hp2 := ValidPres.runScan 4 denSlot yCur yOpp
  have h3 := realizes_seriesInv invSlot denSlot scr inv0Reg
  have hp3 := validPres_seriesInv invSlot denSlot scr inv0Reg
  have h4 := realizes_seriesMul dst numSlot invSlot scr
  exact Realizes.compR h4
    (Realizes.compR h3 (Realizes.compR h2 h1 hp1 le_rfl le_rfl) (hp2.compR hp1) (by omega) le_rfl)
    (hp3.compR (hp2.compR hp1)) le_rfl le_rfl

theorem validPres_branchWeightsHensel (dst yIn yCur yOpp numSlot denSlot invSlot scr inv0Reg : ℕ) :
    ValidPres (branchWeightsHenselFn dst yIn yCur yOpp numSlot denSlot invSlot scr inv0Reg) := by
  unfold branchWeightsHenselFn
  have hz2 : ValidPres (fun st => (zeroIRegFn 2 st.1, st.2)) :=
    fun _ _ _ _ _ hv => ⟨validCtrl_zeroIRegFn hv.1 (by decide), hv.2⟩
  exact (validPres_seriesMul dst numSlot invSlot scr).compR
    ((validPres_seriesInv invSlot denSlot scr inv0Reg).compR
      ((validPres_henselInvSReg inv0Reg 0).compR
        ((ValidPres.runScan 10 denSlot 2 0).compR
          (hz2.compR
            ((ValidPres.runScan 4 denSlot yCur yOpp).compR
              (ValidPres.runScan 4 numSlot yIn yOpp))))))

theorem realizes_branchWeightsHensel (dst yIn yCur yOpp numSlot denSlot invSlot scr inv0Reg : ℕ) :
    Realizes (branchWeightsHenselFn dst yIn yCur yOpp numSlot denSlot invSlot scr inv0Reg) 2 := by
  unfold branchWeightsHenselFn
  have hz2_r : Realizes (fun st => (zeroIRegFn 2 st.1, st.2)) 0 :=
    Realizes.of_ctrl (P_setIReg P_self 2 (P.const _ 0))
  have hz2_p : ValidPres (fun st => (zeroIRegFn 2 st.1, st.2)) :=
    fun _ _ _ _ _ hv => ⟨validCtrl_zeroIRegFn hv.1 (by decide), hv.2⟩
  have h1 := Realizes.runScan 4 numSlot yIn yOpp
  have hp1 := ValidPres.runScan 4 numSlot yIn yOpp
  have h2 := Realizes.runScan 4 denSlot yCur yOpp
  have hp2 := ValidPres.runScan 4 denSlot yCur yOpp
  have h3 := Realizes.runScan 10 denSlot 2 0
  have hp3 := ValidPres.runScan 10 denSlot 2 0
  have h4 := realizes_henselInvSReg inv0Reg 0
  have hp4 := validPres_henselInvSReg inv0Reg 0
  have h5 := realizes_seriesInv invSlot denSlot scr inv0Reg
  have hp5 := validPres_seriesInv invSlot denSlot scr inv0Reg
  have h6 := realizes_seriesMul dst numSlot invSlot scr
  exact Realizes.compR h6
    (Realizes.compR h5
      (Realizes.compR h4
        (Realizes.compR h3
          (Realizes.compR hz2_r (Realizes.compR h2 h1 hp1 le_rfl le_rfl) (hp2.compR hp1) le_rfl (by omega))
          (hz2_p.compR (hp2.compR hp1)) le_rfl le_rfl)
        (hp3.compR (hz2_p.compR (hp2.compR hp1))) le_rfl (by omega))
      (hp4.compR (hp3.compR (hz2_p.compR (hp2.compR hp1)))) (by omega) le_rfl)
    (hp5.compR (hp4.compR (hp3.compR (hz2_p.compR (hp2.compR hp1))))) le_rfl le_rfl

/-- **Exact `hw_br` specification for `branchWeightsFn`** (matching
`TateSphereBridge.ChainStepRecoverySpec.hw_br`):
`PowerSeries.trunc (K + 1) (w * (Y_cur - Y_opp)) = PowerSeries.trunc (K + 1) (y_in - Y_opp)`. -/
theorem branchWeightsFn_agrees_hw_br
    {dst yIn yCur yOpp numSlot denSlot invSlot scr inv0Reg K B : ℕ}
    {ctx : RingCtx} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs)
    (hdst : dst < numSlots) (hyc : yCur < numSlots) (hyo : yOpp < numSlots)
    (hnum : numSlot < numSlots) (hden : denSlot < numSlots)
    (hinv : invSlot < numSlots) (hscr : scr < numSlots)
    (hnum_yc : numSlot ≠ yCur) (hnum_yo : numSlot ≠ yOpp)
    (hden_num : denSlot ≠ numSlot) (hinv_num : invSlot ≠ numSlot) (hinv_den : invSlot ≠ denSlot)
    (hinv_scr : invSlot ≠ scr) (hscr_num : scr ≠ numSlot) (hscr_den : scr ≠ denSlot)
    (hdst_num : dst ≠ numSlot) (hdst_inv : dst ≠ invSlot) (hdst_scr : dst ≠ scr)
    (hi0 : inv0Reg < numSRegs) (hi0_0 : inv0Reg ≠ 0) (hi0_1 : inv0Reg ≠ 1)
    (y_in : (AdjoinRoot (ctxPoly ctx.1 ctx.2))[X])
    (Y_cur Y_opp : PowerSeries (AdjoinRoot (ctxPoly ctx.1 ctx.2)))
    (hyIn_col : evalColSeries (ctxPoly ctx.1 ctx.2) ctx yIn K rs =
      truncSeries K (y_in : PowerSeries _))
    (hyCur_col : evalColSeries (ctxPoly ctx.1 ctx.2) ctx yCur K rs = truncSeries K Y_cur)
    (hyOpp_col : evalColSeries (ctxPoly ctx.1 ctx.2) ctx yOpp K rs = truncSeries K Y_opp)
    (hinv0 : (PowerSeries.constantCoeff Y_cur - PowerSeries.constantCoeff Y_opp) *
      evalElem (ctxPoly ctx.1 ctx.2) (getSReg c inv0Reg) = 1) :
    let fLift := ctxPoly ctx.1 ctx.2
    let w : PowerSeries (AdjoinRoot fLift) :=
      toPowerSeries (evalColSeries fLift ctx dst K
        (branchWeightsFn dst yIn yCur yOpp numSlot denSlot invSlot scr inv0Reg (c, rs)).2)
    PowerSeries.trunc (K + 1) (w * (Y_cur - Y_opp)) =
      PowerSeries.trunc (K + 1) ((y_in : PowerSeries _) - Y_opp) := by
  let fLift := ctxPoly ctx.1 ctx.2
  rcases hs1 : runScanFn 4 numSlot yIn yOpp (c, rs) with ⟨c1, rs1⟩
  rcases hs2 : runScanFn 4 denSlot yCur yOpp (c1, rs1) with ⟨c2, rs2⟩
  rcases hs3 : seriesInvFn invSlot denSlot scr inv0Reg (c2, rs2) with ⟨c3, rs3⟩
  rcases hs4 : seriesMulFn dst numSlot invSlot scr (c3, rs3) with ⟨c4, rs4⟩
  obtain ⟨hv1, _, hsr1, hfr1⟩ := step_runScan_pure hv hs1 (by omega) (by omega)
  obtain ⟨hv2, _, hsr2, hfr2⟩ := step_runScan_pure hv1 hs2 (by omega) (by omega)
  obtain ⟨hv3, _, _, hval3, hfr3⟩ :=
    step_seriesInv hv2 hs3 hinv hden hscr hinv_den hinv_scr hscr_den hi0 hi0_0 hi0_1
  obtain ⟨_, _, _, hval4, _⟩ :=
    step_seriesMul hv3 hs4 hdst hnum hinv hscr hdst_num hdst_inv hdst_scr hscr_num hinv_scr.symm
  have hnum1 : evalColSeries fLift ctx numSlot K rs1 =
      truncSeries K ((y_in : PowerSeries _) - Y_opp) := by
    have h := evalColSeries_runScan_sub hv (a := numSlot) (b := yIn) (c := yOpp) hnum
    rw [hs1] at h
    rw [h, hyIn_col, hyOpp_col, seriesSub_agrees]
  have hden2 : evalColSeries fLift ctx denSlot K rs2 = truncSeries K (Y_cur - Y_opp) := by
    have h := evalColSeries_runScan_sub hv1 (a := denSlot) (b := yCur) (c := yOpp) hden
    rw [hs2] at h
    rw [h, hfr1 yCur hyc hnum_yc.symm, hfr1 yOpp hyo hnum_yo.symm, hyCur_col, hyOpp_col, seriesSub_agrees]
  have hnum3 : evalColSeries fLift ctx numSlot K rs3 =
      truncSeries K ((y_in : PowerSeries _) - Y_opp) := by
    rw [hfr3 numSlot hnum hinv_num.symm hscr_num.symm, hfr2 numSlot hnum hden_num.symm, hnum1]
  have hc2_inv0 : getSReg c2 inv0Reg = getSReg c inv0Reg := by
    rw [hsr2 inv0Reg, hsr1 inv0Reg]
  have h0_sub : PowerSeries.constantCoeff (Y_cur - Y_opp) *
      evalElem fLift (getSReg c inv0Reg) = 1 := by
    simpa [map_sub] using hinv0
  set hu : IsUnit (Y_cur - Y_opp) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (IsUnit.of_mul_eq_one _ h0_sub)
  have hinv3 : evalColSeries fLift ctx invSlot K rs3 =
      truncSeries K ((hu.unit⁻¹ : (PowerSeries (AdjoinRoot fLift))ˣ) : PowerSeries _) := by
    rw [hval3, hden2, hc2_inv0]
    exact seriesInv_agrees (K := K) (Y_cur - Y_opp) (evalElem fLift (getSReg c inv0Reg)) h0_sub
  have hdst4 : evalColSeries fLift ctx dst K rs4 =
      truncSeries K (((y_in : PowerSeries _) - Y_opp) *
        ((hu.unit⁻¹ : (PowerSeries (AdjoinRoot fLift))ˣ) : PowerSeries _)) := by
    rw [hval4, hnum3, hinv3, seriesMul_agrees]
  have hres_eq : branchWeightsFn dst yIn yCur yOpp numSlot denSlot invSlot scr inv0Reg (c, rs) = (c4, rs4) := by
    unfold branchWeightsFn; dsimp only [Function.comp_apply]; rw [hs1, hs2, hs3, hs4]
  dsimp only
  rw [hres_eq, hdst4, ← toPoly_truncSeries_eq_trunc, ← toPoly_truncSeries_eq_trunc]
  congr 1
  rw [← seriesMul_agrees, truncSeries_toPowerSeries, seriesMul_agrees, mul_assoc]
  have hmul1 : ((hu.unit⁻¹ : (PowerSeries (AdjoinRoot fLift))ˣ) : PowerSeries _) * (Y_cur - Y_opp) = 1 :=
    hu.val_inv_mul
  rw [hmul1, mul_one]

/-- Bundled `SpaceRuns` + `hw_br` specification for `branchWeightsVM`. -/
theorem branchWeightsVM_spec (dst yIn yCur yOpp numSlot denSlot invSlot scr inv0Reg : ℕ)
    (hdst : dst < numSlots) (hyc : yCur < numSlots) (hyo : yOpp < numSlots)
    (hnum : numSlot < numSlots) (hden : denSlot < numSlots)
    (hinv : invSlot < numSlots) (hscr : scr < numSlots)
    (hnum_yc : numSlot ≠ yCur) (hnum_yo : numSlot ≠ yOpp)
    (hden_num : denSlot ≠ numSlot) (hinv_num : invSlot ≠ numSlot) (hinv_den : invSlot ≠ denSlot)
    (hinv_scr : invSlot ≠ scr) (hscr_num : scr ≠ numSlot) (hscr_den : scr ≠ denSlot)
    (hdst_num : dst ≠ numSlot) (hdst_inv : dst ≠ invSlot) (hdst_scr : dst ≠ scr)
    (hi0 : inv0Reg < numSRegs) (hi0_0 : inv0Reg ≠ 0) (hi0_1 : inv0Reg ≠ 1) :
    ∃ M : StackVM.Machine, ∃ C k : ℕ,
      (∀ ctx L B c rs s u, ValidState ctx L B c rs →
        SpaceRuns M
          (io ((encode c).bits ++ (arrayBits (rs.map encode) ++ s)) u)
          (io ((encode (branchWeightsFn dst yIn yCur yOpp numSlot denSlot invSlot scr inv0Reg (c, rs)).1).bits ++
               (arrayBits ((branchWeightsFn dst yIn yCur yOpp numSlot denSlot invSlot scr inv0Reg (c, rs)).2.map encode) ++ s)) u)
          (C * (L + 1) ^ 2 * (D_unit ctx B) ^ k)
          (arrayWidthBound ctx L + max s.length u.length + C * (D_unit ctx B) ^ k)) ∧
      (∀ ctx K B c rs (y_in : (AdjoinRoot (ctxPoly ctx.1 ctx.2))[X])
         (Y_cur Y_opp : PowerSeries (AdjoinRoot (ctxPoly ctx.1 ctx.2))),
        ValidState ctx (K + 1) B c rs →
        evalColSeries (ctxPoly ctx.1 ctx.2) ctx yIn K rs = truncSeries K (y_in : PowerSeries _) →
        evalColSeries (ctxPoly ctx.1 ctx.2) ctx yCur K rs = truncSeries K Y_cur →
        evalColSeries (ctxPoly ctx.1 ctx.2) ctx yOpp K rs = truncSeries K Y_opp →
        (PowerSeries.constantCoeff Y_cur - PowerSeries.constantCoeff Y_opp) *
          evalElem (ctxPoly ctx.1 ctx.2) (getSReg c inv0Reg) = 1 →
        PowerSeries.trunc (K + 1)
          (toPowerSeries (evalColSeries (ctxPoly ctx.1 ctx.2) ctx dst K
            (branchWeightsFn dst yIn yCur yOpp numSlot denSlot invSlot scr inv0Reg (c, rs)).2) *
           (Y_cur - Y_opp)) =
          PowerSeries.trunc (K + 1) ((y_in : PowerSeries _) - Y_opp)) := by
  obtain ⟨M, C, k, hM⟩ := realizes_branchWeights dst yIn yCur yOpp numSlot denSlot invSlot scr inv0Reg
  exact ⟨M, C, k, hM, fun _ _ _ _ _ y_in Y_cur Y_opp hv hy1 hy2 hy3 hinv0 =>
    branchWeightsFn_agrees_hw_br hv hdst hyc hyo hnum hden hinv hscr
      hnum_yc hnum_yo hden_num hinv_num hinv_den hinv_scr hscr_num hscr_den
      hdst_num hdst_inv hdst_scr hi0 hi0_0 hi0_1 y_in Y_cur Y_opp hy1 hy2 hy3 hinv0⟩

/-- Exact `hw_br` specification for `branchWeightsHenselFn` over `LiftedRing p e (ctxPoly (p^(e+1)) rem)`
(including `e = 0` for the finite field `K = AdjoinRoot (ctxPoly p rem)`): computes the constant-term
inverse automatically via `rHenselInv`! -/
theorem branchWeightsHenselFn_agrees_hw_br
    {dst yIn yCur yOpp numSlot denSlot invSlot scr inv0Reg p e K B : ℕ}
    [Fact p.Prime] {rem : RingElem} (hm : 0 < rem.length)
    [Fact (Irreducible (ctxPoly p (rModP p rem)))]
    {c : Ctrl} {rs : List Row}
    (hv : ValidState (p ^ (e + 1), rem) (K + 1) B c rs)
    (hp_reg : getIReg c 5 = p)
    (hdst : dst < numSlots) (hyc : yCur < numSlots) (hyo : yOpp < numSlots)
    (hnum : numSlot < numSlots) (hden : denSlot < numSlots)
    (hinv : invSlot < numSlots) (hscr : scr < numSlots)
    (hnum_yc : numSlot ≠ yCur) (hnum_yo : numSlot ≠ yOpp)
    (hden_num : denSlot ≠ numSlot) (hinv_num : invSlot ≠ numSlot) (hinv_den : invSlot ≠ denSlot)
    (hinv_scr : invSlot ≠ scr) (hscr_num : scr ≠ numSlot) (hscr_den : scr ≠ denSlot)
    (hdst_num : dst ≠ numSlot) (hdst_inv : dst ≠ invSlot) (hdst_scr : dst ≠ scr)
    (hi0 : inv0Reg < numSRegs) (hi0_0 : inv0Reg ≠ 0) (hi0_1 : inv0Reg ≠ 1)
    (y_in : (AdjoinRoot (ctxPoly (p ^ (e + 1)) rem))[X])
    (Y_cur Y_opp : PowerSeries (AdjoinRoot (ctxPoly (p ^ (e + 1)) rem)))
    (hyIn_col : evalColSeries (ctxPoly (p ^ (e + 1)) rem) (p ^ (e + 1), rem) yIn K rs =
      truncSeries K (y_in : PowerSeries _))
    (hyCur_col : evalColSeries (ctxPoly (p ^ (e + 1)) rem) (p ^ (e + 1), rem) yCur K rs =
      truncSeries K Y_cur)
    (hyOpp_col : evalColSeries (ctxPoly (p ^ (e + 1)) rem) (p ^ (e + 1), rem) yOpp K rs =
      truncSeries K Y_opp)
    (hred_ne : reduce (ctxPoly_map_redCoeff p e rem)
      (PowerSeries.constantCoeff Y_cur - PowerSeries.constantCoeff Y_opp) ≠ 0) :
    let fLift := ctxPoly (p ^ (e + 1)) rem
    let w : PowerSeries (AdjoinRoot fLift) :=
      toPowerSeries (evalColSeries fLift (p ^ (e + 1), rem) dst K
        (branchWeightsHenselFn dst yIn yCur yOpp numSlot denSlot invSlot scr inv0Reg (c, rs)).2)
    PowerSeries.trunc (K + 1) (w * (Y_cur - Y_opp)) =
      PowerSeries.trunc (K + 1) ((y_in : PowerSeries _) - Y_opp) := by
  let ctx : RingCtx := (p ^ (e + 1), rem)
  let fLift := ctxPoly (p ^ (e + 1)) rem
  rcases hs1 : runScanFn 4 numSlot yIn yOpp (c, rs) with ⟨c1, rs1⟩
  rcases hs2 : runScanFn 4 denSlot yCur yOpp (c1, rs1) with ⟨c2, rs2⟩
  obtain ⟨hv1, hir1, _, hfr1⟩ := step_runScan_pure hv hs1 (by omega) (by omega)
  obtain ⟨hv2, hir2, _, hfr2⟩ := step_runScan_pure hv1 hs2 (by omega) (by omega)
  set c2z := zeroIRegFn 2 c2
  have hv2z : ValidState ctx (K + 1) B c2z rs2 := ⟨validCtrl_zeroIRegFn hv2.1 (by decide), hv2.2⟩
  have h2l : 2 < c2.2.1.length := by rw [hv2.1.2.2.2.1]; unfold numIRegs; omega
  have h5l : 5 < c2.2.1.length := by rw [hv2.1.2.2.2.1]; unfold numIRegs; omega
  have hc2z_2 : getIReg c2z 2 = 0 := getIReg_setIReg_same h2l
  have hc2z_5 : getIReg c2z 5 = p := by
    dsimp only [c2z, zeroIRegFn]
    rw [getIReg_setIReg_ne h5l (by decide),
      hir2 5 (by unfold numIRegs; omega) (by decide),
      hir1 5 (by unfold numIRegs; omega) (by decide), hp_reg]
  rcases hs3 : runScanFn 10 denSlot 2 0 (c2z, rs2) with ⟨c3, rs3⟩
  have hv3 := validPres_of_eq (ValidPres.runScan 10 denSlot 2 0) hv2z hs3
  have hrs3_eq : rs3 = rs2 := by
    have h := runScanFn_rows_eq (op := 10) (a := denSlot) (b := 2) (c := 0) (Or.inl rfl) c2z rs2
    rw [hs3] at h; exact h
  have hc3_s0 : getSReg c3 0 = readEntry ctx rs2 0 denSlot := by
    have h := runScanFn_readAt (a := denSlot) (b := 2) (c := 0) hv2z
      (by unfold numIRegs; omega) (by decide) (by unfold numSRegs; omega)
      (by rw [hc2z_2]; exact Nat.succ_pos K)
    rw [hs3, hc2z_2] at h; exact h
  have hc3_5 : getIReg c3 5 = p := by
    have h := runScanFn_getIReg_ne 10 denSlot 2 0 hv2z (k := 5) (by unfold numIRegs; omega) (by decide)
    rw [hs3] at h; rw [h, hc2z_5]
  have hden2 : evalColSeries fLift ctx denSlot K rs2 = truncSeries K (Y_cur - Y_opp) := by
    have h := evalColSeries_runScan_sub hv1 (a := denSlot) (b := yCur) (c := yOpp) hden
    rw [hs2] at h
    rw [h, hfr1 yCur hyc hnum_yc.symm, hfr1 yOpp hyo hnum_yo.symm, hyCur_col, hyOpp_col, seriesSub_agrees]
  have hs0_eval : evalElem fLift (getSReg c3 0) =
      PowerSeries.constantCoeff Y_cur - PowerSeries.constantCoeff Y_opp := by
    rw [hc3_s0]
    have h0 := congrFun hden2 ⟨0, Nat.succ_pos K⟩
    simpa [evalColSeries, truncSeries, map_sub] using h0
  set c4 := henselInvSRegFn inv0Reg 0 c3
  have hv4 : ValidState ctx (K + 1) B c4 rs3 :=
    validPres_henselInvSReg inv0Reg 0 ctx (K + 1) B c3 rs3 hv3
  have hi0_len : inv0Reg < c3.2.2.length := by rw [hv3.1.2.2.2.2.2.2.1]; exact hi0
  have hc4_inv0 : evalElem fLift (getSReg c4 inv0Reg) =
      Ring.inverse (PowerSeries.constantCoeff Y_cur - PowerSeries.constantCoeff Y_opp) := by
    dsimp only [c4, henselInvSRegFn]
    rw [getSReg_setSReg_same hi0_len, hc3_5, hv3.1.1]
    have hlen_s0 : (getSReg c3 0).length = rem.length := (getSReg_valid hv3.1 0).1
    have hinv_eq := evalElem_rHenselInv (p := p) (e := e) hm hlen_s0
      (by rwa [hs0_eval])
    rw [hinv_eq, hs0_eval]
  have hmul1 : (PowerSeries.constantCoeff Y_cur - PowerSeries.constantCoeff Y_opp) *
      evalElem fLift (getSReg c4 inv0Reg) = 1 := by
    rw [hc4_inv0]
    have hu_c : IsUnit (PowerSeries.constantCoeff Y_cur - PowerSeries.constantCoeff Y_opp) := by
      have hfLift : fLift.Monic := ctxPoly_monic (p ^ (e + 1)) rem
      have hlift := ctxPoly_map_redCoeff p e rem
      exact (isUnit_iff_reduce_ne_zero hfLift hlift _).mpr hred_ne
    exact Ring.mul_inverse_cancel _ hu_c
  -- Now finish via seriesInvFn + seriesMulFn!
  rcases hs5 : seriesInvFn invSlot denSlot scr inv0Reg (c4, rs3) with ⟨c5, rs5⟩
  rcases hs6 : seriesMulFn dst numSlot invSlot scr (c5, rs5) with ⟨c6, rs6⟩
  obtain ⟨hv5, _, _, hval5, hfr5⟩ :=
    step_seriesInv hv4 hs5 hinv hden hscr hinv_den hinv_scr hscr_den hi0 hi0_0 hi0_1
  obtain ⟨_, _, _, hval6, _⟩ :=
    step_seriesMul hv5 hs6 hdst hnum hinv hscr hdst_num hdst_inv hdst_scr hscr_num hinv_scr.symm
  have hnum1 : evalColSeries fLift ctx numSlot K rs1 =
      truncSeries K ((y_in : PowerSeries _) - Y_opp) := by
    have h := evalColSeries_runScan_sub hv (a := numSlot) (b := yIn) (c := yOpp) hnum
    rw [hs1] at h
    rw [h, hyIn_col, hyOpp_col, seriesSub_agrees]
  have hnum5 : evalColSeries fLift ctx numSlot K rs5 =
      truncSeries K ((y_in : PowerSeries _) - Y_opp) := by
    rw [hfr5 numSlot hnum hinv_num.symm hscr_num.symm, hrs3_eq, hfr2 numSlot hnum hden_num.symm, hnum1]
  have h0_sub : PowerSeries.constantCoeff (Y_cur - Y_opp) *
      evalElem fLift (getSReg c4 inv0Reg) = 1 := by
    simpa [map_sub] using hmul1
  set hu : IsUnit (Y_cur - Y_opp) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (IsUnit.of_mul_eq_one _ h0_sub)
  have hinv5 : evalColSeries fLift ctx invSlot K rs5 =
      truncSeries K ((hu.unit⁻¹ : (PowerSeries (AdjoinRoot fLift))ˣ) : PowerSeries _) := by
    rw [hval5, hrs3_eq, hden2]
    exact seriesInv_agrees (K := K) (Y_cur - Y_opp) (evalElem fLift (getSReg c4 inv0Reg)) h0_sub
  have hdst6 : evalColSeries fLift ctx dst K rs6 =
      truncSeries K (((y_in : PowerSeries _) - Y_opp) *
        ((hu.unit⁻¹ : (PowerSeries (AdjoinRoot fLift))ˣ) : PowerSeries _)) := by
    rw [hval6, hnum5, hinv5, seriesMul_agrees]
  have hres_eq : branchWeightsHenselFn dst yIn yCur yOpp numSlot denSlot invSlot scr inv0Reg (c, rs) = (c6, rs6) := by
    unfold branchWeightsHenselFn; dsimp only [Function.comp_apply]
    rw [hs1, hs2]
    change seriesMulFn dst numSlot invSlot scr
      (seriesInvFn invSlot denSlot scr inv0Reg
        (henselInvSRegFn inv0Reg 0 (runScanFn 10 denSlot 2 0 (c2z, rs2)).1,
         (runScanFn 10 denSlot 2 0 (c2z, rs2)).2)) = (c6, rs6)
    rw [hs3]
    change seriesMulFn dst numSlot invSlot scr (seriesInvFn invSlot denSlot scr inv0Reg (c4, rs3)) = (c6, rs6)
    rw [hs5, hs6]
  dsimp only
  rw [hres_eq, hdst6, ← toPoly_truncSeries_eq_trunc, ← toPoly_truncSeries_eq_trunc]
  congr 1
  rw [← seriesMul_agrees, truncSeries_toPowerSeries, seriesMul_agrees, mul_assoc,
    hu.val_inv_mul, mul_one]

end BranchWeightsVM

/-! ## Section 4: Ring-Polymorphic Bottom-Up DP Tables & Base-3 Code Decoding (`MemoTablesPoly`) -/

section MemoTablesPoly

/-- Off-anchor axes for `Fin (m + 1)` with anchor `0 : Fin (m + 1)`. -/
def offAxes (m : ℕ) : List (Fin (m + 1)) :=
  (List.finRange (m + 1)).filter (fun i => decide (i ≠ 0))

lemma offAxes_eq (m : ℕ) : offAxes m = (List.finRange m).map Fin.succ := by
  unfold offAxes
  rw [List.finRange_succ, List.filter_cons]
  have h0 : decide ((0 : Fin (m + 1)) ≠ 0) = false := by simp
  rw [h0, if_neg Bool.false_ne_true, List.filter_map]
  have hfilt : (List.finRange m).filter ((fun i => decide (i ≠ 0)) ∘ Fin.succ) = List.finRange m := by
    refine List.filter_eq_self.mpr fun i _ => ?_
    simp [Fin.succ_ne_zero]
  rw [hfilt]

lemma offAxes_length (m : ℕ) : (offAxes m).length = m := by
  rw [offAxes_eq, List.length_map, List.length_finRange]

/-- Helper for `firstNonzeroDigit` along shifted `Fin.succ` lists. -/
lemma firstNonzeroDigit_map {α β : Type*} (f : α → β) (l : List α) (code : ℕ) :
    firstNonzeroDigit (l.map f) code =
      (firstNonzeroDigit l code).map (fun t => (f t.1, t.2.1, t.2.2.1, t.2.2.2)) := by
  induction l generalizing code with
  | nil => rfl
  | cons a rest ih =>
    unfold firstNonzeroDigit
    simp only [List.map_cons]
    split_ifs
    · rfl
    · rfl
    · rw [ih (code / 3)]
      cases firstNonzeroDigit rest (code / 3) <;> rfl

/-- Iterative forward base-3 scan step for finding the first nonzero base-3 digit of `code`:
state is `(found, pos, isPos, pow3, cur)`. -/
def fndIterStep (st : Bool × ℕ × Bool × ℕ × ℕ) : Bool × ℕ × Bool × ℕ × ℕ :=
  let (found, pos, _isPos, pow3, cur) := st
  if found then st
  else if cur = 0 then st
  else if cur % 3 = 1 then (true, pos, true, pow3, cur)
  else if cur % 3 = 2 then (true, pos, false, pow3, cur)
  else (false, pos + 1, false, 3 * pow3, cur / 3)

/-- Run `j` steps of `fndIterStep` starting from `(false, 0, false, 1, code)`. -/
def fndIter (code : ℕ) : ℕ → Bool × ℕ × Bool × ℕ × ℕ
  | 0 => (false, 0, false, 1, code)
  | j + 1 => fndIterStep (fndIter code j)

/-- Concrete first-nonzero base-3 digit finder (running for `code.size` steps):
returns `(found, pos, isPos, cleared)`. -/
def firstNonzeroCode (code : ℕ) : Bool × ℕ × Bool × ℕ :=
  let (found, pos, isPos, pow3, _) := fndIter code code.size
  if found then (true, pos, isPos, code - (if isPos then 1 else 2) * pow3)
  else (false, 0, false, 0)

/-- Concrete extraction of the first two nonzero base-3 digits of `code`:
returns `(ok, pos₁, p₁, pos₂, p₂, code₁, code₂, code₁₂)`. -/
def splitCodeFirstTwoCode (code : ℕ) : Bool × ℕ × Bool × ℕ × Bool × ℕ × ℕ × ℕ :=
  let r1 := firstNonzeroCode code
  if !r1.1 then (false, 0, false, 0, false, 0, 0, 0)
  else
    let r2 := firstNonzeroCode r1.2.2.2
    if !r2.1 then (false, 0, false, 0, false, 0, 0, 0)
    else
      let code₁ := r1.2.2.2
      let code₁₂ := r2.2.2.2
      let code₂ := code - (code₁ - code₁₂)
      (true, r1.2.1, r1.2.2.1, r2.2.1, r2.2.2.1, code₁, code₂, code₁₂)

lemma fndIter_bound (code j : ℕ) :
    let st := fndIter code j
    st.2.1 ≤ j ∧ st.2.2.2.2 ≤ code ∧ st.2.2.2.1 * st.2.2.2.2 ≤ code ∧
    st.2.2.2.1 ≤ 3 * code + 1 := by
  induction j with
  | zero => simp [fndIter]
  | succ j ih =>
    rcases hst : fndIter code j with ⟨found, pos, isPos, pow3, cur⟩
    rw [hst] at ih
    dsimp only at ih
    unfold fndIter
    rw [hst]
    unfold fndIterStep
    dsimp only
    split_ifs with hf hc h1 h2
    · exact ⟨by dsimp only; omega, ih.2.1, ih.2.2.1, ih.2.2.2⟩
    · exact ⟨by dsimp only; omega, ih.2.1, ih.2.2.1, ih.2.2.2⟩
    · exact ⟨by dsimp only; omega, ih.2.1, ih.2.2.1, ih.2.2.2⟩
    · exact ⟨by dsimp only; omega, ih.2.1, ih.2.2.1, ih.2.2.2⟩
    · have hcur_ge3 : 3 ≤ cur := by omega
      have hmul : 3 * pow3 * (cur / 3) ≤ pow3 * cur := by
        have h3 : 3 * (cur / 3) ≤ cur := Nat.mul_div_le cur 3
        calc 3 * pow3 * (cur / 3) = pow3 * (3 * (cur / 3)) := by ring
          _ ≤ pow3 * cur := Nat.mul_le_mul_left pow3 h3
      have hpow_le : pow3 ≤ code := by
        have : pow3 * 1 ≤ pow3 * cur := Nat.mul_le_mul_left pow3 (by omega)
        omega
      refine ⟨by dsimp only; omega, Nat.le_trans (Nat.div_le_self cur 3) ih.2.1,
        hmul.trans ih.2.2.1, by dsimp only; omega⟩

lemma fndIter_shift (code j : ℕ) (h0 : code % 3 = 0) (hc : code ≠ 0) :
    let st := fndIter (code / 3) j
    fndIter code (j + 1) = (st.1, st.2.1 + 1, st.2.2.1, 3 * st.2.2.2.1, st.2.2.2.2) := by
  induction j with
  | zero =>
    change fndIterStep (false, 0, false, 1, code) = (false, 1, false, 3, code / 3)
    unfold fndIterStep
    simp [hc, h0]
  | succ j ih =>
    change fndIterStep (fndIter code (j + 1)) = _
    rw [ih]
    rcases hst : fndIter (code / 3) j with ⟨found, pos, isPos, pow3, cur⟩
    change fndIterStep (found, pos + 1, isPos, 3 * pow3, cur) =
      let st := fndIterStep (fndIter (code / 3) j)
      (st.1, st.2.1 + 1, st.2.2.1, 3 * st.2.2.2.1, st.2.2.2.2)
    rw [hst]
    unfold fndIterStep
    dsimp only
    split_ifs <;> simp

lemma decodeSignedListAux_zero {α : Type*} (l : List α) :
    decodeSignedListAux l 0 = [] := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [decodeSignedListAux, ih]

lemma fndIter_eq_firstNonzeroDigit (m fuel code : ℕ) (hcm : code < 3 ^ m) (hcf : code < 3 ^ fuel) :
    match firstNonzeroDigit (offAxes m) code with
    | none => (fndIter code fuel).1 = false
    | some (a, p, pos, cleared) =>
      let st := fndIter code fuel
      st.1 = true ∧ st.2.1 = pos ∧ st.2.2.1 = p ∧ a.val = pos + 1 ∧
      code - (if p then 1 else 2) * st.2.2.2.1 = cleared := by
  induction fuel generalizing m code with
  | zero =>
    have hc0 : code = 0 := by simp at hcf; omega
    subst hc0
    have hnone : firstNonzeroDigit (offAxes m) 0 = none := by
      rw [firstNonzeroDigit_none_iff]; exact decodeSignedListAux_zero _
    rw [hnone]; rfl
  | succ fuel ih =>
    by_cases hc0 : code = 0
    · subst hc0
      have hnone : firstNonzeroDigit (offAxes m) 0 = none := by
        rw [firstNonzeroDigit_none_iff]; exact decodeSignedListAux_zero _
      rw [hnone]
      have hf0 : ∀ k, (fndIter 0 k).1 = false := by
        intro k; induction k with
        | zero => rfl
        | succ k ihk =>
          unfold fndIter; rcases h : fndIter 0 k with ⟨f, pos, p, pw, cur⟩
          rw [h] at ihk; dsimp only at ihk; subst ihk
          have hcur0 : cur = 0 := by
            have := (fndIter_bound 0 k).2.1; rw [h] at this; exact Nat.eq_zero_of_le_zero this
          subst hcur0; simp [fndIterStep]
      exact hf0 (fuel + 1)
    · cases m with
      | zero => simp at hcm; omega
      | succ m =>
        have hoff : offAxes (m + 1) = (⟨1, by omega⟩ : Fin (m + 2)) ::
            (offAxes m).map Fin.succ := by
          rw [offAxes_eq, offAxes_eq, List.finRange_succ, List.map_cons, List.map_map]
          rfl
        rw [hoff]
        unfold firstNonzeroDigit
        have hlt3 : code % 3 < 3 := Nat.mod_lt _ (by decide)
        rcases (show code % 3 = 0 ∨ code % 3 = 1 ∨ code % 3 = 2 by omega) with hm | hm | hm
        · simp only [hm, OfNat.zero_ne_ofNat, ↓reduceIte]
          rw [firstNonzeroDigit_map]
          have hdiv_m : code / 3 < 3 ^ m := by rw [pow_succ'] at hcm; omega
          have hdiv_f : code / 3 < 3 ^ fuel := by rw [pow_succ'] at hcf; omega
          have hrec := ih m (code / 3) hdiv_m hdiv_f
          have hsh := fndIter_shift code fuel hm hc0
          cases hfd : firstNonzeroDigit (offAxes m) (code / 3) with
          | none =>
            rw [hfd] at hrec; dsimp only at hrec ⊢
            rw [hsh]; exact hrec
          | some val =>
            rcases val with ⟨a, p, pos, rc⟩
            rw [hfd] at hrec
            simp only [Option.map_some]
            dsimp only at hrec ⊢
            obtain ⟨hf, hpos, hp, haval, hclr⟩ := hrec
            rw [hsh]
            simp only [hf, hpos, hp]
            refine ⟨trivial, rfl, rfl, by simp [haval], ?_⟩
            have hcode_eq : code = 3 * (code / 3) := by omega
            have hmul_sub : 3 * (code / 3) - (if p then 1 else 2) * (3 * (fndIter (code / 3) fuel).2.2.2.1) =
                3 * (code / 3 - (if p then 1 else 2) * (fndIter (code / 3) fuel).2.2.2.1) := by
              rw [show (if p then 1 else 2) * (3 * (fndIter (code / 3) fuel).2.2.2.1) =
                3 * ((if p then 1 else 2) * (fndIter (code / 3) fuel).2.2.2.1) by ring,
                ← Nat.mul_sub_left_distrib]
            have hdiv3 : 3 * (code / 3) / 3 = code / 3 := Nat.mul_div_right _ (by decide)
            change code - (if p then 1 else 2) * (3 * (fndIter (code / 3) fuel).2.2.2.1) = 3 * rc
            rw [hcode_eq, hdiv3, hmul_sub, hclr]
        · simp only [hm, ↓reduceIte]
          have hstep1 : fndIter code 1 = (true, 0, true, 1, code) := by
            change fndIterStep (false, 0, false, 1, code) = _
            unfold fndIterStep; simp [hc0, hm]
          have hconst : ∀ k, fndIter code (k + 1) = (true, 0, true, 1, code) := by
            intro k; induction k with
            | zero => exact hstep1
            | succ k ihk => change fndIterStep (fndIter code (k + 1)) = _; rw [ihk]; rfl
          rw [hconst fuel]
          simp
        · simp only [hm, OfNat.ofNat_ne_one, ↓reduceIte]
          have hstep1 : fndIter code 1 = (true, 0, false, 1, code) := by
            change fndIterStep (false, 0, false, 1, code) = _
            unfold fndIterStep; simp [hc0, hm]
          have hconst : ∀ k, fndIter code (k + 1) = (true, 0, false, 1, code) := by
            intro k; induction k with
            | zero => exact hstep1
            | succ k ihk => change fndIterStep (fndIter code (k + 1)) = _; rw [ihk]; rfl
          rw [hconst fuel]
          simp

/-- Exact correspondence between `firstNonzeroCode code` and `firstNonzeroDigit (offAxes m) code`
for every `code < 3 ^ m`. -/
theorem firstNonzeroCode_spec {m code : ℕ} (hc : code < 3 ^ m) :
    match firstNonzeroDigit (offAxes m) code with
    | none => (firstNonzeroCode code).1 = false
    | some (a, p, pos, cleared) =>
      firstNonzeroCode code = (true, pos, p, cleared) ∧ a.val = pos + 1 := by
  have hlt2 : code < 2 ^ code.size := Nat.lt_size_self code
  have hlt3 : code < 3 ^ code.size :=
    lt_of_lt_of_le hlt2 (Nat.pow_le_pow_left (by decide : 2 ≤ 3) code.size)
  have h := fndIter_eq_firstNonzeroDigit m code.size code hc hlt3
  unfold firstNonzeroCode
  cases hfd : firstNonzeroDigit (offAxes m) code with
  | none =>
    rw [hfd] at h
    simp [h]
  | some val =>
    rcases val with ⟨a, p, pos, cleared⟩
    rw [hfd] at h
    dsimp only at h
    obtain ⟨hf, hpos, hp, haval, hclr⟩ := h
    simp only [hf, ↓reduceIte, hpos, hp, hclr, haval, and_self]

/-- Exact correspondence between `splitCodeFirstTwoCode code` and `splitCodeFirstTwo (offAxes m) code`
for every `code < 3 ^ m`. -/
theorem splitCodeFirstTwoCode_spec {m code : ℕ} (hc : code < 3 ^ m) :
    match splitCodeFirstTwo (offAxes m) code with
    | none => (splitCodeFirstTwoCode code).1 = false
    | some (i, p₁, j, p₂, code₁, code₂, code₁₂) =>
      ∃ pos₁ pos₂ : ℕ,
        i.val = pos₁ + 1 ∧ j.val = pos₂ + 1 ∧ pos₁ < m ∧ pos₂ < m ∧
        splitCodeFirstTwoCode code = (true, pos₁, p₁, pos₂, p₂, code₁, code₂, code₁₂) := by
  have h1 := firstNonzeroCode_spec hc
  unfold splitCodeFirstTwo splitCodeFirstTwoCode
  cases hfd1 : firstNonzeroDigit (offAxes m) code with
  | none =>
    rw [hfd1] at h1
    simp [h1]
  | some v1 =>
    rcases v1 with ⟨i, p₁, pos₁, code₁⟩
    rw [hfd1] at h1
    obtain ⟨hr1, hival⟩ := h1
    obtain ⟨hlt1, _⟩ := firstNonzeroDigit_some (offAxes m) code hfd1
    obtain ⟨hpos1_lt, _⟩ := firstNonzeroDigit_pos_lt (offAxes m) code hfd1
    rw [offAxes_length] at hpos1_lt
    have h2 := firstNonzeroCode_spec (m := m) (hlt1.trans hc)
    simp only [hr1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hfd2 : firstNonzeroDigit (offAxes m) code₁ with
    | none =>
      rw [hfd2] at h2
      simp [h2]
    | some v2 =>
      rcases v2 with ⟨j, p₂, pos₂, code₁₂⟩
      rw [hfd2] at h2
      obtain ⟨hr2, hjval⟩ := h2
      obtain ⟨hpos2_lt, _⟩ := firstNonzeroDigit_pos_lt (offAxes m) code₁ hfd2
      rw [offAxes_length] at hpos2_lt
      simp only [hr2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨pos₁, pos₂, hival, hjval, hpos1_lt, hpos2_lt, rfl⟩

/-- `fndIter code code.size` is unconditionally in `BinaryPT.P`. -/
theorem P_firstNonzeroCode {I : Type} {X : I → Tree} {code : I → ℕ} (hc : P X code) :
    P X (fun i => firstNonzeroCode (code i)) := by
  have hiter : P X (fun i => fndIter (code i) (code i).size) := by
    refine hc.size.loop hc.bitSize (fun i j => fndIter (code i) j) ?_
      ((P.const X false).pair ((P.const X 0).pair ((P.const X false).pair ((P.const X 1).pair hc)))) ?_
    · have hw : BinaryPT.Small X (fun i => 5 * ((code i).size + 5) + 20) :=
        ((BinaryPT.Small.const X 5).mul (hc.bitSize.add (BinaryPT.Small.const X 5))).add
          (BinaryPT.Small.const X 20)
      obtain ⟨k, hk⟩ := hw
      refine ⟨k, fun i j hj => ?_⟩
      have hb := fndIter_bound (code i) j
      rcases hst : fndIter (code i) j with ⟨f, pos, p, pw, cur⟩
      rw [hst] at hb; dsimp only at hb
      have h1 : (encode f).width ≤ 2 := by cases f <;> decide
      have h2 : (encode p).width ≤ 2 := by cases p <;> decide
      have hpos_sz : pos.size ≤ (code i).size + 1 := by
        have hpos_le : pos ≤ (code i).size := hb.1.trans hj
        have hlt : pos < 2 ^ ((code i).size + 1) := by
          have : (code i).size < 2 ^ (code i).size := Nat.lt_two_pow_self
          have : 2 ^ (code i).size ≤ 2 ^ ((code i).size + 1) :=
            Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
          omega
        exact Nat.size_le.mpr hlt
      have hcur_sz : cur.size ≤ (code i).size := Nat.size_le_size hb.2.1
      have hpw_sz : pw.size ≤ (code i).size + 3 := by
        have hlt : 3 * code i + 1 < 2 ^ ((code i).size + 3) := by
          have hlt0 : code i < 2 ^ (code i).size := Nat.lt_size_self (code i)
          have h23 : 2 ^ ((code i).size + 3) = 8 * 2 ^ (code i).size := by rw [pow_add]; ring
          omega
        exact Nat.size_le.mpr (lt_of_le_of_lt hb.2.2.2 hlt)
      have htot : (encode (f, pos, p, pw, cur)).width ≤ 5 * ((code i).size + 5) + 20 := by
        change (encode f).width + ((encode pos).width + ((encode p).width +
          ((encode pw).width + (encode cur).width + 1) + 1) + 1) + 1 ≤ _
        rw [width_encode_nat, width_encode_nat, width_encode_nat]
        omega
      exact htot.trans (hk i)
    · intro J Y σ hσ j _ _ hv
      have hfound := hv.fst
      have hpos := hv.snd.fst
      have hpow3 := hv.snd.snd.snd.fst
      have hcur := hv.snd.snd.snd.snd
      have hmod := hcur.nmod (P.const Y 3)
      have hbranch3 := (hmod.eq (P.const Y 2)).ite
        ((P.const Y true).pair (hpos.pair ((P.const Y false).pair (hpow3.pair hcur))))
        ((P.const Y false).pair ((hpos.nadd (P.const Y 1)).pair
          ((P.const Y false).pair (((P.const Y 3).nmul hpow3).pair (hcur.ndiv (P.const Y 3))))))
      have hbranch2 := (hmod.eq (P.const Y 1)).ite
        ((P.const Y true).pair (hpos.pair ((P.const Y true).pair (hpow3.pair hcur))))
        hbranch3
      have hbranch1 := (hcur.eq (P.const Y 0)).ite hv hbranch2
      exact ((hfound.eq (P.const Y true)).ite hv hbranch1).congr fun t => by
        have hst : ∀ x : Bool × ℕ × Bool × ℕ × ℕ,
            (if x.1 = true then x
             else if x.2.2.2.2 = 0 then x
             else if x.2.2.2.2 % 3 = 1 then (true, x.2.1, true, x.2.2.2.1, x.2.2.2.2)
             else if x.2.2.2.2 % 3 = 2 then (true, x.2.1, false, x.2.2.2.1, x.2.2.2.2)
             else (false, x.2.1 + 1, false, 3 * x.2.2.2.1, x.2.2.2.2 / 3)) = fndIterStep x :=
          fun ⟨_, _, _, _, _⟩ => rfl
        exact hst (fndIter (code (σ t)) (j t))
  have hfound := hiter.fst
  have hpos := hiter.snd.fst
  have hisPos := hiter.snd.snd.fst
  have hpow3 := hiter.snd.snd.snd.fst
  have hcoeff := (hisPos.eq (P.const X true)).ite (P.const X 1) (P.const X 2)
  have hclr := hc.nsub (hcoeff.nmul hpow3)
  exact ((hfound.eq (P.const X true)).ite
    ((P.const X true).pair (hpos.pair (hisPos.pair hclr)))
    ((P.const X false).pair ((P.const X 0).pair ((P.const X false).pair (P.const X 0))))).congr fun i => by
      unfold firstNonzeroCode; rfl

/-- `splitCodeFirstTwoCode` is unconditionally in `BinaryPT.P`. -/
theorem P_splitCodeFirstTwoCode {I : Type} {X : I → Tree} {code : I → ℕ} (hc : P X code) :
    P X (fun i => splitCodeFirstTwoCode (code i)) := by
  have hr1 := P_firstNonzeroCode hc
  have hr2 := P_firstNonzeroCode hr1.snd.snd.snd
  have hc1 := hr1.snd.snd.snd
  have hc12 := hr2.snd.snd.snd
  have hc2 := hc.nsub (hc1.nsub hc12)
  have hzero : P X (fun _ => (false, 0, false, 0, false, 0, 0, 0)) :=
    (P.const X false).pair ((P.const X 0).pair ((P.const X false).pair
      ((P.const X 0).pair ((P.const X false).pair ((P.const X 0).pair ((P.const X 0).pair (P.const X 0)))))))
  have hok := (P.const X true).pair (hr1.snd.fst.pair (hr1.snd.snd.fst.pair
    (hr2.snd.fst.pair (hr2.snd.snd.fst.pair (hc1.pair (hc2.pair hc12))))))
  have hinner := (hr2.fst.eq (P.const X false)).ite hzero hok
  exact ((hr1.fst.eq (P.const X false)).ite hzero hinner).congr fun i => by
    unfold splitCodeFirstTwoCode
    dsimp only
    cases (firstNonzeroCode (code i)).1 <;> simp

/-! ### Ring-Polymorphic Bottom-Up Tables for `bpAxis`, `bpRow`, `bpPair`, `bpBlock`, `denomCommon` -/

section PolyTables

variable {R : Type*} [CommRing R]

/-- Single bottom-up step appending `bpAxisNat rd k` onto `tbl` (length `k`). -/
def bpAxisStep {m : ℕ} (rd : RingData (Fin (m + 1)) R) (tbl : List (BddPair R)) (k : ℕ) :
    BddPair R :=
  if k ≤ 4 then bpAxisSmall rd k
  else
    let i := k / 2 + 1
    let j := k - i
    bpPairStep (tbl.getD (i - j) bpOne)
      (tbl.getD i bpOne) (tbl.getD (i + 1) bpOne) (tbl.getD (i - 1) bpOne)
      (tbl.getD j bpOne) (tbl.getD (j + 1) bpOne) (tbl.getD (j - 1) bpOne)

/-- Bottom-up `List` of `bpAxisNat rd k` for `k ∈ [0, Kmax]`. -/
def bpAxisTable {m : ℕ} (rd : RingData (Fin (m + 1)) R) (Kmax : ℕ) : List (BddPair R) :=
  (List.range (Kmax + 1)).foldl (fun tbl k => tbl ++ [bpAxisStep rd tbl k]) []

/-- Lookup `bpAxis rd k` from `axisTbl` (`|k| ≤ Kmax`). -/
def bpAxisFromTable (axisTbl : List (BddPair R)) (k : ℤ) : BddPair R :=
  if 0 ≤ k then axisTbl.getD k.toNat bpOne else bpNeg (axisTbl.getD (-k).toNat bpOne)

lemma bpAxisTable_spec {m : ℕ} (rd : RingData (Fin (m + 1)) R) (Kmax : ℕ) :
    (bpAxisTable rd Kmax).length = Kmax + 1 ∧
    ∀ k ≤ Kmax, (bpAxisTable rd Kmax).getD k bpOne = bpAxisNat rd k := by
  have hinv : ∀ N,
      let tbl := (List.range N).foldl (fun tbl k => tbl ++ [bpAxisStep rd tbl k]) []
      tbl.length = N ∧ ∀ k < N, tbl.getD k bpOne = bpAxisNat rd k := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      obtain ⟨hlen, hget⟩ := ih
      set prev := (List.range N).foldl (fun tbl k => tbl ++ [bpAxisStep rd tbl k]) []
      have hfold : (List.range (N + 1)).foldl (fun tbl k => tbl ++ [bpAxisStep rd tbl k]) [] =
          prev ++ [bpAxisStep rd prev N] := by
        rw [List.range_succ, List.foldl_append]; rfl
      rw [hfold]
      refine ⟨by simp [hlen], fun k hk => ?_⟩
      by_cases hlt : k < N
      · rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega),
            List.getElem_append_left (by omega)]
        rw [← List.getD_eq_getElem prev bpOne (by omega)]
        exact hget k hlt
      · have heq : k = N := by omega
        subst heq
        rw [List.getD_eq_getElem _ _ (by simp [hlen]),
            List.getElem_append_right (by omega)]
        simp only [hlen, Nat.sub_self, List.getElem_singleton]
        unfold bpAxisStep bpAxisNat
        split_ifs with h4
        · rfl
        · dsimp only
          rw [hget _ (by omega), hget _ (by omega), hget _ (by omega), hget _ (by omega),
              hget _ (by omega), hget _ (by omega), hget _ (by omega)]
  obtain ⟨hlen, hget⟩ := hinv (Kmax + 1)
  exact ⟨hlen, fun k hk => hget k (by omega)⟩

lemma bpAxisFromTable_eq {m : ℕ} (rd : RingData (Fin (m + 1)) R) {Kmax : ℕ} {k : ℤ}
    (hk : k.natAbs ≤ Kmax) :
    bpAxisFromTable (bpAxisTable rd Kmax) k = bpAxis rd k := by
  have h := (bpAxisTable_spec rd Kmax).2
  unfold bpAxisFromTable bpAxis
  split_ifs with h0
  · exact h k.toNat (by omega)
  · rw [h (-k).toNat (by omega)]

/-- Single bottom-up step computing `bpRow rd i pos k` from `rowTbl` (indexed by `k + Kmax`)
and `axisTbl`. -/
def bpRowStep {m : ℕ} (rd : RingData (Fin (m + 1)) R) (axisTbl rowTbl : List (BddPair R))
    (Kmax : ℕ) (i : Fin (m + 1)) (pos : Bool) (k : ℤ) : BddPair R :=
  if k.natAbs ≤ 2 then
    bpSignedRowBase rd i pos k
  else
    let a := if k < 0 then (k + 1) / 2 else k / 2
    let b := k - a
    bpPairStep (bpSignedRowBase rd i pos (a - b))
      (rowTbl.getD (a + Kmax).toNat bpOne)
      (rowTbl.getD (a + 1 + Kmax).toNat bpOne)
      (rowTbl.getD (a - 1 + Kmax).toNat bpOne)
      (bpAxisFromTable axisTbl b)
      (bpAxisFromTable axisTbl (b + 1))
      (bpAxisFromTable axisTbl (b - 1))

/-- Bottom-up `List` of `bpRow rd i pos k` for `k ∈ [-Kmax, Kmax]`, indexed at `(k + Kmax).toNat`. -/
def bpRowTable {m : ℕ} (rd : RingData (Fin (m + 1)) R) (axisTbl : List (BddPair R))
    (i : Fin (m + 1)) (pos : Bool) (Kmax : ℕ) : List (BddPair R) :=
  (List.range (Kmax + 1)).foldl (fun tbl (d : ℕ) =>
    let vPos := bpRowStep rd axisTbl tbl Kmax i pos (d : ℤ)
    let tbl1 := tbl.set (Kmax + d) vPos
    let vNeg := bpRowStep rd axisTbl tbl1 Kmax i pos (-(d : ℤ))
    tbl1.set (Kmax - d) vNeg) (List.replicate (2 * Kmax + 1) bpOne)

lemma bpRowTable_spec {m : ℕ} (rd : RingData (Fin (m + 1)) R) (i : Fin (m + 1)) (pos : Bool) (Kmax : ℕ) :
    let tbl := bpRowTable rd (bpAxisTable rd Kmax) i pos Kmax
    tbl.length = 2 * Kmax + 1 ∧
    ∀ k : ℤ, k.natAbs ≤ Kmax →
      tbl.getD (k + Kmax).toNat bpOne = bpRow rd i pos k := by
  let axisTbl := bpAxisTable rd Kmax
  let step : List (BddPair R) → ℕ → List (BddPair R) := fun tbl (d : ℕ) =>
    let vPos := bpRowStep rd axisTbl tbl Kmax i pos (d : ℤ)
    let tbl1 := tbl.set (Kmax + d) vPos
    let vNeg := bpRowStep rd axisTbl tbl1 Kmax i pos (-(d : ℤ))
    tbl1.set (Kmax - d) vNeg
  have hgetD_set : ∀ (l : List (BddPair R)) (idx j : ℕ) (v : BddPair R),
      idx < l.length → j < l.length →
      (l.set idx v).getD j bpOne = if j = idx then v else l.getD j bpOne := by
    intro l idx j v hidx hj
    have hj' : j < (l.set idx v).length := by simpa using hj
    rw [List.getD_eq_getElem _ _ hj', List.getElem_set]
    by_cases heq : j = idx
    · subst heq; simp
    · simp only [heq, ↓reduceIte, Ne.symm heq, List.getD_eq_getElem _ _ hj]
  have hinv : ∀ N ≤ Kmax + 1,
      let tbl := (List.range N).foldl step (List.replicate (2 * Kmax + 1) bpOne)
      tbl.length = 2 * Kmax + 1 ∧
      ∀ k : ℤ, k.natAbs < N →
        tbl.getD (k + Kmax).toNat bpOne = bpRow rd i pos k := by
    intro N hN
    induction N with
    | zero => simp
    | succ N ih =>
      obtain ⟨hlen, hget⟩ := ih (by omega)
      set prev := (List.range N).foldl step (List.replicate (2 * Kmax + 1) bpOne)
      have hfold : (List.range (N + 1)).foldl step (List.replicate (2 * Kmax + 1) bpOne) =
          step prev N := by
        rw [List.range_succ, List.foldl_append]; rfl
      rw [hfold]
      have hstep_eq : ∀ (tbl : List (BddPair R)) (k : ℤ),
          tbl.length = 2 * Kmax + 1 →
          (∀ k' : ℤ, k'.natAbs < k.natAbs → tbl.getD (k' + Kmax).toNat bpOne = bpRow rd i pos k') →
          k.natAbs ≤ Kmax →
          bpRowStep rd axisTbl tbl Kmax i pos k = bpRow rd i pos k := by
        intro tbl k _ hlt hk
        unfold bpRowStep bpRow
        by_cases h2 : k.natAbs ≤ 2
        · rw [if_pos h2, dif_pos h2]
        · rw [if_neg h2, dif_neg h2]
          set a : ℤ := if k < 0 then (k + 1) / 2 else k / 2
          set b : ℤ := k - a
          have ha0 : a.natAbs < k.natAbs := by dsimp only [a]; split_ifs <;> omega
          have ha1 : (a + 1).natAbs < k.natAbs := by dsimp only [a]; split_ifs <;> omega
          have ha2 : (a - 1).natAbs < k.natAbs := by dsimp only [a]; split_ifs <;> omega
          have hb0 : b.natAbs ≤ Kmax := by dsimp only [b, a]; split_ifs <;> omega
          have hb1 : (b + 1).natAbs ≤ Kmax := by dsimp only [b, a]; split_ifs <;> omega
          have hb2 : (b - 1).natAbs ≤ Kmax := by dsimp only [b, a]; split_ifs <;> omega
          dsimp only
          rw [hlt a ha0, hlt (a + 1) ha1, hlt (a - 1) ha2,
              bpAxisFromTable_eq rd hb0, bpAxisFromTable_eq rd hb1, bpAxisFromTable_eq rd hb2]
      have hpos_val : bpRowStep rd axisTbl prev Kmax i pos (N : ℤ) = bpRow rd i pos (N : ℤ) :=
        hstep_eq prev (N : ℤ) hlen (fun k' hk' => hget k' (by omega)) (by omega)
      set tbl1 := prev.set (Kmax + N) (bpRowStep rd axisTbl prev Kmax i pos (N : ℤ))
      have hlen1 : tbl1.length = 2 * Kmax + 1 := by simp [tbl1, hlen]
      have hget1 : ∀ k' : ℤ, k'.natAbs < N → tbl1.getD (k' + Kmax).toNat bpOne = bpRow rd i pos k' := by
        intro k' hk'
        rw [hgetD_set prev (Kmax + N) (k' + Kmax).toNat _ (by omega) (by omega),
            if_neg (by omega)]
        exact hget k' hk'
      have hneg_val : bpRowStep rd axisTbl tbl1 Kmax i pos (-(N : ℤ)) = bpRow rd i pos (-(N : ℤ)) :=
        hstep_eq tbl1 (-(N : ℤ)) hlen1 (fun k' hk' => hget1 k' (by omega)) (by omega)
      refine ⟨by simp [step, hlen], fun k hk => ?_⟩
      change (tbl1.set (Kmax - N) (bpRowStep rd axisTbl tbl1 Kmax i pos (-(N : ℤ)))).getD
        (k + Kmax).toNat bpOne = bpRow rd i pos k
      rw [hgetD_set tbl1 (Kmax - N) (k + Kmax).toNat _ (by omega) (by omega)]
      by_cases hneg : (k + Kmax).toNat = Kmax - N
      · rw [if_pos hneg, hneg_val]
        have hk_eq : k = -(N : ℤ) := by omega
        rw [hk_eq]
      · rw [if_neg hneg]
        rw [hgetD_set prev (Kmax + N) (k + Kmax).toNat _ (by omega) (by omega)]
        by_cases hpos : (k + Kmax).toNat = Kmax + N
        · rw [if_pos hpos, hpos_val]
          have hk_eq : k = (N : ℤ) := by omega
          rw [hk_eq]
        · rw [if_neg hpos]
          exact hget k (by omega)
  obtain ⟨hlen, hget⟩ := hinv (Kmax + 1) le_rfl
  exact ⟨hlen, fun k hk => hget k (by omega)⟩

/-- Specification of the precomputed Boolean `nzGrid` of shape `3^m × (2*m + 13)` matching
`nz : (Fin (m + 1) → ℤ) → Bool`. -/
def NzGridMatches (m : ℕ) (nz : (Fin (m + 1) → ℤ) → Bool) (nzGrid : List (List (Bool × Bool))) : Prop :=
  nzGrid.length = 3 ^ m ∧
  ∀ code < 3 ^ m,
    (nzGrid.getD code []).length = 2 * m + 13 ∧
    ∀ kIdx < 2 * m + 13,
      let k : ℤ := -(2 * (m : ℤ) + 6) + (kIdx : ℤ)
      (nzGrid.getD code []).getD kIdx (false, false) =
        (nz (ECIdentity.Uniqueness.axis (0 : Fin (m + 1)) -
              signedVec 0 (decodeSignedListAux (offAxes m) code) k),
         nz (signedVec 0 (decodeSignedListAux (offAxes m) code) k))

/-- `bpPair` computed purely from precomputed `axisTbl` and `rowTbls` (`Kmax = 2*m + 7`). -/
def bpPairFromTables {m : ℕ} (rd : RingData (Fin (m + 1)) R)
    (axisTbl : List (BddPair R)) (rowTbl : Fin (m + 1) → Bool → List (BddPair R))
    (Kmax : ℕ) (i j : Fin (m + 1)) (p₁ p₂ : Bool) (k : ℤ) : BddPair R :=
  let a := k / 2
  let l := k % 2
  let getRow (idx : Fin (m + 1)) (p : Bool) (z : ℤ) : BddPair R :=
    (rowTbl idx p).getD (z + Kmax).toNat bpOne
  bpWardStep (bpCross rd i j p₁ p₂) (bpAxisFromTable axisTbl (l + 1)) bpOne
    (getRow j p₂ (a + 1 + l)) (getRow j p₂ (a - 1))
    (getRow i p₁ (a + l)) (getRow i p₁ a)
    (getRow i p₁ (a + 1 + l)) (bpNeg (getRow i p₁ (a - 1)))
    (getRow j p₂ (a + l)) (getRow j p₂ a)

lemma bpPairFromTables_eq {m : ℕ} (rd : RingData (Fin (m + 1)) R) {Kmax : ℕ}
    (i j : Fin (m + 1)) (p₁ p₂ : Bool) {k : ℤ} (hk : k.natAbs + 1 ≤ Kmax) (hK2 : 2 ≤ Kmax) :
    bpPairFromTables rd (bpAxisTable rd Kmax)
      (fun idx p => bpRowTable rd (bpAxisTable rd Kmax) idx p Kmax) Kmax i j p₁ p₂ k =
      bpPair rd i j p₁ p₂ k := by
  unfold bpPairFromTables bpPair
  dsimp only
  have hl : (k % 2 + 1).natAbs ≤ Kmax := by omega
  have ha1 : (k / 2 + 1 + k % 2).natAbs ≤ Kmax := by omega
  have ha2 : (k / 2 - 1).natAbs ≤ Kmax := by omega
  have ha3 : (k / 2 + k % 2).natAbs ≤ Kmax := by omega
  have ha4 : (k / 2).natAbs ≤ Kmax := by omega
  rw [bpAxisFromTable_eq rd hl,
      (bpRowTable_spec rd j p₂ Kmax).2 _ ha1,
      (bpRowTable_spec rd j p₂ Kmax).2 _ ha2,
      (bpRowTable_spec rd i p₁ Kmax).2 _ ha3,
      (bpRowTable_spec rd i p₁ Kmax).2 _ ha4,
      (bpRowTable_spec rd i p₁ Kmax).2 _ ha1,
      (bpRowTable_spec rd i p₁ Kmax).2 _ ha2,
      (bpRowTable_spec rd j p₂ Kmax).2 _ ha3,
      (bpRowTable_spec rd j p₂ Kmax).2 _ ha4]

/-- Single row computation for `bpBlockListTable` at `code` (`< 3^m`). -/
def bpBlockListRow {m : ℕ} (rd : RingData (Fin (m + 1)) R)
    (axisTbl : List (BddPair R)) (rowTbl : Fin (m + 1) → Bool → List (BddPair R))
    (nzGrid : List (List (Bool × Bool))) (dpTbl : List (List (BddPair R))) (code : ℕ) :
    List (BddPair R) :=
  let kSpan := 2 * m + 13
  let Kmax := 2 * m + 7
  let kBase : ℤ := -(2 * (m : ℤ) + 6)
  let getRow (idx : Fin (m + 1)) (p : Bool) (z : ℤ) : BddPair R :=
    (rowTbl idx p).getD (z + Kmax).toNat bpOne
  let getCell (c ki : ℕ) : BddPair R := (dpTbl.getD c []).getD ki bpOne
  (List.range kSpan).map fun (kIdx : ℕ) =>
    let k : ℤ := kBase + (kIdx : ℤ)
    let sp := splitCodeFirstTwoCode code
    if !sp.1 then
      let f1 := firstNonzeroCode code
      if !f1.1 then
        bpAxisFromTable axisTbl k
      else
        let i : Fin (m + 1) := ⟨min (f1.2.1 + 1) m, by omega⟩
        getRow i f1.2.2.1 k
    else
      let pos₁ := sp.2.1
      let p₁ := sp.2.2.1
      let pos₂ := sp.2.2.2.1
      let p₂ := sp.2.2.2.2.1
      let code₁ := sp.2.2.2.2.2.1
      let code₂ := sp.2.2.2.2.2.2.1
      let code₁₂ := sp.2.2.2.2.2.2.2
      let i : Fin (m + 1) := ⟨min (pos₁ + 1) m, by omega⟩
      let j : Fin (m + 1) := ⟨min (pos₂ + 1) m, by omega⟩
      let f12 := firstNonzeroCode code₁₂
      if !f12.1 then
        bpPairFromTables rd axisTbl rowTbl Kmax i j p₁ p₂ k
      else
        let tBit := ((nzGrid.getD code₁₂ []).getD kIdx (false, false)).1
        let t : ℤ := if tBit then 1 else 2
        let tNat : ℕ := if tBit then 1 else 2
        let kSubIdx := kIdx - tNat
        bpWardStep (bpCross rd i j p₁ p₂) (bpAxisFromTable axisTbl t)
          (bpNeg (getCell code₁₂ kSubIdx))
          (getRow j p₂ t) (getCell code₁ kSubIdx) (getCell code₂ kIdx) (getRow i p₁ 0)
          (getRow i p₁ t) (bpNeg (getCell code₂ kSubIdx)) (getCell code₁ kIdx) (getRow j p₂ 0)

/-- Full bottom-up `List`-based DP table matching `bpBlockMemoTable`. -/
def bpBlockListTable {m : ℕ} (rd : RingData (Fin (m + 1)) R)
    (nzGrid : List (List (Bool × Bool))) : List (List (BddPair R)) :=
  let Kmax := 2 * m + 7
  let axisTbl := bpAxisTable rd Kmax
  let rowTbl := fun idx p => bpRowTable rd axisTbl idx p Kmax
  (List.range (3 ^ m)).foldl
    (fun dpTbl code => dpTbl ++ [bpBlockListRow rd axisTbl rowTbl nzGrid dpTbl code]) []

/-- Product extraction from `dpTbl` matching `denomCommonMemo`. -/
def denomCommonFromListTable (m : ℕ) (nzGrid : List (List (Bool × Bool)))
    (dpTbl : List (List (BddPair R))) : R :=
  (List.range (3 ^ m)).foldl (fun acc code =>
    let row := dpTbl.getD code []
    (List.range 13).foldl (fun acc' j =>
      let kIdx := 2 * m + j
      let p := row.getD kIdx bpOne
      let pBit := ((nzGrid.getD code []).getD kIdx (false, false)).2
      let factor := if pBit then p.1 * p.2 else p.1
      acc' * factor) acc) 1

/-- Every entry `(code, kIdx)` with `2 * L ≤ kIdx` of `bpBlockListTable` equals
`bpBlock rd 0 nz (decodeSignedListAux (offAxes m) code) (-(2*m + 6) + kIdx)`! -/
theorem bpBlockListTable_eq_bpBlock {m : ℕ} (rd : RingData (Fin (m + 1)) R)
    {nz : (Fin (m + 1) → ℤ) → Bool} {nzGrid : List (List (Bool × Bool))}
    (hnz : NzGridMatches m nz nzGrid) :
    let tbl := bpBlockListTable rd nzGrid
    tbl.length = 3 ^ m ∧
    ∀ code < 3 ^ m, (tbl.getD code []).length = 2 * m + 13 ∧
      ∀ kIdx < 2 * m + 13,
        2 * (decodeSignedListAux (offAxes m) code).length ≤ kIdx →
        (tbl.getD code []).getD kIdx bpOne =
          bpBlock rd 0 nz (decodeSignedListAux (offAxes m) code) (-(2 * (m : ℤ) + 6) + (kIdx : ℤ)) := by
  let Kmax := 2 * m + 7
  let axisTbl := bpAxisTable rd Kmax
  let rowTbl := fun idx p => bpRowTable rd axisTbl idx p Kmax
  let kSpan := 2 * m + 13
  let kBase : ℤ := -(2 * (m : ℤ) + 6)
  let stepL : List (List (BddPair R)) → ℕ → List (List (BddPair R)) :=
    fun dpTbl code => dpTbl ++ [bpBlockListRow rd axisTbl rowTbl nzGrid dpTbl code]
  have hinv : ∀ N ≤ 3 ^ m,
      let tL := (List.range N).foldl stepL []
      tL.length = N ∧
      ∀ c < N, (tL.getD c []).length = kSpan ∧
        ∀ ki < kSpan,
          2 * (decodeSignedListAux (offAxes m) c).length ≤ ki →
          (tL.getD c []).getD ki bpOne =
            bpBlock rd 0 nz (decodeSignedListAux (offAxes m) c) (kBase + (ki : ℤ)) := by
    intro N hN
    induction N with
    | zero => simp
    | succ N ih =>
      obtain ⟨hlL, hcells⟩ := ih (by omega)
      set prevL := (List.range N).foldl stepL []
      have hfoldL : (List.range (N + 1)).foldl stepL [] = stepL prevL N := by
        rw [List.range_succ, List.foldl_append]; rfl
      rw [hfoldL]
      have hN_lt : N < 3 ^ m := by omega
      have hgetL_lt : ∀ c < N, (stepL prevL N).getD c [] = prevL.getD c [] := by
        intro c hc
        rw [List.getD_eq_getElem _ _ (by simp [stepL, hlL]; omega)]
        dsimp only [stepL]
        rw [List.getElem_append_left (by omega), ← List.getD_eq_getElem prevL [] (by omega)]
      have hgetL_eq : (stepL prevL N).getD N [] = bpBlockListRow rd axisTbl rowTbl nzGrid prevL N := by
        rw [List.getD_eq_getElem _ _ (by simp [stepL, hlL])]
        dsimp only [stepL]
        rw [List.getElem_append_right (by omega)]
        simp [hlL]
      refine ⟨by simp [stepL, hlL], fun c hc => ?_⟩
      by_cases hlt : c < N
      · rw [hgetL_lt c hlt]; exact hcells c hlt
      · have hcN : c = N := by omega
        rw [hcN, hgetL_eq]
        refine ⟨by simp [bpBlockListRow, kSpan], fun ki hki h2L => ?_⟩
        rw [List.getD_eq_getElem _ _ (by simp [bpBlockListRow]; omega)]
        simp only [bpBlockListRow, List.getElem_map, List.getElem_range]
        have hk_abs : (kBase + (ki : ℤ)).natAbs ≤ 2 * m + 6 := by dsimp only [kBase, kSpan] at *; omega
        have hsp_spec := splitCodeFirstTwoCode_spec hN_lt
        cases hsp : splitCodeFirstTwo (offAxes m) N with
        | none =>
          rw [hsp] at hsp_spec
          simp only [hsp_spec, Bool.not_false, ↓reduceIte]
          have hf1_spec := firstNonzeroCode_spec hN_lt
          cases hf1 : firstNonzeroDigit (offAxes m) N with
          | none =>
            rw [hf1] at hf1_spec
            simp only [hf1_spec, Bool.not_false, ↓reduceIte]
            have hemp := (firstNonzeroDigit_none_iff (offAxes m) N).mp hf1
            rw [hemp, bpBlock]
            exact bpAxisFromTable_eq rd (Kmax := Kmax) (by dsimp only [Kmax]; omega)
          | some v1 =>
            rcases v1 with ⟨i, p, pos, c1⟩
            rw [hf1] at hf1_spec
            obtain ⟨hf1_eq, hival⟩ := hf1_spec
            obtain ⟨_, hdec1⟩ := firstNonzeroDigit_some (offAxes m) N hf1
            obtain ⟨hpos_lt, _⟩ := firstNonzeroDigit_pos_lt (offAxes m) N hf1
            rw [offAxes_length] at hpos_lt
            have hf2_none : firstNonzeroDigit (offAxes m) c1 = none := by
              unfold splitCodeFirstTwo at hsp
              rw [hf1] at hsp; dsimp only at hsp
              cases h2 : firstNonzeroDigit (offAxes m) c1 with
              | none => rfl
              | some _ => rw [h2] at hsp; cases hsp
            have hemp2 := (firstNonzeroDigit_none_iff (offAxes m) c1).mp hf2_none
            rw [hdec1, hemp2, bpBlock]
            simp only [hf1_eq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hi_eq : (⟨min (pos + 1) m, by omega⟩ : Fin (m + 1)) = i :=
              Fin.ext (by simp [hival]; omega)
            rw [hi_eq]
            exact (bpRowTable_spec rd i p Kmax).2 _ (by dsimp only [Kmax]; omega)
        | some tup =>
          rcases tup with ⟨i, p₁, j, p₂, code₁, code₂, code₁₂⟩
          rw [hsp] at hsp_spec
          obtain ⟨pos₁, pos₂, hival, hjval, hp1lt, hp2lt, hsp_eq⟩ := hsp_spec
          obtain ⟨hlt1, hlt2, hlt12, hdec, hdec1, hdec2⟩ := splitCodeFirstTwo_spec (offAxes m) N hsp
          simp only [hsp_eq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hi_eq : (⟨min (pos₁ + 1) m, by omega⟩ : Fin (m + 1)) = i :=
            Fin.ext (by simp [hival]; omega)
          have hj_eq : (⟨min (pos₂ + 1) m, by omega⟩ : Fin (m + 1)) = j :=
            Fin.ext (by simp [hjval]; omega)
          rw [hi_eq, hj_eq]
          have hf12_spec := firstNonzeroCode_spec (m := m) (hlt12.trans hN_lt)
          cases hf12 : firstNonzeroDigit (offAxes m) code₁₂ with
          | none =>
            rw [hf12] at hf12_spec
            simp only [hf12_spec, Bool.not_false, ↓reduceIte]
            have hemp12 := (firstNonzeroDigit_none_iff (offAxes m) code₁₂).mp hf12
            rw [hdec, hemp12, bpBlock]
            exact bpPairFromTables_eq rd i j p₁ p₂ (by dsimp only [Kmax]; omega) (by dsimp only [Kmax]; omega)
          | some v3 =>
            rcases v3 with ⟨a3, p3, pos3, c3⟩
            rw [hf12] at hf12_spec
            obtain ⟨hf12_eq, _⟩ := hf12_spec
            obtain ⟨_, hdec12⟩ := firstNonzeroDigit_some (offAxes m) code₁₂ hf12
            simp only [hf12_eq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hnz_c12 := (hnz.2 code₁₂ (hlt12.trans hN_lt)).2 ki hki
            have htBit : ((nzGrid.getD code₁₂ []).getD ki (false, false)).1 =
                nz (ECIdentity.Uniqueness.axis 0 - signedVec 0 (decodeSignedListAux (offAxes m) code₁₂)
                  (kBase + (ki : ℤ))) := congrArg Prod.fst hnz_c12
            rw [htBit]
            set rest := decodeSignedListAux (offAxes m) code₁₂
            set k : ℤ := kBase + (ki : ℤ)
            set tBit := nz (ECIdentity.Uniqueness.axis 0 - signedVec 0 rest k)
            set t : ℤ := if tBit then 1 else 2
            set tNat : ℕ := if tBit then 1 else 2
            have ht_le2 : tNat ≤ 2 := by dsimp only [tNat]; split_ifs <;> omega
            have hL_eq : (decodeSignedListAux (offAxes m) N).length = rest.length + 2 := by
              rw [hdec]; simp [rest]
            have hL1_eq : (decodeSignedListAux (offAxes m) code₁).length = rest.length + 1 := by
              rw [hdec1]; simp [rest]
            have hL2_eq : (decodeSignedListAux (offAxes m) code₂).length = rest.length + 1 := by
              rw [hdec2]; simp [rest]
            have hL12_eq : (decodeSignedListAux (offAxes m) code₁₂).length = rest.length := rfl
            have hki_ge : tNat ≤ ki := by omega
            have hki_sub : ki - tNat < kSpan := by omega
            have hkSub_val : kBase + ((ki - tNat : ℕ) : ℤ) = k - t := by
              have ht_cast : (tNat : ℤ) = t := by dsimp only [tNat, t]; split_ifs <;> rfl
              rw [Nat.cast_sub hki_ge, ht_cast]; dsimp only [k]; ring
            have ht_abs : t.natAbs ≤ Kmax := by dsimp only [t, Kmax]; split_ifs <;> omega
            have h0_abs : (0 : ℤ).natAbs ≤ Kmax := by simp
            have hc12 := (hcells code₁₂ hlt12).2 (ki - tNat) hki_sub (by omega)
            have hc1s := (hcells code₁ hlt1).2 (ki - tNat) hki_sub (by omega)
            have hc2k := (hcells code₂ hlt2).2 ki hki (by omega)
            have hc2s := (hcells code₂ hlt2).2 (ki - tNat) hki_sub (by omega)
            have hc1k := (hcells code₁ hlt1).2 ki hki (by omega)
            rw [hkSub_val] at hc12 hc1s hc2s
            have hbp : bpBlock rd 0 nz ((i, p₁) :: (j, p₂) :: rest) k =
                bpWardStep (bpCross rd i j p₁ p₂) (bpAxis rd t)
                  (bpNeg (bpBlock rd 0 nz rest (k - t))) (bpRow rd j p₂ t)
                  (bpBlock rd 0 nz ((j, p₂) :: rest) (k - t))
                  (bpBlock rd 0 nz ((i, p₁) :: rest) k)
                  (bpRow rd i p₁ 0) (bpRow rd i p₁ t)
                  (bpNeg (bpBlock rd 0 nz ((i, p₁) :: rest) (k - t)))
                  (bpBlock rd 0 nz ((j, p₂) :: rest) k) (bpRow rd j p₂ 0) := by
              rw [show rest = (a3, p3) :: decodeSignedListAux (offAxes m) c3 from hdec12]
              rw [bpBlock]
              simp [t, tBit, rest, hdec12]
              intro h; cases h
            rw [hdec, hbp, bpAxisFromTable_eq rd ht_abs,
                (bpRowTable_spec rd j p₂ Kmax).2 t ht_abs,
                (bpRowTable_spec rd i p₁ Kmax).2 0 h0_abs,
                (bpRowTable_spec rd i p₁ Kmax).2 t ht_abs,
                (bpRowTable_spec rd j p₂ Kmax).2 0 h0_abs,
                hc12, hc1s, hc2k, hc2s, hc1k, hdec1, hdec2]
  exact hinv (3 ^ m) le_rfl

/-- **Unified Exact Algebraic Bridge**: `denomCommonFromListTable m nzGrid (bpBlockListTable rd nzGrid)`
equals `ExplicitDenom.denomCommon rd 0 (List.finRange (m + 1)) nz` over ANY commutative ring `R`! -/
theorem denomCommonFromListTable_eq {m : ℕ} (rd : RingData (Fin (m + 1)) R)
    {nz : (Fin (m + 1) → ℤ) → Bool} {nzGrid : List (List (Bool × Bool))}
    (hnz : NzGridMatches m nz nzGrid) :
    denomCommonFromListTable m nzGrid (bpBlockListTable rd nzGrid) =
      ExplicitDenom.denomCommon rd 0 (List.finRange (m + 1)) nz := by
  rw [← CurveNetBridgePT.denomCommonMemo_eq rd 0 (List.finRange (m + 1))
    (List.nodup_finRange (m + 1)) (fun i => List.mem_finRange i) nz]
  obtain ⟨_, hcells⟩ := bpBlockListTable_eq_bpBlock rd hnz
  obtain ⟨_, hmemo⟩ := CurveNetBridgePT.bpBlockMemoTable_eq rd 0 (offAxes m) nz
  have hfold_congr : ∀ (l : List ℕ) (f g : R → ℕ → R) (init : R),
      (∀ x ∈ l, ∀ a, f a x = g a x) → l.foldl f init = l.foldl g init := by
    intro l f g init hfg
    induction l generalizing init with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldl_cons, hfg x List.mem_cons_self init]
      exact ih _ (fun y hy a => hfg y (List.mem_cons_of_mem x hy) a)
  unfold denomCommonFromListTable denomCommonMemo
  have hoff_def : (List.finRange (m + 1)).filter (fun i => decide (i ≠ 0)) = offAxes m := rfl
  simp only [hoff_def, offAxes_length] at hmemo ⊢
  refine hfold_congr (List.range (3 ^ m)) _ _ 1 fun code hcode a => ?_
  have hc : code < 3 ^ m := List.mem_range.mp hcode
  refine hfold_congr (List.range 13) _ _ a fun j hj a' => ?_
  have hj_lt : j < 13 := List.mem_range.mp hj
  have hki : 2 * m + j < 2 * m + 13 := by omega
  have hL_le : (decodeSignedListAux (offAxes m) code).length ≤ m := by
    simpa [offAxes_length] using decodeSignedListAux_length_le (offAxes m) code
  have hpL := (hcells code hc).2 (2 * m + j) hki (by omega)
  have hpM := hmemo code hc (2 * m + j) hki (by omega)
  have hnz_eq := congrArg Prod.snd ((hnz.2 code hc).2 (2 * m + j) hki)
  have hk_eq : -(2 * (m : ℤ) + 6) + ((2 * m + j : ℕ) : ℤ) = (j : ℤ) - 6 := by push_cast; ring
  rw [hk_eq] at hnz_eq
  rw [hpL, hpM, hnz_eq]

end PolyTables

end MemoTablesPoly


end Sqrt12.DenomMemoVM
