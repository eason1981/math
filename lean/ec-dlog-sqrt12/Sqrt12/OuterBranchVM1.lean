import Sqrt12.OuterVMKit
import Mathlib.Tactic

/-!
# Outer Branch Preparation VM — Part 1: Anchor Chart, Point Branches, Single Units & Weights (`OuterBranchVM1`)

Provides:
1. **`SmallMemRealizes` & `SmallMemValidPres`**:
   Uniform `StackVM` realization predicate for `(x : α, st : MemState)` with
   `T ≤ C * ((Mlen + L + 1) * (L + 1) + (L + 1)^4) * (D_unit ctx B + Wx + 2)^k`
   and linear space `arrayWidthBound ctx L + memWidthBound ctx Mlen + s.length + u.length + C * (D_unit ctx B + Wx + 2)^k`,
   plus compositional builders `ofPT`, `ofAoS`, `ofMem`, `seq`, `ifElse`, and `whileLoop`.
2. **`branchWorkSlots` Memory Layout & `rClamp`**:
   Flat `mem_work` layout of `11 + 4 * s + s * s` truncated series slots storing `t_S`, `w_ε`,
   `D0_pow_ε`, `rev_g`, `rev_lam`, `S_t`, `γ`, `r_hom`, `P.a`, `P.r`, `P.s`, `U_i`, `U_i⁻¹`,
   `rev_U[i]`, `rev_Ax[i]`, and `rev_Ay[i, j]`.
3. **`makeLinearFn` (`Realizes ... 1`) & `jacobiTruncFn` (`Realizes ... 3`)**:
   Linear path constructor `C c0 + C (c1 - c0) * X` and direct Jacobi theta series
   `lambdaSeries t = ∑_{j ≥ 0} (-1)^j (2j + 1) t^{j(j+1)/2}` matching `ECIdentity.TateAddition.lambdaSeries`.
4. **`anchorPrepFn`, `colLoopFn`, `anchorAndColFn`** with `SmallMemValidPres` and `SmallMemRealizes`.
-/

namespace Sqrt12.OuterBranchVM1

open Finset BigOperators Polynomial PowerSeries
open ECSolve ECSolve.Primary ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT ECSolve.TraceCRT.BinaryPT.StackVM
open ECSolve.TraceCRT.BinaryPT.SingleTape
open ECIdentity ECIdentity.Rate ECIdentity.Uniqueness
open SqrtTwelveRate
open Sqrt12.TwoZoneTape Sqrt12.TwoZoneDSL Sqrt12.PTKit Sqrt12.ParamsPT Sqrt12.SeriesOps
open Sqrt12.ArrayScanVM Sqrt12.OuterArrayVM Sqrt12.ChartSeedLinear Sqrt12.ChartLiftVM
open Sqrt12.DenomMemoVM
open Sqrt12.OuterParams Sqrt12.OuterBudgets Sqrt12.OuterFieldBridge Sqrt12.OuterVMKit

/-! ## Section 1: Uniform `SmallMemRealizes` Combinators & `branchWorkSlots` Layout -/

section SmallMemCombinators

/-- Safe `RingElem` clamp into `ValidElem ctx` via `rAdd (modSafe M₀) (rZero m) a`. -/
def rClamp (M₀ m : ℕ) (a : RingElem) : RingElem :=
  rAdd (modSafe M₀) (rZero m) a

lemma rClamp_valid {ctx : RingCtx} (hM : 0 < ctx.1) (a : RingElem) :
    ValidElem ctx (rClamp ctx.1 ctx.2.length a) := by
  unfold rClamp
  rw [modSafe_eq hM]
  exact rAdd_valid hM (by simp [rZero])

lemma rClamp_eq_of_valid {ctx : RingCtx} (hM : 0 < ctx.1) {a : RingElem} (ha : ValidElem ctx a) :
    rClamp ctx.1 ctx.2.length a = a := by
  unfold rClamp
  rw [modSafe_eq hM]
  refine List.ext_getElem (by simp [rAdd, rZero, ha.1]) fun i hi1 hi2 => ?_
  simp only [rAdd, List.getElem_ofFn, rZero]
  have hz : (List.replicate ctx.2.length 0).getD i 0 = 0 := by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate, ← ha.1]; exact hi2), List.getElem_replicate]
  have hlt : a[i] < ctx.1 := ha.2 _ (List.getElem_mem hi2)
  have hget : a.getD i 0 = a[i] := List.getD_eq_getElem a 0 hi2
  rw [hz, hget, zero_add, Nat.mod_eq_of_lt hlt]

lemma P_rClamp {I : Type} {X : I → Tree} {M₀ m : I → ℕ} {a : I → RingElem}
    (hM : P X M₀) (hm : P X m) (hsm : Small X m) (ha : P X a) :
    P X (fun i => rClamp (M₀ i) (m i) (a i)) :=
  PTKit.P.rAdd (P_modSafe hM) (ArrayScanVM.P_rZero hm hsm) ha

lemma P_nmin {I : Type} {X : I → Tree} {a b : I → ℕ} (ha : P X a) (hb : P X b) :
    P X (fun i => min (a i) (b i)) :=
  ((ha.nlt hb).ite ha hb).congr fun i => by
    by_cases h : a i < b i
    · simp [h, Nat.min_eq_left h.le]
    · simp [h, Nat.min_eq_right (Nat.le_of_not_lt h)]

/-- Validity + small-state width preservation predicate for `(x : α, st : MemState)`. -/
def SmallMemValidPres {α : Type} [Pack α] (F : α × MemState → α × MemState) : Prop :=
  ∀ (ctx : RingCtx) (L B Mlen Wx : ℕ) (x : α) (st : MemState),
    ValidMemState ctx L B Mlen st →
    (encode x).width ≤ Wx →
    ValidMemState ctx L B Mlen (F (x, st)).2 ∧ (encode (F (x, st)).1).width ≤ Wx

/-- Uniform space-bounded `StackVM.Machine` realization on `smallMemStore x st s u`:
- Time: `C * ((Mlen + L + 1) * (L + 1)^2 + (L + 1)^4) * (D_unit ctx B + Wx + 2)^k`
- Space: `arrayWidthBound ctx L + memWidthBound ctx Mlen + s.length + u.length + C * (D_unit ctx B + Wx + 2)^k` -/
def SmallMemRealizes {α : Type} [Pack α] (F : α × MemState → α × MemState) : Prop :=
  ∃ M : StackVM.Machine, ∃ C k : ℕ,
    ∀ (ctx : RingCtx) (L B Mlen Wx : ℕ) (x : α) (st : MemState) (s u : Word),
      ValidMemState ctx L B Mlen st →
      (encode x).width ≤ Wx →
      let res := F (x, st)
      SpaceRuns M
        (smallMemStore x st s u)
        (smallMemStore res.1 res.2 s u)
        (C * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx + 2) ^ k)
        (arrayWidthBound ctx L + memWidthBound ctx Mlen + s.length + u.length +
          C * (D_unit ctx B + Wx + 2) ^ k)

lemma SmallMemValidPres.id {α : Type} [Pack α] :
    SmallMemValidPres (fun p : α × MemState => p) :=
  fun _ _ _ _ _ _ _ hv hw => ⟨hv, hw⟩

lemma SmallMemValidPres.seq {α : Type} [Pack α] {F₁ F₂ : α × MemState → α × MemState}
    (h₁ : SmallMemValidPres F₁) (h₂ : SmallMemValidPres F₂) :
    SmallMemValidPres (F₂ ∘ F₁) := fun ctx L B Mlen Wx x st hv hw => by
  obtain ⟨hv1, hw1⟩ := h₁ ctx L B Mlen Wx x st hv hw
  exact h₂ ctx L B Mlen Wx (F₁ (x, st)).1 (F₁ (x, st)).2 hv1 hw1

lemma SmallMemValidPres.rcomp {α : Type} [Pack α] {F₁ F₂ : α × MemState → α × MemState}
    (h₂ : SmallMemValidPres F₂) (h₁ : SmallMemValidPres F₁) :
    SmallMemValidPres (F₂ ∘ F₁) := h₁.seq h₂

private lemma factor_pos (Mlen L : ℕ) : 1 ≤ (Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4 := by
  have h1 : 1 ≤ (L + 1) ^ 4 := Nat.one_le_pow 4 (L + 1) (Nat.succ_pos L)
  omega

private lemma dunit_le_base (ctx : RingCtx) (B Wx : ℕ) :
    D_unit ctx B ≤ D_unit ctx B + Wx + 2 := by omega

/-- Lift a `BinaryPT.P` transition `f : α × Ctrl → α × Ctrl` into `SmallMemRealizes`. -/
theorem SmallMemRealizes.ofPT {α : Type} [Pack α] {f : α × Ctrl → α × Ctrl}
    (hf : P (fun p : α × Ctrl => encode p) f) :
    SmallMemRealizes (fun p : α × MemState =>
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
  · have h1 := factor_pos Mlen L
    have h2 : 4 ^ k * (D_unit ctx B + Wx + 2) ^ (k + 1) ≤
        (10 * 4 ^ k + 4) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) *
          (D_unit ctx B + Wx + 2) ^ (k + 1) := by
      calc 4 ^ k * (D_unit ctx B + Wx + 2) ^ (k + 1)
          = (4 ^ k * 1) * (D_unit ctx B + Wx + 2) ^ (k + 1) := by ring
        _ ≤ ((10 * 4 ^ k + 4) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4)) *
              (D_unit ctx B + Wx + 2) ^ (k + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) h1)
    exact hpow.trans h2
  · simp only [List.length_append]
    have h1 : 2 * (encode (x, st.1)).width + 2 * ((encode (x, st.1)).width + 2) ^ k ≤
        (10 * 4 ^ k + 4) * (D_unit ctx B + Wx + 2) ^ (k + 1) := by
      have ha : 2 * (encode (x, st.1)).width ≤ 4 * (D_unit ctx B + Wx + 2) := by omega
      have hb : 4 * (D_unit ctx B + Wx + 2) ≤ 4 * (D_unit ctx B + Wx + 2) ^ (k + 1) :=
        Nat.mul_le_mul_left 4 hbase_le
      have hc : 2 * ((encode (x, st.1)).width + 2) ^ k ≤ 2 * 4 ^ k * (D_unit ctx B + Wx + 2) ^ (k + 1) := by
        calc 2 * ((encode (x, st.1)).width + 2) ^ k
            ≤ 2 * (4 ^ k * (D_unit ctx B + Wx + 2) ^ (k + 1)) := Nat.mul_le_mul_left 2 hpow
          _ = 2 * 4 ^ k * (D_unit ctx B + Wx + 2) ^ (k + 1) := by ring
      have hd : (10 * 4 ^ k + 4) * (D_unit ctx B + Wx + 2) ^ (k + 1) =
          10 * 4 ^ k * (D_unit ctx B + Wx + 2) ^ (k + 1) + 4 * (D_unit ctx B + Wx + 2) ^ (k + 1) := by ring
      have he : 2 * 4 ^ k * (D_unit ctx B + Wx + 2) ^ (k + 1) ≤
          10 * 4 ^ k * (D_unit ctx B + Wx + 2) ^ (k + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    omega

lemma SmallMemRealizes.id {α : Type} [Pack α] :
    SmallMemRealizes (fun p : α × MemState => p) :=
  SmallMemRealizes.ofPT (f := fun p : α × Ctrl => p) (P.input _)

/-- Lift any `ArrayScanVM.Realizes F deg` (`deg ≤ 4`) into `SmallMemRealizes`. -/
theorem SmallMemRealizes.ofAoS {α : Type} [Pack α] {F : Ctrl × List Row → Ctrl × List Row} {deg : ℕ}
    (hF : Realizes F deg) (hdeg : deg ≤ 4 := by omega) :
    SmallMemRealizes (fun p : α × MemState => (p.1, liftAoS F p.2)) := by
  obtain ⟨M, C, k, hM⟩ := withSmall_AoS (α := α) hF
  refine ⟨M, C + 40, k + 1, fun ctx L B Mlen Wx x st s u hv hwx => ?_⟩
  have hrun := hM ctx L B x st s u hv.1
  have hbase_pos : 1 ≤ D_unit ctx B + Wx + 2 := by omega
  have hpow_d : D_unit ctx B ^ k ≤ (D_unit ctx B + Wx + 2) ^ (k + 1) :=
    (Nat.pow_le_pow_left (dunit_le_base ctx B Wx) k).trans
      (Nat.pow_le_pow_right hbase_pos (Nat.le_succ k))
  have hbase_le : D_unit ctx B + Wx + 2 ≤ (D_unit ctx B + Wx + 2) ^ (k + 1) :=
    Nat.le_self_pow (Nat.succ_ne_zero k) _
  have hdeg_le : (L + 1) ^ deg ≤ (Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4 :=
    (Nat.pow_le_pow_right (Nat.succ_pos L) hdeg).trans (Nat.le_add_left _ _)
  have hfac := factor_pos Mlen L
  have hcw_le : ctrlWidthBound ctx B ≤ D_unit ctx B := by unfold D_unit; omega
  have hw_mem : (arrayBits (st.2.2.map encode)).length ≤ memWidthBound ctx Mlen :=
    arrayBits_mem_length_le hv.2.1 hv.2.2.1
  refine hrun.mono ?_ ?_
  · have h1 : C * (L + 1) ^ deg * D_unit ctx B ^ k ≤
        C * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx + 2) ^ (k + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left C hdeg_le) hpow_d
    have h2 : 12 * (encode x).width + 8 ≤
        40 * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx + 2) ^ (k + 1) := by
      have ha : 12 * (encode x).width + 8 ≤ 40 * (D_unit ctx B + Wx + 2) := by omega
      calc 12 * (encode x).width + 8
          ≤ 40 * (D_unit ctx B + Wx + 2) := ha
        _ ≤ (40 * 1) * (D_unit ctx B + Wx + 2) ^ (k + 1) := by
            rw [mul_one]; exact Nat.mul_le_mul_left 40 hbase_le
        _ ≤ (40 * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4)) * (D_unit ctx B + Wx + 2) ^ (k + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 40 hfac)
    have h3 : (C + 40) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx + 2) ^ (k + 1) =
        C * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx + 2) ^ (k + 1) +
        40 * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx + 2) ^ (k + 1) := by ring
    omega
  · simp only [List.length_append]
    have h1 : C * D_unit ctx B ^ k ≤ C * (D_unit ctx B + Wx + 2) ^ (k + 1) :=
      Nat.mul_le_mul_left C hpow_d
    have h2 : 16 * (encode x).width + 4 * ctrlWidthBound ctx B + 20 ≤
        40 * (D_unit ctx B + Wx + 2) ^ (k + 1) := by
      have ha : 16 * (encode x).width + 4 * ctrlWidthBound ctx B + 20 ≤ 40 * (D_unit ctx B + Wx + 2) := by omega
      exact ha.trans (Nat.mul_le_mul_left 40 hbase_le)
    have h3 : (C + 40) * (D_unit ctx B + Wx + 2) ^ (k + 1) =
        C * (D_unit ctx B + Wx + 2) ^ (k + 1) + 40 * (D_unit ctx B + Wx + 2) ^ (k + 1) := by ring
    omega

/-- Lift any `DenomMemoMem.MemRealizes G dM dL` (`dM ≤ 1, dL ≤ 2`) into `SmallMemRealizes`. -/
theorem SmallMemRealizes.ofMem {α : Type} [Pack α] {G : MemState → MemState} {dM dL : ℕ}
    (hG : MemRealizes G dM dL) (hdM : dM ≤ 1 := by omega) (hdL : dL ≤ 2 := by omega) :
    SmallMemRealizes (fun p : α × MemState => (p.1, G p.2)) := by
  obtain ⟨M, C, k, hM⟩ := withSmall_Mem (α := α) (hG.mono hdM hdL)
  refine ⟨M, C + 40, k + 1, fun ctx L B Mlen Wx x st s u hv hwx => ?_⟩
  have hrun := hM ctx L B Mlen x st s u hv
  have hbase_pos : 1 ≤ D_unit ctx B + Wx + 2 := by omega
  have hpow_d : D_unit ctx B ^ k ≤ (D_unit ctx B + Wx + 2) ^ (k + 1) :=
    (Nat.pow_le_pow_left (dunit_le_base ctx B Wx) k).trans
      (Nat.pow_le_pow_right hbase_pos (Nat.le_succ k))
  have hbase_le : D_unit ctx B + Wx + 2 ≤ (D_unit ctx B + Wx + 2) ^ (k + 1) :=
    Nat.le_self_pow (Nat.succ_ne_zero k) _
  have hfac := factor_pos Mlen L
  have hcw_le : ctrlWidthBound ctx B ≤ D_unit ctx B := by unfold D_unit; omega
  refine hrun.mono ?_ ?_
  · simp only [pow_one]
    have h1 : C * (Mlen + L + 1) * (L + 1) ^ 2 * D_unit ctx B ^ k ≤
        C * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx + 2) ^ (k + 1) := by
      have ha : C * (Mlen + L + 1) * (L + 1) ^ 2 = C * ((Mlen + L + 1) * (L + 1) ^ 2) := by ring
      rw [ha]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left C (Nat.le_add_right _ _)) hpow_d
    have h2 : 12 * (encode x).width + 8 ≤
        40 * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx + 2) ^ (k + 1) := by
      have ha : 12 * (encode x).width + 8 ≤ 40 * (D_unit ctx B + Wx + 2) := by omega
      calc 12 * (encode x).width + 8
          ≤ 40 * (D_unit ctx B + Wx + 2) := ha
        _ ≤ (40 * 1) * (D_unit ctx B + Wx + 2) ^ (k + 1) := by
            rw [mul_one]; exact Nat.mul_le_mul_left 40 hbase_le
        _ ≤ (40 * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4)) * (D_unit ctx B + Wx + 2) ^ (k + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 40 hfac)
    have h3 : (C + 40) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx + 2) ^ (k + 1) =
        C * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx + 2) ^ (k + 1) +
        40 * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx + 2) ^ (k + 1) := by ring
    omega
  · have h1 : C * D_unit ctx B ^ k ≤ C * (D_unit ctx B + Wx + 2) ^ (k + 1) :=
      Nat.mul_le_mul_left C hpow_d
    have h2 : 16 * (encode x).width + 4 * ctrlWidthBound ctx B + 20 ≤
        40 * (D_unit ctx B + Wx + 2) ^ (k + 1) := by
      have ha : 16 * (encode x).width + 4 * ctrlWidthBound ctx B + 20 ≤ 40 * (D_unit ctx B + Wx + 2) := by omega
      exact ha.trans (Nat.mul_le_mul_left 40 hbase_le)
    have h3 : (C + 40) * (D_unit ctx B + Wx + 2) ^ (k + 1) =
        C * (D_unit ctx B + Wx + 2) ^ (k + 1) + 40 * (D_unit ctx B + Wx + 2) ^ (k + 1) := by ring
    omega

/-- Sequential composition of `SmallMemRealizes`. -/
theorem SmallMemRealizes.seq {α : Type} [Pack α] {F₁ F₂ : α × MemState → α × MemState}
    (h₁ : SmallMemRealizes F₁) (hp₁ : SmallMemValidPres F₁) (h₂ : SmallMemRealizes F₂) :
    SmallMemRealizes (F₂ ∘ F₁) := by
  obtain ⟨M₁, C₁, k₁, hM₁⟩ := h₁
  obtain ⟨M₂, C₂, k₂, hM₂⟩ := h₂
  refine ⟨M₁.seq M₂, C₁ + C₂, max k₁ k₂, fun ctx L B Mlen Wx x st s u hv hwx => ?_⟩
  have hbase_pos : 1 ≤ D_unit ctx B + Wx + 2 := by omega
  have hk₁ : (D_unit ctx B + Wx + 2) ^ k₁ ≤ (D_unit ctx B + Wx + 2) ^ max k₁ k₂ :=
    Nat.pow_le_pow_right hbase_pos (le_max_left k₁ k₂)
  have hk₂ : (D_unit ctx B + Wx + 2) ^ k₂ ≤ (D_unit ctx B + Wx + 2) ^ max k₁ k₂ :=
    Nat.pow_le_pow_right hbase_pos (le_max_right k₁ k₂)
  obtain ⟨hv1, hw1⟩ := hp₁ ctx L B Mlen Wx x st hv hwx
  have hr1 := hM₁ ctx L B Mlen Wx x st s u hv hwx
  have hr2 := hM₂ ctx L B Mlen Wx (F₁ (x, st)).1 (F₁ (x, st)).2 s u hv1 hw1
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

theorem SmallMemRealizes.rcomp {α : Type} [Pack α] {F₁ F₂ : α × MemState → α × MemState}
    (h₂ : SmallMemRealizes F₂) (hp₁ : SmallMemValidPres F₁) (h₁ : SmallMemRealizes F₁) :
    SmallMemRealizes (F₂ ∘ F₁) := h₁.seq hp₁ h₂

/-- Conditional branching in `SmallMemRealizes`. -/
theorem SmallMemRealizes.ifElse {α : Type} [Pack α] {cond : α × Ctrl → Bool}
    {F_T F_F : α × MemState → α × MemState}
    (hcond : P (fun p : α × Ctrl => encode p) cond)
    (hT : SmallMemRealizes F_T) (hF : SmallMemRealizes F_F) :
    SmallMemRealizes (fun p : α × MemState =>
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
    have ha : 2 * (encode (x, st.1)).width ≤ 4 * (D_unit ctx B + Wx + 2) ^ kMax := by
      have : 2 * (encode (x, st.1)).width ≤ 4 * (D_unit ctx B + Wx + 2) := by omega
      exact this.trans (Nat.mul_le_mul_left 4 hbase_le)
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
  have hfac := factor_pos Mlen L
  have hW_add : W_big + 4 ≤ arrayWidthBound ctx L + memWidthBound ctx Mlen + s.length + u.length +
      (10 * 4 ^ k_c + C_T + C_F + 20) * (D_unit ctx B + Wx + 2) ^ kMax := by
    dsimp only [W_big]
    have h4 : 4 ≤ 4 * (D_unit ctx B + Wx + 2) ^ kMax := by
      have : 1 ≤ (D_unit ctx B + Wx + 2) ^ kMax := Nat.one_le_pow _ _ hbase_pos; omega
    have heq : (10 * 4 ^ k_c + C_T + C_F + 20) * (D_unit ctx B + Wx + 2) ^ kMax =
        (10 * 4 ^ k_c + C_T + C_F + 16) * (D_unit ctx B + Wx + 2) ^ kMax +
        4 * (D_unit ctx B + Wx + 2) ^ kMax := by ring
    omega
  cases hcond_val : cond (x, st.1)
  · dsimp only; rw [hcond_val]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hFrun : SpaceRuns M_F (io ((encode (x, st.1)).bits ++ tail) u)
        (smallMemStore (F_F (x, st)).1 (F_F (x, st)).2 s u)
        (C_F * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx + 2) ^ kMax) W_big := by
      have hpowF := Nat.pow_le_pow_right hbase_pos (show k_F ≤ kMax by dsimp only [kMax]; omega)
      refine (hMF ctx L B Mlen Wx x st s u hv hwx).mono (Nat.mul_le_mul_left _ hpowF) ?_
      dsimp only [W_big]
      have := Nat.mul_le_mul (show C_F ≤ 10 * 4 ^ k_c + C_T + C_F + 16 by omega) hpowF
      omega
    refine (ctrlIf_false_space M_c M_T M_F cond (x, st.1) tail u _ _ _ W_big hcond_val hc_run hFrun).mono ?_ hW_add
    have h1 : 4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax + 6 ≤
        (10 * 4 ^ k_c + 20) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx + 2) ^ kMax := by
      have h6 : 6 ≤ 20 * (D_unit ctx B + Wx + 2) ^ kMax := by omega
      have ha : 4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax + 6 ≤ (10 * 4 ^ k_c + 20) * (D_unit ctx B + Wx + 2) ^ kMax := by
        have : (10 * 4 ^ k_c + 20) * (D_unit ctx B + Wx + 2) ^ kMax =
            10 * 4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax + 20 * (D_unit ctx B + Wx + 2) ^ kMax := by ring
        have : 4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax ≤ 10 * 4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      calc 4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax + 6
          ≤ ((10 * 4 ^ k_c + 20) * 1) * (D_unit ctx B + Wx + 2) ^ kMax := by rwa [mul_one]
        _ ≤ ((10 * 4 ^ k_c + 20) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4)) * (D_unit ctx B + Wx + 2) ^ kMax :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hfac)
    have h2 : (10 * 4 ^ k_c + C_T + C_F + 20) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx + 2) ^ kMax =
        (10 * 4 ^ k_c + 20) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx + 2) ^ kMax +
        C_T * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx + 2) ^ kMax +
        C_F * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx + 2) ^ kMax := by ring
    omega
  · dsimp only; rw [hcond_val]; simp only [↓reduceIte]
    have hTrun : SpaceRuns M_T (io ((encode (x, st.1)).bits ++ tail) u)
        (smallMemStore (F_T (x, st)).1 (F_T (x, st)).2 s u)
        (C_T * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx + 2) ^ kMax) W_big := by
      have hpowT := Nat.pow_le_pow_right hbase_pos (show k_T ≤ kMax by dsimp only [kMax]; omega)
      refine (hMT ctx L B Mlen Wx x st s u hv hwx).mono (Nat.mul_le_mul_left _ hpowT) ?_
      dsimp only [W_big]
      have := Nat.mul_le_mul (show C_T ≤ 10 * 4 ^ k_c + C_T + C_F + 16 by omega) hpowT
      omega
    refine (ctrlIf_true_space M_c M_T M_F cond (x, st.1) tail u _ _ _ W_big hcond_val hc_run hTrun).mono ?_ hW_add
    have h1 : 4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax + 6 ≤
        (10 * 4 ^ k_c + 20) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx + 2) ^ kMax := by
      have h6 : 6 ≤ 20 * (D_unit ctx B + Wx + 2) ^ kMax := by omega
      have ha : 4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax + 6 ≤ (10 * 4 ^ k_c + 20) * (D_unit ctx B + Wx + 2) ^ kMax := by
        have : (10 * 4 ^ k_c + 20) * (D_unit ctx B + Wx + 2) ^ kMax =
            10 * 4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax + 20 * (D_unit ctx B + Wx + 2) ^ kMax := by ring
        have : 4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax ≤ 10 * 4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      calc 4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax + 6
          ≤ ((10 * 4 ^ k_c + 20) * 1) * (D_unit ctx B + Wx + 2) ^ kMax := by rwa [mul_one]
        _ ≤ ((10 * 4 ^ k_c + 20) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4)) * (D_unit ctx B + Wx + 2) ^ kMax :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hfac)
    have h2 : (10 * 4 ^ k_c + C_T + C_F + 20) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx + 2) ^ kMax =
        (10 * 4 ^ k_c + 20) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx + 2) ^ kMax +
        C_T * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx + 2) ^ kMax +
        C_F * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx + 2) ^ kMax := by ring
    omega

/-- Bounded `ctrlWhile` loop in `SmallMemRealizes` whenever iteration count `N ≤ Wx`. -/
theorem SmallMemRealizes.whileLoop {α : Type} [Pack α] {cond : α × Ctrl → Bool}
    {step : α × MemState → α × MemState} (N : α × MemState → ℕ)
    (hcond : P (fun p : α × Ctrl => encode p) cond)
    (hstep : SmallMemRealizes step) (hp : SmallMemValidPres step)
    (hN_le : ∀ ctx L B Mlen Wx x st, ValidMemState ctx L B Mlen st → (encode x).width ≤ Wx →
      N (x, st) ≤ Wx)
    (hgo : ∀ ctx L B Mlen Wx x st, ValidMemState ctx L B Mlen st → (encode x).width ≤ Wx →
      ∀ j < N (x, st), cond ((step^[j] (x, st)).1, (step^[j] (x, st)).2.1) = true)
    (hend : ∀ ctx L B Mlen Wx x st, ValidMemState ctx L B Mlen st → (encode x).width ≤ Wx →
      cond ((step^[N (x, st)] (x, st)).1, (step^[N (x, st)] (x, st)).2.1) = false) :
    SmallMemRealizes (fun p : α × MemState => step^[N p] p) := by
  obtain ⟨M_c, k_c, hMc⟩ := P_spaceRuns_tight (X := fun p : α × Ctrl => encode p)
    (f := fun p => (cond p, p)) (hcond.pair (P.input _))
  obtain ⟨M_b, C_b, k_b, hMb⟩ := hstep
  let kMax := max k_c k_b + 1
  refine ⟨ctrlWhile M_c M_b, 10 * 4 ^ k_c + C_b + 20, kMax + 1,
    fun ctx L B Mlen Wx x st s u hv hwx => ?_⟩
  have hbase_pos : 1 ≤ D_unit ctx B + Wx + 2 := by omega
  have hbase_le : D_unit ctx B + Wx + 2 ≤ (D_unit ctx B + Wx + 2) ^ kMax :=
    Nat.le_self_pow (by dsimp only [kMax]; omega) _
  have hiter_valid : ∀ j, ValidMemState ctx L B Mlen (step^[j] (x, st)).2 ∧
      (encode (step^[j] (x, st)).1).width ≤ Wx := by
    intro j
    induction j with
    | zero => exact ⟨hv, hwx⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact hp ctx L B Mlen Wx _ _ ih.1 ih.2
  let cs : ℕ → α × Ctrl := fun j => ((step^[j] (x, st)).1, (step^[j] (x, st)).2.1)
  let rests : ℕ → Word := fun j =>
    arrayBits ((step^[j] (x, st)).2.2.1.map encode) ++ (arrayBits ((step^[j] (x, st)).2.2.2.map encode) ++ s)
  let W_big : ℕ := arrayWidthBound ctx L + memWidthBound ctx Mlen + s.length + u.length +
    (10 * 4 ^ k_c + C_b + 16) * (D_unit ctx B + Wx + 2) ^ kMax
  have hcw_le : ctrlWidthBound ctx B ≤ D_unit ctx B := by unfold D_unit; omega
  have hcond_runs : ∀ j ≤ N (x, st),
      SpaceRuns M_c (io ((encode (cs j)).bits ++ rests j) u)
        (io ((encode (cond (cs j), cs j)).bits ++ rests j) u)
        (4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax) W_big := fun j _ => by
    obtain ⟨hvj, hwj⟩ := hiter_valid j
    have hw_c : (encode (cs j).2).width ≤ ctrlWidthBound ctx B := width_encode_ctrl_le hvj.1.1
    have hw_p : (encode (cs j)).width + 2 ≤ 2 * (D_unit ctx B + Wx + 2) := by
      change (encode (step^[j] (x, st)).1).width + (encode (cs j).2).width + 1 + 2 ≤ _; omega
    have hpow_c : ((encode (cs j)).width + 2) ^ k_c ≤ 4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax := by
      calc ((encode (cs j)).width + 2) ^ k_c
          ≤ (2 * (D_unit ctx B + Wx + 2)) ^ k_c := Nat.pow_le_pow_left hw_p k_c
        _ = 2 ^ k_c * (D_unit ctx B + Wx + 2) ^ k_c := mul_pow 2 _ k_c
        _ ≤ 4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) k_c)
              (Nat.pow_le_pow_right hbase_pos (by dsimp only [kMax]; omega))
    have hw_rs : (arrayBits ((step^[j] (x, st)).2.2.1.map encode)).length ≤ arrayWidthBound ctx L := by
      have h1 := arrayBits_length_le ((step^[j] (x, st)).2.2.1.map encode) (rowWidthBound ctx) (fun t ht => by
        rw [List.mem_map] at ht; obtain ⟨r, hr, rfl⟩ := ht; exact width_encode_row_le (hvj.1.2.2 r hr))
      rw [List.length_map, hvj.1.2.1] at h1; exact h1
    have hw_mem : (arrayBits ((step^[j] (x, st)).2.2.2.map encode)).length ≤ memWidthBound ctx Mlen :=
      arrayBits_mem_length_le hvj.2.1 hvj.2.2.1
    refine (hMc (cs j) (rests j) u).mono hpow_c ?_
    dsimp only [rests, W_big]; simp only [List.length_append]
    have ha : 2 * (encode (cs j)).width ≤ 4 * (D_unit ctx B + Wx + 2) ^ kMax := by
      have : 2 * (encode (cs j)).width ≤ 4 * (D_unit ctx B + Wx + 2) := by omega
      exact this.trans (Nat.mul_le_mul_left 4 hbase_le)
    have hb : 2 * ((encode (cs j)).width + 2) ^ k_c ≤ 2 * 4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax := by
      calc 2 * ((encode (cs j)).width + 2) ^ k_c
          ≤ 2 * (4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax) := Nat.mul_le_mul_left 2 hpow_c
        _ = 2 * 4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax := by ring
    have hc : (10 * 4 ^ k_c + C_b + 16) * (D_unit ctx B + Wx + 2) ^ kMax =
        10 * 4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax + C_b * (D_unit ctx B + Wx + 2) ^ kMax +
        16 * (D_unit ctx B + Wx + 2) ^ kMax := by ring
    have hd : 2 * 4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax ≤ 10 * 4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hbody_runs : ∀ j < N (x, st),
      SpaceRuns M_b (io ((encode (cs j)).bits ++ rests j) u)
        (io ((encode (cs (j + 1))).bits ++ rests (j + 1)) u)
        (C_b * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx + 2) ^ kMax) W_big := fun j _ => by
    obtain ⟨hvj, hwj⟩ := hiter_valid j
    have hpowB := Nat.pow_le_pow_right hbase_pos (show k_b ≤ kMax by dsimp only [kMax]; omega)
    have hr := hMb ctx L B Mlen Wx (step^[j] (x, st)).1 (step^[j] (x, st)).2 s u hvj hwj
    have hnext : step ((step^[j] (x, st)).1, (step^[j] (x, st)).2) = step^[j + 1] (x, st) := by
      rw [Function.iterate_succ_apply']
    rw [hnext] at hr
    refine hr.mono (Nat.mul_le_mul_left _ hpowB) ?_
    dsimp only [W_big]
    have := Nat.mul_le_mul (show C_b ≤ 10 * 4 ^ k_c + C_b + 16 by omega) hpowB
    omega
  have hw := ctrlWhile_space M_c M_b cond cs rests u (N (x, st)) _ _ W_big
    (hgo ctx L B Mlen Wx x st hv hwx)
    (hend ctx L B Mlen Wx x st hv hwx)
    hcond_runs hbody_runs
  have hN := hN_le ctx L B Mlen Wx x st hv hwx
  have hfac := factor_pos Mlen L
  refine hw.mono ?_ ?_
  · have hstep_le :
        C_b * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx + 2) ^ kMax +
          4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax + 6 ≤
        (10 * 4 ^ k_c + C_b + 20) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx + 2) ^ kMax := by
      have h6 : 6 ≤ 20 * (D_unit ctx B + Wx + 2) ^ kMax := by omega
      have ha : 4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax + 6 ≤
          (10 * 4 ^ k_c + 20) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx + 2) ^ kMax := by
        have h1 : 4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax + 6 ≤ (10 * 4 ^ k_c + 20) * (D_unit ctx B + Wx + 2) ^ kMax := by
          have : (10 * 4 ^ k_c + 20) * (D_unit ctx B + Wx + 2) ^ kMax =
              10 * 4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax + 20 * (D_unit ctx B + Wx + 2) ^ kMax := by ring
          have : 4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax ≤ 10 * 4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        calc 4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax + 6
            ≤ ((10 * 4 ^ k_c + 20) * 1) * (D_unit ctx B + Wx + 2) ^ kMax := by rwa [mul_one]
          _ ≤ ((10 * 4 ^ k_c + 20) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4)) * (D_unit ctx B + Wx + 2) ^ kMax :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hfac)
      have hb : (10 * 4 ^ k_c + C_b + 20) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx + 2) ^ kMax =
          (10 * 4 ^ k_c + 20) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx + 2) ^ kMax +
          C_b * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx + 2) ^ kMax := by ring
      omega
    have hmul_N : N (x, st) * (C_b * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) * (D_unit ctx B + Wx + 2) ^ kMax +
          4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax + 6) +
          4 ^ k_c * (D_unit ctx B + Wx + 2) ^ kMax + 4 ≤
        (N (x, st) + 1) * ((10 * 4 ^ k_c + C_b + 20) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) *
          (D_unit ctx B + Wx + 2) ^ kMax) := by
      have h1 := Nat.mul_le_mul_left (N (x, st)) hstep_le
      have h2 : (N (x, st) + 1) * ((10 * 4 ^ k_c + C_b + 20) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) *
          (D_unit ctx B + Wx + 2) ^ kMax) =
          N (x, st) * ((10 * 4 ^ k_c + C_b + 20) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) *
          (D_unit ctx B + Wx + 2) ^ kMax) +
          (10 * 4 ^ k_c + C_b + 20) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) *
          (D_unit ctx B + Wx + 2) ^ kMax := by ring
      omega
    have hN1 : N (x, st) + 1 ≤ D_unit ctx B + Wx + 2 := by omega
    calc _ ≤ (D_unit ctx B + Wx + 2) * ((10 * 4 ^ k_c + C_b + 20) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) *
            (D_unit ctx B + Wx + 2) ^ kMax) := hmul_N.trans (Nat.mul_le_mul_right _ hN1)
      _ = (10 * 4 ^ k_c + C_b + 20) * ((Mlen + L + 1) * (L + 1) ^ 2 + (L + 1) ^ 4) *
            (D_unit ctx B + Wx + 2) ^ (kMax + 1) := by rw [pow_succ]; ring
  · dsimp only [W_big]
    have hpow_inc : (D_unit ctx B + Wx + 2) ^ kMax ≤ (D_unit ctx B + Wx + 2) ^ (kMax + 1) :=
      Nat.pow_le_pow_right hbase_pos (Nat.le_succ kMax)
    have h4 : 4 ≤ 4 * (D_unit ctx B + Wx + 2) ^ (kMax + 1) := by
      have : 1 ≤ (D_unit ctx B + Wx + 2) ^ (kMax + 1) := Nat.one_le_pow _ _ hbase_pos; omega
    have h1 := Nat.mul_le_mul_left (10 * 4 ^ k_c + C_b + 16) hpow_inc
    have heq : (10 * 4 ^ k_c + C_b + 20) * (D_unit ctx B + Wx + 2) ^ (kMax + 1) =
        (10 * 4 ^ k_c + C_b + 16) * (D_unit ctx B + Wx + 2) ^ (kMax + 1) +
        4 * (D_unit ctx B + Wx + 2) ^ (kMax + 1) := by ring
    omega

/-! ### `branchWorkSlots` Flat Memory Layout -/

def bwTS : ℕ := 0
def bwWeight : ℕ := 1
def bwD0Pow : ℕ := 2
def bwRevG : ℕ := 3
def bwRevLam : ℕ := 4
def bwSt : ℕ := 5
def bwGamma : ℕ := 6
def bwRHom : ℕ := 7
def bwPa : ℕ := 8
def bwPr : ℕ := 9
def bwPs : ℕ := 10
def bwU (i : ℕ) : ℕ := 11 + i
def bwUInv (s i : ℕ) : ℕ := 11 + s + i
def bwRevU (s i : ℕ) : ℕ := 11 + 2 * s + i
def bwRevAx (s i : ℕ) : ℕ := 11 + 3 * s + i
def bwRevAy (s i j : ℕ) : ℕ := 11 + 4 * s + i * s + j

def branchWorkSlots (s : ℕ) : ℕ := 11 + 4 * s + s * s

theorem branchWorkSlots_le_seriesNumSlots (s : ℕ) (hs : 0 < s) :
    branchWorkSlots s ≤ seriesNumSlots (s - 1) 0 := by
  unfold branchWorkSlots seriesNumSlots seriesOffDP seriesOffRow seriesOffAxis
  rcases s with _ | m
  · omega
  · simp only [Nat.add_sub_cancel]
    nlinarith

/-- Evaluate series slot `slot` of `mem` as a `TruncSeries (AdjoinRoot (ctxPoly ctx.1 ctx.2)) K`. -/
noncomputable def memSeriesTrunc (ctx : RingCtx) (K slot : ℕ) (mem : List RingElem) :
    TruncSeries (AdjoinRoot (ctxPoly ctx.1 ctx.2)) K :=
  fun j => evalElem (ctxPoly ctx.1 ctx.2) (mem.getD (slot * (K + 1) + j.val) (rZero ctx.2.length))

/-- Helper: store AoS column `col` into `mem` slot `slotFn x`. -/
def storeColToMemFn {α : Type} (col : ℕ) (slotFn : α → ℕ) : α × MemState → α × MemState :=
  fun p =>
    let c1 := setIRegCap 6 (fun _ => slotFn p.1) p.2.1
    (p.1, storeSeriesAtFn col 0 (c1, p.2.2.1, p.2.2.2))

/-- Helper: load `mem` slot `slotFn x` into AoS column `col`. -/
def loadMemToColFn {α : Type} (col : ℕ) (slotFn : α → ℕ) : α × MemState → α × MemState :=
  fun p =>
    let c1 := setIRegCap 6 (fun _ => slotFn p.1) p.2.1
    (p.1, loadSeriesAtFn col 0 (c1, p.2.2.1, p.2.2.2))

theorem validPres_storeColToMem {α : Type} [Pack α] (col : ℕ) (slotFn : α → ℕ) :
    SmallMemValidPres (storeColToMemFn col slotFn) := fun ctx L B Mlen Wx x st hv hwx => by
  have h1 := memValidPres_setIRegCap (r := 6) (by decide) (by decide) (by decide) (fun _ => slotFn x)
    ctx L B Mlen st hv
  exact ⟨memValidPres_storeSeriesAt col 0 ctx L B Mlen _ h1, hwx⟩

theorem validPres_loadMemToCol {α : Type} [Pack α] (col : ℕ) (slotFn : α → ℕ) :
    SmallMemValidPres (loadMemToColFn col slotFn) := fun ctx L B Mlen Wx x st hv hwx => by
  have h1 := memValidPres_setIRegCap (r := 6) (by decide) (by decide) (by decide) (fun _ => slotFn x)
    ctx L B Mlen st hv
  exact ⟨memValidPres_loadSeriesAt col 0 ctx L B Mlen _ h1, hwx⟩

theorem realizes_storeColToMem {α : Type} [Pack α] (col : ℕ) {slotFn : α → ℕ}
    (hslot : P (fun x : α => encode x) slotFn) :
    SmallMemRealizes (storeColToMemFn col slotFn) := by
  have hpt : SmallMemRealizes (fun p : α × MemState =>
      (p.1, (setIRegCap 6 (fun _ => slotFn p.1) p.2.1, p.2.2.1, p.2.2.2))) :=
    SmallMemRealizes.ofPT ((P.input _).fst.pair
      (P_setIReg (P.input _).snd 6 (P_nmin (hslot.pull (P.input _).fst) (P_ctrlMemCap (P.input _).snd))))
  have hp1 : SmallMemValidPres (fun p : α × MemState =>
      (p.1, (setIRegCap 6 (fun _ => slotFn p.1) p.2.1, p.2.2.1, p.2.2.2))) :=
    fun ctx L B Mlen Wx x st hv hwx =>
      ⟨memValidPres_setIRegCap (r := 6) (by decide) (by decide) (by decide) (fun _ => slotFn x) ctx L B Mlen st hv, hwx⟩
  exact hpt.seq hp1 (SmallMemRealizes.ofMem (memRealizes_storeSeriesAt col 0))

theorem realizes_loadMemToCol {α : Type} [Pack α] (col : ℕ) {slotFn : α → ℕ}
    (hslot : P (fun x : α => encode x) slotFn) :
    SmallMemRealizes (loadMemToColFn col slotFn) := by
  have hpt : SmallMemRealizes (fun p : α × MemState =>
      (p.1, (setIRegCap 6 (fun _ => slotFn p.1) p.2.1, p.2.2.1, p.2.2.2))) :=
    SmallMemRealizes.ofPT ((P.input _).fst.pair
      (P_setIReg (P.input _).snd 6 (P_nmin (hslot.pull (P.input _).fst) (P_ctrlMemCap (P.input _).snd))))
  have hp1 : SmallMemValidPres (fun p : α × MemState =>
      (p.1, (setIRegCap 6 (fun _ => slotFn p.1) p.2.1, p.2.2.1, p.2.2.2))) :=
    fun ctx L B Mlen Wx x st hv hwx =>
      ⟨memValidPres_setIRegCap (r := 6) (by decide) (by decide) (by decide) (fun _ => slotFn x) ctx L B Mlen st hv, hwx⟩
  exact hpt.seq hp1 (SmallMemRealizes.ofMem (memRealizes_loadSeriesAt col 0))

theorem storeColToMemFn_spec {α : Type} {col : ℕ} {slotFn : α → ℕ} {ctx : RingCtx}
    {K B Mlen : ℕ} {x : α} {st : MemState}
    (hv : ValidMemState ctx (K + 1) B Mlen st)
    (hbound : (slotFn x + 1) * (K + 1) ≤ Mlen)
    (hcap : (slotFn x + 1) * (K + 1) ≤ ctrlMemCap st.1) :
    let res := storeColToMemFn col slotFn (x, st)
    res.1 = x ∧
    ValidMemState ctx (K + 1) B Mlen res.2 ∧
    res.2.2.1 = st.2.1 ∧
    memSeriesTrunc ctx K (slotFn x) res.2.2.2 = evalColSeries (ctxPoly ctx.1 ctx.2) ctx col K st.2.1 ∧
    (∀ sl, sl ≠ slotFn x → (sl + 1) * (K + 1) ≤ Mlen →
      memSeriesTrunc ctx K sl res.2.2.2 = memSeriesTrunc ctx K sl st.2.2) := by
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
  obtain ⟨hv2, hrs2, _, hwr, hpres⟩ :=
    storeSeriesAtFn_spec (col := col) (off := 0) h1 (by rw [h6, add_zero]; exact hbound)
      (by rw [h6, add_zero, hcap1]; exact hcap)
  refine ⟨rfl, hv2, hrs2, ?_, ?_⟩
  · funext ⟨j, hj⟩
    simp only [storeColToMemFn, memSeriesTrunc, evalColSeries]
    rw [show slotFn x * (K + 1) + j = (getIReg (setIRegCap 6 (fun _ => slotFn x) st.1) 6 + 0) * (K + 1) + j by rw [h6, add_zero]]
    exact congrArg (evalElem (ctxPoly ctx.1 ctx.2)) (hwr j hj)
  · intro sl hsl hsl_b
    funext ⟨j, hj⟩
    simp only [storeColToMemFn, memSeriesTrunc]
    have hidx_lt : sl * (K + 1) + j < Mlen := by
      have : sl * (K + 1) + j < (sl + 1) * (K + 1) := by nlinarith
      omega
    have hdisj : sl * (K + 1) + j < (getIReg (setIRegCap 6 (fun _ => slotFn x) st.1) 6 + 0) * (K + 1) ∨
        (getIReg (setIRegCap 6 (fun _ => slotFn x) st.1) 6 + 0 + 1) * (K + 1) ≤ sl * (K + 1) + j := by
      rw [h6, add_zero]
      rcases lt_or_gt_of_ne hsl with hlt | hgt
      · left; have : sl + 1 ≤ slotFn x := hlt; nlinarith
      · right; have : slotFn x + 1 ≤ sl := hgt; nlinarith
    exact congrArg (evalElem (ctxPoly ctx.1 ctx.2)) (hpres _ hidx_lt hdisj)

theorem loadMemToColFn_spec {α : Type} {col : ℕ} {slotFn : α → ℕ} {ctx : RingCtx}
    {K B Mlen : ℕ} {x : α} {st : MemState}
    (hv : ValidMemState ctx (K + 1) B Mlen st) (hcol : col < numSlots)
    (hbound : (slotFn x + 1) * (K + 1) ≤ Mlen)
    (hcap : (slotFn x + 1) * (K + 1) ≤ ctrlMemCap st.1) :
    let res := loadMemToColFn col slotFn (x, st)
    res.1 = x ∧
    ValidMemState ctx (K + 1) B Mlen res.2 ∧
    res.2.2.2 = st.2.2 ∧
    evalColSeries (ctxPoly ctx.1 ctx.2) ctx col K res.2.2.1 = memSeriesTrunc ctx K (slotFn x) st.2.2 ∧
    (∀ s < numSlots, s ≠ col →
      evalColSeries (ctxPoly ctx.1 ctx.2) ctx s K res.2.2.1 = evalColSeries (ctxPoly ctx.1 ctx.2) ctx s K st.2.1) := by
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
  obtain ⟨hv2, hmem2, _, hrd, hother⟩ :=
    loadSeriesAtFn_spec (col := col) (off := 0) h1 hcol (by rw [h6, add_zero]; exact hbound)
      (by rw [h6, add_zero, hcap1]; exact hcap)
  refine ⟨rfl, hv2, hmem2, ?_, ?_⟩
  · funext ⟨j, hj⟩
    simp only [loadMemToColFn, evalColSeries, memSeriesTrunc]
    rw [show slotFn x * (K + 1) + j = (getIReg (setIRegCap 6 (fun _ => slotFn x) st.1) 6 + 0) * (K + 1) + j by rw [h6, add_zero]]
    exact congrArg (evalElem (ctxPoly ctx.1 ctx.2)) (hrd j hj)
  · intro s hs hne
    funext ⟨j, hj⟩
    simp only [loadMemToColFn, evalColSeries]
    exact congrArg (evalElem (ctxPoly ctx.1 ctx.2)) (hother s hs hne j hj)

end SmallMemCombinators

/-! ## Section 2: `makeLinearFn` & `jacobiTruncFn` (`lambdaSeries t`) -/

section LinearAndJacobi

/-- Control update setting `sreg 0 := rSub M (sreg c1Reg) (sreg c0Reg)` and `ireg 2 := min 1 (ireg 4)`. -/
def makeLinearCtrlFn (c0Reg c1Reg : ℕ) (c : Ctrl) : Ctrl :=
  let M := modSafe c.1.1
  let c' := setSReg c 0 (rSub M (getSReg c c1Reg) (getSReg c c0Reg))
  setIReg c' 2 (min 1 (getIReg c 4))

/-- Construct `C c0 + C (c1 - c0) * X` in `slot[dst]` from `c0 = sreg[c0Reg]`, `c1 = sreg[c1Reg]`. -/
def makeLinearFn (dst c0Reg c1Reg : ℕ) : Ctrl × List Row → Ctrl × List Row :=
  (runScanFn 11 dst 2 0) ∘
  (fun st => (makeLinearCtrlFn c0Reg c1Reg st.1, st.2)) ∘
  (runScanFn 2 dst c0Reg 0)

private lemma validPres_makeLinearCtrl (c0Reg c1Reg : ℕ) :
    ValidPres (fun st => (makeLinearCtrlFn c0Reg c1Reg st.1, st.2)) := fun ctx L B c rs hv => by
  have hM := hv.1.2.1.1
  have hMs : modSafe c.1.1 = ctx.1 := by rw [hv.1.1, modSafe_eq hM]
  have h4 : getIReg c 4 = L := hv.1.2.2.2.2.2.1
  have hsub : ValidElem ctx (rSub (modSafe c.1.1) (getSReg c c1Reg) (getSReg c c0Reg)) := by
    rw [hMs]; exact rSub_valid hM (getSReg_valid hv.1 c1Reg).1
  have hvc1 := validCtrl_setSReg (k := 0) hv.1 hsub
  exact ⟨validCtrl_setIReg hvc1 (by decide) (by rw [h4]; exact (Nat.min_le_right 1 L).trans hv.1.2.2.1), hv.2⟩

theorem validPres_makeLinear (dst c0Reg c1Reg : ℕ) : ValidPres (makeLinearFn dst c0Reg c1Reg) :=
  (ValidPres.runScan 11 dst 2 0).compR ((validPres_makeLinearCtrl c0Reg c1Reg).compR (ValidPres.runScan 2 dst c0Reg 0))

theorem realizes_makeLinear (dst c0Reg c1Reg : ℕ) : Realizes (makeLinearFn dst c0Reg c1Reg) 1 := by
  have hctrl_r : Realizes (fun st => (makeLinearCtrlFn c0Reg c1Reg st.1, st.2)) 0 :=
    Realizes.of_ctrl (P_setIReg
      (P_setSReg P_self 0 (PTKit.P.rSub (P_modSafe (P_self (A := Ctrl)).fst.fst)
        (P_getSReg P_self c1Reg) (P_getSReg P_self c0Reg)))
      2 (P_nmin (P.const _ 1) (P_getIReg P_self 4)))
  exact Realizes.compR (Realizes.runScan 11 dst 2 0)
    (Realizes.compR hctrl_r (Realizes.runScan 2 dst c0Reg 0) (ValidPres.runScan 2 dst c0Reg 0) le_rfl (by decide))
    ((validPres_makeLinearCtrl c0Reg c1Reg).compR (ValidPres.runScan 2 dst c0Reg 0)) le_rfl le_rfl

theorem makeLinearFn_agrees {dst c0Reg c1Reg K B : ℕ} {ctx : RingCtx} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs) (hdst : dst < numSlots) (hK : 0 < K) :
    let fLift := ctxPoly ctx.1 ctx.2
    let res := makeLinearFn dst c0Reg c1Reg (c, rs)
    ValidState ctx (K + 1) B res.1 res.2 ∧
    evalColSeries fLift ctx dst K res.2 =
      truncSeries K (PowerSeries.C (evalElem fLift (getSReg c c0Reg)) +
        PowerSeries.C (evalElem fLift (getSReg c c1Reg) - evalElem fLift (getSReg c c0Reg)) * PowerSeries.X) ∧
    (∀ s < numSlots, s ≠ dst → evalColSeries fLift ctx s K res.2 = evalColSeries fLift ctx s K rs) := by
  intro fLift res
  rcases hs1 : runScanFn 2 dst c0Reg 0 (c, rs) with ⟨c1, rs1⟩
  obtain ⟨hv1, _, hsr1, hne1⟩ := step_runScan_pure hv hs1 (by omega) (by omega)
  have hc0_col : evalColSeries fLift ctx dst K rs1 = seriesConst (evalElem fLift (getSReg c c0Reg)) := by
    have h := evalColSeries_runScan_constSReg hv (a := dst) (b := c0Reg) (c := 0) hdst
    rwa [hs1] at h
  set c2 := makeLinearCtrlFn c0Reg c1Reg c1
  have hv2 : ValidState ctx (K + 1) B c2 rs1 := validPres_makeLinearCtrl c0Reg c1Reg ctx (K + 1) B c1 rs1 hv1
  have h4_1 : getIReg c1 4 = K + 1 := hv1.1.2.2.2.2.2.1
  have h2_ir2 : getIReg c2 2 = 1 := by
    dsimp only [c2, makeLinearCtrlFn]
    rw [getIReg_set_eq (by simp [setSReg, hv1.1.2.2.2.1]) (by unfold numIRegs; omega), h4_1]
    exact Nat.min_eq_left (by omega)
  have h2_sr0 : evalElem fLift (getSReg c2 0) =
      evalElem fLift (getSReg c c1Reg) - evalElem fLift (getSReg c c0Reg) := by
    dsimp only [c2, makeLinearCtrlFn]
    have hs0 : getSReg (setIReg (setSReg c1 0 (rSub (modSafe c1.1.1) (getSReg c1 c1Reg) (getSReg c1 c0Reg))) 2
        (min 1 (getIReg c1 4))) 0 =
        rSub (modSafe c1.1.1) (getSReg c1 c1Reg) (getSReg c1 c0Reg) := by
      change getSReg (setSReg c1 0 _) 0 = _
      exact getSReg_set_eq hv1.1.2.2.2.2.2.2.1 (by unfold numSRegs; omega)
    have hlen_eq : (getSReg c1 c1Reg).length = (getSReg c1 c0Reg).length := by
      rw [(getSReg_valid hv1.1 c1Reg).1, (getSReg_valid hv1.1 c0Reg).1]
    rw [hs0, hv1.1.1, modSafe_eq hv.1.2.1.1, evalElem_rSub hv.1.2.1.1 fLift hlen_eq, hsr1, hsr1]
  rcases hs3 : runScanFn 11 dst 2 0 (c2, rs1) with ⟨c3, rs3⟩
  obtain ⟨hv3, _, _, hne3⟩ := step_runScan_pure hv2 hs3 (by omega) (by omega)
  have hres_eq : res = (c3, rs3) := by
    change makeLinearFn dst c0Reg c1Reg (c, rs) = (c3, rs3)
    unfold makeLinearFn; dsimp only [Function.comp_apply]; rw [hs1, hs3]
  rw [hres_eq]
  refine ⟨hv3, ?_, fun s hs hne => by rw [hne3 s hs hne, hne1 s hs hne]⟩
  funext ⟨j, hj⟩
  simp only [evalColSeries, truncSeries]
  have hwr := runScanFn_readEntry_writeAt hv2 (a := dst) (b := 2) (c := 0) (j := j) hj hdst
    (by unfold numIRegs; omega) (by decide)
  rw [hs3] at hwr
  rw [hwr, h2_ir2, map_add, PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  rcases j with _ | _ | j'
  · simp only [Nat.zero_ne_one, ↓reduceIte, mul_zero, add_zero]
    have := congrFun hc0_col ⟨0, hj⟩
    simpa [evalColSeries, seriesConst] using this
  · simp only [↓reduceIte, Nat.one_ne_zero, zero_add, h2_sr0, mul_one]
  · simp only [Nat.succ_ne_zero, show j' + 2 ≠ 1 by omega, ↓reduceIte, mul_zero, add_zero]
    have h0 := congrFun hc0_col ⟨j' + 2, hj⟩
    simpa [evalColSeries, seriesConst, PowerSeries.coeff_C] using h0

/-- Control step for `jacobiTruncFn`: `sreg 4 := -sreg 4`, `sreg 5 := sreg 5 + 1 + 1`, `sreg 6 := sreg 4 * sreg 5`. -/
def jacobiCtrlStepFn (c : Ctrl) : Ctrl :=
  let M := modSafe c.1.1
  let one := rOne M c.1.2.length
  let sgn' := rNeg M (getSReg c 4)
  let twoJ1' := rAdd M (rAdd M (getSReg c 5) one) one
  let coeff' := rMulSafe M c.1.2 sgn' twoJ1'
  setSReg (setSReg (setSReg c 4 sgn') 5 twoJ1') 6 coeff'

/-- Control init for `jacobiTruncFn`: `sreg 4 := 1`, `sreg 5 := 1`. -/
def jacobiCtrlInitFn (c : Ctrl) : Ctrl :=
  let M := modSafe c.1.1
  let one := rOne M c.1.2.length
  setSReg (setSReg c 4 one) 5 one

/-- One step (`j = 1 .. K`) of `jacobiTruncFn`. -/
def jacobiStepFn (dst tSlot : ℕ) : Ctrl × List Row → Ctrl × List Row :=
  (runScanFn 6 dst 6 11) ∘
  (fun st => (jacobiCtrlStepFn st.1, st.2)) ∘
  (runScanFn 1 11 12 0) ∘
  (seriesMulFn 12 11 10 15) ∘
  (runScanFn 1 10 12 0) ∘
  (seriesMulFn 12 10 tSlot 15)

/-- Compute `truncSeries K (ECIdentity.TateAddition.lambdaSeries t)` into `slot[dst]` from `slot[tSlot]`
(`dst < 10, tSlot < 10, dst ≠ tSlot`). -/
def jacobiTruncFn (dst tSlot : ℕ) : Ctrl × List Row → Ctrl × List Row :=
  (forReg1UpFn 3 (jacobiStepFn dst tSlot)) ∘
  (fun st => (jacobiCtrlInitFn st.1, st.2)) ∘
  (runScanFn 18 11 1 0) ∘
  (runScanFn 18 10 1 0) ∘
  (runScanFn 18 dst 1 0)

private lemma validPres_jacobiCtrlInit : ValidPres (fun st => (jacobiCtrlInitFn st.1, st.2)) :=
  fun ctx L B c rs hv => by
    have hM := hv.1.2.1.1; have hMs : modSafe c.1.1 = ctx.1 := by rw [hv.1.1, modSafe_eq hM]
    have ho : ValidElem ctx (rOne (modSafe c.1.1) c.1.2.length) := by rw [hMs, hv.1.1]; exact rOne_valid hM
    exact ⟨validCtrl_setSReg (k := 5) (validCtrl_setSReg (k := 4) hv.1 ho) ho, hv.2⟩

private lemma validPres_jacobiCtrlStep : ValidPres (fun st => (jacobiCtrlStepFn st.1, st.2)) :=
  fun ctx L B c rs hv => by
    have hM := hv.1.2.1.1; have hMs : modSafe c.1.1 = ctx.1 := by rw [hv.1.1, modSafe_eq hM]
    have h4 : ValidElem ctx (rNeg (modSafe c.1.1) (getSReg c 4)) := by
      rw [hMs]; exact rNeg_valid hM (getSReg_valid hv.1 4).1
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
    exact ⟨validCtrl_setSReg (k := 6) (validCtrl_setSReg (k := 5) (validCtrl_setSReg (k := 4) hv.1 h4) h5) h6, hv.2⟩

theorem validPres_jacobiTrunc (dst tSlot : ℕ) : ValidPres (jacobiTruncFn dst tSlot) :=
  (ValidPres.forReg1Up (by decide)
    ((ValidPres.runScan 6 dst 6 11).compR (validPres_jacobiCtrlStep.compR
      ((ValidPres.runScan 1 11 12 0).compR ((validPres_seriesMul 12 11 10 15).compR
        ((ValidPres.runScan 1 10 12 0).compR (validPres_seriesMul 12 10 tSlot 15))))))).compR
    (validPres_jacobiCtrlInit.compR ((ValidPres.runScan 18 11 1 0).compR
      ((ValidPres.runScan 18 10 1 0).compR (ValidPres.runScan 18 dst 1 0))))

theorem realizes_jacobiTrunc (dst tSlot : ℕ) : Realizes (jacobiTruncFn dst tSlot) 3 := by
  have hci_r : Realizes (fun st => (jacobiCtrlInitFn st.1, st.2)) 0 := by
    refine Realizes.of_ctrl ?_
    have hM := P_modSafe (P_self (A := Ctrl)).fst.fst
    have hrem := (P_self (A := Ctrl)).fst.snd
    have hone := P_rOne hM hrem.length hrem.length_small
    exact P_setSReg (P_setSReg P_self 4 hone) 5 hone
  have hcs_r : Realizes (fun st => (jacobiCtrlStepFn st.1, st.2)) 0 := by
    refine Realizes.of_ctrl ?_
    have hM := P_modSafe (P_self (A := Ctrl)).fst.fst
    have hrem := (P_self (A := Ctrl)).fst.snd
    have hone := P_rOne hM hrem.length hrem.length_small
    have hsgn := P_rNeg hM (P_getSReg P_self 4)
    have ht := PTKit.P.rAdd hM (PTKit.P.rAdd hM (P_getSReg P_self 5) hone) hone
    have hco := P_rMulSafe hM hrem hsgn ht
    exact P_setSReg (P_setSReg (P_setSReg P_self 4 hsgn) 5 ht) 6 hco
  have hp1 := validPres_seriesMul 12 10 tSlot 15
  have hp2 := (ValidPres.runScan 1 10 12 0).compR hp1
  have hp3 := (validPres_seriesMul 12 11 10 15).compR hp2
  have hp4 := (ValidPres.runScan 1 11 12 0).compR hp3
  have hp5 := validPres_jacobiCtrlStep.compR hp4
  have hst_p : ValidPres (jacobiStepFn dst tSlot) := (ValidPres.runScan 6 dst 6 11).compR hp5
  have hst_r : Realizes (jacobiStepFn dst tSlot) 2 := by
    have h1 : Realizes ((runScanFn 1 10 12 0) ∘ (seriesMulFn 12 10 tSlot 15)) 2 :=
      Realizes.compR (Realizes.runScan 1 10 12 0) (realizes_seriesMul 12 10 tSlot 15) hp1 le_rfl (by decide)
    have h2 : Realizes ((seriesMulFn 12 11 10 15) ∘ (runScanFn 1 10 12 0) ∘ (seriesMulFn 12 10 tSlot 15)) 2 :=
      Realizes.compR (realizes_seriesMul 12 11 10 15) h1 hp2 le_rfl le_rfl
    have h3 : Realizes ((runScanFn 1 11 12 0) ∘ (seriesMulFn 12 11 10 15) ∘ (runScanFn 1 10 12 0) ∘ (seriesMulFn 12 10 tSlot 15)) 2 :=
      Realizes.compR (Realizes.runScan 1 11 12 0) h2 hp3 le_rfl (by decide)
    have h4 : Realizes ((fun st => (jacobiCtrlStepFn st.1, st.2)) ∘ (runScanFn 1 11 12 0) ∘ (seriesMulFn 12 11 10 15) ∘ (runScanFn 1 10 12 0) ∘ (seriesMulFn 12 10 tSlot 15)) 2 :=
      Realizes.compR hcs_r h3 hp4 le_rfl (by decide)
    exact Realizes.compR (Realizes.runScan 6 dst 6 11) h4 hp5 le_rfl (by decide)
  have hkeep : ∀ ctx L B c rs, ValidState ctx L B c rs →
      getIReg (jacobiStepFn dst tSlot (c, rs)).1 3 = getIReg c 3 := by
    intro ctx L B
    have hsc : ∀ op a b d, ∀ c0 rs0, ValidState ctx L B c0 rs0 →
        getIReg (runScanFn op a b d (c0, rs0)).1 3 = getIReg c0 3 :=
      fun op a b d _ _ h0 => runScanFn_getIReg_ne op a b d h0 (by unfold numIRegs; omega) (by decide)
    have hmul : ∀ d a b s, ∀ c0 rs0, ValidState ctx L B c0 rs0 →
        getIReg (seriesMulFn d a b s (c0, rs0)).1 3 = getIReg c0 3 :=
      fun _ _ _ _ _ _ h0 => seriesMulFn_getIReg_ne h0 (by unfold numIRegs; omega) (by decide) (by decide)
    exact keep_ireg_comp hp5 (hsc _ _ _ _)
      (keep_ireg_comp hp4 (fun _ _ _ => rfl)
        (keep_ireg_comp hp3 (hsc _ _ _ _)
          (keep_ireg_comp hp2 (hmul _ _ _ _)
            (keep_ireg_comp hp1 (hsc _ _ _ _) (hmul _ _ _ _)))))
  have hloop_r := Realizes.forReg1Up (by unfold numIRegs; omega) (by decide) hst_r hst_p hkeep
  have hi1 : Realizes ((runScanFn 18 10 1 0) ∘ (runScanFn 18 dst 1 0)) 1 :=
    Realizes.compR (Realizes.runScan 18 10 1 0) (Realizes.runScan 18 dst 1 0)
      (ValidPres.runScan 18 dst 1 0) le_rfl le_rfl
  have hi2 : Realizes ((runScanFn 18 11 1 0) ∘ (runScanFn 18 10 1 0) ∘ (runScanFn 18 dst 1 0)) 1 :=
    Realizes.compR (Realizes.runScan 18 11 1 0) hi1
      ((ValidPres.runScan 18 10 1 0).compR (ValidPres.runScan 18 dst 1 0)) le_rfl le_rfl
  have hi3 : Realizes ((fun st => (jacobiCtrlInitFn st.1, st.2)) ∘ (runScanFn 18 11 1 0) ∘ (runScanFn 18 10 1 0) ∘ (runScanFn 18 dst 1 0)) 1 :=
    Realizes.compR hci_r hi2
      ((ValidPres.runScan 18 11 1 0).compR ((ValidPres.runScan 18 10 1 0).compR (ValidPres.runScan 18 dst 1 0)))
      le_rfl (by decide)
  exact Realizes.compR hloop_r hi3
    (validPres_jacobiCtrlInit.compR ((ValidPres.runScan 18 11 1 0).compR
      ((ValidPres.runScan 18 10 1 0).compR (ValidPres.runScan 18 dst 1 0)))) (by decide) le_rfl

theorem jacobiTruncFn_agrees {dst tSlot K B : ℕ} {ctx : RingCtx} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs) (hm : 0 < ctx.2.length)
    (hdst : dst < 10) (ht : tSlot < 10) (hne : dst ≠ tSlot)
    {T : PowerSeries (AdjoinRoot (ctxPoly ctx.1 ctx.2))}
    (hT0 : PowerSeries.constantCoeff T = 0)
    (ht_col : evalColSeries (ctxPoly ctx.1 ctx.2) ctx tSlot K rs = truncSeries K T) :
    let fLift := ctxPoly ctx.1 ctx.2
    let res := jacobiTruncFn dst tSlot (c, rs)
    ValidState ctx (K + 1) B res.1 res.2 ∧
    evalColSeries fLift ctx dst K res.2 = truncSeries K (ECIdentity.TateAddition.lambdaSeries T) ∧
    (∀ s < 10, s ≠ dst → evalColSeries fLift ctx s K res.2 = evalColSeries fLift ctx s K rs) := by
  unfold jacobiTruncFn forReg1UpFn
  dsimp only [Function.comp_apply]
  rcases hs0 : runScanFn 18 dst 1 0 (c, rs) with ⟨c0, rs0⟩
  rcases hs1 : runScanFn 18 10 1 0 (c0, rs0) with ⟨c1, rs1⟩
  rcases hs2 : runScanFn 18 11 1 0 (c1, rs1) with ⟨c2, rs2⟩
  obtain ⟨hv0, _, _, hne0⟩ := step_runScan_pure hv hs0 (by omega) (by omega)
  obtain ⟨hv1, _, _, hne1⟩ := step_runScan_pure hv0 hs1 (by omega) (by omega)
  obtain ⟨hv2, _, _, hne2⟩ := step_runScan_pure hv1 hs2 (by omega) (by omega)
  have hdst0 : evalColSeries (ctxPoly ctx.1 ctx.2) ctx dst K rs2 = truncSeries K 1 := by
    have h := evalColSeries_runScan_constNat hv (a := dst) (b := 1) (c := 0) (by unfold numSlots; omega) hm
    rw [hs0] at h
    rw [hne2 dst (by unfold numSlots; omega) (by omega), hne1 dst (by unfold numSlots; omega) (by omega), h, truncSeries_one]
    simp [seriesOne]
  have h10_0 : evalColSeries (ctxPoly ctx.1 ctx.2) ctx 10 K rs2 = truncSeries K 1 := by
    have h := evalColSeries_runScan_constNat hv0 (a := 10) (b := 1) (c := 0) (by unfold numSlots; omega) hm
    rw [hs1] at h
    rw [hne2 10 (by unfold numSlots; omega) (by decide), h, truncSeries_one]; simp [seriesOne]
  have h11_0 : evalColSeries (ctxPoly ctx.1 ctx.2) ctx 11 K rs2 = truncSeries K 1 := by
    have h := evalColSeries_runScan_constNat hv1 (a := 11) (b := 1) (c := 0) (by unfold numSlots; omega) hm
    rw [hs2] at h; rw [h, truncSeries_one]; simp [seriesOne]
  set c3 := jacobiCtrlInitFn c2
  have hv3 : ValidState ctx (K + 1) B c3 rs2 := validPres_jacobiCtrlInit ctx (K + 1) B c2 rs2 hv2
  have hL4 : getIReg c3 4 = K + 1 := hv3.1.2.2.2.2.2.1
  have h3_s4 : evalElem (ctxPoly ctx.1 ctx.2) (getSReg c3 4) = 1 := by
    dsimp only [c3, jacobiCtrlInitFn]
    rw [getSReg_set_ne (by simp [setSReg, hv2.1.2.2.2.2.2.2.1]) (by unfold numSRegs; omega) (by decide),
      getSReg_set_eq hv2.1.2.2.2.2.2.2.1 (by unfold numSRegs; omega),
      hv2.1.1, modSafe_eq hv.1.2.1.1, evalElem_rOne (ctxPoly ctx.1 ctx.2) hm]
  have h3_s5 : evalElem (ctxPoly ctx.1 ctx.2) (getSReg c3 5) = 1 := by
    dsimp only [c3, jacobiCtrlInitFn]
    rw [getSReg_set_eq (by simp [setSReg, hv2.1.2.2.2.2.2.2.1]) (by unfold numSRegs; omega),
      hv2.1.1, modSafe_eq hv.1.2.1.1, evalElem_rOne (ctxPoly ctx.1 ctx.2) hm]
  set step : Ctrl × List Row → Ctrl × List Row := fun s =>
    let s' := jacobiStepFn dst tSlot s; (incIRegFn 3 s'.1, s'.2)
  have hinv : ∀ n ≤ K,
      let st := step^[n] (oneIRegFn 3 c3, rs2)
      ValidState ctx (K + 1) B st.1 st.2 ∧
      evalElem (ctxPoly ctx.1 ctx.2) (getSReg st.1 4) = (-1 : AdjoinRoot (ctxPoly ctx.1 ctx.2)) ^ n ∧
      evalElem (ctxPoly ctx.1 ctx.2) (getSReg st.1 5) = (2 * (n : AdjoinRoot (ctxPoly ctx.1 ctx.2)) + 1) ∧
      evalColSeries (ctxPoly ctx.1 ctx.2) ctx 10 K st.2 = truncSeries K (T ^ n) ∧
      evalColSeries (ctxPoly ctx.1 ctx.2) ctx 11 K st.2 = truncSeries K (T ^ (n * (n + 1) / 2)) ∧
      evalColSeries (ctxPoly ctx.1 ctx.2) ctx dst K st.2 = truncSeries K (ECIdentity.Boxes.jacobi n T) ∧
      (∀ s < 10, s ≠ dst → evalColSeries (ctxPoly ctx.1 ctx.2) ctx s K st.2 =
        evalColSeries (ctxPoly ctx.1 ctx.2) ctx s K rs) := by
    intro n hn
    induction n with
    | zero =>
      dsimp only [Function.iterate_zero_apply]
      refine ⟨⟨validCtrl_oneIRegFn hv3.1 (by decide), hv3.2⟩,
        by simpa [oneIRegFn, getSReg, setIReg] using h3_s4,
        by simpa [oneIRegFn, getSReg, setIReg] using h3_s5,
        by simpa using h10_0, by simpa using h11_0,
        by simpa [ECIdentity.Boxes.jacobi, ECIdentity.Boxes.A, ECIdentity.Boxes.tri] using hdst0,
        fun s hs hsd => by
          rw [hne2 s (by unfold numSlots; omega) (by omega),
            hne1 s (by unfold numSlots; omega) (by omega),
            hne0 s (by unfold numSlots; omega) hsd]⟩
    | succ n ih =>
      obtain ⟨hvn, hs4n, hs5n, h10n, h11n, hdstn, hfrn⟩ := ih (Nat.le_of_succ_le hn)
      rw [Function.iterate_succ_apply']
      rcases hst_eq : step^[n] (oneIRegFn 3 c3, rs2) with ⟨cn, rsn⟩
      rw [hst_eq] at hvn hs4n hs5n h10n h11n hdstn hfrn
      dsimp only [step, jacobiStepFn, Function.comp_apply]
      rcases ha : seriesMulFn 12 10 tSlot 15 (cn, rsn) with ⟨ca, rsa⟩
      rcases hb : runScanFn 1 10 12 0 (ca, rsa) with ⟨cb, rsb⟩
      rcases hc : seriesMulFn 12 11 10 15 (cb, rsb) with ⟨cc, rsc⟩
      rcases hd : runScanFn 1 11 12 0 (cc, rsc) with ⟨cd, rsd⟩
      set ce := jacobiCtrlStepFn cd
      rcases hf : runScanFn 6 dst 6 11 (ce, rsd) with ⟨cf, rsf⟩
      obtain ⟨hva, _, hsra, hvala, hnea⟩ := step_seriesMul hvn ha
        (by unfold numSlots; omega) (by unfold numSlots; omega) (by unfold numSlots; omega) (by unfold numSlots; omega)
        (by decide) (by omega) (by decide) (by decide) (by omega)
      obtain ⟨hvb, _, hsrb, hneb⟩ := step_runScan_pure hva hb (by omega) (by omega)
      obtain ⟨hvc, _, hsrc, hvalc, hnec⟩ := step_seriesMul hvb hc
        (by unfold numSlots; omega) (by unfold numSlots; omega) (by unfold numSlots; omega) (by unfold numSlots; omega)
        (by decide) (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hvd, _, hsrd, hned⟩ := step_runScan_pure hvc hd (by omega) (by omega)
      have hve : ValidState ctx (K + 1) B ce rsd := validPres_jacobiCtrlStep ctx (K + 1) B cd rsd hvd
      obtain ⟨hvf, _, hsrf, hnef⟩ := step_runScan_pure hve hf (by omega) (by omega)
      have h10_b : evalColSeries (ctxPoly ctx.1 ctx.2) ctx 10 K rsb = truncSeries K (T ^ (n + 1)) := by
        have hcp := evalColSeries_runScan_copy hva (a := 10) (b := 12) (c := 0) (by unfold numSlots; omega)
        rw [hb] at hcp
        rw [hcp, hvala, h10n, hfrn tSlot ht hne.symm, ht_col, seriesMul_agrees, pow_succ]
      have htri_nat : n * (n + 1) / 2 + (n + 1) = (n + 1) * (n + 2) / 2 := by
        obtain ⟨m, hm'⟩ := Nat.even_mul_succ_self n |>.two_dvd
        have : (n + 1) * (n + 2) = 2 * (m + (n + 1)) := by linarith
        omega
      have h11_d : evalColSeries (ctxPoly ctx.1 ctx.2) ctx 11 K rsd = truncSeries K (T ^ ((n + 1) * (n + 2) / 2)) := by
        have hcp := evalColSeries_runScan_copy hvc (a := 11) (b := 12) (c := 0) (by unfold numSlots; omega)
        rw [hd] at hcp
        rw [hcp, hvalc, h10_b, hneb 11 (by unfold numSlots; omega) (by decide),
          hnea 11 (by unfold numSlots; omega) (by decide) (by decide), h11n, seriesMul_agrees, ← pow_add, htri_nat]
      have hsr4_d : getSReg cd 4 = getSReg cn 4 := by
        rw [hsrd 4, hsrc 4 (by unfold numSRegs; omega) (by decide) (by decide),
          hsrb 4, hsra 4 (by unfold numSRegs; omega) (by decide) (by decide)]
      have hsr5_d : getSReg cd 5 = getSReg cn 5 := by
        rw [hsrd 5, hsrc 5 (by unfold numSRegs; omega) (by decide) (by decide),
          hsrb 5, hsra 5 (by unfold numSRegs; omega) (by decide) (by decide)]
      have hM := hvd.1.2.1.1; have hMs : modSafe cd.1.1 = ctx.1 := by rw [hvd.1.1, modSafe_eq hM]
      have hslen := hvd.1.2.2.2.2.2.2.1
      have hl5 : (getSReg cd 5).length = (rOne ctx.1 ctx.2.length).length := by
        rw [(getSReg_valid hvd.1 5).1, (rOne_valid hM).1]
      have hl5a : (rAdd ctx.1 (getSReg cd 5) (rOne ctx.1 ctx.2.length)).length = (rOne ctx.1 ctx.2.length).length := by
        rw [(rAdd_valid hM (getSReg_valid hvd.1 5).1).1, (rOne_valid hM).1]
      have he4 : evalElem (ctxPoly ctx.1 ctx.2) (getSReg ce 4) = (-1 : AdjoinRoot (ctxPoly ctx.1 ctx.2)) ^ (n + 1) := by
        dsimp only [ce, jacobiCtrlStepFn]
        rw [getSReg_set_ne (by simp [setSReg, hslen]) (by unfold numSRegs; omega) (by decide),
          getSReg_set_ne (by simp [setSReg, hslen]) (by unfold numSRegs; omega) (by decide),
          getSReg_set_eq hslen (by unfold numSRegs; omega),
          hMs, evalElem_rNeg hM, hsr4_d, hs4n, pow_succ]; ring
      have he5 : evalElem (ctxPoly ctx.1 ctx.2) (getSReg ce 5) =
          2 * ((n + 1 : ℕ) : AdjoinRoot (ctxPoly ctx.1 ctx.2)) + 1 := by
        dsimp only [ce, jacobiCtrlStepFn]
        rw [getSReg_set_ne (by simp [setSReg, hslen]) (by unfold numSRegs; omega) (by decide),
          getSReg_set_eq (by simp [setSReg, hslen]) (by unfold numSRegs; omega),
          hMs, hvd.1.1, evalElem_rAdd (ctxPoly ctx.1 ctx.2) hl5a, evalElem_rAdd (ctxPoly ctx.1 ctx.2) hl5,
          hsr5_d, hs5n, evalElem_rOne (ctxPoly ctx.1 ctx.2) hm]
        push_cast; ring
      have he6 : evalElem (ctxPoly ctx.1 ctx.2) (getSReg ce 6) =
          (-1 : AdjoinRoot (ctxPoly ctx.1 ctx.2)) ^ (n + 1) *
            (2 * ((n + 1 : ℕ) : AdjoinRoot (ctxPoly ctx.1 ctx.2)) + 1) := by
        dsimp only [ce, jacobiCtrlStepFn]
        rw [getSReg_set_eq (by simp [setSReg, hslen]) (by unfold numSRegs; omega),
          hMs, hvd.1.1, evalElem_rMulSafe hM (rAdd_valid hM (rAdd_valid hM (getSReg_valid hvd.1 5).1).1).1,
          evalElem_rNeg hM, evalElem_rAdd (ctxPoly ctx.1 ctx.2) hl5a, evalElem_rAdd (ctxPoly ctx.1 ctx.2) hl5,
          hsr4_d, hsr5_d, hs4n, hs5n, evalElem_rOne (ctxPoly ctx.1 ctx.2) hm, pow_succ]
        push_cast; ring
      have hlo_d : ∀ s < 10, evalColSeries (ctxPoly ctx.1 ctx.2) ctx s K rsd =
          evalColSeries (ctxPoly ctx.1 ctx.2) ctx s K rsn := fun s hs => by
        have hlt : s < numSlots := by unfold numSlots; omega
        rw [hned s hlt (by omega), hnec s hlt (by omega) (by omega),
          hneb s hlt (by omega), hnea s hlt (by omega) (by omega)]
      refine ⟨⟨validCtrl_incIRegFn hvf.1 (by decide), hvf.2⟩,
        by change evalElem (ctxPoly ctx.1 ctx.2) (getSReg cf 4) = _; rw [hsrf 4, he4],
        by change evalElem (ctxPoly ctx.1 ctx.2) (getSReg cf 5) = _; rw [hsrf 5, he5],
        by rw [hnef 10 (by unfold numSlots; omega) (by omega), hned 10 (by unfold numSlots; omega) (by decide),
               hnec 10 (by unfold numSlots; omega) (by decide) (by decide), h10_b],
        by rw [hnef 11 (by unfold numSlots; omega) (by omega), h11_d],
        ?_,
        fun s hs hsd => by rw [hnef s (by unfold numSlots; omega) hsd, hlo_d s hs, hfrn s hs hsd]⟩
      have hfm := evalColSeries_runScan_fmadd hve (a := dst) (b := 6) (c := 11) (by unfold numSlots; omega)
      rw [hf] at hfm
      rw [hfm, hlo_d dst hdst, hdstn, h11_d, he6]
      funext ⟨j, hj⟩
      simp only [seriesAdd, seriesScale, truncSeries, ECIdentity.Boxes.jacobi, Finset.sum_range_succ,
        map_add, ECIdentity.Boxes.A, ECIdentity.Boxes.tri]
      have hC : PowerSeries.coeff j (((-1 : PowerSeries (AdjoinRoot (ctxPoly ctx.1 ctx.2))) ^ (n + 1) *
            T ^ ((n + 1) * (n + 2) / 2)) *
            (2 * ((n + 1 : ℕ) : PowerSeries (AdjoinRoot (ctxPoly ctx.1 ctx.2))) + 1)) =
          ((-1 : AdjoinRoot (ctxPoly ctx.1 ctx.2)) ^ (n + 1) *
            (2 * ((n + 1 : ℕ) : AdjoinRoot (ctxPoly ctx.1 ctx.2)) + 1)) *
            PowerSeries.coeff j (T ^ ((n + 1) * (n + 2) / 2)) := by
        have h1 : ((-1 : PowerSeries (AdjoinRoot (ctxPoly ctx.1 ctx.2))) ^ (n + 1) *
              T ^ ((n + 1) * (n + 2) / 2)) *
              (2 * ((n + 1 : ℕ) : PowerSeries (AdjoinRoot (ctxPoly ctx.1 ctx.2))) + 1) =
            PowerSeries.C ((-1 : AdjoinRoot (ctxPoly ctx.1 ctx.2)) ^ (n + 1) *
              (2 * ((n + 1 : ℕ) : AdjoinRoot (ctxPoly ctx.1 ctx.2)) + 1)) *
              T ^ ((n + 1) * (n + 2) / 2) := by
          rw [map_mul, map_pow, map_neg, map_one, map_add, map_mul, map_ofNat, map_natCast, map_one]
          ring
        rw [h1, PowerSeries.coeff_C_mul]
      rw [hC, show (n + 1) * (n + 1 + 1) / 2 = (n + 1) * (n + 2) / 2 from rfl]
  have hfin := hinv K le_rfl
  rw [hL4, Nat.add_sub_cancel]
  refine ⟨hfin.1, ?_, hfin.2.2.2.2.2.2⟩
  rw [hfin.2.2.2.2.2.1]
  funext ⟨j, hj⟩
  simp only [truncSeries, ECIdentity.TateAddition.lambdaSeries, ECIdentity.TateAddition.assemble,
    PowerSeries.coeff_mk]
  have hsub : ∀ m, j < m →
      PowerSeries.coeff j (ECIdentity.Boxes.A T m *
        (2 * (m : PowerSeries (AdjoinRoot (ctxPoly ctx.1 ctx.2))) + 1)) = 0 := by
    intro m hm'
    unfold ECIdentity.Boxes.A
    have htri : m ≤ ECIdentity.Boxes.tri m := by
      unfold ECIdentity.Boxes.tri
      cases m with
      | zero => omega
      | succ m' =>
        have : 2 * (m' + 1) ≤ (m' + 1) * (m' + 1 + 1) := by nlinarith
        omega
    have hd : PowerSeries.X ^ ECIdentity.Boxes.tri m ∣ T ^ ECIdentity.Boxes.tri m :=
      pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hT0) _
    obtain ⟨q, hq⟩ := hd
    have heq : (-1 : PowerSeries (AdjoinRoot (ctxPoly ctx.1 ctx.2))) ^ m * T ^ ECIdentity.Boxes.tri m *
          (2 * (m : PowerSeries (AdjoinRoot (ctxPoly ctx.1 ctx.2))) + 1) =
        PowerSeries.X ^ ECIdentity.Boxes.tri m *
          ((-1 : PowerSeries (AdjoinRoot (ctxPoly ctx.1 ctx.2))) ^ m * q *
            (2 * (m : PowerSeries (AdjoinRoot (ctxPoly ctx.1 ctx.2))) + 1)) := by
      rw [hq]; ring
    rw [heq, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  unfold ECIdentity.Boxes.jacobi
  rw [map_sum, map_sum]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega : j + 1 ≤ K + 1)) ?_
  intro m _ hnot
  exact hsub m (by simp only [Finset.mem_range] at hnot; omega)

end LinearAndJacobi

/-! ## Section 3: `BranchScalarInput` Field Projections in `BinaryPT.P` -/

section BSIP

private lemma bsi_field_raw {I : Type} {X : I → Tree} {b : I → BranchScalarInput}
    (hb : P X b) :
    P X (fun i => (b i).p) ∧ P X (fun i => (b i).s) ∧ P X (fun i => (b i).K_deg) ∧
    P X (fun i => (b i).e₀) ∧ P X (fun i => (b i).aDst) ∧ P X (fun i => (b i).rDst) ∧
    P X (fun i => (b i).sDst) ∧ P X (fun i => (b i).a0) ∧ P X (fun i => (b i).r0) ∧
    P X (fun i => (b i).s0) ∧ P X (fun i => (b i).z0) ∧ P X (fun i => (b i).z0Inv) ∧
    P X (fun i => (b i).detInv) ∧ P X (fun i => (b i).nodalX0) ∧
    P X (fun i => (b i).epsBits) ∧ P X (fun i => (b i).xDst) ∧ P X (fun i => (b i).yDst) ∧
    P X (fun i => (b i).x0) ∧ P X (fun i => (b i).zBr) ∧ P X (fun i => (b i).zBrInv) ∧
    P X (fun i => (b i).inv1Sub) ∧ P X (fun i => (b i).inv1Add) ∧
    P X (fun i => (b i).ordT) ∧ P X (fun i => (b i).ordF) ∧
    P X (fun i => (b i).ordU0T) ∧ P X (fun i => (b i).ordU0F) := by
  have r := hb.raw
  refine ⟨P.of_raw r.left.left.left,
    P.of_raw r.left.left.right.right.left,
    P.of_raw r.left.left.right.right.right.left,
    P.of_raw r.left.left.right.right.right.right,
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

/-- Helper: `SmallMemValidPres` for any `setSReg` with `rClamp` (preserves `ireg 5, 9` and `x`). -/
private lemma validPres_setSRegClamp {α : Type} [Pack α] (k : ℕ) (f : α → RingElem) :
    SmallMemValidPres (fun p : α × MemState =>
      (p.1, (setSReg p.2.1 k (rClamp p.2.1.1.1 p.2.1.1.2.length (f p.1)), p.2.2.1, p.2.2.2))) :=
  fun ctx L B Mlen Wx x st hv hwx => by
    have hcl : ValidElem ctx (rClamp st.1.1.1 st.1.1.2.length (f x)) := by
      rw [hv.1.1.1]; exact rClamp_valid hv.1.1.2.1.1 (f x)
    have hvc := validCtrl_setSReg (k := k) hv.1.1 hcl
    exact ⟨⟨⟨hvc, hv.1.2⟩, hv.2.1, hv.2.2.1, hv.2.2.2⟩, hwx⟩

private lemma realizes_setSRegClamp {α : Type} [Pack α] (k : ℕ) {f : α → RingElem}
    (hf : P (fun x : α => encode x) f) :
    SmallMemRealizes (fun p : α × MemState =>
      (p.1, (setSReg p.2.1 k (rClamp p.2.1.1.1 p.2.1.1.2.length (f p.1)), p.2.2.1, p.2.2.2))) := by
  have hc := (P.input (fun p : α × Ctrl => encode p)).snd
  have hcl := P_rClamp hc.fst.fst hc.fst.snd.length hc.fst.snd.length_small (hf.pull (P.input _).fst)
  exact SmallMemRealizes.ofPT ((P.input _).fst.pair (P_setSReg hc k hcl))

private lemma validPres_liftAoS_small {α : Type} [Pack α] {F : Ctrl × List Row → Ctrl × List Row}
    (hp : ValidPres F)
    (h59 : ∀ ctx L B c rs, ValidState ctx L B c rs →
      getIReg (F (c, rs)).1 5 = getIReg c 5 ∧ getIReg (F (c, rs)).1 9 = getIReg c 9) :
    SmallMemValidPres (fun p : α × MemState => (p.1, liftAoS F p.2)) :=
  fun ctx L B Mlen _ _ st hv hwx => ⟨MemValidPres.ofAoS hp h59 ctx L B Mlen st hv, hwx⟩

private lemma keep59_comp {F₁ F₂ : Ctrl × List Row → Ctrl × List Row}
    (hp₁ : ValidPres F₁)
    (h₁ : ∀ ctx L B c rs, ValidState ctx L B c rs →
      getIReg (F₁ (c, rs)).1 5 = getIReg c 5 ∧ getIReg (F₁ (c, rs)).1 9 = getIReg c 9)
    (h₂ : ∀ ctx L B c rs, ValidState ctx L B c rs →
      getIReg (F₂ (c, rs)).1 5 = getIReg c 5 ∧ getIReg (F₂ (c, rs)).1 9 = getIReg c 9) :
    ∀ ctx L B c rs, ValidState ctx L B c rs →
      getIReg ((F₂ ∘ F₁) (c, rs)).1 5 = getIReg c 5 ∧ getIReg ((F₂ ∘ F₁) (c, rs)).1 9 = getIReg c 9 :=
  fun ctx L B c rs hv => by
    obtain ⟨a, b⟩ := h₁ ctx L B c rs hv
    obtain ⟨c', d'⟩ := h₂ ctx L B (F₁ (c, rs)).1 (F₁ (c, rs)).2 (hp₁ ctx L B c rs hv)
    exact ⟨c'.trans a, d'.trans b⟩

private lemma keep59_forReg1Up {r : ℕ} (hr4 : r ≠ 4) (hr5 : r ≠ 5) (hr9 : r ≠ 9)
    {F : Ctrl × List Row → Ctrl × List Row} (hp : ValidPres F)
    (h59 : ∀ ctx L B c rs, ValidState ctx L B c rs →
      getIReg (F (c, rs)).1 5 = getIReg c 5 ∧ getIReg (F (c, rs)).1 9 = getIReg c 9) :
    ∀ ctx L B c rs, ValidState ctx L B c rs →
      getIReg (forReg1UpFn r F (c, rs)).1 5 = getIReg c 5 ∧
      getIReg (forReg1UpFn r F (c, rs)).1 9 = getIReg c 9 := by
  intro ctx L B c rs hv
  unfold forReg1UpFn
  have h5l : 5 < c.2.1.length := by rw [hv.1.2.2.2.1]; unfold numIRegs; omega
  have h9l : 9 < c.2.1.length := by rw [hv.1.2.2.2.1]; unfold numIRegs; omega
  have hv0 : ValidState ctx L B (oneIRegFn r c) rs := ⟨validCtrl_oneIRegFn hv.1 hr4, hv.2⟩
  have h05 : getIReg (oneIRegFn r c) 5 = getIReg c 5 := getIReg_setIReg_ne h5l hr5.symm
  have h09 : getIReg (oneIRegFn r c) 9 = getIReg c 9 := getIReg_setIReg_ne h9l hr9.symm
  let step : Ctrl × List Row → Ctrl × List Row := fun s => let s' := F s; (incIRegFn r s'.1, s'.2)
  have hinv : ∀ n, ValidState ctx L B (step^[n] (oneIRegFn r c, rs)).1 (step^[n] (oneIRegFn r c, rs)).2 ∧
      getIReg (step^[n] (oneIRegFn r c, rs)).1 5 = getIReg c 5 ∧
      getIReg (step^[n] (oneIRegFn r c, rs)).1 9 = getIReg c 9 := by
    intro n; induction n with
    | zero => exact ⟨hv0, h05, h09⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      set st := step^[n] (oneIRegFn r c, rs)
      have h1 := hp ctx L B st.1 st.2 ih.1
      obtain ⟨a, b⟩ := h59 ctx L B st.1 st.2 ih.1
      have h5l' : 5 < (F st).1.2.1.length := by rw [h1.1.2.2.2.1]; unfold numIRegs; omega
      have h9l' : 9 < (F st).1.2.1.length := by rw [h1.1.2.2.2.1]; unfold numIRegs; omega
      exact ⟨⟨validCtrl_incIRegFn h1.1 hr4, h1.2⟩,
        (getIReg_setIReg_ne h5l' hr5.symm).trans (a.trans ih.2.1),
        (getIReg_setIReg_ne h9l' hr9.symm).trans (b.trans ih.2.2)⟩
  exact (hinv (getIReg c 4 - 1)).2

private lemma keep59_runScan (op a b d : ℕ) :
    ∀ ctx L B c rs, ValidState ctx L B c rs →
      getIReg (runScanFn op a b d (c, rs)).1 5 = getIReg c 5 ∧
      getIReg (runScanFn op a b d (c, rs)).1 9 = getIReg c 9 := fun _ _ _ _ _ hv =>
  ⟨runScanFn_getIReg_ne op a b d hv (by unfold numIRegs; omega) (by decide),
   runScanFn_getIReg_ne op a b d hv (by unfold numIRegs; omega) (by decide)⟩

private lemma keep59_seriesMul (dst a b scr : ℕ) :
    ∀ ctx L B c rs, ValidState ctx L B c rs →
      getIReg (seriesMulFn dst a b scr (c, rs)).1 5 = getIReg c 5 ∧
      getIReg (seriesMulFn dst a b scr (c, rs)).1 9 = getIReg c 9 := fun _ _ _ _ _ hv =>
  ⟨seriesMulFn_getIReg_ne hv (by unfold numIRegs; omega) (by decide) (by decide),
   seriesMulFn_getIReg_ne hv (by unfold numIRegs; omega) (by decide) (by decide)⟩

private lemma keep59_forRegDown {r : ℕ} (hr4 : r ≠ 4) (hr5 : r ≠ 5) (hr9 : r ≠ 9)
    {F : Ctrl × List Row → Ctrl × List Row} (hp : ValidPres F)
    (h59 : ∀ ctx L B c rs, ValidState ctx L B c rs →
      getIReg (F (c, rs)).1 5 = getIReg c 5 ∧ getIReg (F (c, rs)).1 9 = getIReg c 9) :
    ∀ ctx L B c rs, ValidState ctx L B c rs →
      getIReg (forRegDownFn r F (c, rs)).1 5 = getIReg c 5 ∧
      getIReg (forRegDownFn r F (c, rs)).1 9 = getIReg c 9 := by
  intro ctx L B c rs hv
  unfold forRegDownFn
  have h5l : 5 < c.2.1.length := by rw [hv.1.2.2.2.1]; unfold numIRegs; omega
  have h9l : 9 < c.2.1.length := by rw [hv.1.2.2.2.1]; unfold numIRegs; omega
  have hv0 : ValidState ctx L B (lastIRegFn r c) rs := ⟨validCtrl_lastIRegFn hv.1 hr4, hv.2⟩
  have h05 : getIReg (lastIRegFn r c) 5 = getIReg c 5 := getIReg_setIReg_ne h5l hr5.symm
  have h09 : getIReg (lastIRegFn r c) 9 = getIReg c 9 := getIReg_setIReg_ne h9l hr9.symm
  let step : Ctrl × List Row → Ctrl × List Row := fun s => let s' := F (decIRegFn r s.1, s.2); s'
  have hinv : ∀ n, ValidState ctx L B (step^[n] (lastIRegFn r c, rs)).1 (step^[n] (lastIRegFn r c, rs)).2 ∧
      getIReg (step^[n] (lastIRegFn r c, rs)).1 5 = getIReg c 5 ∧
      getIReg (step^[n] (lastIRegFn r c, rs)).1 9 = getIReg c 9 := by
    intro n; induction n with
    | zero => exact ⟨hv0, h05, h09⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      set st := step^[n] (lastIRegFn r c, rs)
      have h5l' : 5 < st.1.2.1.length := by rw [ih.1.1.2.2.2.1]; unfold numIRegs; omega
      have h9l' : 9 < st.1.2.1.length := by rw [ih.1.1.2.2.2.1]; unfold numIRegs; omega
      have hvd : ValidState ctx L B (decIRegFn r st.1) st.2 := ⟨validCtrl_decIRegFn ih.1.1 hr4, ih.1.2⟩
      obtain ⟨a, b⟩ := h59 ctx L B (decIRegFn r st.1) st.2 hvd
      exact ⟨hp ctx L B _ _ hvd,
        a.trans ((getIReg_setIReg_ne h5l' hr5.symm).trans ih.2.1),
        b.trans ((getIReg_setIReg_ne h9l' hr9.symm).trans ih.2.2)⟩
  exact (hinv (getIReg c 4 - 1)).2

private lemma keep59_zeroIReg (r : ℕ) (hr5 : r ≠ 5) (hr9 : r ≠ 9) :
    ∀ ctx L B c rs, ValidState ctx L B c rs →
      getIReg (zeroIRegFn r c) 5 = getIReg c 5 ∧ getIReg (zeroIRegFn r c) 9 = getIReg c 9 :=
  fun _ _ _ c _ hv =>
    ⟨getIReg_set_ne hv.1.2.2.2.1 (by unfold numIRegs; omega) hr5.symm,
     getIReg_set_ne hv.1.2.2.2.1 (by unfold numIRegs; omega) hr9.symm⟩

private lemma keep59_lastIReg (r : ℕ) (hr5 : r ≠ 5) (hr9 : r ≠ 9) :
    ∀ ctx L B c rs, ValidState ctx L B c rs →
      getIReg (lastIRegFn r c) 5 = getIReg c 5 ∧ getIReg (lastIRegFn r c) 9 = getIReg c 9 :=
  fun _ _ _ c _ hv =>
    ⟨getIReg_set_ne hv.1.2.2.2.1 (by unfold numIRegs; omega) hr5.symm,
     getIReg_set_ne hv.1.2.2.2.1 (by unfold numIRegs; omega) hr9.symm⟩

private lemma keep59_seriesInv (dst src scr inv0Reg : ℕ) :
    ∀ ctx L B c rs, ValidState ctx L B c rs →
      getIReg (seriesInvFn dst src scr inv0Reg (c, rs)).1 5 = getIReg c 5 ∧
      getIReg (seriesInvFn dst src scr inv0Reg (c, rs)).1 9 = getIReg c 9 := by
  unfold seriesInvFn
  have hz8_p : ValidPres (fun st => (zeroIRegFn 8 st.1, st.2)) :=
    fun _ _ _ _ _ hv => ⟨validCtrl_zeroIRegFn hv.1 (by decide), hv.2⟩
  have hinit_p : ValidPres ((runScanFn 9 scr 1 0) ∘ (fun st => (zeroSRegFn 1 st.1, st.2)) ∘
      (runScanFn 2 scr inv0Reg 0) ∘ (runScanFn 2 dst inv0Reg 0)) :=
    (ValidPres.runScan 9 scr 1 0).compR ((validPres_zeroSReg 1).compR
      ((ValidPres.runScan 2 scr inv0Reg 0).compR (ValidPres.runScan 2 dst inv0Reg 0)))
  have hinit_k : ∀ ctx L B c rs, ValidState ctx L B c rs →
      getIReg (((runScanFn 9 scr 1 0) ∘ (fun st => (zeroSRegFn 1 st.1, st.2)) ∘
        (runScanFn 2 scr inv0Reg 0) ∘ (runScanFn 2 dst inv0Reg 0)) (c, rs)).1 5 = getIReg c 5 ∧
      getIReg (((runScanFn 9 scr 1 0) ∘ (fun st => (zeroSRegFn 1 st.1, st.2)) ∘
        (runScanFn 2 scr inv0Reg 0) ∘ (runScanFn 2 dst inv0Reg 0)) (c, rs)).1 9 = getIReg c 9 := by
    intro ctx L B c rs hv
    have v1 := ValidPres.runScan 2 dst inv0Reg 0 ctx L B c rs hv
    have k1 := keep59_runScan 2 dst inv0Reg 0 ctx L B c rs hv
    have v2 := ValidPres.runScan 2 scr inv0Reg 0 ctx L B _ _ v1
    have k2 := keep59_runScan 2 scr inv0Reg 0 ctx L B _ _ v1
    have v3 := validPres_zeroSReg 1 ctx L B _ _ v2
    have k4 := keep59_runScan 9 scr 1 0 ctx L B _ _ v3
    exact ⟨k4.1.trans (k2.1.trans k1.1), k4.2.trans (k2.2.trans k1.2)⟩
  have hbody_p : ValidPres ((runScanFn 9 scr 1 0) ∘ (fun st => (zeroSRegFn 1 st.1, st.2)) ∘
      (runScanFn 11 scr 8 1) ∘ (fun st => (zeroIRegFn 8 st.1, st.2)) ∘
      (runScanFn 11 dst 1 1) ∘ (fun st => (negMulSRegFn 1 inv0Reg 0 st.1, st.2)) ∘
      (runScanFn 13 src scr 0) ∘ (fun st => (zeroSRegFn 0 st.1, st.2))) :=
    (ValidPres.runScan 9 scr 1 0).compR ((validPres_zeroSReg 1).compR ((ValidPres.runScan 11 scr 8 1).compR
      (hz8_p.compR ((ValidPres.runScan 11 dst 1 1).compR ((validPres_negMulSReg 1 inv0Reg 0).compR
        ((ValidPres.runScan 13 src scr 0).compR (validPres_zeroSReg 0)))))))
  have hbody_k : ∀ ctx L B c rs, ValidState ctx L B c rs →
      getIReg (((runScanFn 9 scr 1 0) ∘ (fun st => (zeroSRegFn 1 st.1, st.2)) ∘
        (runScanFn 11 scr 8 1) ∘ (fun st => (zeroIRegFn 8 st.1, st.2)) ∘
        (runScanFn 11 dst 1 1) ∘ (fun st => (negMulSRegFn 1 inv0Reg 0 st.1, st.2)) ∘
        (runScanFn 13 src scr 0) ∘ (fun st => (zeroSRegFn 0 st.1, st.2))) (c, rs)).1 5 = getIReg c 5 ∧
      getIReg (((runScanFn 9 scr 1 0) ∘ (fun st => (zeroSRegFn 1 st.1, st.2)) ∘
        (runScanFn 11 scr 8 1) ∘ (fun st => (zeroIRegFn 8 st.1, st.2)) ∘
        (runScanFn 11 dst 1 1) ∘ (fun st => (negMulSRegFn 1 inv0Reg 0 st.1, st.2)) ∘
        (runScanFn 13 src scr 0) ∘ (fun st => (zeroSRegFn 0 st.1, st.2))) (c, rs)).1 9 = getIReg c 9 := by
    intro ctx L B c rs hv
    have v1 := validPres_zeroSReg 0 ctx L B c rs hv
    have v2 := ValidPres.runScan 13 src scr 0 ctx L B _ _ v1
    have k2 := keep59_runScan 13 src scr 0 ctx L B _ _ v1
    have v3 := validPres_negMulSReg 1 inv0Reg 0 ctx L B _ _ v2
    have v4 := ValidPres.runScan 11 dst 1 1 ctx L B _ _ v3
    have k4 := keep59_runScan 11 dst 1 1 ctx L B _ _ v3
    have v5 := hz8_p ctx L B _ _ v4
    have k5 := keep59_zeroIReg 8 (by decide) (by decide) ctx L B _ _ v4
    have v6 := ValidPres.runScan 11 scr 8 1 ctx L B _ _ v5
    have k6 := keep59_runScan 11 scr 8 1 ctx L B _ _ v5
    have v7 := validPres_zeroSReg 1 ctx L B _ _ v6
    have k8 := keep59_runScan 9 scr 1 0 ctx L B _ _ v7
    exact ⟨k8.1.trans (k6.1.trans (k5.1.trans (k4.1.trans k2.1))),
           k8.2.trans (k6.2.trans (k5.2.trans (k4.2.trans k2.2)))⟩
  exact keep59_comp hinit_p hinit_k (keep59_forReg1Up (by decide) (by decide) (by decide) hbody_p hbody_k)

private lemma keep59_seriesComp (dst f g tmp scr : ℕ) :
    ∀ ctx L B c rs, ValidState ctx L B c rs →
      getIReg (seriesCompFn dst f g tmp scr (c, rs)).1 5 = getIReg c 5 ∧
      getIReg (seriesCompFn dst f g tmp scr (c, rs)).1 9 = getIReg c 9 := by
  unfold seriesCompFn
  have hl8_p : ValidPres (fun st => (lastIRegFn 8 st.1, st.2)) :=
    fun _ _ _ _ _ hv => ⟨validCtrl_lastIRegFn hv.1 (by decide), hv.2⟩
  have hinit_p : ValidPres ((runScanFn 2 dst 0 0) ∘ (runScanFn 10 f 8 0) ∘ (fun st => (lastIRegFn 8 st.1, st.2))) :=
    (ValidPres.runScan 2 dst 0 0).compR ((ValidPres.runScan 10 f 8 0).compR hl8_p)
  have hinit_k : ∀ ctx L B c rs, ValidState ctx L B c rs →
      getIReg (((runScanFn 2 dst 0 0) ∘ (runScanFn 10 f 8 0) ∘ (fun st => (lastIRegFn 8 st.1, st.2))) (c, rs)).1 5 = getIReg c 5 ∧
      getIReg (((runScanFn 2 dst 0 0) ∘ (runScanFn 10 f 8 0) ∘ (fun st => (lastIRegFn 8 st.1, st.2))) (c, rs)).1 9 = getIReg c 9 := by
    intro ctx L B c rs hv
    have v1 := hl8_p ctx L B c rs hv
    have k1 := keep59_lastIReg 8 (by decide) (by decide) ctx L B c rs hv
    have v2 := ValidPres.runScan 10 f 8 0 ctx L B _ _ v1
    have k2 := keep59_runScan 10 f 8 0 ctx L B _ _ v1
    have k3 := keep59_runScan 2 dst 0 0 ctx L B _ _ v2
    exact ⟨k3.1.trans (k2.1.trans k1.1), k3.2.trans (k2.2.trans k1.2)⟩
  have hbody_p : ValidPres ((runScanFn 19 dst 0 0) ∘ (runScanFn 10 f 2 0) ∘
      (runScanFn 1 dst tmp 0) ∘ (seriesMulFn tmp dst g scr)) :=
    (ValidPres.runScan 19 dst 0 0).compR ((ValidPres.runScan 10 f 2 0).compR
      ((ValidPres.runScan 1 dst tmp 0).compR (validPres_seriesMul tmp dst g scr)))
  have hbody_k : ∀ ctx L B c rs, ValidState ctx L B c rs →
      getIReg (((runScanFn 19 dst 0 0) ∘ (runScanFn 10 f 2 0) ∘
        (runScanFn 1 dst tmp 0) ∘ (seriesMulFn tmp dst g scr)) (c, rs)).1 5 = getIReg c 5 ∧
      getIReg (((runScanFn 19 dst 0 0) ∘ (runScanFn 10 f 2 0) ∘
        (runScanFn 1 dst tmp 0) ∘ (seriesMulFn tmp dst g scr)) (c, rs)).1 9 = getIReg c 9 := by
    intro ctx L B c rs hv
    have v1 := validPres_seriesMul tmp dst g scr ctx L B c rs hv
    have k1 := keep59_seriesMul tmp dst g scr ctx L B c rs hv
    have v2 := ValidPres.runScan 1 dst tmp 0 ctx L B _ _ v1
    have k2 := keep59_runScan 1 dst tmp 0 ctx L B _ _ v1
    have v3 := ValidPres.runScan 10 f 2 0 ctx L B _ _ v2
    have k3 := keep59_runScan 10 f 2 0 ctx L B _ _ v2
    have k4 := keep59_runScan 19 dst 0 0 ctx L B _ _ v3
    exact ⟨k4.1.trans (k3.1.trans (k2.1.trans k1.1)), k4.2.trans (k3.2.trans (k2.2.trans k1.2))⟩
  exact keep59_comp hinit_p hinit_k (keep59_forRegDown (by decide) (by decide) (by decide) hbody_p hbody_k)

end BSIP

/-! ## Section 4: Anchor Chart Preparation (`anchorPrepFn`) & Column Loop (`colLoopFn`) -/

section AnchorAndCol

/-- Execute a list of `(α × MemState)` transitions sequentially without deep term nesting. -/
def runMemSteps {α : Type} : List (α × MemState → α × MemState) → α × MemState → α × MemState
  | [], p => p
  | f :: fs, p => runMemSteps fs (f p)

@[simp] lemma runMemSteps_nil {α : Type} (p : α × MemState) : runMemSteps [] p = p := rfl
@[simp] lemma runMemSteps_cons {α : Type} (f : α × MemState → α × MemState)
    (fs : List (α × MemState → α × MemState)) (p : α × MemState) :
    runMemSteps (f :: fs) p = runMemSteps fs (f p) := rfl

lemma runMemSteps_fst {α : Type} (fs : List (α × MemState → α × MemState))
    (hfst : ∀ f ∈ fs, ∀ p, (f p).1 = p.1) (p : α × MemState) :
    (runMemSteps fs p).1 = p.1 := by
  induction fs generalizing p with
  | nil => rfl
  | cons f fs ih =>
    rw [runMemSteps_cons, ih (fun g hg => hfst g (List.mem_cons_of_mem f hg)), hfst f List.mem_cons_self]

/-- Helper: set `sreg[k]` to clamped scalar `f x` in `α × MemState`. -/
def setSR {α : Type} (k : ℕ) (f : α → RingElem) (p : α × MemState) : α × MemState :=
  (p.1, (setSReg p.2.1 k (rClamp p.2.1.1.1 p.2.1.1.2.length (f p.1)), p.2.2.1, p.2.2.2))

/-- Helper: lift an AoS operation onto `α × MemState`. -/
def doAoS {α : Type} (F : Ctrl × List Row → Ctrl × List Row) (p : α × MemState) : α × MemState :=
  (p.1, liftAoS F p.2)

/-- Helper: load `c1Inv = rHenselInv bsi.p ctx.1 ctx.2 (getSReg c 0)` into `sreg 5`. -/
def setC1InvFn (p : BranchScalarInput × MemState) : BranchScalarInput × MemState :=
  let c := p.2.1
  let inv := rHenselInv p.1.p c.1.1 c.1.2 (getSReg c 0)
  (p.1, (setSReg c 5 inv, p.2.2.1, p.2.2.2))

/-- Read `t_S[1]` (`slot 0` at `ireg 2 = min 1 (ireg 4)`) into `sreg 0`, then set `sreg 5 := rHenselInv`. -/
def prepC1InvFn : BranchScalarInput × MemState → BranchScalarInput × MemState :=
  runMemSteps
    [ fun p => (p.1, (setIReg p.2.1 2 (min 1 (getIReg p.2.1 4)), p.2.2.1, p.2.2.2)),
      doAoS (runScanFn 10 0 2 0),
      setC1InvFn ]

/-- `AnchorPrep` step 1a: build `P.a, P.r, P.s` and store to `bwPa, bwPr, bwPs`. -/
def anchorLinesFn : BranchScalarInput × MemState → BranchScalarInput × MemState :=
  runMemSteps
    [ setSR 2 (·.a0),
      setSR 3 (·.aDst),
      doAoS (makeLinearFn 7 2 3),
      storeColToMemFn 7 (fun _ => bwPa),
      setSR 2 (·.r0),
      setSR 3 (·.rDst),
      doAoS (makeLinearFn 8 2 3),
      storeColToMemFn 8 (fun _ => bwPr),
      setSR 2 (·.s0),
      setSR 3 (·.sDst),
      doAoS (makeLinearFn 9 2 3),
      storeColToMemFn 9 (fun _ => bwPs) ]

/-- `AnchorPrep` step 1b: build `b0, b1, b2`, run `chartLiftFn`, `jacobiTruncFn`, and `γ = g * lam⁻¹`. -/
def anchorChartLiftFn : BranchScalarInput × MemState → BranchScalarInput × MemState :=
  runMemSteps
    [ doAoS (runScanFn 1 0 7 0),
      doAoS (seriesMulFn 10 7 7 15),
      doAoS (seriesMulFn 1 9 10 15),
      doAoS (seriesMulFn 11 10 10 15),
      doAoS (seriesMulFn 12 8 9 15),
      doAoS (runScanFn 4 13 12 7),
      doAoS (seriesMulFn 2 11 13 15),
      setSR 4 (·.z0),
      setSR 5 (·.z0Inv),
      setSR 6 (·.detInv),
      doAoS chartLiftFn,
      storeColToMemFn 5 (fun _ => bwTS),
      storeColToMemFn 4 (fun _ => bwRevG),
      doAoS (jacobiTruncFn 6 5),
      storeColToMemFn 6 (fun _ => bwRevLam),
      doAoS (fun st => (DenomMemoVM.oneSRegFn 2 st.1, st.2)),
      doAoS (seriesInvFn 7 6 15 2),
      doAoS (seriesMulFn 8 4 7 15),
      storeColToMemFn 8 (fun _ => bwGamma) ]

/-- `AnchorPrep` step 2a: compute `home` and `r_hom = C nodalX0 - γ^2 * home`, store to `bwRHom`. -/
def anchorHomeRHomFn : BranchScalarInput × MemState → BranchScalarInput × MemState :=
  runMemSteps
    [ doAoS (runScanFn 1 0 5 0),
      doAoS (runScanFn 1 5 3 0),
      setSR 2 (·.z0Inv),
      doAoS (seriesInvFn 6 5 15 2),
      doAoS tateTailTruncFn,
      doAoS (runScanFn 18 2 1 0),
      doAoS (runScanFn 4 1 2 5),
      setSR 2 (fun b => b.inv1Sub.getD 0 []),
      doAoS (seriesInvFn 2 1 15 2),
      doAoS (seriesMulFn 1 2 2 15),
      doAoS (seriesMulFn 2 1 5 15),
      doAoS (runScanFn 3 7 2 7),
      loadMemToColFn 1 (fun _ => bwGamma),
      doAoS (seriesMulFn 2 1 1 15),
      doAoS (seriesMulFn 3 2 7 15),
      setSR 2 (·.nodalX0),
      doAoS (runScanFn 2 4 2 0),
      doAoS (runScanFn 4 7 4 3),
      storeColToMemFn 7 (fun _ => bwRHom) ]

/-- `AnchorPrep` step 2b: compute `S_t`, revert `g` and `lam_S`, initialize `bwWeight`. -/
def anchorRevAndWeightFn : BranchScalarInput × MemState → BranchScalarInput × MemState :=
  runMemSteps
    [ loadMemToColFn 0 (fun _ => bwTS),
      prepC1InvFn,
      doAoS seriesRevFn,
      storeColToMemFn 1 (fun _ => bwSt),
      loadMemToColFn 0 (fun _ => bwRevG),
      doAoS (seriesCompFn 2 0 1 11 12),
      storeColToMemFn 2 (fun _ => bwRevG),
      loadMemToColFn 0 (fun _ => bwRevLam),
      doAoS (seriesCompFn 2 0 1 11 12),
      storeColToMemFn 2 (fun _ => bwRevLam),
      fun p => if p.1.epsBits.getD 0 false
        then doAoS (runScanFn 0 2 0 0) p
        else doAoS (runScanFn 18 2 1 0) p,
      storeColToMemFn 2 (fun _ => bwWeight) ]

def anchorPrepFn : BranchScalarInput × MemState → BranchScalarInput × MemState :=
  runMemSteps [anchorLinesFn, anchorChartLiftFn, anchorHomeRHomFn, anchorRevAndWeightFn]

/-- State for the column loop: `(bsi, i)` paired with `MemState`. -/
abbrev ColLoopSmall := BranchScalarInput × ℕ

/-- Point branch + single theta + reversion step for column `i = p.1.2`. -/
def colPointPartFn : ColLoopSmall × MemState → ColLoopSmall × MemState :=
  runMemSteps
    [ loadMemToColFn 0 (fun _ : ColLoopSmall => bwTS),
      loadMemToColFn 1 (fun _ : ColLoopSmall => bwGamma),
      loadMemToColFn 2 (fun _ : ColLoopSmall => bwRHom),
      fun p =>
        let b := p.1.1; let i := p.1.2; let c := p.2.1
        let M := modSafe c.1.1; let m := c.1.2.length
        let x0i := rAdd M (rClamp c.1.1 m (b.x0.getD i [])) (rClamp c.1.1 m b.nodalX0)
        let x1i := rAdd M (rClamp c.1.1 m (b.xDst.getD i [])) (rClamp c.1.1 m b.nodalX0)
        (p.1, (setSReg (setSReg c 2 x0i) 3 x1i, p.2.2.1, p.2.2.2)),
      doAoS (makeLinearFn 3 2 3),
      setSR 5 (fun q : ColLoopSmall => q.1.zBr.getD q.2 []),
      setSR 6 (fun q : ColLoopSmall => q.1.zBrInv.getD q.2 []),
      setSR 7 (fun q : ColLoopSmall => q.1.inv1Add.getD q.2 []),
      doAoS pointBranchRecurseFn,
      setSR 2 (fun q : ColLoopSmall => q.1.zBrInv.getD q.2 []),
      doAoS (seriesInvFn 6 5 15 2),
      doAoS (thetaTruncFn 7 0 5 6),
      storeColToMemFn 5 (fun q : ColLoopSmall => bwU q.2),
      storeColToMemFn 6 (fun q : ColLoopSmall => bwUInv q.1.s q.2),
      loadMemToColFn 1 (fun _ : ColLoopSmall => bwSt),
      doAoS (seriesCompFn 2 5 1 11 12),
      storeColToMemFn 2 (fun q : ColLoopSmall => bwRevU q.1.s q.2),
      doAoS (seriesCompFn 2 7 1 11 12),
      storeColToMemFn 2 (fun q : ColLoopSmall => bwRevAx q.1.s q.2) ]

/-- Ordinate + branch interpolation weight update for `i > 0`. -/
def colWeightPartFn : ColLoopSmall × MemState → ColLoopSmall × MemState :=
  runMemSteps
    [ loadMemToColFn 3 (fun _ : ColLoopSmall => bwPa),
      loadMemToColFn 4 (fun _ : ColLoopSmall => bwPr),
      loadMemToColFn 5 (fun _ : ColLoopSmall => bwPs),
      setSR 2 (fun q : ColLoopSmall => q.1.x0.getD q.2 []),
      setSR 3 (fun q : ColLoopSmall => q.1.xDst.getD q.2 []),
      doAoS (makeLinearFn 6 2 3),
      doAoS (seriesMulFn 7 4 6 15),
      doAoS (runScanFn 3 0 7 3),
      doAoS (seriesMulFn 7 6 6 15),
      doAoS (seriesMulFn 8 7 6 15),
      doAoS (seriesMulFn 9 5 7 15),
      doAoS (runScanFn 3 1 8 9),
      setSR 4 (fun q : ColLoopSmall => q.1.ordT.getD q.2 []),
      setSR 5 (fun q : ColLoopSmall => q.1.ordU0T.getD q.2 []),
      doAoS quadHenselFn,
      doAoS (runScanFn 1 3 2 0),
      setSR 4 (fun q : ColLoopSmall => q.1.ordF.getD q.2 []),
      setSR 5 (fun q : ColLoopSmall => q.1.ordU0F.getD q.2 []),
      doAoS quadHenselFn,
      doAoS (runScanFn 1 4 2 0),
      setSR 2 (fun q : ColLoopSmall => q.1.yDst.getD q.2 []),
      doAoS (runScanFn 2 5 2 0),
      fun p =>
        if p.1.1.epsBits.getD p.1.2 false then
          let c := p.2.1; let M := modSafe c.1.1; let m := c.1.2.length
          let diff := rSub M (rClamp c.1.1 m (p.1.1.ordT.getD p.1.2 [])) (rClamp c.1.1 m (p.1.1.ordF.getD p.1.2 []))
          let inv0 := rHenselInv p.1.1.p c.1.1 c.1.2 diff
          doAoS (branchWeightsFn 6 5 3 4 7 8 9 15 2) (p.1, (setSReg c 2 inv0, p.2.2.1, p.2.2.2))
        else
          let c := p.2.1; let M := modSafe c.1.1; let m := c.1.2.length
          let diff := rSub M (rClamp c.1.1 m (p.1.1.ordF.getD p.1.2 [])) (rClamp c.1.1 m (p.1.1.ordT.getD p.1.2 []))
          let inv0 := rHenselInv p.1.1.p c.1.1 c.1.2 diff
          doAoS (branchWeightsFn 6 5 4 3 7 8 9 15 2) (p.1, (setSReg c 2 inv0, p.2.2.1, p.2.2.2)),
      loadMemToColFn 7 (fun _ : ColLoopSmall => bwWeight),
      doAoS (seriesMulFn 8 7 6 15),
      storeColToMemFn 8 (fun _ : ColLoopSmall => bwWeight) ]

/-- Single iteration of the column loop (clamped `i := min (i + 1) b.s`). -/
def colLoopStepFn : ColLoopSmall × MemState → ColLoopSmall × MemState :=
  runMemSteps
    [ colPointPartFn,
      fun p => if 0 < p.1.2 then colWeightPartFn p else p,
      fun p => ((p.1.1, min (p.1.2 + 1) p.1.1.s), p.2) ]

/-- Full column loop running `bsi.s` iterations starting from `i = 0`. -/
def colLoopFn (p : BranchScalarInput × MemState) : BranchScalarInput × MemState :=
  let res := colLoopStepFn^[p.1.s] ((p.1, 0), p.2)
  (res.1.1, res.2)

/-- Combined Stage A1: `anchorPrepFn` followed by `colLoopFn`. -/
def anchorAndColFn (p : BranchScalarInput × MemState) : BranchScalarInput × MemState :=
  colLoopFn (anchorPrepFn p)

end AnchorAndCol

end Sqrt12.OuterBranchVM1
