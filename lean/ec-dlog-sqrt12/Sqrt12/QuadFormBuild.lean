import Sqrt12.NodeTypes
import Mathlib.Tactic

/-!
# Computable Quadratic-Form & Integral-Basis Builder (`QuadFormBuild`)

Provides exact, computable (`BinaryPT.P`) builders for `NodeTypes.QuadFormData`,
`NodeTypes.AffIntervalData`, and `NodeTypes.QuadTableData` from affine integer forms:
1. **`AffForm`**: `(const : ℤ, coeffs : List ℤ)` representing `c + ∑_i coeffs[i] * z_i`,
   with exact `evalZ`, `evalR`, algebraic operations (`affZero`, `affConst`, `affVar`,
   `affAdd`, `affSub`, `affNeg`, `affScale`), and `Pack` + `BinaryPT.P` combinators.
2. **`affMulToQuad`, `affSqToQuad`, `affChoose2ToQuad`, `quadAdd`, `quadScale`, `quadSum`**:
   exact products, squares, binomial `C(L, 2)`, and sums of `QuadFormData`, proving both
   exact integer `evalZ` AND exact real `evalR` identities (in particular `0 ≤ (affSqToQuad L).evalR x`).
3. **`quadToBasisTerms`**: exact decomposition of any `QuadFormData` into the integral binomial
   basis `{1, z_i, C(z_i, 2), z_i * z_j (i < j)}` with explicit basis-element bounds `|P(z)| ≤ C^2`.
4. **`posDef_of_diag_lowerBound` & `mass_bound_of_diag_lowerBound`**:
   proves `Matrix.PosDef`, `Summable`, and explicit `massBoundB` whenever `potentialR x`
   dominates `c_min * ∑ i, (x i)^2` (or `c_min * ∑ i, (x i - shift i)^2`).
-/

namespace Sqrt12.QuadFormBuild

open Finset Matrix
open ECSolve.TraceCRT.BinaryPT
open Sqrt12.NodeTypes

/-! ## Section 1: Affine Integer Forms (`AffForm`) -/

/-- An affine integer form `const + ∑_{i < dim} coeffs[i] * z_i`. -/
structure AffForm where
  const : ℤ
  coeffs : List ℤ
  deriving DecidableEq

instance : Pack AffForm where
  encode a := encode (a.const, a.coeffs)

theorem P.mkAffForm {I : Type} {X : I → Tree} {c : I → ℤ} {cs : I → List ℤ}
    (hc : P X c) (hcs : P X cs) : P X (fun i => AffForm.mk (c i) (cs i)) :=
  hc.pair hcs

theorem P.af_const {I : Type} {X : I → Tree} {a : I → AffForm} (h : P X a) :
    P X (fun i => (a i).const) :=
  P.of_raw h.raw.left

theorem P.af_coeffs {I : Type} {X : I → Tree} {a : I → AffForm} (h : P X a) :
    P X (fun i => (a i).coeffs) :=
  P.of_raw h.raw.right

def AffForm.evalZ (dim : ℕ) (a : AffForm) (z : Fin dim → ℤ) : ℤ :=
  a.const + ∑ i : Fin dim, a.coeffs.getD i.val 0 * z i

noncomputable def AffForm.evalR (dim : ℕ) (a : AffForm) (x : Fin dim → ℝ) : ℝ :=
  (a.const : ℝ) + ∑ i : Fin dim, (a.coeffs.getD i.val 0 : ℝ) * x i

theorem AffForm.evalR_int (dim : ℕ) (a : AffForm) (z : Fin dim → ℤ) :
    a.evalR dim (fun i => (z i : ℝ)) = (a.evalZ dim z : ℝ) := by
  unfold AffForm.evalR AffForm.evalZ
  push_cast
  rfl

def affZero (dim : ℕ) : AffForm := ⟨0, List.replicate dim 0⟩

def affConst (dim : ℕ) (c : ℤ) : AffForm := ⟨c, List.replicate dim 0⟩

def affVar (dim idx : ℕ) : AffForm :=
  ⟨0, List.ofFn fun i : Fin dim => if i.val = idx then 1 else 0⟩

def affAdd (dim : ℕ) (a b : AffForm) : AffForm :=
  ⟨a.const + b.const, List.ofFn fun i : Fin dim => a.coeffs.getD i.val 0 + b.coeffs.getD i.val 0⟩

def affSub (dim : ℕ) (a b : AffForm) : AffForm :=
  ⟨a.const - b.const, List.ofFn fun i : Fin dim => a.coeffs.getD i.val 0 - b.coeffs.getD i.val 0⟩

def affNeg (dim : ℕ) (a : AffForm) : AffForm :=
  ⟨-a.const, List.ofFn fun i : Fin dim => -(a.coeffs.getD i.val 0)⟩

def affScale (dim : ℕ) (k : ℤ) (a : AffForm) : AffForm :=
  ⟨k * a.const, List.ofFn fun i : Fin dim => k * a.coeffs.getD i.val 0⟩

private lemma getD_ofFn_val {α : Type*} {n : ℕ} (f : Fin n → α) (d : α) (i : Fin n) :
    (List.ofFn f).getD i.val d = f i := by
  simp [List.getD_eq_getElem?_getD, i.isLt]

@[simp] theorem affConst_evalZ (dim : ℕ) (c : ℤ) (z : Fin dim → ℤ) :
    (affConst dim c).evalZ dim z = c := by
  unfold affConst AffForm.evalZ
  simp

@[simp] theorem affConst_evalR (dim : ℕ) (c : ℤ) (x : Fin dim → ℝ) :
    (affConst dim c).evalR dim x = (c : ℝ) := by
  unfold affConst AffForm.evalR
  simp

@[simp] theorem affZero_evalZ (dim : ℕ) (z : Fin dim → ℤ) :
    (affZero dim).evalZ dim z = 0 := affConst_evalZ dim 0 z

@[simp] theorem affVar_evalZ (dim : ℕ) (idx : Fin dim) (z : Fin dim → ℤ) :
    (affVar dim idx.val).evalZ dim z = z idx := by
  unfold affVar AffForm.evalZ
  rw [zero_add, Finset.sum_eq_single idx]
  · rw [List.getD_eq_getElem _ _ (by simp [idx.isLt]), List.getElem_ofFn]
    simp
  · intro j _ hne
    rw [List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_ofFn]
    have : j.val ≠ idx.val := fun h => hne (Fin.ext h)
    simp [this]
  · intro h; exact (h (Finset.mem_univ _)).elim

@[simp] theorem affVar_evalR (dim : ℕ) (idx : Fin dim) (x : Fin dim → ℝ) :
    (affVar dim idx.val).evalR dim x = x idx := by
  unfold affVar AffForm.evalR
  simp only [Int.cast_zero, zero_add]
  rw [Finset.sum_eq_single idx]
  · rw [List.getD_eq_getElem _ _ (by simp [idx.isLt]), List.getElem_ofFn]
    simp
  · intro j _ hne
    rw [List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_ofFn]
    have : j.val ≠ idx.val := fun h => hne (Fin.ext h)
    simp [this]
  · intro h; exact (h (Finset.mem_univ _)).elim

@[simp] theorem affAdd_evalZ (dim : ℕ) (a b : AffForm) (z : Fin dim → ℤ) :
    (affAdd dim a b).evalZ dim z = a.evalZ dim z + b.evalZ dim z := by
  unfold affAdd AffForm.evalZ
  have hget : ∀ i : Fin dim,
      (List.ofFn fun j : Fin dim => a.coeffs.getD j.val 0 + b.coeffs.getD j.val 0).getD i.val 0 =
        a.coeffs.getD i.val 0 + b.coeffs.getD i.val 0 := fun i => by
    rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn]
  simp_rw [hget, add_mul, Finset.sum_add_distrib]
  ring

@[simp] theorem affAdd_evalR (dim : ℕ) (a b : AffForm) (x : Fin dim → ℝ) :
    (affAdd dim a b).evalR dim x = a.evalR dim x + b.evalR dim x := by
  unfold affAdd AffForm.evalR
  have hget : ∀ i : Fin dim,
      (List.ofFn fun j : Fin dim => a.coeffs.getD j.val 0 + b.coeffs.getD j.val 0).getD i.val 0 =
        a.coeffs.getD i.val 0 + b.coeffs.getD i.val 0 := fun i => by
    rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn]
  simp_rw [hget, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring

@[simp] theorem affSub_evalZ (dim : ℕ) (a b : AffForm) (z : Fin dim → ℤ) :
    (affSub dim a b).evalZ dim z = a.evalZ dim z - b.evalZ dim z := by
  unfold affSub AffForm.evalZ
  have hget : ∀ i : Fin dim,
      (List.ofFn fun j : Fin dim => a.coeffs.getD j.val 0 - b.coeffs.getD j.val 0).getD i.val 0 =
        a.coeffs.getD i.val 0 - b.coeffs.getD i.val 0 := fun i => by
    rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn]
  simp_rw [hget, sub_mul, Finset.sum_sub_distrib]
  ring

@[simp] theorem affSub_evalR (dim : ℕ) (a b : AffForm) (x : Fin dim → ℝ) :
    (affSub dim a b).evalR dim x = a.evalR dim x - b.evalR dim x := by
  unfold affSub AffForm.evalR
  have hget : ∀ i : Fin dim,
      (List.ofFn fun j : Fin dim => a.coeffs.getD j.val 0 - b.coeffs.getD j.val 0).getD i.val 0 =
        a.coeffs.getD i.val 0 - b.coeffs.getD i.val 0 := fun i => by
    rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn]
  simp_rw [hget, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
  ring

@[simp] theorem affScale_evalZ (dim : ℕ) (k : ℤ) (a : AffForm) (z : Fin dim → ℤ) :
    (affScale dim k a).evalZ dim z = k * a.evalZ dim z := by
  unfold affScale AffForm.evalZ
  have hget : ∀ i : Fin dim,
      (List.ofFn fun j : Fin dim => k * a.coeffs.getD j.val 0).getD i.val 0 =
        k * a.coeffs.getD i.val 0 := fun i => by
    rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn]
  simp_rw [hget, mul_assoc, ← Finset.mul_sum]
  ring

@[simp] theorem affScale_evalR (dim : ℕ) (k : ℤ) (a : AffForm) (x : Fin dim → ℝ) :
    (affScale dim k a).evalR dim x = (k : ℝ) * a.evalR dim x := by
  unfold affScale AffForm.evalR
  have hget : ∀ i : Fin dim,
      (List.ofFn fun j : Fin dim => k * a.coeffs.getD j.val 0).getD i.val 0 =
        k * a.coeffs.getD i.val 0 := fun i => by
    rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn]
  simp_rw [hget, Int.cast_mul, mul_assoc, ← Finset.mul_sum]
  ring

/-! ## Section 2: Exact `QuadFormData` Builders (`affMulToQuad`, `affSqToQuad`, `quadAdd`, `quadSum`) -/

def quadZero (dim : ℕ) : QuadFormData :=
  ⟨0, List.replicate dim 0, List.replicate dim 0, List.replicate dim (List.replicate dim 0)⟩

def quadConst (dim : ℕ) (c : ℤ) : QuadFormData :=
  ⟨c, List.replicate dim 0, List.replicate dim 0, List.replicate dim (List.replicate dim 0)⟩

def quadOfAff (dim : ℕ) (a : AffForm) : QuadFormData :=
  ⟨a.const, List.ofFn fun i : Fin dim => a.coeffs.getD i.val 0,
    List.replicate dim 0, List.replicate dim (List.replicate dim 0)⟩

/-- Exact product of two affine forms `a(z) * b(z)` represented in the integral binomial basis
`{1, z_i, C(z_i, 2), z_i * z_j}` via `z_i^2 = 2 * C(z_i, 2) + z_i`. -/
def affMulToQuad (dim : ℕ) (a b : AffForm) : QuadFormData :=
  let ca := a.const
  let cb := b.const
  let lin : List ℤ := List.ofFn fun i : Fin dim =>
    let ai := a.coeffs.getD i.val 0
    let bi := b.coeffs.getD i.val 0
    ca * bi + cb * ai + ai * bi
  let diagC2 : List ℤ := List.ofFn fun i : Fin dim =>
    2 * a.coeffs.getD i.val 0 * b.coeffs.getD i.val 0
  let cross : List (List ℤ) := List.ofFn fun i : Fin dim =>
    List.ofFn fun j : Fin dim =>
      if i.val < j.val then
        a.coeffs.getD i.val 0 * b.coeffs.getD j.val 0 +
        a.coeffs.getD j.val 0 * b.coeffs.getD i.val 0
      else 0
  ⟨ca * cb, lin, diagC2, cross⟩

/-- Exact square `(a(z))^2` as a `QuadFormData`. -/
def affSqToQuad (dim : ℕ) (a : AffForm) : QuadFormData :=
  affMulToQuad dim a a

/-- Exact binomial `a(z) * (a(z) - 1) / 2` as a `QuadFormData`.
Uses `c(c-1)/2` for the constant, `c * a_i + a_i(a_i - 1)/2` for `z_i`,
`a_i^2` for `C(z_i, 2)`, and `a_i * a_j` for `z_i * z_j` (`i < j`). -/
def affChoose2ToQuad (dim : ℕ) (a : AffForm) : QuadFormData :=
  let c := a.const
  let lin : List ℤ := List.ofFn fun i : Fin dim =>
    let ai := a.coeffs.getD i.val 0
    c * ai + ai * (ai - 1) / 2
  let diagC2 : List ℤ := List.ofFn fun i : Fin dim =>
    let ai := a.coeffs.getD i.val 0
    ai * ai
  let cross : List (List ℤ) := List.ofFn fun i : Fin dim =>
    List.ofFn fun j : Fin dim =>
      if i.val < j.val then a.coeffs.getD i.val 0 * a.coeffs.getD j.val 0 else 0
  ⟨c * (c - 1) / 2, lin, diagC2, cross⟩

def quadAdd (dim : ℕ) (p q : QuadFormData) : QuadFormData :=
  ⟨p.const + q.const,
   List.ofFn fun i : Fin dim => p.lin.getD i.val 0 + q.lin.getD i.val 0,
   List.ofFn fun i : Fin dim => p.diagC2.getD i.val 0 + q.diagC2.getD i.val 0,
   List.ofFn fun i : Fin dim =>
     List.ofFn fun j : Fin dim =>
       (p.cross.getD i.val []).getD j.val 0 + (q.cross.getD i.val []).getD j.val 0⟩

def quadScale (dim : ℕ) (k : ℤ) (q : QuadFormData) : QuadFormData :=
  ⟨k * q.const,
   List.ofFn fun i : Fin dim => k * q.lin.getD i.val 0,
   List.ofFn fun i : Fin dim => k * q.diagC2.getD i.val 0,
   List.ofFn fun i : Fin dim =>
     List.ofFn fun j : Fin dim => k * (q.cross.getD i.val []).getD j.val 0⟩

def quadSum (dim : ℕ) (qs : List QuadFormData) : QuadFormData :=
  qs.foldl (quadAdd dim) (quadZero dim)

private lemma int_two_mul_choose2 (z : ℤ) : 2 * (z * (z - 1) / 2) = z * z - z := by
  have heven : (2 : ℤ) ∣ z * (z - 1) := by
    rcases Int.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * k - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by ring⟩
  obtain ⟨m, hm⟩ := heven
  have hdiv : z * (z - 1) / 2 = m := by omega
  rw [hdiv]
  linarith

theorem quadZero_evalZ (dim : ℕ) (z : Fin dim → ℤ) :
    (quadZero dim).evalZ dim z = 0 := by
  unfold quadZero QuadFormData.evalZ
  simp

theorem quadZero_evalR (dim : ℕ) (x : Fin dim → ℝ) :
    (quadZero dim).evalR dim x = 0 := by
  unfold quadZero QuadFormData.evalR QuadFormData.matQ QuadFormData.linQ QuadFormData.constQ
  simp

theorem quadConst_evalZ (dim : ℕ) (c : ℤ) (z : Fin dim → ℤ) :
    (quadConst dim c).evalZ dim z = c := by
  unfold quadConst QuadFormData.evalZ
  simp

theorem quadOfAff_evalZ (dim : ℕ) (a : AffForm) (z : Fin dim → ℤ) :
    (quadOfAff dim a).evalZ dim z = a.evalZ dim z := by
  unfold quadOfAff QuadFormData.evalZ AffForm.evalZ
  simp

theorem quadAdd_evalZ (dim : ℕ) (p q : QuadFormData) (z : Fin dim → ℤ) :
    (quadAdd dim p q).evalZ dim z = p.evalZ dim z + q.evalZ dim z := by
  unfold quadAdd QuadFormData.evalZ
  simp_rw [getD_ofFn_val]
  have hsum_cr : (∑ i : Fin dim, ∑ j : Fin dim,
      if i.val < j.val then ((p.cross.getD i.val []).getD j.val 0 + (q.cross.getD i.val []).getD j.val 0) * z i * z j else 0) =
      (∑ i : Fin dim, ∑ j : Fin dim, if i.val < j.val then (p.cross.getD i.val []).getD j.val 0 * z i * z j else 0) +
      (∑ i : Fin dim, ∑ j : Fin dim, if i.val < j.val then (q.cross.getD i.val []).getD j.val 0 * z i * z j else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have h1 : (∑ i : Fin dim, (p.lin.getD i.val 0 + q.lin.getD i.val 0) * z i) =
      (∑ i : Fin dim, p.lin.getD i.val 0 * z i) + (∑ i : Fin dim, q.lin.getD i.val 0 * z i) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
  have h2 : (∑ i : Fin dim, (p.diagC2.getD i.val 0 + q.diagC2.getD i.val 0) * (z i * (z i - 1) / 2)) =
      (∑ i : Fin dim, p.diagC2.getD i.val 0 * (z i * (z i - 1) / 2)) +
      (∑ i : Fin dim, q.diagC2.getD i.val 0 * (z i * (z i - 1) / 2)) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
  rw [h1, h2, hsum_cr]
  ring

theorem quadAdd_evalR (dim : ℕ) (p q : QuadFormData) (x : Fin dim → ℝ) :
    (quadAdd dim p q).evalR dim x = p.evalR dim x + q.evalR dim x := by
  unfold quadAdd QuadFormData.evalR QuadFormData.matQ QuadFormData.linQ QuadFormData.constQ
  simp only [Matrix.of_apply, getD_ofFn_val]
  have hq1 : (∑ i : Fin dim, ∑ j : Fin dim,
      x i * ((if i.val = j.val then ((p.diagC2.getD i.val 0 + q.diagC2.getD i.val 0 : ℤ) : ℚ) / 2
              else if i.val < j.val then (((p.cross.getD i.val []).getD j.val 0 + (q.cross.getD i.val []).getD j.val 0 : ℤ) : ℚ) / 2
              else (((p.cross.getD j.val []).getD i.val 0 + (q.cross.getD j.val []).getD i.val 0 : ℤ) : ℚ) / 2 : ℚ) : ℝ) * x j) =
      (∑ i : Fin dim, ∑ j : Fin dim,
        x i * ((if i.val = j.val then ((p.diagC2.getD i.val 0 : ℤ) : ℚ) / 2
                else if i.val < j.val then (((p.cross.getD i.val []).getD j.val 0 : ℤ) : ℚ) / 2
                else (((p.cross.getD j.val []).getD i.val 0 : ℤ) : ℚ) / 2 : ℚ) : ℝ) * x j) +
      (∑ i : Fin dim, ∑ j : Fin dim,
        x i * ((if i.val = j.val then ((q.diagC2.getD i.val 0 : ℤ) : ℚ) / 2
                else if i.val < j.val then (((q.cross.getD i.val []).getD j.val 0 : ℤ) : ℚ) / 2
                else (((q.cross.getD j.val []).getD i.val 0 : ℤ) : ℚ) / 2 : ℚ) : ℝ) * x j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> push_cast <;> ring
  have hq2 : (∑ i : Fin dim, (((p.lin.getD i.val 0 + q.lin.getD i.val 0 : ℤ) : ℚ) -
        ((p.diagC2.getD i.val 0 + q.diagC2.getD i.val 0 : ℤ) : ℚ) / 2 : ℚ) * x i) =
      (∑ i : Fin dim, (((p.lin.getD i.val 0 : ℤ) : ℚ) - ((p.diagC2.getD i.val 0 : ℤ) : ℚ) / 2 : ℚ) * x i) +
      (∑ i : Fin dim, (((q.lin.getD i.val 0 : ℤ) : ℚ) - ((q.diagC2.getD i.val 0 : ℤ) : ℚ) / 2 : ℚ) * x i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring
  rw [hq1, hq2]
  push_cast; ring

theorem quadScale_evalZ (dim : ℕ) (k : ℤ) (q : QuadFormData) (z : Fin dim → ℤ) :
    (quadScale dim k q).evalZ dim z = k * q.evalZ dim z := by
  unfold quadScale QuadFormData.evalZ
  simp_rw [getD_ofFn_val]
  have hcr_mul : (∑ i : Fin dim, ∑ j : Fin dim,
      if i.val < j.val then (k * (q.cross.getD i.val []).getD j.val 0) * z i * z j else 0) =
      k * ∑ i : Fin dim, ∑ j : Fin dim,
        if i.val < j.val then (q.cross.getD i.val []).getD j.val 0 * z i * z j else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [hcr_mul]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  ring

theorem quadSum_evalZ (dim : ℕ) (qs : List QuadFormData) (z : Fin dim → ℤ) :
    (quadSum dim qs).evalZ dim z = (qs.map fun q => q.evalZ dim z).sum := by
  unfold quadSum
  suffices ∀ init, (qs.foldl (quadAdd dim) init).evalZ dim z =
      init.evalZ dim z + (qs.map fun q => q.evalZ dim z).sum by
    rw [this (quadZero dim), quadZero_evalZ, zero_add]
  induction qs with
  | nil => intro init; simp
  | cons q rest ih =>
    intro init
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, quadAdd_evalZ]
    ring

theorem quadSum_evalR (dim : ℕ) (qs : List QuadFormData) (x : Fin dim → ℝ) :
    (quadSum dim qs).evalR dim x = (qs.map fun q => q.evalR dim x).sum := by
  unfold quadSum
  suffices ∀ init, (qs.foldl (quadAdd dim) init).evalR dim x =
      init.evalR dim x + (qs.map fun q => q.evalR dim x).sum by
    rw [this (quadZero dim), quadZero_evalR, zero_add]
  induction qs with
  | nil => intro init; simp
  | cons q rest ih =>
    intro init
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, quadAdd_evalR]
    ring

theorem affMulToQuad_evalZ (dim : ℕ) (a b : AffForm) (z : Fin dim → ℤ) :
    (affMulToQuad dim a b).evalZ dim z = a.evalZ dim z * b.evalZ dim z := by
  unfold affMulToQuad QuadFormData.evalZ AffForm.evalZ
  dsimp only
  simp_rw [getD_ofFn_val]
  -- Expand RHS `(a.const + ∑ ai z_i) * (b.const + ∑ bi z_i)`
  have hprod : (∑ i : Fin dim, a.coeffs.getD i.val 0 * z i) *
      (∑ j : Fin dim, b.coeffs.getD j.val 0 * z j) =
      (∑ i : Fin dim, a.coeffs.getD i.val 0 * b.coeffs.getD i.val 0 * z i * z i) +
      (∑ i : Fin dim, ∑ j : Fin dim,
        if i.val < j.val then
          (a.coeffs.getD i.val 0 * b.coeffs.getD j.val 0 +
           a.coeffs.getD j.val 0 * b.coeffs.getD i.val 0) * z i * z j
        else 0) := by
    rw [Finset.sum_mul_sum]
    have hsplit : ∀ i j : Fin dim,
        a.coeffs.getD i.val 0 * z i * (b.coeffs.getD j.val 0 * z j) =
        (if i.val = j.val then a.coeffs.getD i.val 0 * b.coeffs.getD i.val 0 * z i * z i else 0) +
        (if i.val < j.val then a.coeffs.getD i.val 0 * b.coeffs.getD j.val 0 * z i * z j else 0) +
        (if j.val < i.val then a.coeffs.getD i.val 0 * b.coeffs.getD j.val 0 * z i * z j else 0) := by
      intro i j
      by_cases h1 : i.val = j.val
      · obtain rfl : i = j := Fin.ext h1
        simp only [↓reduceIte, lt_irrefl, add_zero]; ring
      · by_cases h2 : i.val < j.val
        · have h3 : ¬ j.val < i.val := by omega
          simp only [h1, h2, h3, ↓reduceIte, zero_add, add_zero]; ring
        · have h3 : j.val < i.val := by omega
          simp only [h1, h2, h3, ↓reduceIte, zero_add]; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hdiag_eq : (∑ i : Fin dim, ∑ j : Fin dim,
        if i.val = j.val then a.coeffs.getD i.val 0 * b.coeffs.getD i.val 0 * z i * z i else 0) =
        ∑ i : Fin dim, a.coeffs.getD i.val 0 * b.coeffs.getD i.val 0 * z i * z i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hne; rw [if_neg (fun h => hne (Fin.ext h.symm))]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hswap : (∑ i : Fin dim, ∑ j : Fin dim,
        if j.val < i.val then a.coeffs.getD i.val 0 * b.coeffs.getD j.val 0 * z i * z j else 0) =
        ∑ i : Fin dim, ∑ j : Fin dim,
          if i.val < j.val then a.coeffs.getD j.val 0 * b.coeffs.getD i.val 0 * z i * z j else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [hdiag_eq, hswap, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have hdiag_comb : (∑ i : Fin dim,
      (a.const * b.coeffs.getD i.val 0 + b.const * a.coeffs.getD i.val 0 +
        a.coeffs.getD i.val 0 * b.coeffs.getD i.val 0) * z i) +
      (∑ i : Fin dim, 2 * a.coeffs.getD i.val 0 * b.coeffs.getD i.val 0 * (z i * (z i - 1) / 2)) =
      a.const * (∑ i : Fin dim, b.coeffs.getD i.val 0 * z i) +
      b.const * (∑ i : Fin dim, a.coeffs.getD i.val 0 * z i) +
      (∑ i : Fin dim, a.coeffs.getD i.val 0 * b.coeffs.getD i.val 0 * z i * z i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc2 := int_two_mul_choose2 (z i)
    have h2 : 2 * a.coeffs.getD i.val 0 * b.coeffs.getD i.val 0 * (z i * (z i - 1) / 2) =
        a.coeffs.getD i.val 0 * b.coeffs.getD i.val 0 * (2 * (z i * (z i - 1) / 2)) := by ring
    rw [h2, hc2]
    ring
  have hcr_simp : (∑ i : Fin dim, ∑ j : Fin dim,
      if i.val < j.val then
        (if i.val < j.val then
          a.coeffs.getD i.val 0 * b.coeffs.getD j.val 0 +
          a.coeffs.getD j.val 0 * b.coeffs.getD i.val 0
        else 0) * z i * z j
      else 0) =
      ∑ i : Fin dim, ∑ j : Fin dim,
        if i.val < j.val then
          (a.coeffs.getD i.val 0 * b.coeffs.getD j.val 0 +
           a.coeffs.getD j.val 0 * b.coeffs.getD i.val 0) * z i * z j
        else 0 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> rfl
  rw [hcr_simp]
  linarith [hprod, hdiag_comb]

theorem affMulToQuad_evalR (dim : ℕ) (a b : AffForm) (x : Fin dim → ℝ) :
    (affMulToQuad dim a b).evalR dim x = a.evalR dim x * b.evalR dim x := by
  unfold affMulToQuad QuadFormData.evalR QuadFormData.matQ QuadFormData.linQ QuadFormData.constQ
    AffForm.evalR
  dsimp only
  simp only [Matrix.of_apply, getD_ofFn_val]
  have hquad_part : (∑ i : Fin dim, ∑ j : Fin dim,
      x i * ((if i.val = j.val then ((2 * a.coeffs.getD i.val 0 * b.coeffs.getD i.val 0 : ℤ) : ℚ) / 2
        else if i.val < j.val then
          (((if i.val < j.val then a.coeffs.getD i.val 0 * b.coeffs.getD j.val 0 +
             a.coeffs.getD j.val 0 * b.coeffs.getD i.val 0 else 0 : ℤ) : ℚ) / 2)
        else
          (((if j.val < i.val then a.coeffs.getD j.val 0 * b.coeffs.getD i.val 0 +
             a.coeffs.getD i.val 0 * b.coeffs.getD j.val 0 else 0 : ℤ) : ℚ) / 2) : ℚ) : ℝ) * x j) =
      (∑ i : Fin dim, (a.coeffs.getD i.val 0 : ℝ) * x i) *
      (∑ j : Fin dim, (b.coeffs.getD j.val 0 : ℝ) * x j) := by
    have hcell : ∀ i j : Fin dim,
        x i * ((if i.val = j.val then ((2 * a.coeffs.getD i.val 0 * b.coeffs.getD i.val 0 : ℤ) : ℚ) / 2
          else if i.val < j.val then
            (((if i.val < j.val then a.coeffs.getD i.val 0 * b.coeffs.getD j.val 0 +
               a.coeffs.getD j.val 0 * b.coeffs.getD i.val 0 else 0 : ℤ) : ℚ) / 2)
          else
            (((if j.val < i.val then a.coeffs.getD j.val 0 * b.coeffs.getD i.val 0 +
               a.coeffs.getD i.val 0 * b.coeffs.getD j.val 0 else 0 : ℤ) : ℚ) / 2) : ℚ) : ℝ) * x j =
        ((a.coeffs.getD i.val 0 : ℝ) * (b.coeffs.getD j.val 0 : ℝ) +
         (a.coeffs.getD j.val 0 : ℝ) * (b.coeffs.getD i.val 0 : ℝ)) / 2 * x i * x j := by
      intro i j
      by_cases h1 : i.val = j.val
      · obtain rfl : i = j := Fin.ext h1
        simp only [↓reduceIte]; push_cast; ring
      · by_cases h2 : i.val < j.val
        · simp only [h1, h2, ↓reduceIte]; push_cast; ring
        · have h3 : j.val < i.val := by omega
          simp only [h1, h2, h3, ↓reduceIte]; push_cast; ring
    simp_rw [hcell]
    have hsplit : (∑ i : Fin dim, ∑ j : Fin dim,
        ((a.coeffs.getD i.val 0 : ℝ) * (b.coeffs.getD j.val 0 : ℝ) +
         (a.coeffs.getD j.val 0 : ℝ) * (b.coeffs.getD i.val 0 : ℝ)) / 2 * x i * x j) =
        (∑ i : Fin dim, ∑ j : Fin dim,
          ((a.coeffs.getD i.val 0 : ℝ) * x i) * ((b.coeffs.getD j.val 0 : ℝ) * x j) / 2) +
        (∑ i : Fin dim, ∑ j : Fin dim,
          ((a.coeffs.getD j.val 0 : ℝ) * x j) * ((b.coeffs.getD i.val 0 : ℝ) * x i) / 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsplit]
    have hswap : (∑ i : Fin dim, ∑ j : Fin dim,
        ((a.coeffs.getD j.val 0 : ℝ) * x j) * ((b.coeffs.getD i.val 0 : ℝ) * x i) / 2) =
        ∑ i : Fin dim, ∑ j : Fin dim,
          ((a.coeffs.getD i.val 0 : ℝ) * x i) * ((b.coeffs.getD j.val 0 : ℝ) * x j) / 2 :=
      Finset.sum_comm
    rw [hswap, ← Finset.sum_add_distrib]
    have hhalf : (∑ i : Fin dim,
        ((∑ j : Fin dim, ((a.coeffs.getD i.val 0 : ℝ) * x i) * ((b.coeffs.getD j.val 0 : ℝ) * x j) / 2) +
         (∑ j : Fin dim, ((a.coeffs.getD i.val 0 : ℝ) * x i) * ((b.coeffs.getD j.val 0 : ℝ) * x j) / 2))) =
        ∑ i : Fin dim, ∑ j : Fin dim,
          ((a.coeffs.getD i.val 0 : ℝ) * x i) * ((b.coeffs.getD j.val 0 : ℝ) * x j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hhalf, Finset.sum_mul_sum]
  have hlin_part : (∑ i : Fin dim,
      ((((a.const * b.coeffs.getD i.val 0 + b.const * a.coeffs.getD i.val 0 +
          a.coeffs.getD i.val 0 * b.coeffs.getD i.val 0 : ℤ) : ℚ) -
        ((2 * a.coeffs.getD i.val 0 * b.coeffs.getD i.val 0 : ℤ) : ℚ) / 2 : ℚ) : ℝ) * x i) =
      (a.const : ℝ) * (∑ i : Fin dim, (b.coeffs.getD i.val 0 : ℝ) * x i) +
      (b.const : ℝ) * (∑ i : Fin dim, (a.coeffs.getD i.val 0 : ℝ) * x i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring
  rw [hquad_part, hlin_part]
  push_cast; ring

theorem affSqToQuad_evalZ (dim : ℕ) (a : AffForm) (z : Fin dim → ℤ) :
    (affSqToQuad dim a).evalZ dim z = (a.evalZ dim z) ^ 2 := by
  rw [affSqToQuad, affMulToQuad_evalZ, sq]

theorem affSqToQuad_evalR (dim : ℕ) (a : AffForm) (x : Fin dim → ℝ) :
    (affSqToQuad dim a).evalR dim x = (a.evalR dim x) ^ 2 := by
  rw [affSqToQuad, affMulToQuad_evalR, sq]

theorem affSqToQuad_evalR_nonneg (dim : ℕ) (a : AffForm) (x : Fin dim → ℝ) :
    0 ≤ (affSqToQuad dim a).evalR dim x := by
  rw [affSqToQuad_evalR]; exact sq_nonneg _

theorem affChoose2ToQuad_evalZ (dim : ℕ) (a : AffForm) (z : Fin dim → ℤ) :
    (affChoose2ToQuad dim a).evalZ dim z = a.evalZ dim z * (a.evalZ dim z - 1) / 2 := by
  have h2 : 2 * (affChoose2ToQuad dim a).evalZ dim z =
      2 * (a.evalZ dim z * (a.evalZ dim z - 1) / 2) := by
    rw [int_two_mul_choose2]
    have hsq := affSqToQuad_evalZ dim a z
    rw [sq] at hsq
    rw [← hsq]
    unfold affChoose2ToQuad affSqToQuad affMulToQuad QuadFormData.evalZ AffForm.evalZ
    dsimp only
    simp_rw [getD_ofFn_val]
    have hc0 := int_two_mul_choose2 a.const
    have hsum_lin : 2 * (∑ i : Fin dim, (a.const * a.coeffs.getD i.val 0 +
        a.coeffs.getD i.val 0 * (a.coeffs.getD i.val 0 - 1) / 2) * z i) =
        (∑ i : Fin dim, (a.const * a.coeffs.getD i.val 0 + a.const * a.coeffs.getD i.val 0 +
          a.coeffs.getD i.val 0 * a.coeffs.getD i.val 0) * z i) -
        (∑ i : Fin dim, a.coeffs.getD i.val 0 * z i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := int_two_mul_choose2 (a.coeffs.getD i.val 0)
      have hmul := congrArg (· * z i) hi
      linarith [hmul]
    have hsum_diag : 2 * (∑ i : Fin dim, a.coeffs.getD i.val 0 * a.coeffs.getD i.val 0 * (z i * (z i - 1) / 2)) =
        ∑ i : Fin dim, 2 * a.coeffs.getD i.val 0 * a.coeffs.getD i.val 0 * (z i * (z i - 1) / 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hsum_cr : 2 * (∑ i : Fin dim, ∑ j : Fin dim,
        if i.val < j.val then (if i.val < j.val then a.coeffs.getD i.val 0 * a.coeffs.getD j.val 0 else 0) * z i * z j else 0) =
        ∑ i : Fin dim, ∑ j : Fin dim,
          if i.val < j.val then (if i.val < j.val then
            a.coeffs.getD i.val 0 * a.coeffs.getD j.val 0 +
            a.coeffs.getD j.val 0 * a.coeffs.getD i.val 0 else 0) * z i * z j else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    linarith [hc0, hsum_lin, hsum_diag, hsum_cr]
  omega

/-! ## Section 3: Integral Binomial Basis Decomposition (`quadToBasisTerms`) -/

/-- Basis monomial `z_i` as a `QuadFormData`. -/
def basisLinQF (dim idx : ℕ) : QuadFormData :=
  ⟨0, List.ofFn fun i : Fin dim => if i.val = idx then 1 else 0,
    List.replicate dim 0, List.replicate dim (List.replicate dim 0)⟩

/-- Basis monomial `C(z_i, 2) = z_i * (z_i - 1) / 2` as a `QuadFormData`. -/
def basisDiagC2QF (dim idx : ℕ) : QuadFormData :=
  ⟨0, List.replicate dim 0,
    List.ofFn fun i : Fin dim => if i.val = idx then 1 else 0,
    List.replicate dim (List.replicate dim 0)⟩

/-- Basis monomial `z_i * z_j` (`i < j`) as a `QuadFormData`. -/
def basisCrossQF (dim i₀ j₀ : ℕ) : QuadFormData :=
  ⟨0, List.replicate dim 0, List.replicate dim 0,
    List.ofFn fun i : Fin dim =>
      List.ofFn fun j : Fin dim => if i.val = i₀ ∧ j.val = j₀ then 1 else 0⟩

theorem basisLinQF_evalZ (dim : ℕ) (idx : Fin dim) (z : Fin dim → ℤ) :
    (basisLinQF dim idx.val).evalZ dim z = z idx := by
  unfold basisLinQF QuadFormData.evalZ
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, List.getElem?_ofFn,
    Fin.isLt, ↓reduceIte, Option.getD_some, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  rw [Finset.sum_eq_single idx]
  · simp
  · intro j _ hne
    have : j.val ≠ idx.val := fun h => hne (Fin.ext h)
    simp [this]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem basisDiagC2QF_evalZ (dim : ℕ) (idx : Fin dim) (z : Fin dim → ℤ) :
    (basisDiagC2QF dim idx.val).evalZ dim z = z idx * (z idx - 1) / 2 := by
  unfold basisDiagC2QF QuadFormData.evalZ
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, List.getElem?_ofFn,
    Fin.isLt, ↓reduceIte, Option.getD_some, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  rw [Finset.sum_eq_single idx]
  · simp
  · intro j _ hne
    have : j.val ≠ idx.val := fun h => hne (Fin.ext h)
    simp [this]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem basisCrossQF_evalZ (dim : ℕ) (i₀ j₀ : Fin dim) (hlt : i₀.val < j₀.val) (z : Fin dim → ℤ) :
    (basisCrossQF dim i₀.val j₀.val).evalZ dim z = z i₀ * z j₀ := by
  unfold basisCrossQF QuadFormData.evalZ
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, List.getElem?_ofFn,
    Fin.isLt, ↓reduceIte, Option.getD_some, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single j₀]
    · simp [hlt]
    · intro j _ hne
      have : j.val ≠ j₀.val := fun he => hne (Fin.ext he)
      by_cases h : i₀.val < j.val
      · simp [h, this]
      · simp [h]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro i _ hne
    refine Finset.sum_eq_zero fun j _ => ?_
    have : i.val ≠ i₀.val := fun he => hne (Fin.ext he)
    by_cases h : i.val < j.val
    · simp [h, this]
    · simp [h]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Decompose `q : QuadFormData` into `(q.const, terms)` where each `(a_r, P_r)` in `terms`
is a coefficient times a single integral-basis monomial (`z_i`, `C(z_i, 2)`, or `z_i * z_j`). -/
def quadToBasisTerms (dim : ℕ) (q : QuadFormData) : ℤ × List (ℤ × QuadFormData) :=
  let linTerms : List (ℤ × QuadFormData) :=
    (List.finRange dim).map fun i => (q.lin.getD i.val 0, basisLinQF dim i.val)
  let diagTerms : List (ℤ × QuadFormData) :=
    (List.finRange dim).map fun i => (q.diagC2.getD i.val 0, basisDiagC2QF dim i.val)
  let crossTerms : List (ℤ × QuadFormData) :=
    (List.finRange dim).flatMap fun i =>
      ((List.finRange dim).filter fun j => i.val < j.val).map fun j =>
        ((q.cross.getD i.val []).getD j.val 0, basisCrossQF dim i.val j.val)
  (q.const, linTerms ++ diagTerms ++ crossTerms)

theorem quadToBasisTerms_length_le (dim : ℕ) (q : QuadFormData) :
    (quadToBasisTerms dim q).2.length ≤ 2 * dim + dim * dim := by
  unfold quadToBasisTerms
  dsimp only
  simp only [List.length_append, List.length_map, List.length_finRange, List.length_flatMap]
  have hcr : ((List.finRange dim).map fun i =>
      ((List.finRange dim).filter fun j => decide (i.val < j.val)).length).sum ≤ dim * dim := by
    have hle : ∀ l : List (Fin dim),
        (l.map fun i => ((List.finRange dim).filter fun j => decide (i.val < j.val)).length).sum ≤
          l.length * dim := by
      intro l
      induction l with
      | nil => simp
      | cons a rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hf : ((List.finRange dim).filter fun j => decide (a.val < j.val)).length ≤ dim :=
          (List.length_filter_le _ _).trans (by simp)
        nlinarith
    simpa [List.length_finRange] using hle (List.finRange dim)
  omega

theorem quadToBasisTerms_evalZ (dim : ℕ) (q : QuadFormData) (z : Fin dim → ℤ) :
    q.evalZ dim z =
      (quadToBasisTerms dim q).1 +
        ((quadToBasisTerms dim q).2.map fun t => t.1 * t.2.evalZ dim z).sum := by
  unfold quadToBasisTerms
  dsimp only
  simp only [List.map_append, List.sum_append, List.map_map, List.map_flatMap]
  have hlin : ((List.finRange dim).map ((fun x : ℤ × QuadFormData =>
      x.1 * x.2.evalZ dim z) ∘ fun i => (q.lin.getD i.val 0, basisLinQF dim i.val))).sum =
      ∑ i : Fin dim, q.lin.getD i.val 0 * z i := by
    rw [Fin.sum_univ_def]
    exact congrArg List.sum (List.map_congr_left fun i _ => by
      simp [basisLinQF_evalZ])
  have hdiag : ((List.finRange dim).map ((fun x : ℤ × QuadFormData =>
      x.1 * x.2.evalZ dim z) ∘ fun i => (q.diagC2.getD i.val 0, basisDiagC2QF dim i.val))).sum =
      ∑ i : Fin dim, q.diagC2.getD i.val 0 * (z i * (z i - 1) / 2) := by
    rw [Fin.sum_univ_def]
    exact congrArg List.sum (List.map_congr_left fun i _ => by
      simp [basisDiagC2QF_evalZ])
  have hflat : ∀ (l : List (Fin dim)) (f : Fin dim → List ℤ),
      (l.flatMap f).sum = (l.map fun i => (f i).sum).sum := by
    intro l f
    induction l with
    | nil => simp
    | cons a r ih => simp [List.flatMap_cons, List.sum_append, ih]
  have hcr : ((List.finRange dim).flatMap fun i =>
      List.map ((fun t : ℤ × QuadFormData => t.1 * t.2.evalZ dim z) ∘
        fun j => ((q.cross.getD i.val []).getD j.val 0, basisCrossQF dim i.val j.val))
          ((List.finRange dim).filter fun j => decide (i.val < j.val))).sum =
      ∑ i : Fin dim, ∑ j : Fin dim,
        if i.val < j.val then (q.cross.getD i.val []).getD j.val 0 * z i * z j else 0 := by
    rw [hflat, Fin.sum_univ_def]
    refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
    rw [Fin.sum_univ_def]
    have hinner : ∀ l : List (Fin dim),
        ((l.filter fun j => decide (i.val < j.val)).map
          ((fun t : ℤ × QuadFormData => t.1 * t.2.evalZ dim z) ∘
            fun j => ((q.cross.getD i.val []).getD j.val 0, basisCrossQF dim i.val j.val))).sum =
        (l.map fun j => if i.val < j.val then (q.cross.getD i.val []).getD j.val 0 * z i * z j else 0).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a r ih =>
        by_cases h : i.val < a.val
        · simp only [List.filter_cons, h, decide_true, ↓reduceIte, List.map_cons, List.sum_cons,
            Function.comp_apply, basisCrossQF_evalZ dim i a h z, ih, mul_assoc]
        · simp only [List.filter_cons, h, decide_false, Bool.false_eq_true, ↓reduceIte,
            List.map_cons, List.sum_cons, zero_add, ih]
    exact hinner (List.finRange dim)
  rw [hlin, hdiag, hcr]
  unfold QuadFormData.evalZ
  ring

/-- Every basis monomial `P` produced by `quadToBasisTerms` satisfies `|P(z)| ≤ max C 1 ^ 2`
whenever `∀ i, |z i| ≤ C`! -/
theorem quadToBasisTerms_basis_bound (dim C : ℕ) (q : QuadFormData)
    {z : Fin dim → ℤ} (hz : ∀ i : Fin dim, |z i| ≤ (C : ℤ))
    {t : ℤ × QuadFormData} (ht : t ∈ (quadToBasisTerms dim q).2) :
    |t.2.evalZ dim z| ≤ ((max C 1 : ℕ) : ℤ) ^ 2 := by
  have hC1 : (1 : ℤ) ≤ ((max C 1 : ℕ) : ℤ) := by exact_mod_cast le_max_right C 1
  have hCC : (C : ℤ) ≤ ((max C 1 : ℕ) : ℤ) := by exact_mod_cast le_max_left C 1
  have hz' : ∀ i : Fin dim, |z i| ≤ ((max C 1 : ℕ) : ℤ) := fun i => (hz i).trans hCC
  unfold quadToBasisTerms at ht
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq] at ht
  rcases ht with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, j, hij, rfl⟩
  · rw [basisLinQF_evalZ]
    have := hz' i
    nlinarith [abs_nonneg (z i)]
  · rw [basisDiagC2QF_evalZ]
    have h2 := int_two_mul_choose2 (z i)
    have hzi := hz' i
    have hsq : |z i * z i - z i| ≤ 2 * ((max C 1 : ℕ) : ℤ) ^ 2 := by
      have h1 : |z i * z i| = |z i| * |z i| := abs_mul _ _
      calc |z i * z i - z i|
          ≤ |z i * z i| + |z i| := abs_sub _ _
        _ = |z i| * |z i| + |z i| := by rw [h1]
        _ ≤ ((max C 1 : ℕ) : ℤ) * ((max C 1 : ℕ) : ℤ) + ((max C 1 : ℕ) : ℤ) := by
              nlinarith [abs_nonneg (z i)]
        _ ≤ 2 * ((max C 1 : ℕ) : ℤ) ^ 2 := by nlinarith
    have h2abs : 2 * |z i * (z i - 1) / 2| = |z i * z i - z i| := by
      rw [← h2, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)]
    linarith
  · rw [basisCrossQF_evalZ dim i j hij z, abs_mul]
    have hi := hz' i
    have hj := hz' j
    nlinarith [abs_nonneg (z i), abs_nonneg (z j)]

/-! ## Section 4: `PosDef` and Explicit Gaussian Mass Bound -/

private lemma quadratic_part_of_evalR (dim : ℕ) (q : QuadFormData) (x : Fin dim → ℝ) :
    (∑ i : Fin dim, ∑ j : Fin dim, x i * ((q.matQ dim i j : ℚ) : ℝ) * x j) =
      (q.evalR dim x + q.evalR dim (-x)) / 2 - ((q.constQ : ℚ) : ℝ) := by
  unfold QuadFormData.evalR
  simp only [Pi.neg_apply, neg_mul, mul_neg, neg_neg, Finset.sum_neg_distrib]
  ring

/-- If a `NodeInput`'s real potential `potentialR` satisfies `c * ∑ i, (x i)^2 ≤ potentialR x`
for all `x` (or up to linear/constant terms, i.e., `c * ∑ i, (x i)^2 ≤ (potentialR x + potentialR (-x)) / 2 - potentialR 0`)
with `0 < c`, then `potentialMat` is strictly positive definite (`Matrix.PosDef`)! -/
theorem potential_posDef_of_lowerBound (inp : NodeInput) {c : ℝ} (hc : 0 < c)
    (hlb : ∀ x : Fin inp.dim → ℝ,
      c * ∑ i : Fin inp.dim, (x i) ^ 2 ≤
        (inp.potentialR x + inp.potentialR (-x)) / 2 - inp.potentialR 0) :
    (inp.potentialMat.map (Rat.cast : ℚ → ℝ)).PosDef := by
  have hsym : (inp.potentialMat.map (Rat.cast : ℚ → ℝ)).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_trivial,
      NodeInput.potentialMat, Matrix.of_apply]
    congr 1
    have hmap : (inp.quadTables.map fun t => t.qForm.matQ inp.dim j i / ((t.cutoff + 1 : ℕ) : ℚ)) =
        (inp.quadTables.map fun t => t.qForm.matQ inp.dim i j / ((t.cutoff + 1 : ℕ) : ℚ)) :=
      List.map_congr_left fun t _ => by rw [t.qForm.matQ_sym]
    rw [hmap]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hsym, fun x hx => ?_⟩
  have hform : star x ⬝ᵥ (inp.potentialMat.map (Rat.cast : ℚ → ℝ)).mulVec x =
      (inp.potentialR x + inp.potentialR (-x)) / 2 - inp.potentialR 0 := by
    have h1 : star x ⬝ᵥ (inp.potentialMat.map (Rat.cast : ℚ → ℝ)).mulVec x =
        ∑ i : Fin inp.dim, ∑ j : Fin inp.dim,
          x i * ((inp.potentialMat i j : ℚ) : ℝ) * x j := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Matrix.map_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    have hpot_quad : ∀ l : List QuadTableData,
        (∑ i : Fin inp.dim, ∑ j : Fin inp.dim,
          x i * (((l.map fun t => t.qForm.matQ inp.dim i j / ((t.cutoff + 1 : ℕ) : ℚ)).sum : ℚ) : ℝ) * x j) =
        ((l.map fun t => t.qForm.evalR inp.dim x / ((t.cutoff + 1 : ℕ) : ℝ)).sum +
         (l.map fun t => t.qForm.evalR inp.dim (-x) / ((t.cutoff + 1 : ℕ) : ℝ)).sum) / 2 -
         (l.map fun t => t.qForm.evalR inp.dim 0 / ((t.cutoff + 1 : ℕ) : ℝ)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons t rest ih =>
        simp only [List.map_cons, List.sum_cons, Rat.cast_add, Rat.cast_div, Rat.cast_natCast]
        have hsplit : (∑ i : Fin inp.dim, ∑ j : Fin inp.dim,
            x i * (((t.qForm.matQ inp.dim i j : ℚ) : ℝ) / ((t.cutoff + 1 : ℕ) : ℝ) +
              ((rest.map fun t' => t'.qForm.matQ inp.dim i j / ((t'.cutoff + 1 : ℕ) : ℚ)).sum : ℚ)) * x j) =
            (∑ i : Fin inp.dim, ∑ j : Fin inp.dim,
              x i * ((t.qForm.matQ inp.dim i j : ℚ) : ℝ) * x j) / ((t.cutoff + 1 : ℕ) : ℝ) +
            (∑ i : Fin inp.dim, ∑ j : Fin inp.dim,
              x i * ((rest.map fun t' => t'.qForm.matQ inp.dim i j / ((t'.cutoff + 1 : ℕ) : ℚ)).sum : ℚ) * x j) := by
          rw [Finset.sum_div, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_div, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsplit, ih, quadratic_part_of_evalR]
        have h0 : t.qForm.evalR inp.dim 0 = ((t.qForm.constQ : ℚ) : ℝ) := by
          simp [QuadFormData.evalR]
        rw [h0]
        ring
    unfold NodeInput.potentialMat NodeInput.potentialR
    simpa only [Matrix.of_apply] using hpot_quad inp.quadTables
  rw [hform]
  have hsum_pos : 0 < ∑ i : Fin inp.dim, (x i) ^ 2 := by
    have hne : ∃ i, x i ≠ 0 := by
      by_contra hall; push Not at hall; exact hx (funext hall)
    obtain ⟨i₀, hi₀⟩ := hne
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
      (Finset.single_le_sum (f := fun i => (x i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i₀))
  exact lt_of_lt_of_le (mul_pos hc hsum_pos) (hlb x)

/-- 1D Gaussian sum upper bound: for any `c > 0`, `shift : ℝ`,
`∑' n : ℤ, exp (-c * (n - shift)^2) ≤ 2 + 2 / √c` (or `≤ 3 + 2 / c` when `c ≤ 1`).
Using the elementary geometric-series bound `exp (-c * k^2) ≤ exp (-c * k)` for `k ≥ 1`:
`∑' n : ℤ, exp (-c * (n - shift)^2) ≤ 3 + 2 / c` for ALL `0 < c`! -/
theorem tsum_exp_neg_sq_shift_le {c : ℝ} (hc : 0 < c) (shift : ℝ) :
    Summable (fun n : ℤ => Real.exp (-c * ((n : ℝ) - shift) ^ 2)) ∧
    (∑' n : ℤ, Real.exp (-c * ((n : ℝ) - shift) ^ 2)) ≤ 3 + 2 / c := by
  let m : ℤ := ⌊shift⌋
  have hshift_lo : (m : ℝ) ≤ shift := Int.floor_le shift
  have hshift_hi : shift < (m : ℝ) + 1 := Int.lt_floor_add_one shift
  -- Shift the sum by `m`: `n = m + k`
  let f : ℤ → ℝ := fun k => Real.exp (-c * (((m + k : ℤ) : ℝ) - shift) ^ 2)
  have hdom : ∀ k : ℤ, f k ≤
      if k.natAbs ≤ 1 then (1 : ℝ)
      else Real.exp (-c * (((k.natAbs - 1 : ℕ) : ℝ))) := by
    intro k
    dsimp only [f]
    split_ifs with h01
    · exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (((m + k : ℤ) : ℝ) - shift)])
    · apply Real.exp_le_exp.mpr
      have hna_ge2 : 2 ≤ k.natAbs := by omega
      have hdist : ((k.natAbs - 1 : ℕ) : ℝ) ≤ |((m + k : ℤ) : ℝ) - shift| := by
        push_cast
        rcases lt_or_gt_of_ne (show k ≠ 0 by omega) with hlt | hgt
        · have hk1 : k ≤ -2 := by omega
          have hna : ((k.natAbs - 1 : ℕ) : ℝ) = -(k : ℝ) - 1 := by
            have hcast : ((k.natAbs : ℕ) : ℤ) = -k := by omega
            have hreal : ((k.natAbs : ℕ) : ℝ) = -(k : ℝ) := by
              rw [← Int.cast_natCast, hcast]; push_cast; rfl
            rw [Nat.cast_sub (by omega : 1 ≤ k.natAbs), Nat.cast_one, hreal]
          rw [hna, abs_of_nonpos (by linarith)]
          linarith
        · have hk2 : 2 ≤ k := by omega
          have hna : ((k.natAbs - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            have hcast : ((k.natAbs : ℕ) : ℤ) = k := by omega
            have hreal : ((k.natAbs : ℕ) : ℝ) = (k : ℝ) := by
              rw [← Int.cast_natCast, hcast]
            rw [Nat.cast_sub (by omega : 1 ≤ k.natAbs), Nat.cast_one, hreal]
          rw [hna, abs_of_nonneg (by linarith)]
          linarith
      have hge1 : (1 : ℝ) ≤ ((k.natAbs - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ k.natAbs - 1 by omega)
      have hsq : ((k.natAbs - 1 : ℕ) : ℝ) ≤ (((m + k : ℤ) : ℝ) - shift) ^ 2 := by
        have h1 : ((k.natAbs - 1 : ℕ) : ℝ) ^ 2 ≤ |((m + k : ℤ) : ℝ) - shift| ^ 2 :=
          pow_le_pow_left₀ (by positivity) hdist 2
        rw [sq_abs] at h1
        nlinarith
      nlinarith
  let g : ℤ → ℝ := fun k =>
    if k.natAbs ≤ 1 then (1 : ℝ) else Real.exp (-c * ((k.natAbs - 1 : ℕ) : ℝ))
  have hlt1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun j : ℕ => (Real.exp (-c)) ^ j) :=
    summable_geometric_of_lt_one (Real.exp_nonneg _) hlt1
  have hsum_nat : Summable (fun j : ℕ => g (j : ℤ)) := by
    have hshift : Summable (fun j : ℕ => (Real.exp (-c)) ^ (j + 1)) :=
      hgeom.comp_injective (add_left_injective 1)
    rw [← summable_nat_add_iff 2]
    refine Summable.of_nonneg_of_le (fun j => by dsimp only [g]; split_ifs <;> positivity)
      (fun j => ?_) hshift
    dsimp only [g]
    have hgt1 : ¬ ((j + 2 : ℕ) : ℤ).natAbs ≤ 1 := by omega
    rw [if_neg hgt1, ← Real.exp_nat_mul]
    apply le_of_eq; congr 1
    have : ((j + 2 : ℕ) : ℤ).natAbs - 1 = j + 1 := by omega
    rw [this]; push_cast; ring
  have hsum_neg : Summable (fun j : ℕ => g (-(j : ℤ) - 1)) := by
    have hshift : Summable (fun j : ℕ => (Real.exp (-c)) ^ (j + 1)) :=
      hgeom.comp_injective (add_left_injective 1)
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun j => by dsimp only [g]; split_ifs <;> positivity)
      (fun j => ?_) hshift
    dsimp only [g]
    have hgt1 : ¬ (-((j + 1 : ℕ) : ℤ) - 1).natAbs ≤ 1 := by omega
    rw [if_neg hgt1, ← Real.exp_nat_mul]
    apply le_of_eq; congr 1
    have : (-((j + 1 : ℕ) : ℤ) - 1).natAbs - 1 = j + 1 := by omega
    rw [this]; push_cast; ring
  have hg_sum : Summable g := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨hsum_nat, ?_⟩
    rw [← summable_nat_add_iff 1]
    refine hsum_neg.congr fun j => ?_
    congr 1; push_cast; ring
  have hf_sum : Summable f :=
    Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) hdom hg_sum
  have horig_sum : Summable (fun n : ℤ => Real.exp (-c * ((n : ℝ) - shift) ^ 2)) := by
    exact ((Equiv.addLeft m).summable_iff).mp hf_sum
  refine ⟨horig_sum, ?_⟩
  have heq : (∑' n : ℤ, Real.exp (-c * ((n : ℝ) - shift) ^ 2)) = ∑' k : ℤ, f k := by
    exact (Equiv.addLeft m).tsum_eq (fun n : ℤ => Real.exp (-c * ((n : ℝ) - shift) ^ 2)) |>.symm
  rw [heq]
  have hle_g : (∑' k : ℤ, f k) ≤ ∑' k : ℤ, g k := hf_sum.tsum_le_tsum hdom hg_sum
  have hge_split : (∑' k : ℤ, g k) =
      (∑' j : ℕ, g (j : ℤ)) + (∑' j : ℕ, g (-(j : ℤ) - 1)) := by
    have h := tsum_of_nat_of_neg_add_one hsum_nat (hsum_neg.congr fun j => by congr 1; ring)
    refine h.trans ?_
    congr 1
    exact tsum_congr fun j => by congr 1; ring
  have hpos_val : (∑' j : ℕ, g (j : ℤ)) = 2 + ∑' j : ℕ, (Real.exp (-c)) ^ (j + 1) := by
    have hsum1 : Summable (fun j : ℕ => g ((j + 1 : ℕ) : ℤ)) :=
      hsum_nat.comp_injective (add_left_injective 1)
    rw [hsum_nat.tsum_eq_zero_add, hsum1.tsum_eq_zero_add]
    have hg0 : g ((0 : ℕ) : ℤ) = 1 := by simp [g]
    have hg1 : g ((0 + 1 : ℕ) : ℤ) = 1 := by simp [g]
    rw [hg0, hg1]
    have hrest : (fun j : ℕ => g ((j + 1 + 1 : ℕ) : ℤ)) = fun j : ℕ => (Real.exp (-c)) ^ (j + 1) := by
      ext j
      dsimp only [g]
      have hgt1 : ¬ ((j + 1 + 1 : ℕ) : ℤ).natAbs ≤ 1 := by omega
      rw [if_neg hgt1, ← Real.exp_nat_mul]
      congr 1
      have : ((j + 1 + 1 : ℕ) : ℤ).natAbs - 1 = j + 1 := by omega
      rw [this]; push_cast; ring
    rw [hrest]; ring
  have hneg_val : (∑' j : ℕ, g (-(j : ℤ) - 1)) = 1 + ∑' j : ℕ, (Real.exp (-c)) ^ (j + 1) := by
    rw [hsum_neg.tsum_eq_zero_add]
    have hgm1 : g (-((0 : ℕ) : ℤ) - 1) = 1 := by simp [g]
    rw [hgm1]
    have hrest : (fun j : ℕ => g (-((j + 1 : ℕ) : ℤ) - 1)) = fun j : ℕ => (Real.exp (-c)) ^ (j + 1) := by
      ext j
      dsimp only [g]
      have hgt1 : ¬ (-((j + 1 : ℕ) : ℤ) - 1).natAbs ≤ 1 := by omega
      rw [if_neg hgt1, ← Real.exp_nat_mul]
      congr 1
      have : (-((j + 1 : ℕ) : ℤ) - 1).natAbs - 1 = j + 1 := by omega
      rw [this]; push_cast; ring
    rw [hrest]
  have htail_le : (∑' j : ℕ, (Real.exp (-c)) ^ (j + 1)) ≤ 1 / c := by
    have hfact : (∑' j : ℕ, (Real.exp (-c)) ^ (j + 1)) =
        Real.exp (-c) * ∑' j : ℕ, (Real.exp (-c)) ^ j := by
      simp_rw [pow_succ', tsum_mul_left]
    rw [hfact, tsum_geometric_of_lt_one (Real.exp_nonneg _) hlt1]
    have hexp_ge : 1 + c ≤ Real.exp c := by linarith [Real.add_one_le_exp c]
    have hden_pos : 0 < 1 - Real.exp (-c) := by linarith
    rw [← div_eq_mul_inv, div_le_div_iff₀ hden_pos hc]
    have hmul : Real.exp (-c) * Real.exp c = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (-c)]
  have hdiv : (2 : ℝ) / c = 2 * (1 / c) := by ring
  linarith [hle_g, hge_split, hpos_val, hneg_val, htail_le, hdiv]

private lemma prod_tsum_fin {dim : ℕ} (u : Fin dim → ℤ → ℝ)
    (hnn : ∀ i n, 0 ≤ u i n) (hsum : ∀ i, Summable (u i)) :
    Summable (fun z : Fin dim → ℤ => ∏ i : Fin dim, u i (z i)) ∧
    (∑' z : Fin dim → ℤ, ∏ i : Fin dim, u i (z i)) = ∏ i : Fin dim, ∑' n : ℤ, u i n := by
  induction dim with
  | zero =>
    refine ⟨summable_of_hasFiniteSupport (Set.toFinite _), ?_⟩
    rw [tsum_fintype, Finset.univ_unique]
    simp
  | succ d ih =>
    obtain ⟨ih_sum, ih_eq⟩ := ih (fun i => u i.succ) (fun i => hnn i.succ) (fun i => hsum i.succ)
    let f0 : ℤ → ℝ := u 0
    let frest : (Fin d → ℤ) → ℝ := fun z => ∏ i : Fin d, u i.succ (z i)
    have hprod_sum : Summable (fun p : ℤ × (Fin d → ℤ) => f0 p.1 * frest p.2) :=
      Summable.mul_of_nonneg (hsum 0) ih_sum (hnn 0)
        (fun z => Finset.prod_nonneg fun i _ => hnn i.succ (z i))
    let e : (Fin (d + 1) → ℤ) ≃ ℤ × (Fin d → ℤ) :=
      { toFun := fun z => (z 0, fun i => z i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun z => funext (Fin.cases rfl (fun _ => rfl))
        right_inv := fun ⟨_, _⟩ => rfl }
    have hcomp_eq : ∀ z : Fin (d + 1) → ℤ, (∏ i : Fin (d + 1), u i (z i)) =
        f0 (e z).1 * frest (e z).2 := fun z =>
      Fin.prod_univ_succ (fun i => u i (z i))
    have hmain_sum : Summable (fun z : Fin (d + 1) → ℤ => ∏ i : Fin (d + 1), u i (z i)) := by
      have hfun : (fun z : Fin (d + 1) → ℤ => ∏ i : Fin (d + 1), u i (z i)) =
          (fun p : ℤ × (Fin d → ℤ) => f0 p.1 * frest p.2) ∘ e := funext hcomp_eq
      rw [hfun]
      exact (e.summable_iff).mpr hprod_sum
    refine ⟨hmain_sum, ?_⟩
    simp_rw [hcomp_eq]
    rw [e.tsum_eq (fun p : ℤ × (Fin d → ℤ) => f0 p.1 * frest p.2),
      hprod_sum.tsum_prod' (fun b => ih_sum.mul_left (f0 b)), Fin.prod_univ_succ, ← ih_eq]
    simp_rw [tsum_mul_left]
    rw [tsum_mul_right]

/-- Multidimensional Gaussian sum bound from a separable lower bound:
if `∀ z : Fin dim → ℤ, ∑ i, c * ((z i : ℝ) - shift i)^2 ≤ f z`, then `exp (-f z)` is summable
with `∑' z, exp (-f z) ≤ (3 + 2 / c) ^ dim`! -/
theorem tsum_exp_neg_multi_le {dim : ℕ} {c : ℝ} (hc : 0 < c) (shift : Fin dim → ℝ)
    (f : (Fin dim → ℤ) → ℝ)
    (hlb : ∀ z : Fin dim → ℤ, ∑ i : Fin dim, c * ((z i : ℝ) - shift i) ^ 2 ≤ f z) :
    Summable (fun z : Fin dim → ℤ => Real.exp (-f z)) ∧
    (∑' z : Fin dim → ℤ, Real.exp (-f z)) ≤ (3 + 2 / c) ^ dim := by
  let u : Fin dim → ℤ → ℝ := fun i n => Real.exp (-c * ((n : ℝ) - shift i) ^ 2)
  let g : (Fin dim → ℤ) → ℝ := fun z => ∏ i : Fin dim, u i (z i)
  have hdom : ∀ z, Real.exp (-f z) ≤ g z := fun z => by
    dsimp only [g, u]
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    have := hlb z
    simp only [Finset.sum_neg_distrib, neg_mul]
    linarith
  have h1d : ∀ i : Fin dim, Summable (u i) :=
    fun i => (tsum_exp_neg_sq_shift_le hc (shift i)).1
  obtain ⟨hg_sum, hg_eq⟩ := prod_tsum_fin u (fun _ _ => Real.exp_nonneg _) h1d
  have hf_sum : Summable (fun z => Real.exp (-f z)) :=
    Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) hdom hg_sum
  refine ⟨hf_sum, ?_⟩
  have hle1 : (∑' z, Real.exp (-f z)) ≤ ∑' z, g z := hf_sum.tsum_le_tsum hdom hg_sum
  rw [hg_eq] at hle1
  refine hle1.trans ?_
  calc ∏ i : Fin dim, ∑' n : ℤ, u i n
      ≤ ∏ _i : Fin dim, (3 + 2 / c) :=
        Finset.prod_le_prod₀ (fun i _ => tsum_nonneg fun _ => Real.exp_nonneg _)
          (fun i _ => (tsum_exp_neg_sq_shift_le hc (shift i)).2)
    _ = (3 + 2 / c) ^ dim := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ## Section 5: `BinaryPT.P` Combinators for `AffForm` and `QuadFormData` -/

section PTCombinators

variable {I : Type} {X : I → Tree}

theorem affZero_P {dim : I → ℕ} (hd : P X dim) (hsd : Small X dim) :
    P X (fun i => affZero (dim i)) :=
  P.mkAffForm (P.const X 0)
    ((hd.ofFn (f := fun _ _ => (0 : ℤ)) hsd fun {_ _ _} _ _ _ => P.const _ 0).congr fun i => by
      simp [List.ofFn_const])

theorem affConst_P {dim : I → ℕ} {c : I → ℤ} (hd : P X dim) (hsd : Small X dim) (hc : P X c) :
    P X (fun i => affConst (dim i) (c i)) :=
  P.mkAffForm hc
    ((hd.ofFn (f := fun _ _ => (0 : ℤ)) hsd fun {_ _ _} _ _ _ => P.const _ 0).congr fun i => by
      simp [List.ofFn_const])

theorem affVar_P {dim idx : I → ℕ} (hd : P X dim) (hsd : Small X dim) (hi : P X idx) :
    P X (fun i => affVar (dim i) (idx i)) :=
  P.mkAffForm (P.const X 0)
    (hd.ofFn hsd fun {_ _ _} hσ _ hk =>
      (hk.finVal.eq (hi.pull hσ)).ite (P.const _ 1) (P.const _ 0))

theorem affAdd_P {dim : I → ℕ} {a b : I → AffForm}
    (hd : P X dim) (hsd : Small X dim) (ha : P X a) (hb : P X b) :
    P X (fun i => affAdd (dim i) (a i) (b i)) :=
  P.mkAffForm ((P.af_const ha).iadd (P.af_const hb))
    (hd.ofFn hsd fun {_ _ _} hσ _ hk =>
      ((P.af_coeffs (ha.pull hσ)).listGetD hk.finVal (P.const _ 0)).iadd
        ((P.af_coeffs (hb.pull hσ)).listGetD hk.finVal (P.const _ 0)))

theorem affSub_P {dim : I → ℕ} {a b : I → AffForm}
    (hd : P X dim) (hsd : Small X dim) (ha : P X a) (hb : P X b) :
    P X (fun i => affSub (dim i) (a i) (b i)) :=
  P.mkAffForm ((P.af_const ha).isub (P.af_const hb))
    (hd.ofFn hsd fun {_ _ _} hσ _ hk =>
      ((P.af_coeffs (ha.pull hσ)).listGetD hk.finVal (P.const _ 0)).isub
        ((P.af_coeffs (hb.pull hσ)).listGetD hk.finVal (P.const _ 0)))

theorem affScale_P {dim : I → ℕ} {k : I → ℤ} {a : I → AffForm}
    (hd : P X dim) (hsd : Small X dim) (hk : P X k) (ha : P X a) :
    P X (fun i => affScale (dim i) (k i) (a i)) :=
  P.mkAffForm (hk.imul (P.af_const ha))
    (hd.ofFn hsd fun {_ _ _} hσ _ hj =>
      (hk.pull hσ).imul ((P.af_coeffs (ha.pull hσ)).listGetD hj.finVal (P.const _ 0)))

theorem quadZero_P {dim : I → ℕ} (hd : P X dim) (hsd : Small X dim) :
    P X (fun i => quadZero (dim i)) := by
  have hrow : P X (fun i => List.replicate (dim i) (0 : ℤ)) :=
    (hd.ofFn (f := fun _ _ => (0 : ℤ)) hsd fun {_ _ _} _ _ _ => P.const _ 0).congr fun i => by
      simp [List.ofFn_const]
  have hmat : P X (fun i => List.replicate (dim i) (List.replicate (dim i) (0 : ℤ))) :=
    (hd.ofFn (f := fun i _ => List.replicate (dim i) (0 : ℤ)) hsd
      fun {_ _ _} hσ _ _ => hrow.pull hσ).congr fun i => by
      simp [List.ofFn_const]
  exact P.mkQuadFormData (P.const X 0) hrow hrow hmat

theorem affMulToQuad_P {dim : I → ℕ} {a b : I → AffForm}
    (hd : P X dim) (hsd : Small X dim) (ha : P X a) (hb : P X b) :
    P X (fun i => affMulToQuad (dim i) (a i) (b i)) := by
  have hconst := (P.af_const ha).imul (P.af_const hb)
  have hlin := hd.ofFn (f := fun i (k : Fin (dim i)) =>
      (a i).const * (b i).coeffs.getD k.val 0 + (b i).const * (a i).coeffs.getD k.val 0 +
        (a i).coeffs.getD k.val 0 * (b i).coeffs.getD k.val 0) hsd fun {_ _ _} hσ _ hk =>
    let ai := (P.af_coeffs (ha.pull hσ)).listGetD hk.finVal (P.const _ 0)
    let bi := (P.af_coeffs (hb.pull hσ)).listGetD hk.finVal (P.const _ 0)
    (((P.af_const (ha.pull hσ)).imul bi).iadd ((P.af_const (hb.pull hσ)).imul ai)).iadd (ai.imul bi)
  have hdiag := hd.ofFn (f := fun i (k : Fin (dim i)) =>
      2 * (a i).coeffs.getD k.val 0 * (b i).coeffs.getD k.val 0) hsd fun {_ _ _} hσ _ hk =>
    let ai := (P.af_coeffs (ha.pull hσ)).listGetD hk.finVal (P.const _ 0)
    let bi := (P.af_coeffs (hb.pull hσ)).listGetD hk.finVal (P.const _ 0)
    ((P.const _ 2).imul ai).imul bi
  have hcross := hd.ofFn (f := fun i (r : Fin (dim i)) =>
      List.ofFn fun c : Fin (dim i) =>
        if r.val < c.val then
          (a i).coeffs.getD r.val 0 * (b i).coeffs.getD c.val 0 +
          (a i).coeffs.getD c.val 0 * (b i).coeffs.getD r.val 0
        else 0) hsd fun {_ _ σ} hσ r hi =>
    (hd.pull hσ).ofFn (f := fun t (c : Fin (dim (σ t))) =>
      if (r t).val < c.val then
        (a (σ t)).coeffs.getD (r t).val 0 * (b (σ t)).coeffs.getD c.val 0 +
        (a (σ t)).coeffs.getD c.val 0 * (b (σ t)).coeffs.getD (r t).val 0
      else 0) (hsd.pull hσ) fun {_ _ _} hτ _ hj =>
      let hσ' := hσ.trans hτ
      let ai := (P.af_coeffs (ha.pull hσ')).listGetD (hi.pull hτ).finVal (P.const _ 0)
      let aj := (P.af_coeffs (ha.pull hσ')).listGetD hj.finVal (P.const _ 0)
      let bi := (P.af_coeffs (hb.pull hσ')).listGetD (hi.pull hτ).finVal (P.const _ 0)
      let bj := (P.af_coeffs (hb.pull hσ')).listGetD hj.finVal (P.const _ 0)
      ((hi.pull hτ).finVal.nlt hj.finVal).ite ((ai.imul bj).iadd (aj.imul bi)) (P.const _ 0)
  exact P.mkQuadFormData hconst hlin hdiag hcross

theorem affSqToQuad_P {dim : I → ℕ} {a : I → AffForm}
    (hd : P X dim) (hsd : Small X dim) (ha : P X a) :
    P X (fun i => affSqToQuad (dim i) (a i)) :=
  affMulToQuad_P hd hsd ha ha

theorem affChoose2ToQuad_P {dim : I → ℕ} {a : I → AffForm}
    (hd : P X dim) (hsd : Small X dim) (ha : P X a) :
    P X (fun i => affChoose2ToQuad (dim i) (a i)) := by
  have hconst := ((P.af_const ha).imul ((P.af_const ha).isub (P.const X 1))).idiv (P.const X 2)
  have hlin := hd.ofFn (f := fun i (k : Fin (dim i)) =>
      (a i).const * (a i).coeffs.getD k.val 0 +
        (a i).coeffs.getD k.val 0 * ((a i).coeffs.getD k.val 0 - 1) / 2) hsd fun {_ _ _} hσ _ hk =>
    let ai := (P.af_coeffs (ha.pull hσ)).listGetD hk.finVal (P.const _ 0)
    ((P.af_const (ha.pull hσ)).imul ai).iadd ((ai.imul (ai.isub (P.const _ 1))).idiv (P.const _ 2))
  have hdiag := hd.ofFn (f := fun i (k : Fin (dim i)) =>
      (a i).coeffs.getD k.val 0 * (a i).coeffs.getD k.val 0) hsd fun {_ _ _} hσ _ hk =>
    let ai := (P.af_coeffs (ha.pull hσ)).listGetD hk.finVal (P.const _ 0)
    ai.imul ai
  have hcross := hd.ofFn (f := fun i (r : Fin (dim i)) =>
      List.ofFn fun c : Fin (dim i) =>
        if r.val < c.val then (a i).coeffs.getD r.val 0 * (a i).coeffs.getD c.val 0 else 0) hsd fun {_ _ σ} hσ r hi =>
    (hd.pull hσ).ofFn (f := fun t (c : Fin (dim (σ t))) =>
      if (r t).val < c.val then
        (a (σ t)).coeffs.getD (r t).val 0 * (a (σ t)).coeffs.getD c.val 0
      else 0) (hsd.pull hσ) fun {_ _ _} hτ _ hj =>
      let hσ' := hσ.trans hτ
      let ai := (P.af_coeffs (ha.pull hσ')).listGetD (hi.pull hτ).finVal (P.const _ 0)
      let aj := (P.af_coeffs (ha.pull hσ')).listGetD hj.finVal (P.const _ 0)
      ((hi.pull hτ).finVal.nlt hj.finVal).ite (ai.imul aj) (P.const _ 0)
  exact P.mkQuadFormData hconst hlin hdiag hcross

theorem quadAdd_P {dim : I → ℕ} {p q : I → QuadFormData}
    (hd : P X dim) (hsd : Small X dim) (hp : P X p) (hq : P X q) :
    P X (fun i => quadAdd (dim i) (p i) (q i)) :=
  P.mkQuadFormData
    ((P.qf_const hp).iadd (P.qf_const hq))
    (hd.ofFn hsd fun {_ _ _} hσ _ hk =>
      ((P.qf_lin (hp.pull hσ)).listGetD hk.finVal (P.const _ 0)).iadd
        ((P.qf_lin (hq.pull hσ)).listGetD hk.finVal (P.const _ 0)))
    (hd.ofFn hsd fun {_ _ _} hσ _ hk =>
      ((P.qf_diagC2 (hp.pull hσ)).listGetD hk.finVal (P.const _ 0)).iadd
        ((P.qf_diagC2 (hq.pull hσ)).listGetD hk.finVal (P.const _ 0)))
    (hd.ofFn hsd fun {_ _ _} hσ _ hi =>
      (hd.pull hσ).ofFn (hsd.pull hσ) fun {_ _ _} hτ _ hj =>
        let hσ' := hσ.trans hτ
        (((P.qf_cross (hp.pull hσ')).listGetD (hi.pull hτ).finVal (P.const _ [])).listGetD hj.finVal (P.const _ 0)).iadd
          (((P.qf_cross (hq.pull hσ')).listGetD (hi.pull hτ).finVal (P.const _ [])).listGetD hj.finVal (P.const _ 0)))

theorem quadScale_P {dim : I → ℕ} {k : I → ℤ} {q : I → QuadFormData}
    (hd : P X dim) (hsd : Small X dim) (hk : P X k) (hq : P X q) :
    P X (fun i => quadScale (dim i) (k i) (q i)) :=
  P.mkQuadFormData
    (hk.imul (P.qf_const hq))
    (hd.ofFn hsd fun {_ _ _} hσ _ hj =>
      (hk.pull hσ).imul ((P.qf_lin (hq.pull hσ)).listGetD hj.finVal (P.const _ 0)))
    (hd.ofFn hsd fun {_ _ _} hσ _ hj =>
      (hk.pull hσ).imul ((P.qf_diagC2 (hq.pull hσ)).listGetD hj.finVal (P.const _ 0)))
    (hd.ofFn hsd fun {_ _ _} hσ _ hi =>
      (hd.pull hσ).ofFn (hsd.pull hσ) fun {_ _ _} hτ _ hj =>
        let hσ' := hσ.trans hτ
        (hk.pull hσ').imul
          (((P.qf_cross (hq.pull hσ')).listGetD (hi.pull hτ).finVal (P.const _ [])).listGetD hj.finVal (P.const _ 0)))

end PTCombinators

end Sqrt12.QuadFormBuild

#print axioms Sqrt12.QuadFormBuild.affMulToQuad_evalZ
#print axioms Sqrt12.QuadFormBuild.affMulToQuad_evalR
#print axioms Sqrt12.QuadFormBuild.affSqToQuad_evalR_nonneg
#print axioms Sqrt12.QuadFormBuild.affChoose2ToQuad_evalZ
#print axioms Sqrt12.QuadFormBuild.quadToBasisTerms_evalZ
#print axioms Sqrt12.QuadFormBuild.quadToBasisTerms_basis_bound
#print axioms Sqrt12.QuadFormBuild.potential_posDef_of_lowerBound
#print axioms Sqrt12.QuadFormBuild.tsum_exp_neg_multi_le
#print axioms Sqrt12.QuadFormBuild.affMulToQuad_P
#print axioms Sqrt12.QuadFormBuild.quadAdd_P
