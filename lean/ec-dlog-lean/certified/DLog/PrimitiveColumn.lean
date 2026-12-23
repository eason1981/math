/-
Adapted for Lean 4.30.0-rc2 from
https://github.com/kzoacn/math/blob/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/dlog/DLog/PrimitiveColumn.lean
Copyright (c) 2026 Kaiyi Zhang. MIT license in DLog/License.lean.
-/
import DLog.HKZOracle
import DLog.FastMatrix
import Mathlib.Data.Int.Order.Units
/-!
# Completing an integer vector by pairwise Bézout transformations

Accumulate the gcd of the entries processed so far in one distinguished
position. At every nontrivial step two columns are changed by a determinant
one matrix. The resulting first column is the input divided by its content.
-/

namespace DLog.PrimitiveColumn

open DLog.Realization Matrix

variable {n : ℕ}

private def mix (M : ZMat n) (i j : Fin n) (p q u v : ℤ) : ZMat n :=
  (M.updateCol i (p • M.col i + q • M.col j)).updateCol j (u • M.col i + v • M.col j)

private theorem mul_mix (M N : ZMat n) (i j : Fin n) (p q u v : ℤ) :
    M * mix N i j p q u v = mix (M * N) i j p q u v := by
  simp only [mix, mul_updateCol, mulVec_add, mulVec_smul]
  rfl

private theorem mix_unit {M : ZMat n} (hM : IsUnit M) {i j : Fin n} (hij : i ≠ j)
    {p q u v : ℤ} (hd : p * v - q * u = 1) : IsUnit (mix M i j p q u v) := by
  have h : mix M i j p q u v * mix 1 i j v (-q) (-u) p = M := by
    rw [mul_mix, mul_one]
    ext k l
    by_cases hi : l = i
    · subst l
      simp only [mix, updateCol_ne hij, updateCol_self, Pi.add_apply, Pi.smul_apply,
        col_apply, smul_eq_mul]
      linear_combination M k i * hd
    by_cases hj : l = j
    · subst l
      simp only [mix, updateCol_ne hij, updateCol_self, Pi.add_apply, Pi.smul_apply,
        col_apply, smul_eq_mul]
      linear_combination M k j * hd
    simp only [mix, updateCol_ne hi, updateCol_ne hj]
  rw [← h] at hM
  exact isUnit_of_mul_isUnit_left hM

private theorem bezout (a : ℤ) {b : ℤ} (hb : b ≠ 0) :
    let g := (Int.gcd a b : ℤ)
    a / g * Int.gcdA a b - b / g * (-Int.gcdB a b) = 1 := by
  let g := (Int.gcd a b : ℤ)
  have hg : g ≠ 0 := by
    intro h
    exact hb (Int.gcd_eq_zero_iff.mp (Int.ofNat_eq_zero.mp h)).2
  apply mul_left_cancel₀ hg
  rw [mul_sub, ← mul_assoc, ← mul_assoc, Int.mul_ediv_cancel' (Int.gcd_dvd_left a b),
    Int.mul_ediv_cancel' (Int.gcd_dvd_right a b), mul_neg, sub_neg_eq_add, mul_one]
  exact (Int.gcd_eq_gcd_ab a b).symm

private def step (z : Fin n → ℤ) (i : Fin n) (s : ℤ × ZMat n) (j : Fin n) :
    ℤ × ZMat n :=
  if j = i ∨ z j = 0 then s
  else
    let a := s.1
    let b := z j
    let g := (Int.gcd a b : ℤ)
    (g, FastMatrix.tabulate (mix s.2 i j (a / g) (b / g) (-Int.gcdB a b) (Int.gcdA a b)))

private theorem step_unit (z : Fin n → ℤ) (i j : Fin n) (s : ℤ × ZMat n)
    (h : IsUnit s.2) : IsUnit (step z i s j).2 := by
  rw [step]
  split
  · exact h
  · rename_i h'
    obtain ⟨hji, hb⟩ := not_or.mp h'
    simpa only [FastMatrix.tabulate_eq] using mix_unit h (Ne.symm hji) (bezout s.1 hb)

private theorem step_other (z : Fin n → ℤ) (i j : Fin n) (s : ℤ × ZMat n)
    {l : Fin n} (hi : l ≠ i) (hj : l ≠ j) (k : Fin n) :
    (step z i s j).2 k l = s.2 k l := by
  rw [step]
  split
  · rfl
  · simp only [FastMatrix.tabulate_eq, mix, updateCol_ne hi, updateCol_ne hj]

private theorem step_pivot (z : Fin n → ℤ) (i j : Fin n) (s : ℤ × ZMat n) (k : Fin n)
    (hji : j ≠ i) :
    (step z i s j).1 * (step z i s j).2 k i = s.1 * s.2 k i + z j * s.2 k j := by
  rw [step]
  split
  · rename_i h
    simp [h.resolve_left hji]
  · simp only [FastMatrix.tabulate_eq, mix, updateCol_ne hji.symm, updateCol_self,
      Pi.add_apply, Pi.smul_apply, col_apply, smul_eq_mul, mul_add, ← mul_assoc,
      Int.mul_ediv_cancel' (Int.gcd_dvd_left s.1 (z j)),
      Int.mul_ediv_cancel' (Int.gcd_dvd_right s.1 (z j))]

/-- After a pass through distinct indices, all other columns are still
coordinate vectors and the scaled pivot column contains the visited entries. -/
private theorem pass_spec (z : Fin n → ℤ) (i : Fin n) (l : List (Fin n)) (hn : l.Nodup) :
    let s := l.foldl (step z i) (z i, 1)
    IsUnit s.2 ∧
    (∀ j, j ≠ i → j ∉ l → ∀ k, s.2 k j = if k = j then 1 else 0) ∧
    ∀ k, s.1 * s.2 k i = if k = i ∨ k ∈ l then z k else 0 := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨isUnit_one, fun _ _ _ _ => Matrix.one_apply, ?_⟩
    intro k
    by_cases h : k = i <;> simp [h]
  | append_singleton l j ih =>
    have hn' := List.nodup_append_comm.mp hn
    rw [List.singleton_append, List.nodup_cons] at hn'
    obtain ⟨hu, hc, hp⟩ := ih hn'.2
    let s := l.foldl (step z i) (z i, 1)
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨step_unit z i j s hu, ?_, ?_⟩
    · intro m hi hm k
      simp only [List.mem_append, List.mem_singleton, not_or] at hm
      exact (step_other z i j s hi hm.2 k).trans (hc m hi hm.1 k)
    intro k
    by_cases hji : j = i
    · subst j
      by_cases hki : k = i <;> simpa [step, hki] using hp k
    rw [step_pivot z i j s k hji, hp k, hc j hji hn'.1 k]
    by_cases hkj : k = j
    · subst k
      simp [hji, hn'.1]
    simp [hkj]

@[macro_inline] private def finish (s : ℤ × ZMat n) (i : Fin n) : ZMat n :=
  if s.1 < 0 then FastMatrix.tabulate (s.2.updateCol i ((-1 : ℤ) • s.2.col i)) else s.2

private theorem finish_unit {s : ℤ × ZMat n} (i : Fin n) (h : IsUnit s.2) :
    IsUnit (finish s i) := by
  rw [finish]
  split
  · rw [FastMatrix.tabulate_eq, isUnit_iff_isUnit_det, det_updateCol_smul,
      show s.2.updateCol i (s.2.col i) = s.2 from updateCol_eq_self _ _, neg_one_mul]
    exact ((isUnit_iff_isUnit_det _).mp h).neg
  · exact h

private theorem finish_col (s : ℤ × ZMat n) (i k : Fin n) :
    (s.1.natAbs : ℤ) * finish s i k i = s.1 * s.2 k i := by
  rw [Int.natCast_natAbs, finish]
  split
  · rename_i h
    simp [abs_of_neg h]
  · rename_i h
    rw [abs_of_nonneg (le_of_not_gt h)]

/-- Complete a primitive vector to an integral basis. For a nonprimitive
nonzero input, complete its primitive part. The zero vector gives identity. -/
@[macro_inline] def extend (z : Fin n → ℤ) : ZMat n :=
  if hn : 0 < n then
    let i : Fin n := ⟨0, hn⟩
    finish ((List.finRange n).foldl (step z i) (z i, 1)) i
  else 1

/-- The pivot divides the input by a nonnegative integer factor. -/
theorem extend_spec (z : Fin n → ℤ) (i : Fin n) (hi : i.val = 0) :
    IsUnit (extend z) ∧ ∃ g : ℕ, ∀ k, (g : ℤ) * extend z k i = z k := by
  have hn : 0 < n := by simpa only [hi] using i.isLt
  have he : (⟨0, hn⟩ : Fin n) = i := Fin.ext hi.symm
  obtain ⟨hu, _, hp⟩ := pass_spec z i _ (List.nodup_finRange n)
  rw [extend, dif_pos hn]
  dsimp only
  rw [he]
  let s := (List.finRange n).foldl (step z i) (z i, 1)
  refine ⟨finish_unit i hu, s.1.natAbs, fun k => ?_⟩
  exact (finish_col _ i k).trans ((hp k).trans (if_pos (Or.inr (List.mem_finRange k))))

/-- The change of basis is unimodular in all dimensions, including zero. -/
theorem extend_unit (z : Fin n → ℤ) : IsUnit (extend z) := by
  by_cases hn : 0 < n
  · exact (extend_spec z ⟨0, hn⟩ rfl).1
  · simp [extend, hn]

/-- A common divisor of the input entries must be a unit when the input is
primitive. This forces the nonnegative factor in `extend_spec` to be one. -/
theorem extend_col {z : Fin n → ℤ} (hz : ∀ d : ℤ, (∀ k, d ∣ z k) → IsUnit d)
    (i : Fin n) (hi : i.val = 0) : (extend z).col i = z := by
  obtain ⟨g, hg⟩ := (extend_spec z i hi).2
  have hu := hz g fun k => ⟨extend z k i, (hg k).symm⟩
  have he : (g : ℤ) = 1 := by
    simpa using Int.isUnit_iff_abs_eq.mp hu
  funext k
  simpa only [he, one_mul, col_apply] using hg k

theorem extend_col_zero {z : Fin (n + 1) → ℤ}
    (hz : ∀ d : ℤ, (∀ k, d ∣ z k) → IsUnit d) : (extend z).col 0 = z :=
  extend_col hz 0 rfl

end DLog.PrimitiveColumn
