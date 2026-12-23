/-
Adapted for Lean 4.30.0-rc2 from
https://github.com/kzoacn/math/blob/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/dlog/DLog/RationalCenters.lean
Copyright (c) 2026 Kaiyi Zhang. MIT license in DLog/License.lean.
-/
import DLog.RationalGeometry
import DLog.SplitGeometry
import DLog.ExactBall

/-! # Rational enumeration centers and squared lengths -/

namespace DLog.RationalCenters

open Matrix Triangular SplitGeometry

variable {d n m : ℕ}

section Gram

private theorem last_zero {R : Mat (n + 1)} (hr : Positive R) (j : Fin n) :
    R (Fin.last n) j.castSucc = 0 := hr.upper (Fin.castSucc_lt_last j)

private theorem last_inv_zero {R : Mat (n + 1)} (hr : Positive R) (j : Fin n) :
    R⁻¹ (Fin.last n) j.castSucc = 0 := inv_upper hr (Fin.castSucc_lt_last j)

/-- In the last coordinate the solution of the normal equations is just
the last shift divided by the last diagonal. -/
theorem gram_last_center {R : Mat (n + 1)} (hr : Positive R) (c : V (n + 1)) :
    -((Rᵀ * R)⁻¹ *ᵥ (Rᵀ *ᵥ c)) (Fin.last n) =
      -c (Fin.last n) / R (Fin.last n) (Fin.last n) := by
  have ht : IsUnit Rᵀ.det := by
    rw [det_transpose]
    exact isUnit_iff_ne_zero.mpr hr.det_pos.ne'
  rw [mulVec_mulVec, Matrix.mul_inv_rev, Matrix.mul_assoc, nonsing_inv_mul _ ht, Matrix.mul_one]
  simp [mulVec, dotProduct, Fin.sum_univ_castSucc, last_inv_zero hr,
    inv_diag hr, div_eq_inv_mul]

/-- The last diagonal of the inverse Gram matrix is the reciprocal
of the squared Gram–Schmidt length. -/
theorem gram_last_sq {R : Mat (n + 1)} (hr : Positive R) :
    (((Rᵀ * R)⁻¹) (Fin.last n) (Fin.last n))⁻¹ = R (Fin.last n) (Fin.last n) ^ 2 := by
  rw [Matrix.mul_inv_rev, ← transpose_nonsing_inv, Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp [last_inv_zero hr, inv_diag hr, sq]

theorem gram_cut {R : Mat (n + 1)} (hr : Positive R) :
    cut (Rᵀ * R) = (cut R)ᵀ * cut R := by
  ext i j
  change (Rᵀ * R) i.castSucc j.castSucc = _
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [transpose_apply, last_zero hr, zero_mul, add_zero]
  rfl

theorem gram_shift {R : Mat (n + 1)} (hr : Positive R) (c : V (n + 1)) (i : ℤ) :
    shifted (Rᵀ * R) (Rᵀ *ᵥ c) i = (cut R)ᵀ *ᵥ shifted R c i := by
  funext j
  simp only [shifted, Matrix.mul_apply, mulVec, dotProduct, transpose_apply, cut, submatrix_apply,
    Fin.sum_univ_castSucc, last_zero hr, zero_mul, add_zero, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, mul_assoc]

end Gram

open RationalGeometry (QMat QV castVec castMatrix cast_inverse cast_mulVec)

section Rational

/-- Delete the final row and column of the current Gram matrix. -/
def minor (G : QMat (n + 1)) : QMat n := G.submatrix Fin.castSucc Fin.castSucc

/-- Once the final coefficient is fixed, update the inner products of
the remaining columns with the shift. -/
def update (G : QMat (n + 1)) (v : QV (n + 1)) (i : ℤ) : QV n :=
  fun j => G j.castSucc (Fin.last n) * i + v j.castSucc

/-- Rational back substitution. At a node with no assigned coefficient
in this block, solve the normal equations and read the last coordinate.
The assignment list is stored newest first. -/
def blockCenter : {n : ℕ} → QMat n → QV n → (List ℤ → ℚ) → List ℤ → ℚ
  | 0, _, _, tail, z => tail z
  | n + 1, G, v, tail, z =>
    match z.reverse with
    | [] => -((RationalGeometry.inverse G) *ᵥ v) (Fin.last n)
    | i :: t => blockCenter (minor G) (update G v i) tail t.reverse

/-- Squared lengths, from the last column to the first. -/
def blockSq : {n : ℕ} → QMat n → List ℚ
  | 0, _ => []
  | n + 1, G => ((RationalGeometry.inverse G) (Fin.last n) (Fin.last n))⁻¹ ::
      blockSq (minor G)

private theorem cast_minor (G : QMat (n + 1)) :
    castMatrix (minor G) = cut (castMatrix G) := rfl

private theorem cast_update (G : QMat (n + 1)) (v : QV (n + 1)) (i : ℤ) :
    castVec (update G v i) = shifted (castMatrix G) (castVec v) i := by
  funext j
  simp [update, shifted, castVec, castMatrix]

/-- Equality at all partial assignments, including ones outside the
enumerated ball. -/
theorem blockCenter_eq {G : QMat n} {v : QV n} {R : Mat n} {c : V n}
    (hr : Positive R) (hg : castMatrix G = Rᵀ * R) (hv : castVec v = Rᵀ *ᵥ c)
    (tail : List ℤ → ℚ) :
    (fun z => (blockCenter G v tail z : ℝ)) = triangularCenter R c (fun z => (tail z : ℝ)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext z
    rw [blockCenter, triangularCenter, branch]
    cases z.reverse with
    | nil =>
      change ((-(((RationalGeometry.inverse G) *ᵥ v) (Fin.last n)) : ℚ) : ℝ) = _
      rw [Rat.cast_neg]
      change -(castVec (RationalGeometry.inverse G *ᵥ v)) (Fin.last n) = _
      rw [cast_mulVec, cast_inverse, hg, hv, gram_last_center hr]
    | cons i t =>
      have hg' : castMatrix (minor G) = (cut R)ᵀ * cut R := by
        rw [cast_minor, hg, gram_cut hr]
      have hv' : castVec (update G v i) = (cut R)ᵀ *ᵥ shifted R c i := by
        rw [cast_update, hg, hv, gram_shift hr]
      exact congrFun (ih (cut_positive hr) hg' hv') t.reverse

theorem blockSq_spec {G : QMat n} {R : Mat n} (hr : Positive R)
    (hg : castMatrix G = Rᵀ * R) :
    (∀ q ∈ blockSq G, 0 < q) ∧ ExactBall.lengths (blockSq G) = (lengths R).reverse := by
  induction n with
  | zero => simp [blockSq, ExactBall.lengths, lengths]
  | succ n ih =>
    let q := ((RationalGeometry.inverse G) (Fin.last n) (Fin.last n))⁻¹
    let h := R (Fin.last n) (Fin.last n)
    have hh : 0 < h := hr.diag _
    have he : (q : ℝ) = h ^ 2 := by
      unfold q
      rw [Rat.cast_inv]
      change ((castMatrix (RationalGeometry.inverse G)) (Fin.last n) (Fin.last n))⁻¹ = _
      rw [cast_inverse, hg, gram_last_sq hr]
    have hq : 0 < q := by
      have : 0 < (q : ℝ) := he.symm ▸ pow_pos hh 2
      exact_mod_cast this
    have hg' : castMatrix (minor G) = (cut R)ᵀ * cut R := by rw [cast_minor, hg, gram_cut hr]
    obtain ⟨hp, hl⟩ := ih (cut_positive hr) hg'
    rw [blockSq]
    refine ⟨?_, ?_⟩
    · exact fun x hx => (List.mem_cons.mp hx).elim (fun e => e.symm ▸ hq) (hp x)
    · change Real.sqrt (q : ℝ) :: ExactBall.lengths (blockSq (minor G)) = _
      rw [he, Real.sqrt_sq hh.le, hl, lengths, lengths, List.ofFn_succ', List.concat_eq_append,
        List.reverse_concat]
      rfl

end Rational

end DLog.RationalCenters
