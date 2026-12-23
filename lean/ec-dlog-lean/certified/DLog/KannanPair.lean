/-
Adapted for Lean 4.30.0-rc2 from
https://github.com/kzoacn/math/blob/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/dlog/DLog/KannanPair.lean
Copyright (c) 2026 Kaiyi Zhang. MIT license in DLog/License.lean.
-/
import DLog.ReductionSpec
import DLog.ReductionBasics

/-!
# Contraction at an unsuccessful Kannan test

The projected suffix minimum bounds the second Gram–Schmidt length.
The exact planar minimum is bounded both by the two-dimensional
Minkowski estimate and by the old second column.
-/

namespace DLog.ReductionSpec

open Matrix Segment GramShortest
open Triangular (Mat Positive Z point)
open RationalGeometry (QMat castMatrix)
open Realization (ZMat)
open GramMatrix (Valid change)
open Real

variable {n : ℕ}

private theorem leading_gram {d k : ℕ} {G : QMat d} {R : Mat d}
    (hr : Positive R) (hg : castMatrix G = Rᵀ * R) (hk : k ≤ d) :
    let f := Fin.castLE hk
    let B := R.submatrix f f
    Positive B ∧ castMatrix (G.submatrix f f) = Bᵀ * B := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h := GramData.leading_eq (k := k) (l := m) G hr hg
  rw [GramData.leading, dif_pos hk] at h
  exact ⟨hr.front_pos, h⟩

private theorem change_prefix {d k : ℕ} (G : QMat d) (M : ZMat k)
    (hk : k ≤ d) (i j : Fin k) :
    let f := Fin.castLE hk
    change G (GramMatrix.onPrefix d M) (f i) (f j) = change (G.submatrix f f) M i j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  change change G (GramMatrix.onPrefix (k + m) M) (Fin.castAdd m i) (Fin.castAdd m j) =
    change (G.submatrix (Fin.castAdd m) (Fin.castAdd m)) M i j
  rw [GramMatrix.onPrefix_eq]
  simp [change, Realization.extend, Realization.pack, Matrix.mul_apply, Fin.sum_univ_add]

private theorem shortest_le_second {G : QMat (n + 2)} (hg : Valid G) :
    minimumSq G ≤ G 1 1 := by
  let z : Z (n + 2) := Pi.single 1 1
  have hz : z ≠ 0 := by
    intro h
    have := congrFun h 1
    simp [z] at this
  have he : normSq G z = G 1 1 := by
    simp [normSq, z, Pi.single_apply, dotProduct, mulVec]
  exact ((search_spec hg (by omega)).2 z hz).trans_eq he

/-- Failure rules out a shortest vector parallel to the first column. -/
private theorem shortest_tail_ne {G : QMat (n + 2)} (hg : Valid G)
    (hfail : ¬ 3 * G 0 0 ≤ 4 * G 1 1) : (fun i : Fin (n + 1) => search G i.succ) ≠ 0 := by
  let z := search G
  intro hz
  have he : z = fun i => z 0 * first (n + 2) i := by
    funext i
    cases i using Fin.cases with
    | zero => simp [first]
    | succ i =>
      have h : z i.succ = 0 := congrFun hz i
      simp [h, first]
  have hn : z 0 ≠ 0 := by
    intro h
    apply (search_spec hg (by omega)).1
    exact he.trans (by simp only [h, zero_mul]; rfl)
  have hsq : 1 ≤ (z 0 : ℚ) ^ 2 := by
    have h : (1 : ℤ) ≤ z 0 ^ 2 := by
      have hp : (0 : ℤ) < z 0 ^ 2 := sq_pos_of_ne_zero hn
      omega
    exact_mod_cast h
  have hp : 0 < G 0 0 := by
    rw [← normSq_first G]
    exact normSq_pos hg (first_ne_zero (by omega))
  have hle : G 0 0 ≤ minimumSq G := by
    change G 0 0 ≤ normSq G z
    rw [he, normSq_scale, normSq_first]
    exact le_mul_of_one_le_left hp.le hsq
  exact hfail (by linarith [shortest_le_second hg])

private theorem projected_bound {G : QMat (n + 2)} {R : Mat (n + 2)}
    (hr : Positive R) (hg : castMatrix G = Rᵀ * R)
    (hs : MinLength (HKZ.tailBlock R) (HKZ.tailBlock R 0 0))
    (hfail : ¬ 3 * G 0 0 ≤ 4 * G 1 1) :
    R 1 1 ^ 2 ≤ (minimumSq G : ℝ) := by
  let z : Z (n + 1) := fun i => search G i.succ
  have hv : Valid G := ⟨R, hr.det_pos.ne', hg⟩
  have h := hs z (shortest_tail_ne hv hfail)
  have he (i : Fin (n + 1)) :
      point R (search G) i.succ = point (HKZ.tailBlock R) z i := by
    have hzero : R i.succ 0 = 0 := hr.upper (Fin.succ_pos i)
    rw [point, mulVec, dotProduct, Fin.sum_univ_succ, hzero, zero_mul, zero_add]
    rfl
  rw [minimumSq, normSq_cast hg, SplitGeometry.squared, dotProduct, Fin.sum_univ_succ]
  simp_rw [he, ← sq]
  rw [← Fin.succ_zero_eq_one]
  exact h.trans (le_add_of_nonneg_left (sq_nonneg _))

/-- The two-dimensional minimum is bounded in terms of the original
diagonal, without the need to recover a QR frame for the new basis. -/
private theorem plane_bound {G : QMat 2} {R : Mat 2}
    (hr : Positive R) (hg : castMatrix G = Rᵀ * R) (hp : 0 < minimumSq G) :
    (minimumSq G : ℝ) ≤ 2 * R 0 0 * R 1 1 := by
  have hv : Valid G := ⟨R, hr.det_pos.ne', hg⟩
  have hp' : 0 < (minimumSq G : ℝ) := by exact_mod_cast hp
  have hmin : MinLength R (√(minimumSq G : ℝ)) := by
    intro z hz
    rw [Real.sq_sqrt hp'.le]
    have hb : (minimumSq G : ℝ) ≤ (normSq G z : ℝ) := by
      exact_mod_cast (show minimumSq G ≤ normSq G z from (search_spec hv (by decide)).2 z hz)
    simpa only [normSq_cast hg, SplitGeometry.squared, dotProduct, sq] using hb
  have h := hmin.bound hr (by decide) (Real.sqrt_pos_of_pos hp')
  rw [Real.sq_sqrt hp'.le, lengths_prod hr, det_of_upperTriangular hr.upper,
    Fin.prod_univ_two] at h
  norm_num at h
  simpa only [mul_assoc] using h

private theorem ratio_arithmetic {a b y μ : ℝ} (ha : 0 < a) (hμ : 0 < μ)
    (hb : b ^ 2 ≤ μ) (hy : y ≤ 2 * a * b) (ht : 4 * y ≤ 3 * a ^ 2) :
    √(y / μ) ≤ √(2 * √(a ^ 2 / μ)) ∧
    √(y / μ) ≤ √3 / 2 * √(a ^ 2 / μ) := by
  have hs := Real.sqrt_pos_of_pos hμ
  rw [Real.sqrt_div (sq_nonneg a), Real.sqrt_sq ha.le]
  constructor
  · apply Real.sqrt_le_sqrt
    have hb' : b ≤ √μ := (le_abs_self b).trans (Real.sqrt_sq_eq_abs b ▸
      Real.sqrt_le_sqrt hb)
    calc
      y / μ ≤ 2 * a * √μ / μ :=
        div_le_div_of_nonneg_right (hy.trans (mul_le_mul_of_nonneg_left hb' (by positivity))) hμ.le
      _ = 2 * a * √μ / (√μ * √μ) := by rw [← sq, Real.sq_sqrt hμ.le]
      _ = 2 * (a / √μ) := by rw [mul_div_mul_right _ _ hs.ne', mul_div_assoc]
  · refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), div_pow,
      Real.sq_sqrt hμ.le]
    field_simp
    linarith

/-- The extended two-dimensional change places the old planar minimum
in the first diagonal entry of the whole Gram matrix. -/
private theorem pair_head (hp : Planar) {G : QMat (n + 3)} {R : Mat (n + 3)}
    (hr : Positive R) (hg : castMatrix G = Rᵀ * R) :
    (change G (pair G) 0 0 : ℝ) ≤ 2 * R 0 0 * R 1 1 ∧
    change G (pair G) 0 0 ≤ G 1 1 := by
  have hk : 2 ≤ n + 3 := by omega
  let f := Fin.castLE hk
  let H := G.submatrix f f
  let A := R.submatrix f f
  obtain ⟨ha, hh⟩ := leading_gram hr hg hk
  have hv : Valid H := ⟨A, ha.det_pos.ne', hh⟩
  have red := hp H hv
  have he : change G (pair G) 0 0 = minimumSq H := by
    calc
      _ = change H (RationalLLL.gauss H) 0 0 :=
        change_prefix G (RationalLLL.gauss H) hk 0 0
      _ = minimumSq (change H (RationalLLL.gauss H)) := (red.head.minimumSq red.valid).symm
      _ = minimumSq H := minimumSq_change hv (by decide) (RationalLLL.gauss_isUnit H)
  rw [he]
  have h₀ : f 0 = 0 := rfl
  have h₁ : f 1 = 1 := by
    apply Fin.ext
    simp [f]
  have hmin := plane_bound (G := H) (R := A) ha hh (minimumSq_pos hv (by decide))
  have hcol := shortest_le_second hv
  simpa only [A, H, submatrix_apply, h₀, h₁] using And.intro hmin hcol

/-- Each failure shortens the first vector by a fixed factor. In
addition, the ratio to the lattice minimum contracts by a square root. -/
theorem pair_contraction (hp : Planar) {G : QMat (n + 3)} (ht : Tail G)
    (hfail : ¬ 3 * G 0 0 ≤ 4 * G 1 1) :
    ratio (change G (pair G)) ≤ √(2 * ratio G) ∧
    ratio (change G (pair G)) ≤ √3 / 2 * ratio G := by
  have hv := ht.valid
  have hμ : 0 < (minimumSq G : ℝ) := by exact_mod_cast minimumSq_pos hv (by omega)
  obtain ⟨R, hr, hg, hs, _⟩ := ht
  have hb := projected_bound hr hg (projected_first hs) hfail
  obtain ⟨hy, hcol⟩ := pair_head hp hr hg
  have ht' : 4 * (change G (pair G) 0 0 : ℝ) ≤ 3 * (G 0 0 : ℝ) := by
    exact_mod_cast (show 4 * change G (pair G) 0 0 ≤ 3 * G 0 0 by linarith)
  rw [QuasiNodes.gram_zero hr hg] at ht'
  unfold ratio
  rw [minimumSq_change hv (by omega) (pair_unit G), QuasiNodes.gram_zero hr hg]
  exact ratio_arithmetic (hr.diag 0) hμ hb hy ht'

end DLog.ReductionSpec
