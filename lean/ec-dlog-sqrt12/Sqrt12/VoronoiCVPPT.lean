import Sqrt12.VoronoiCVP
import Sqrt12.QuadraticGaussFull
import Sqrt12.PTKit
import ECSolve.DetProgram
import ECSolve.HKZLLL
import ECSolve.IntegralPack
import ECSolve.IntegralRat
import ECSolve.IntegralRatList
import ECSolve.ScalarLists
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Polynomial-Time (`BinaryPT.P`) Bridge for Voronoi CVP & Rational Matrix Inversion

1. **Rational determinant, Cramer inverse, and `‖A⁻¹‖_∞` exponent (`qDet`, `qInv`, `invNormExp`)**
   in `BinaryPT.P` using `ECSolve.Det.Eliminate.evaluate_program`, plus `posDef_dom_of_invNormExp`
   connecting `invNormExp A` to the eigenvalue lower bound required by `QuadraticGaussFull.CertifiedRun`.
2. **Coordinate-size bound from `normSqD` (`coord_sq_le_adjugate_mul_normSqD`, `vec_width_of_normSqD`)**
   via `D.adjugate` and `VoronoiCVP.cauchy_schwarz_int`.
3. **`BinaryPT.P` proofs for `Sqrt12.VoronoiCVP`**:
   `P_innerD`, `P_normSqD`, `P_cvp`, `P_lllBasis`, `P_buildVoronoiList`, `P_preprocessVoronoi`,
   `P_allMinCosetReps` whenever `Small X (fun i => 2 ^ (2 * r i))`.
-/

namespace Sqrt12.VoronoiCVPPT

open Matrix Finset
open ECSolve.TraceCRT.BinaryPT ECSolve.Integral ECSolve.Integral.Program
open Sqrt12.VoronoiCVP Sqrt12.PTKit Sqrt12.QuadraticGaussFull

/-! ## Section 1: Rational Determinant, Cramer Inverse, and `‖A⁻¹‖_∞` Bound -/

section MatrixInv

/-- Executable rational determinant via `ECSolve.Det.Eliminate.evaluate`. -/
def qDet {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : ℚ :=
  ECSolve.Det.Eliminate.evaluate M

theorem qDet_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : qDet M = M.det :=
  ECSolve.Det.Eliminate.evaluate_eq M

/-- Executable rational matrix inverse via Cramer's rule (`det (M.updateCol i e_j) / det M`). -/
def qInv {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  let d := qDet M
  Matrix.of fun i j => qDet (M.updateCol i (Pi.single j 1)) / d

theorem qInv_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : qInv M = M⁻¹ := by
  ext i j
  rw [qInv, Matrix.of_apply, qDet_eq, qDet_eq]
  have hcram : (M.updateCol i (Pi.single j 1)).det = M.adjugate i j := by
    have h1 : Matrix.cramer M (Pi.single j 1) i = (M.updateCol i (Pi.single j 1)).det :=
      Matrix.cramer_apply M (Pi.single j 1) i
    rw [← h1, Matrix.cramer_eq_adjugate_mulVec]
    simp
  rw [hcram, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    div_eq_inv_mul]

/-- Rational absolute value. -/
def qAbs (q : ℚ) : ℚ := if q < 0 then -q else q

theorem qAbs_eq_abs (q : ℚ) : qAbs q = |q| := by
  unfold qAbs
  rcases lt_or_ge q 0 with h | h
  · rw [if_pos h, abs_of_neg h]
  · rw [if_neg (not_lt.mpr h), abs_of_nonneg h]

/-- Exponent `h : ℕ` with `2^h ≥ 1 + ∑ i, ∑ j, |A⁻¹ i j| ≥ ‖A⁻¹‖_∞`. -/
def invNormExp {s : ℕ} (A : Matrix (Fin s) (Fin s) ℚ) : ℕ :=
  let B := qInv A
  let S : ℚ := ∑ i : Fin s, ∑ j : Fin s, qAbs (B i j)
  Nat.clog 2 (⌈S⌉.toNat + 1)

theorem invNormExp_row_sum_le {s : ℕ} (A : Matrix (Fin s) (Fin s) ℚ) (i : Fin s) :
    ∑ j : Fin s, |((A⁻¹ i j : ℚ) : ℝ)| ≤ (2 : ℝ) ^ (invNormExp A) := by
  have h1 : ∑ j : Fin s, |(A⁻¹ i j : ℚ)| ≤ ∑ i' : Fin s, ∑ j : Fin s, qAbs (qInv A i' j) := by
    rw [qInv_eq]
    simp_rw [qAbs_eq_abs]
    exact Finset.single_le_sum (f := fun i' => ∑ j : Fin s, |A⁻¹ i' j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have h1r : ∑ j : Fin s, |((A⁻¹ i j : ℚ) : ℝ)| ≤
      ((∑ i' : Fin s, ∑ j : Fin s, qAbs (qInv A i' j) : ℚ) : ℝ) := by
    have : ∑ j : Fin s, |((A⁻¹ i j : ℚ) : ℝ)| = ((∑ j : Fin s, |A⁻¹ i j| : ℚ) : ℝ) := by
      push_cast; rfl
    rw [this]
    exact_mod_cast h1
  set S : ℚ := ∑ i' : Fin s, ∑ j : Fin s, qAbs (qInv A i' j)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    rw [qAbs_eq_abs]; exact abs_nonneg _
  have hceil_nn : (0 : ℤ) ≤ ⌈S⌉ := Int.ceil_nonneg hS_nn
  have hS_le_ceil : (S : ℝ) ≤ (⌈S⌉.toNat : ℝ) := by
    have hle : S ≤ (⌈S⌉ : ℚ) := Int.le_ceil S
    have hcast : (⌈S⌉.toNat : ℤ) = ⌈S⌉ := Int.toNat_of_nonneg hceil_nn
    rw [← hcast] at hle
    exact_mod_cast hle
  have hpow : (⌈S⌉.toNat + 1 : ℕ) ≤ 2 ^ (invNormExp A) :=
    Nat.le_pow_clog (by decide : 1 < 2) _
  have hpowr : (⌈S⌉.toNat : ℝ) + 1 ≤ (2 : ℝ) ^ (invNormExp A) := by exact_mod_cast hpow
  linarith

/-- If `A` is rational symmetric positive-definite, then `A ⪰ 2^(-invNormExp A) • I`,
i.e., `(1 / 2^(invNormExp A)) * ∑ i, (x i)^2 ≤ matQuad (A.map Rat.cast) x`. -/
theorem posDef_dom_of_invNormExp {s : ℕ} {A : Matrix (Fin s) (Fin s) ℚ}
    (hA : (A.map (Rat.cast : ℚ → ℝ)).PosDef) :
    ∀ x : Fin s → ℝ,
      ((2 : ℝ) ^ (2 * 0) / (2 : ℝ) ^ (invNormExp A)) * ∑ i : Fin s, (x i) ^ 2 ≤
        matQuad (A.map (Rat.cast : ℚ → ℝ)) x := by
  set AR : Matrix (Fin s) (Fin s) ℝ := A.map (Rat.cast : ℚ → ℝ)
  have hH : AR.IsHermitian := hA.isHermitian
  have hAR_det_ne : AR.det ≠ 0 := hA.det_pos.ne'
  have hA_det_ne : A.det ≠ 0 := by
    intro h0
    apply hAR_det_ne
    have : AR.det = ((A.det : ℚ) : ℝ) := (RingHom.map_det (Rat.castHom ℝ) A).symm
    rw [this, h0, Rat.cast_zero]
  have hinv_map : AR⁻¹ = A⁻¹.map (Rat.cast : ℚ → ℝ) := by
    have hmul : AR * A⁻¹.map (Rat.cast : ℚ → ℝ) = 1 := by
      have h1 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA_det_ne)
      calc AR * A⁻¹.map (Rat.cast : ℚ → ℝ)
          = (A * A⁻¹).map (Rat.castHom ℝ) := by
              rw [Matrix.map_mul]; rfl
        _ = (1 : Matrix (Fin s) (Fin s) ℚ).map (Rat.castHom ℝ) := by rw [h1]
        _ = 1 := by ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
    exact Matrix.inv_eq_right_inv hmul
  -- Every eigenvalue `lam` of `AR` satisfies `lam ≥ 1 / 2^(invNormExp A)`!
  have heig_ge : ∀ k : Fin s, (1 : ℝ) / (2 : ℝ) ^ (invNormExp A) ≤ hH.eigenvalues k := by
    intro k
    have hlam_pos : 0 < hH.eigenvalues k := hA.eigenvalues_pos k
    let v : Fin s → ℝ := (hH.eigenvectorBasis k : EuclideanSpace ℝ (Fin s)).ofLp
    have hv_eig : AR *ᵥ v = hH.eigenvalues k • v := by
      simpa [v] using hH.mulVec_eigenvectorBasis k
    have hv_inv : AR⁻¹ *ᵥ v = (hH.eigenvalues k)⁻¹ • v := by
      have h1 : AR⁻¹ *ᵥ (AR *ᵥ v) = AR⁻¹ *ᵥ (hH.eigenvalues k • v) := congrArg (AR⁻¹ *ᵥ ·) hv_eig
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hAR_det_ne),
        one_mulVec, mulVec_smul] at h1
      have h2 := congrArg ((hH.eigenvalues k)⁻¹ • ·) h1.symm
      rw [smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul] at h2
      exact h2
    have hv_ne : v ≠ 0 := by
      intro h0
      have hnorm := hH.eigenvectorBasis.orthonormal.1 k
      have hzero : (hH.eigenvectorBasis k : EuclideanSpace ℝ (Fin s)) = 0 := by
        ext i; exact congrFun h0 i
      rw [hzero, norm_zero] at hnorm
      norm_num at hnorm
    have hne_univ : (Finset.univ : Finset (Fin s)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hv_ne; ext i; exact absurd (Finset.mem_univ i) (hempty ▸ Finset.notMem_empty i)
    obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|) hne_univ
    have hvi₀_pos : 0 < |v i₀| := by
      by_contra hle
      push Not at hle
      apply hv_ne
      ext i
      have h1 : |v i| ≤ 0 := (hi₀_max i (Finset.mem_univ i)).trans hle
      exact abs_nonpos_iff.mp h1
    have hrow : (hH.eigenvalues k)⁻¹ * |v i₀| ≤ (2 : ℝ) ^ (invNormExp A) * |v i₀| := by
      have heq := congrFun hv_inv i₀
      simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct] at heq
      calc (hH.eigenvalues k)⁻¹ * |v i₀|
          = |(hH.eigenvalues k)⁻¹ * v i₀| := by rw [abs_mul, abs_of_pos (inv_pos.mpr hlam_pos)]
        _ = |∑ j : Fin s, AR⁻¹ i₀ j * v j| := by rw [heq]
        _ ≤ ∑ j : Fin s, |AR⁻¹ i₀ j * v j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin s, |AR⁻¹ i₀ j| * |v j| := by simp_rw [abs_mul]
        _ ≤ ∑ j : Fin s, |AR⁻¹ i₀ j| * |v i₀| :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hi₀_max j (Finset.mem_univ j)) (abs_nonneg _)
        _ = (∑ j : Fin s, |AR⁻¹ i₀ j|) * |v i₀| := (Finset.sum_mul ..).symm
        _ ≤ (2 : ℝ) ^ (invNormExp A) * |v i₀| := by
            rw [hinv_map]
            exact mul_le_mul_of_nonneg_right (invNormExp_row_sum_le A i₀) hvi₀_pos.le
    have hinv_le : (hH.eigenvalues k)⁻¹ ≤ (2 : ℝ) ^ (invNormExp A) :=
      le_of_mul_le_mul_right hrow hvi₀_pos
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hinv_le hlam_pos.le
    rwa [mul_inv_cancel₀ hlam_pos.ne'] at this
  -- Express `matQuad AR x` in the orthonormal eigenbasis!
  intro x
  simp only [mul_zero, pow_zero]
  let xe : EuclideanSpace ℝ (Fin s) := (EuclideanSpace.equiv (Fin s) ℝ).symm x
  let c : Fin s → ℝ := fun k => inner ℝ (hH.eigenvectorBasis k) xe
  have hparseval : ∑ i : Fin s, (x i) ^ 2 = ∑ k : Fin s, (c k) ^ 2 := by
    have h1 : ‖xe‖ ^ 2 = ∑ i : Fin s, (x i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [xe, Real.norm_eq_abs, sq_abs]
    have h2 : ∑ k : Fin s, ‖c k‖ ^ 2 = ‖xe‖ ^ 2 :=
      hH.eigenvectorBasis.sum_sq_norm_inner_right xe
    rw [← h1, ← h2]
    refine Finset.sum_congr rfl fun k _ => by simp [Real.norm_eq_abs, sq_abs]
  have hquad_spec : matQuad AR x = ∑ k : Fin s, hH.eigenvalues k * (c k) ^ 2 := by
    have hspec : ∀ i j, AR i j = ∑ k : Fin s,
        (hH.eigenvectorBasis k : EuclideanSpace ℝ (Fin s)) i * hH.eigenvalues k *
          (hH.eigenvectorBasis k : EuclideanSpace ℝ (Fin s)) j := by
      intro i j
      have h := congrFun (congrFun hH.spectral_theorem i) j
      simpa [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply,
        Matrix.IsHermitian.eigenvectorUnitary_apply, mul_assoc] using h
    have hc_eq : ∀ k : Fin s,
        c k = ∑ i : Fin s, x i * (hH.eigenvectorBasis k : EuclideanSpace ℝ (Fin s)) i := by
      intro k
      simp only [c, xe, PiLp.inner_apply]
      rfl
    unfold matQuad
    simp_rw [hspec]
    calc ∑ i : Fin s, ∑ j : Fin s, x i * (∑ k : Fin s,
            (hH.eigenvectorBasis k : EuclideanSpace ℝ (Fin s)) i * hH.eigenvalues k *
              (hH.eigenvectorBasis k : EuclideanSpace ℝ (Fin s)) j) * x j
        = ∑ k : Fin s, hH.eigenvalues k *
            (∑ i : Fin s, x i * (hH.eigenvectorBasis k : EuclideanSpace ℝ (Fin s)) i) *
            (∑ j : Fin s, x j * (hH.eigenvectorBasis k : EuclideanSpace ℝ (Fin s)) j) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext i
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = ∑ k : Fin s, hH.eigenvalues k * (c k) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hc_eq k]; ring
  rw [hparseval, hquad_spec, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (heig_ge k) (sq_nonneg _)

section MatrixInvPT
variable {I : Type} {X : I → Tree} {n : I → ℕ} {M : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ}

theorem P_qAbs {q : I → ℚ} (hq : P X q) : P X (fun i => qAbs (q i)) :=
  (hq.qlt (P.const X (0 : ℚ))).ite hq.qneg hq

theorem P_qDet (hn : P X n) (hsn : Small X n) (hM : P X M) :
    P X (fun i => qDet (M i)) :=
  ECSolve.Det.Eliminate.evaluate_program hn hsn hM

theorem P_qInv (hn : P X n) (hsn : Small X n) (hM : P X M) :
    P X (fun i => qInv (M i)) := by
  have hd := P_qDet hn hsn hM
  refine Program.fin_matrix hn hsn hn hsn ?_
  intro J Y σ hσ a b ha hb
  have hMupd : P Y (fun t => (M (σ t)).updateCol (a t) (Pi.single (b t) 1)) := by
    refine Program.fin_matrix (hn.pull hσ) (hsn.pull hσ) (hn.pull hσ) (hsn.pull hσ) ?_
    intro K Z τ hτ u v hu hv
    have hcond := hv.eq (ha.pull hτ)
    have hval := (hu.eq (hb.pull hτ)).ite (P.const Z (1 : ℚ)) (P.const Z (0 : ℚ))
    have hentry := Program.fin_matrix_entry (hM.pull (hσ.trans hτ)) hu hv
    refine (hcond.ite hval hentry).congr fun t => ?_
    simp only [Matrix.updateCol_apply, Pi.single_apply]
  exact (P_qDet (hn.pull hσ) (hsn.pull hσ) hMupd).qdiv (hd.pull hσ)

theorem P_invNormExp (hn : P X n) (hsn : Small X n) (hM : P X M) :
    P X (fun i => invNormExp (M i)) := by
  have hB := P_qInv hn hsn hM
  have hS : P X (fun i => ∑ a : Fin (n i), ∑ b : Fin (n i), qAbs (qInv (M i) a b)) := by
    refine hn.qsumFin hsn ?_
    intro J Y σ hσ a ha
    refine (hn.pull hσ).qsumFin (hsn.pull hσ) ?_
    intro K Z τ hτ b hb
    exact P_qAbs (Program.fin_matrix_entry (hB.pull (hσ.trans hτ)) (ha.pull hτ) hb)
  exact (hS.qceil.itoNat.succ).clog_two

theorem small_invNormExp (hn : P X n) (hsn : Small X n) (hM : P X M) :
    Small X (fun i => invNormExp (M i)) := by
  have hB := P_qInv hn hsn hM
  have hS : P X (fun i => ∑ a : Fin (n i), ∑ b : Fin (n i), qAbs (qInv (M i) a b)) := by
    refine hn.qsumFin hsn ?_
    intro J Y σ hσ a ha
    refine (hn.pull hσ).qsumFin (hsn.pull hσ) ?_
    intro K Z τ hτ b hb
    exact P_qAbs (Program.fin_matrix_entry (hB.pull (hσ.trans hτ)) (ha.pull hτ) hb)
  exact (hS.qceil.itoNat.succ).small_clog_two

end MatrixInvPT

end MatrixInv

/-! ## Section 2: Coordinate Width Bounds from `normSqD` for `IntPD` Metrics -/

section WidthBounds

theorem intPD_det_pos {r : ℕ} {D : Matrix (Fin r) (Fin r) ℤ} (hD : IntPD D) :
    0 < D.det := by
  obtain ⟨R, hRpos, hRgram⟩ := intPD_cholesky hD
  have hDcast : D.map (Int.cast : ℤ → ℝ) = Rᵀ * R := by
    rw [← hRgram]
    ext i j
    simp [DLog.RationalGeometry.castMatrix]
  have hdetR : (D.det : ℝ) = (R.det) ^ 2 := by
    have h1 : (D.map (Int.cast : ℤ → ℝ)).det = (D.det : ℝ) :=
      (RingHom.map_det (Int.castRingHom ℝ) D).symm
    rw [← h1, hDcast, Matrix.det_mul, Matrix.det_transpose, sq]
  have hposR : (0 : ℝ) < (D.det : ℝ) := by
    rw [hdetR]; exact pow_pos hRpos.det_pos 2
  exact_mod_cast hposR

/-- Cauchy–Schwarz with the `i`-th column of `D.adjugate`:
`D.det * (y i)^2 ≤ normSqD D y * D.adjugate i i`, so `(y i)^2 ≤ normSqD D y * D.adjugate i i`. -/
theorem coord_sq_le_adjugate_mul_normSqD {r : ℕ} {D : Matrix (Fin r) (Fin r) ℤ}
    (hD : IntPD D) (y : Vec r) (i : Fin r) :
    (y i) ^ 2 ≤ normSqD D y * D.adjugate i i := by
  have hdet_pos : 0 < D.det := intPD_det_pos hD
  let c : Vec r := D.adjugate *ᵥ Pi.single i 1
  have hDc : D *ᵥ c = D.det • Pi.single i 1 := by
    simp only [c, mulVec_mulVec, Matrix.mul_adjugate, smul_mulVec, one_mulVec]
  have hinner : innerD D y c = D.det * y i := by
    unfold innerD
    rw [hDc, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
  have hnorm_c : normSqD D c = D.det * D.adjugate i i := by
    unfold normSqD innerD
    rw [hDc, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
    simp [c]
  have hcs := cauchy_schwarz_int hD y c
  rw [hinner, hnorm_c] at hcs
  have h1 : D.det * (y i) ^ 2 ≤ normSqD D y * D.adjugate i i := by nlinarith
  nlinarith [sq_nonneg (y i)]

/-- Elementary Leibniz bound on integer determinants in terms of max entry magnitude. -/
theorem int_det_natAbs_le {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ) {B : ℕ}
    (hM : ∀ i j, (M i j).natAbs ≤ B) :
    M.det.natAbs ≤ r.factorial * B ^ r := by
  rw [Matrix.det_apply]
  have hsum : (∑ σ : Equiv.Perm (Fin r),
      (Equiv.Perm.sign σ : ℤ) * ∏ i : Fin r, M (σ i) i).natAbs ≤
      ∑ σ : Equiv.Perm (Fin r),
        ((Equiv.Perm.sign σ : ℤ) * ∏ i : Fin r, M (σ i) i).natAbs := by
    have h := Finset.abs_sum_le_sum_abs
      (fun σ : Equiv.Perm (Fin r) => (Equiv.Perm.sign σ : ℤ) * ∏ i : Fin r, M (σ i) i)
      Finset.univ
    have hl : |(∑ σ : Equiv.Perm (Fin r),
        (Equiv.Perm.sign σ : ℤ) * ∏ i : Fin r, M (σ i) i)| =
        ((∑ σ : Equiv.Perm (Fin r),
        (Equiv.Perm.sign σ : ℤ) * ∏ i : Fin r, M (σ i) i).natAbs : ℤ) :=
      (Int.natCast_natAbs _).symm
    have hr : (∑ σ : Equiv.Perm (Fin r),
        |(Equiv.Perm.sign σ : ℤ) * ∏ i : Fin r, M (σ i) i|) =
        ((∑ σ : Equiv.Perm (Fin r),
          ((Equiv.Perm.sign σ : ℤ) * ∏ i : Fin r, M (σ i) i).natAbs : ℕ) : ℤ) := by
      push_cast; rfl
    rw [hl, hr] at h
    exact_mod_cast h
  refine hsum.trans ?_
  have hterm : ∀ σ : Equiv.Perm (Fin r),
      ((Equiv.Perm.sign σ : ℤ) * ∏ i : Fin r, M (σ i) i).natAbs ≤ B ^ r := by
    intro σ
    rw [Int.natAbs_mul]
    have hsign : ((Equiv.Perm.sign σ : ℤ)).natAbs = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign, one_mul]
    have hprod : (∏ i : Fin r, M (σ i) i).natAbs = ∏ i : Fin r, (M (σ i) i).natAbs := by
      induction (Finset.univ : Finset (Fin r)) using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [Finset.prod_cons, Finset.prod_cons, Int.natAbs_mul, ih]
    rw [hprod]
    calc ∏ i : Fin r, (M (σ i) i).natAbs
        ≤ ∏ _i : Fin r, B := Finset.prod_le_prod' fun i _ => hM (σ i) i
      _ = B ^ r := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc ∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) * ∏ i : Fin r, M (σ i) i).natAbs
      ≤ ∑ _σ : Equiv.Perm (Fin r), B ^ r := Finset.sum_le_sum fun σ _ => hterm σ
    _ = r.factorial * B ^ r := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]

theorem int_natAbs_le_two_pow_width (z : ℤ) : z.natAbs ≤ 2 ^ (encode z).width := by
  rw [width_encode_int]
  have h1 : z.natAbs < 2 ^ z.natAbs.size := Nat.lt_size_self z.natAbs
  exact h1.le.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem adjugate_diag_natAbs_le {r : ℕ} (D : Matrix (Fin r) (Fin r) ℤ) (i : Fin r) :
    (D.adjugate i i).natAbs ≤ 2 ^ (r * (r + (encode D).width)) := by
  have hcram : D.adjugate i i = (D.updateCol i (Pi.single i 1)).det := by
    have h1 := Matrix.cramer_apply D (Pi.single i 1) i
    rw [Matrix.cramer_eq_adjugate_mulVec] at h1
    simpa [mulVec_single_one] using h1
  rw [hcram]
  have hentry : ∀ a b : Fin r,
      ((D.updateCol i (Pi.single i 1)) a b).natAbs ≤ 2 ^ (encode D).width := by
    intro a b
    simp only [Matrix.updateCol_apply, Pi.single_apply]
    split_ifs
    · exact Nat.one_le_two_pow
    · exact Nat.zero_le _
    · exact (int_natAbs_le_two_pow_width (D a b)).trans
        (Nat.pow_le_pow_right (by decide) (fin_matrix_entry_width D a b))
  have hdet := int_det_natAbs_le (D.updateCol i (Pi.single i 1)) hentry
  have hfac : r.factorial ≤ 2 ^ (r * r) := by
    calc r.factorial ≤ r ^ r := Nat.factorial_le_pow r
      _ ≤ (2 ^ r) ^ r := Nat.pow_le_pow_left Nat.lt_two_pow_self.le r
      _ = 2 ^ (r * r) := by rw [← pow_mul]
  calc (D.updateCol i (Pi.single i 1)).det.natAbs
      ≤ r.factorial * (2 ^ (encode D).width) ^ r := hdet
    _ ≤ 2 ^ (r * r) * 2 ^ ((encode D).width * r) := by
        rw [← pow_mul]; exact Nat.mul_le_mul_right _ hfac
    _ = 2 ^ (r * (r + (encode D).width)) := by rw [← pow_add]; congr 1; ring

/-- Uniform width bound on any vector `y : Vec r` from `normSqD D y ≤ N` when `IntPD D`. -/
theorem vec_width_of_normSqD {r : ℕ} {D : Matrix (Fin r) (Fin r) ℤ} (hD : IntPD D)
    {y : Vec r} {N : ℕ} (hN : normSqD D y ≤ (N : ℤ)) :
    (encode y).width ≤ vectorWidth r (N.size + r * (r + (encode D).width) + 5) := by
  refine fin_width y fun i => ?_
  have hsq := coord_sq_le_adjugate_mul_normSqD hD y i
  have hnn_y : 0 ≤ normSqD D y := normSqD_nonneg hD y
  have hnat : (y i).natAbs ≤ N * (D.adjugate i i).natAbs := by
    have h1 : ((y i).natAbs : ℤ) ≤ (y i) ^ 2 := by
      have : (y i) ^ 2 = ((y i).natAbs : ℤ) * ((y i).natAbs : ℤ) := by
        rw [← Int.natAbs_sq, sq]
      rw [this]
      exact_mod_cast Nat.le_mul_self (y i).natAbs
    have h2 : normSqD D y * D.adjugate i i ≤ (N : ℤ) * ((D.adjugate i i).natAbs : ℤ) := by
      have hadj : D.adjugate i i ≤ ((D.adjugate i i).natAbs : ℤ) := by omega
      have h3 : normSqD D y * D.adjugate i i ≤ normSqD D y * ((D.adjugate i i).natAbs : ℤ) :=
        mul_le_mul_of_nonneg_left hadj hnn_y
      have h4 : normSqD D y * ((D.adjugate i i).natAbs : ℤ) ≤
          (N : ℤ) * ((D.adjugate i i).natAbs : ℤ) :=
        mul_le_mul_of_nonneg_right hN (Int.natCast_nonneg _)
      exact h3.trans h4
    exact_mod_cast h1.trans (hsq.trans h2)
  have hlt : (y i).natAbs < 2 ^ (N.size + r * (r + (encode D).width)) := by
    have hNlt : N < 2 ^ N.size := Nat.lt_size_self N
    have hadj := adjugate_diag_natAbs_le D i
    have hpos : 0 < 2 ^ (r * (r + (encode D).width)) := by positivity
    calc (y i).natAbs ≤ N * (D.adjugate i i).natAbs := hnat
      _ ≤ N * 2 ^ (r * (r + (encode D).width)) := Nat.mul_le_mul_left N hadj
      _ < 2 ^ N.size * 2 ^ (r * (r + (encode D).width)) := Nat.mul_lt_mul_of_pos_right hNlt hpos
      _ = 2 ^ (N.size + r * (r + (encode D).width)) := (pow_add ..).symm
  rw [width_encode_int]
  have hsz : (y i).natAbs.size ≤ N.size + r * (r + (encode D).width) := Nat.size_le.mpr hlt
  have hb := Bool.toNat_le (decide (y i < 0))
  omega

/-- Upper bound on `(normSqD D x).toNat` in terms of `r`, `(encode D).width`, and coordinate bound `M`. -/
theorem normSqD_le_of_coord_bound {r : ℕ} (D : Matrix (Fin r) (Fin r) ℤ) (x : Vec r) {M : ℕ}
    (hx : ∀ i, (x i).natAbs ≤ M) :
    normSqD D x ≤ ((r * r * 2 ^ (encode D).width * M * M : ℕ) : ℤ) := by
  unfold normSqD innerD dotProduct mulVec
  calc ∑ i : Fin r, x i * ∑ j : Fin r, D i j * x j
      ≤ ∑ i : Fin r, ((r * 2 ^ (encode D).width * M * M : ℕ) : ℤ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.mul_sum]
        calc ∑ j : Fin r, x i * (D i j * x j)
            ≤ ∑ _j : Fin r, ((2 ^ (encode D).width * M * M : ℕ) : ℤ) := by
              refine Finset.sum_le_sum fun j _ => ?_
              have h1 : (x i * (D i j * x j)).natAbs ≤ 2 ^ (encode D).width * M * M := by
                rw [Int.natAbs_mul, Int.natAbs_mul]
                have hDij : (D i j).natAbs ≤ 2 ^ (encode D).width :=
                  (int_natAbs_le_two_pow_width (D i j)).trans
                    (Nat.pow_le_pow_right (by decide) (fin_matrix_entry_width D i j))
                have hxi := hx i
                have hxj := hx j
                calc (x i).natAbs * ((D i j).natAbs * (x j).natAbs)
                    = (D i j).natAbs * (x i).natAbs * (x j).natAbs := by ring
                  _ ≤ 2 ^ (encode D).width * M * M :=
                      Nat.mul_le_mul (Nat.mul_le_mul hDij hxi) hxj
              have hle : x i * (D i j * x j) ≤ ((x i * (D i j * x j)).natAbs : ℤ) := by omega
              exact hle.trans (by exact_mod_cast h1)
          _ = ((r * 2 ^ (encode D).width * M * M : ℕ) : ℤ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast; ring
    _ = ((r * r * 2 ^ (encode D).width * M * M : ℕ) : ℤ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

end WidthBounds

/-! ## Section 3: `BinaryPT.P` Programs for `Sqrt12.VoronoiCVP` -/

section VoronoiPT

variable {I : Type} {X : I → Tree} {r : I → ℕ}

/-- `innerD D x y` is in `BinaryPT.P` when `Small X r`. -/
theorem P_innerD (hr : P X r) (hsr : Small X r)
    {D : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℤ}
    {x y : ∀ i, Vec (r i)}
    (hD : P X D) (hx : P X x) (hy : P X y) :
    P X (fun i => innerD (D i) (x i) (y i)) := by
  unfold innerD dotProduct mulVec
  refine ECSolve.Det.isumFin hr hsr ?_
  intro J Y σ hσ a ha
  have hxi := Program.fin_entry (hx.pull hσ) ha
  have hsum : P Y (fun t => ∑ b : Fin (r (σ t)), D (σ t) (a t) b * y (σ t) b) := by
    refine ECSolve.Det.isumFin (hr.pull hσ) (hsr.pull hσ) ?_
    intro K Z τ hτ b hb
    exact (Program.fin_matrix_entry (hD.pull (hσ.trans hτ)) (ha.pull hτ) hb).imul
      (Program.fin_entry (hy.pull (hσ.trans hτ)) hb)
  exact hxi.imul hsum

/-- `normSqD D x` is in `BinaryPT.P` when `Small X r`. -/
theorem P_normSqD (hr : P X r) (hsr : Small X r)
    {D : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℤ} {x : ∀ i, Vec (r i)}
    (hD : P X D) (hx : P X x) :
    P X (fun i => normSqD (D i) (x i)) :=
  P_innerD hr hsr hD hx hx

/-- `bestVoronoi D x A` is in `BinaryPT.P`. -/
theorem P_bestVoronoi (hr : P X r) (hsr : Small X r)
    {D : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℤ}
    {x : ∀ i, Vec (r i)} {A : ∀ i, List (Vec (r i))}
    (hD : P X D) (hx : P X x) (hA : P X A) :
    P X (fun i => bestVoronoi (D i) (x i) (A i)) := by
  -- Express `bestVoronoi` as a `foldr` over `A`, where every accumulator is either `none` or `some v` for `v ∈ A`!
  let step (i : I) (v : Vec (r i)) (acc : Option (Vec (r i))) : Option (Vec (r i)) :=
    match acc with
    | none => if 2 * innerD (D i) (x i) v > normSqD (D i) v then some v else none
    | some u =>
      if 2 * innerD (D i) (x i) v > normSqD (D i) v ∧
         innerD (D i) (x i) v * normSqD (D i) u > innerD (D i) (x i) u * normSqD (D i) v then
        some v
      else some u
  have hfold_eq : ∀ i (L : List (Vec (r i))),
      L.foldr (step i) none = bestVoronoi (D i) (x i) L := by
    intro i L
    induction L with
    | nil => rfl
    | cons v vs ih =>
      simp only [List.foldr_cons, bestVoronoi, ih, step]
      cases bestVoronoi (D i) (x i) vs <;> rfl
  have hmem_or_none : ∀ i (L : List (Vec (r i))),
      L.foldr (step i) none = none ∨ ∃ v ∈ L, L.foldr (step i) none = some v := by
    intro i L
    induction L with
    | nil => left; rfl
    | cons v vs ih =>
      simp only [List.foldr_cons, step]
      rcases ih with hnone | ⟨u, hu, hsome⟩
      · rw [hnone]; dsimp only
        split_ifs
        · exact Or.inr ⟨v, List.mem_cons_self, rfl⟩
        · exact Or.inl rfl
      · rw [hsome]; dsimp only
        split_ifs
        · exact Or.inr ⟨v, List.mem_cons_self, rfl⟩
        · exact Or.inr ⟨u, List.mem_cons_of_mem v hu, rfl⟩
  refine (hA.foldr (f := step) (P.none X (fun i => Vec (r i))) ?_ ?_).congr
    fun i => hfold_eq i (A i)
  · intro J Y σ hσ v acc hv hacc
    have hr' := hr.pull hσ
    have hsr' := hsr.pull hσ
    have hD' := hD.pull hσ
    have hx' := hx.pull hσ
    have hxv := P_innerD hr' hsr' hD' hx' hv
    have hvv := P_normSqD hr' hsr' hD' hv
    have hgt1 := hvv.ilt ((P.const Y (2 : ℤ)).imul hxv)
    refine hacc.optionCases ?_ ?_
    · intro K Z τ hτ hnone
      refine ((hgt1.pull hτ).ite (hv.pull hτ).some (P.none Z (fun k => Vec (r (σ (τ k)))))).congr
        fun k => by simp only [step, hnone k, gt_iff_lt]
    · intro K Z τ hτ u hsome hu
      have hr'' := hr'.pull hτ
      have hsr'' := hsr'.pull hτ
      have hD'' := hD'.pull hτ
      have hx'' := hx'.pull hτ
      have hxu := P_innerD hr'' hsr'' hD'' hx'' hu
      have huu := P_normSqD hr'' hsr'' hD'' hu
      have hgt2 := (hxu.imul (hvv.pull hτ)).ilt ((hxv.pull hτ).imul huu)
      have hboth := (hgt1.pull hτ).band hgt2
      refine (hboth.bite (hv.pull hτ).some hu.some).congr fun k => by
        simp only [step, hsome k, gt_iff_lt, Bool.and_eq_true, decide_eq_true_eq]
  · obtain ⟨k, hk⟩ := hA.width.add (Small.const X 2)
    refine ⟨k, fun i j _ => ?_⟩
    rcases hmem_or_none i ((A i).drop j) with hnone | ⟨v, hv, hsome⟩
    · rw [hnone, width_encode_none]
      exact (Nat.le_add_left 1 _).trans (hk i)
    · rw [hsome, width_encode_some]
      have hvA : v ∈ A i := List.mem_of_mem_drop hv
      exact (Nat.add_le_add_right (width_encode_of_mem hvA) 2).trans (hk i)

/-- `cvpStep D A x` is in `BinaryPT.P`. -/
theorem P_cvpStep (hr : P X r) (hsr : Small X r)
    {D : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℤ}
    {A : ∀ i, List (Vec (r i))} {x : ∀ i, Vec (r i)}
    (hD : P X D) (hA : P X A) (hx : P X x) :
    P X (fun i => cvpStep (D i) (A i) (x i)) := by
  unfold cvpStep
  refine (P_bestVoronoi hr hsr hD hx hA).optionMap ?_
  intro J Y σ hσ v hv
  refine Program.fin_vec (hr.pull hσ) (hsr.pull hσ) ?_
  intro K Z τ hτ a ha
  exact (Program.fin_entry (hx.pull (hσ.trans hτ)) ha).isub (Program.fin_entry (hv.pull hτ) ha)

private theorem cvpStep_normSqD_le {r : ℕ} {D : Matrix (Fin r) (Fin r) ℤ} (hD : IntPD D)
    {A : List (Vec r)} (hA : ∀ v ∈ A, v ≠ 0) (x : Vec r) :
    normSqD D ((cvpStep D A x).getD x) ≤ normSqD D x := by
  unfold cvpStep
  cases hb : bestVoronoi D x A with
  | none => simp
  | some v =>
    simp only [Option.map_some, Option.getD_some]
    have hpos : ∀ u ∈ A, 0 < normSqD D u := fun u hu => hD.pos u (hA u hu)
    obtain ⟨_, hv_gt, _⟩ := bestVoronoi_some_spec hpos hb
    rw [normSqD_sub hD]
    linarith

private theorem cvpLoop_eq_iterate {r : ℕ} (D : Matrix (Fin r) (Fin r) ℤ)
    (A : List (Vec r)) (fuel : ℕ) (x : Vec r) :
    cvpLoop D A fuel x = (fun y => (cvpStep D A y).getD y)^[fuel] x := by
  induction fuel generalizing x with
  | zero => rfl
  | succ fuel ih =>
    simp only [cvpLoop, Function.iterate_succ_apply]
    cases hs : cvpStep D A x with
    | none =>
      simp only [Option.getD_none]
      have hfix : ∀ n : ℕ, (fun y => (cvpStep D A y).getD y)^[n] x = x := by
        intro n
        induction n with
        | zero => rfl
        | succ n ihn => rw [Function.iterate_succ_apply, hs, Option.getD_none, ihn]
      exact (hfix fuel).symm
    | some x' =>
      simp only [Option.getD_some]
      exact ih x'

private theorem cvpLoop_normSqD_le {r : ℕ} {D : Matrix (Fin r) (Fin r) ℤ} (hD : IntPD D)
    {A : List (Vec r)} (hA : ∀ v ∈ A, v ≠ 0) (fuel : ℕ) (x : Vec r) :
    normSqD D (cvpLoop D A fuel x) ≤ normSqD D x := by
  rw [cvpLoop_eq_iterate]
  induction fuel generalizing x with
  | zero => exact le_rfl
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    exact (ih _).trans (cvpStep_normSqD_le hD hA x)

/-- `cvpLoop D A fuel x` is in `BinaryPT.P` when `Small X r`, `Small X fuel`, `IntPD D`,
and every vector in `A` is nonzero. -/
theorem P_cvpLoop (hr : P X r) (hsr : Small X r)
    {D : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℤ}
    {A : ∀ i, List (Vec (r i))} {fuel : I → ℕ} {x : ∀ i, Vec (r i)}
    (hD : P X D) (hDpd : ∀ i, IntPD (D i))
    (hA : P X A) (hAnz : ∀ i, ∀ v ∈ A i, v ≠ 0)
    (hfuel : P X fuel) (hsfuel : Small X fuel) (hx : P X x) :
    P X (fun i => cvpLoop (D i) (A i) (fuel i) (x i)) := by
  let st (i : I) (j : ℕ) : Vec (r i) := (fun y => (cvpStep (D i) (A i) y).getD y)^[j] (x i)
  have hns : P X (fun i => (normSqD (D i) (x i)).toNat) := (P_normSqD hr hsr hD hx).itoNat
  refine (hfuel.loop hsfuel st ?_ hx ?_).congr fun i => (cvpLoop_eq_iterate ..).symm
  · have hw := vectorWidth_small hsr
      ((hns.bitSize.add (hsr.mul (hsr.add hD.width))).add (Small.const X 5))
    obtain ⟨k, hk⟩ := hw
    refine ⟨k, fun i j _ => ?_⟩
    have hle : normSqD (D i) (st i j) ≤ ((normSqD (D i) (x i)).toNat : ℤ) := by
      have h1 : normSqD (D i) (st i j) ≤ normSqD (D i) (x i) := by
        simpa [st, cvpLoop_eq_iterate] using cvpLoop_normSqD_le (hDpd i) (hAnz i) j (x i)
      have hnn := normSqD_nonneg (hDpd i) (x i)
      omega
    exact (vec_width_of_normSqD (hDpd i) hle).trans (hk i)
  · intro J Y σ hσ j _ _ hst
    have hstep := P_cvpStep (hr.pull hσ) (hsr.pull hσ) (hD.pull hσ) (hA.pull hσ) hst
    exact (hstep.getD hst).congr fun t =>
      (Function.iterate_succ_apply' (fun y => (cvpStep (D (σ t)) (A (σ t)) y).getD y)
        (j t) (x (σ t))).symm

/-- `scaleExp D x` is in `BinaryPT.P` and `Small X`. -/
theorem P_scaleExp (hr : P X r) (hsr : Small X r)
    {D : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℤ} {x : ∀ i, Vec (r i)}
    (hD : P X D) (hx : P X x) :
    P X (fun i => scaleExp (D i) (x i)) := by
  unfold scaleExp
  have hn := (P_normSqD hr hsr hD hx).itoNat
  have hlog := (((P.const X 2).nmul (P.nsqrt hn)).nadd (P.const X 2)).log_two.succ
  exact (hn.eq (P.const X 0)).ite (P.const X 0) hlog

theorem small_scaleExp (hr : P X r) (hsr : Small X r)
    {D : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℤ} {x : ∀ i, Vec (r i)}
    (hD : P X D) (hx : P X x) :
    Small X (fun i => scaleExp (D i) (x i)) := by
  have hn := (P_normSqD hr hsr hD hx).itoNat
  have h1 : Small X (fun i => Nat.log 2 ((normSqD (D i) (x i)).toNat + 1) + 4) :=
    (hn.succ.small_log2.congr fun i => Nat.log2_eq_log_two).add (Small.const X 4)
  exact h1.mono fun i => scaleExp_le_log (D i) (x i)

private def cvpDescendIter {r : ℕ} (D : Matrix (Fin r) (Fin r) ℤ) (k : ℕ) (A : List (Vec r))
    (j : ℕ) : ℕ → Vec r → Vec r
  | 0, x => x
  | t + 1, x => cvpScale D k A (j - 1 - t) (cvpDescendIter D k A j t x)

private theorem cvpDescendIter_shift {r : ℕ} (D : Matrix (Fin r) (Fin r) ℤ) (k : ℕ)
    (A : List (Vec r)) (j t : ℕ) (ht : t ≤ j) (x : Vec r) :
    cvpDescendIter D k A (j + 1) (t + 1) x =
      cvpDescendIter D k A j t (cvpScale D k A j x) := by
  induction t with
  | zero =>
    simp [cvpDescendIter]
  | succ t ih =>
    conv_lhs => rw [cvpDescendIter]
    rw [ih (by omega), cvpDescendIter]
    congr 1
    omega

private theorem cvpDescendIter_eq {r : ℕ} (D : Matrix (Fin r) (Fin r) ℤ) (k : ℕ)
    (A : List (Vec r)) (j : ℕ) (x : Vec r) :
    cvpDescendIter D k A j j x = cvpDescend D k A j x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [cvpDescendIter_shift D k A j j le_rfl x, ih, cvpDescend]

private theorem cvpScale_normSqD_le {r : ℕ} {D : Matrix (Fin r) (Fin r) ℤ} (hD : IntPD D)
    {A : List (Vec r)} (hA : ∀ v ∈ A, v ≠ 0) (k s : ℕ) (x : Vec r) :
    normSqD D (cvpScale D k A s x) ≤ normSqD D x := by
  unfold cvpScale
  apply cvpLoop_normSqD_le hD
  intro v hv
  rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
  intro h0
  apply hA u hu
  ext i
  have hi := congrFun h0 i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
  have h2ne : (2 : ℤ) ^ s ≠ 0 := by positivity
  exact (mul_eq_zero.mp hi).resolve_left h2ne

private theorem cvpDescendIter_normSqD_le {r : ℕ} {D : Matrix (Fin r) (Fin r) ℤ} (hD : IntPD D)
    {A : List (Vec r)} (hA : ∀ v ∈ A, v ≠ 0) (k j t : ℕ) (x : Vec r) :
    normSqD D (cvpDescendIter D k A j t x) ≤ normSqD D x := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    simp only [cvpDescendIter]
    exact (cvpScale_normSqD_le hD hA k _ _).trans ih

theorem cvp_normSqD_le {r : ℕ} {D : Matrix (Fin r) (Fin r) ℤ} (hD : IntPD D)
    {A : List (Vec r)} (hA : ∀ v ∈ A, v ≠ 0) (k : ℕ) (x : Vec r) :
    normSqD D (cvp D k A x) ≤ normSqD D x := by
  rw [cvp, ← cvpDescendIter_eq]
  exact cvpDescendIter_normSqD_le hD hA k _ _ x

/-- `cvp D k A x` is in `BinaryPT.P` when `Small X (fun i => 2 ^ (2 * r i))`, `k i ≤ r i`,
`IntPD (D i)`, and every vector in `A i` is nonzero. -/
theorem P_cvp (hr : P X r) (hs2r : Small X (fun i => 2 ^ (2 * r i)))
    {D : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℤ}
    {k : I → ℕ} {A : ∀ i, List (Vec (r i))} {x : ∀ i, Vec (r i)}
    (hD : P X D) (hDpd : ∀ i, IntPD (D i))
    (hk : P X k) (hkr : ∀ i, k i ≤ r i)
    (hA : P X A) (hAnz : ∀ i, ∀ v ∈ A i, v ≠ 0) (hx : P X x) :
    P X (fun i => cvp (D i) (k i) (A i) (x i)) := by
  have hsr : Small X r := hs2r.mono fun i =>
    (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hj := P_scaleExp hr hsr hD hx
  have hsj := small_scaleExp hr hsr hD hx
  have hns := (P_normSqD hr hsr hD hx).itoNat
  refine (hj.loop hsj (fun i t => cvpDescendIter (D i) (k i) (A i) (scaleExp (D i) (x i)) t (x i))
    ?_ hx ?_).congr fun i => cvpDescendIter_eq ..
  · have hw := vectorWidth_small hsr
      ((hns.bitSize.add (hsr.mul (hsr.add hD.width))).add (Small.const X 5))
    obtain ⟨d, hd⟩ := hw
    refine ⟨d, fun i t _ => ?_⟩
    have hle : normSqD (D i) (cvpDescendIter (D i) (k i) (A i) (scaleExp (D i) (x i)) t (x i)) ≤
        ((normSqD (D i) (x i)).toNat : ℤ) := by
      have h1 := cvpDescendIter_normSqD_le (hDpd i) (hAnz i) (k i) (scaleExp (D i) (x i)) t (x i)
      have hnn := normSqD_nonneg (hDpd i) (x i)
      omega
    exact (vec_width_of_normSqD (hDpd i) hle).trans (hd i)
  · intro J Y σ hσ t _ ht hst
    have hr' := hr.pull hσ
    have hsr' := hsr.pull hσ
    have hs2r' := hs2r.pull hσ
    have hD' := hD.pull hσ
    have hA' := hA.pull hσ
    have hk' := hk.pull hσ
    have hs_exp := ((hj.pull hσ).nsub (P.const Y 1)).nsub ht
    have hss_exp := ((hsj.pull hσ).sub (fun _ => 1)).sub t
    have hscale : P Y (fun u => (2 : ℤ) ^ (scaleExp (D (σ u)) (x (σ u)) - 1 - t u)) :=
      (P.const Y (2 : ℤ)).ipow hs_exp hss_exp
    have hAscaled : P Y (fun u => (A (σ u)).map (fun v =>
        ((2 : ℤ) ^ (scaleExp (D (σ u)) (x (σ u)) - 1 - t u)) • v)) := by
      refine hA'.map ?_
      intro K Z τ hτ v _ hv
      refine Program.fin_vec (hr'.pull hτ) (hsr'.pull hτ) ?_
      intro L W ρ hρ a ha
      exact (hscale.pull (hτ.trans hρ)).imul (Program.fin_entry (hv.pull hρ) ha)
    have hfuel : P Y (fun u => 3 ^ (k (σ u))) :=
      (P.const Y 3).npow hk' (hsr'.mono fun u => hkr (σ u))
    have hsfuel : Small Y (fun u => 3 ^ (k (σ u))) :=
      hs2r'.mono fun u => by
        calc 3 ^ k (σ u) ≤ 4 ^ k (σ u) := Nat.pow_le_pow_left (by decide) _
          _ = 2 ^ (2 * k (σ u)) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
          _ ≤ 2 ^ (2 * r (σ u)) := Nat.pow_le_pow_right (by decide) (by have := hkr (σ u); omega)
    have hAnz' : ∀ u, ∀ v ∈ (A (σ u)).map (fun v =>
        ((2 : ℤ) ^ (scaleExp (D (σ u)) (x (σ u)) - 1 - t u)) • v), v ≠ 0 := by
      intro u v hv
      rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
      intro h0
      apply hAnz (σ u) w hw
      ext a
      have ha := congrFun h0 a
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha
      exact (mul_eq_zero.mp ha).resolve_left (by positivity)
    exact P_cvpLoop hr' hsr' hD' (fun u => hDpd (σ u)) hAscaled hAnz' hfuel hsfuel hst

/-- `parityPatterns m` is in `BinaryPT.P` when `Small X (fun i => 2 ^ (m i))`. -/
theorem P_parityPatterns {m : I → ℕ} (hm : P X m) (hs2m : Small X (fun i => 2 ^ (m i))) :
    P X (fun i => parityPatterns (m i)) := by
  have hsm : Small X m := hs2m.mono fun i => Nat.lt_two_pow_self.le
  refine hm.loop hsm (fun _ j => parityPatterns j) ?_ ?_ ?_
  · have hw := (hs2m.mul ((vectorWidth_small hsm (Small.const X 2)).succ)).succ
    obtain ⟨k, hk⟩ := hw
    refine ⟨k, fun i j hj => ?_⟩
    have h1 := width_encode_list_le (parityPatterns j) (w := vectorWidth (m i) 2) (fun ε _ => by
      have hle : (encode ε).width ≤ vectorWidth j 2 :=
        fin_width ε (fun a => by rw [width_encode_bool]; cases ε a <;> decide)
      exact hle.trans (by unfold vectorWidth; gcongr))
    rw [parityPatterns_length] at h1
    have hpow : 2 ^ j ≤ 2 ^ m i := Nat.pow_le_pow_right (by decide) hj
    exact (h1.trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ hpow))).trans (hk i)
  · refine (P.singleton (A := fun _ => Fin 0 → Bool) ?_).congr fun _ => rfl
    refine Program.fin_vec (P.const X 0) (Small.const X 0) ?_
    intro J Y σ _ a _
    exact (P.const Y false).congr fun t => Fin.elim0 (a t)
  · intro J Y σ hσ j hjlt hj hst
    have hsj : Small Y j := (hsm.pull hσ).mono fun t => (hjlt t).le
    have hsnoc (b : Bool) : P Y (fun t =>
        (parityPatterns (j t)).map (fun ε : Fin (j t) → Bool =>
          (Fin.snoc (α := fun _ => Bool) ε b : Fin (j t + 1) → Bool))) := by
      refine hst.map ?_
      intro K Z τ hτ ε _ hε
      refine Program.fin_vec (hj.pull hτ).succ (hsj.pull hτ).succ ?_
      intro L W ρ hρ a ha
      have hlt := ha.finVal.nlt (hj.pull (hτ.trans hρ))
      have hbody : P W (fun u => if h : (a u).val < j (τ (ρ u)) then
          ε (ρ u) ⟨(a u).val, h⟩ else b) := by
        refine hlt.boolCases ?_ ?_
        · intro M U μ hμ htrue
          have hlt' : ∀ u, (a (μ u)).val < j (τ (ρ (μ u))) := fun u => of_decide_eq_true (htrue u)
          refine (Program.fin_entry (hε.pull (hρ.trans hμ))
            ((ha.finVal.pull hμ).finMk hlt')).congr fun u => by simp [hlt' u]
        · intro M U μ hμ hfalse
          have hge : ∀ u, ¬ (a (μ u)).val < j (τ (ρ (μ u))) := fun u =>
            of_decide_eq_false (by simpa using hfalse u)
          exact (P.const U b).congr fun u => by simp [hge u]
      exact hbody.congr fun u => by
        simp only [Fin.snoc, cast_eq]
        rfl
    exact (hsnoc false).append (hsnoc true)

/-- `lllBasis D B` is in `BinaryPT.P` when `Small X r`, `IntPD D`, and `B.det ≠ 0`. -/
theorem P_lllBasis (hr : P X r) (hsr : Small X r)
    {D B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℤ}
    (hD : P X D) (hB : P X B)
    (hDpd : ∀ i, IntPD (D i)) (hBdet : ∀ i, (B i).det ≠ 0) :
    P X (fun i => lllBasis (D i) (B i)) := by
  have hBT : P X (fun i => (B i)ᵀ) := by
    refine Program.fin_matrix hr hsr hr hsr ?_
    intro J Y σ hσ a b ha hb
    exact Program.fin_matrix_entry (hB.pull hσ) hb ha
  have hBTD : P X (fun i => (B i)ᵀ * D i) := ECSolve.HKZ.Program.imul hr hsr hBT hD
  have hBTDB : P X (fun i => (B i)ᵀ * D i * B i) := ECSolve.HKZ.Program.imul hr hsr hBTD hB
  have hG : P X (fun i => gramQMat (D i) (B i)) := by
    refine Program.fin_matrix hr hsr hr hsr ?_
    intro J Y σ hσ a b ha hb
    exact (Program.fin_matrix_entry (hBTDB.pull hσ) ha hb).qint
  have hU : P X (fun i => lllTransform (D i) (B i)) :=
    ECSolve.HKZ.Program.lll hr hsr hG (fun i => gramQMat_valid (hDpd i) (hBdet i))
  exact ECSolve.HKZ.Program.imul hr hsr hB hU

/-- Uniform squared-norm upper bound on every vector in `buildVoronoiPrefix D B m hm`:
at every level, every vector comes from `± buildCosetRep`, whose norm is at most the norm of
`cosetTarget` with `{0, 1}` coordinates. -/
theorem buildVoronoiPrefix_normSqD_le {r : ℕ} {D B : Matrix (Fin r) (Fin r) ℤ}
    (hD : IntPD D) (hB : B.det ≠ 0)
    {R : DLog.Triangular.Mat r} (hR : IsLovaszReduced R)
    (hGR : DLog.RationalGeometry.castMatrix (gramQMat D B) = Rᵀ * R)
    {m : ℕ} (hm : m ≤ r) :
    ∀ v ∈ buildVoronoiPrefix D B m hm,
      normSqD D v ≤
        ((r * r * 2 ^ (encode D).width * (r * 2 ^ (encode B).width) *
          (r * 2 ^ (encode B).width) : ℕ) : ℤ) := by
  cases m with
  | zero =>
    intro v hv; simp [buildVoronoiPrefix] at hv
  | succ i =>
    have hprev_spec := (buildVoronoiPrefix_spec hD hB hR hGR i (Nat.le_of_succ_le hm)).1
    have hprev2_nz : ∀ u ∈ (buildVoronoiPrefix D B i (Nat.le_of_succ_le hm)).map
        (fun w => (2 : ℤ) • w), u ≠ 0 := (hprev_spec.scale (by norm_num)).ne_zero
    have hcoset_bound : ∀ ε : Fin (i + 1) → Bool,
        normSqD D (buildCosetRep D B i hm
          ((buildVoronoiPrefix D B i (Nat.le_of_succ_le hm)).map (fun w => (2 : ℤ) • w)) ε) ≤
        ((r * r * 2 ^ (encode D).width * (r * 2 ^ (encode B).width) *
          (r * 2 ^ (encode B).width) : ℕ) : ℤ) := by
      intro ε
      set prev2 := (buildVoronoiPrefix D B i (Nat.le_of_succ_le hm)).map (fun w => (2 : ℤ) • w)
      set K := Nat.sqrt (2 ^ (i + 1) - 1)
      have hK1 : 1 ≤ K := by
        rw [Nat.le_sqrt]
        have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
        rw [pow_succ]; omega
      set b := ε ⟨i, Nat.lt_succ_self i⟩
      have hmem_k : digit b ∈ parityRange K b := by
        rw [mem_parityRange_iff]
        cases b <;> simp [digit, hK1]
      have hne : ((parityRange K b).map (fun k => cvp D i prev2 (cosetTarget B i hm ε k))) ≠ [] := by
        intro h0
        have := List.map_eq_nil_iff.mp h0
        rw [this] at hmem_k
        cases hmem_k
      have hcand_mem : cvp D i prev2 (cosetTarget B i hm ε (digit b)) ∈
          (parityRange K b).map (fun k => cvp D i prev2 (cosetTarget B i hm ε k)) :=
        List.mem_map.mpr ⟨digit b, hmem_k, rfl⟩
      have hpick := (pickShortest_spec D (cosetTarget B i hm ε (digit b)) hne).2 _ hcand_mem
      have hcvp_le := cvp_normSqD_le hD hprev2_nz i (cosetTarget B i hm ε (digit b))
      have hcoord : ∀ a : Fin r,
          (cosetTarget B i hm ε (digit b) a).natAbs ≤ r * 2 ^ (encode B).width := by
        intro a
        unfold cosetTarget prefixBasis mulVec dotProduct
        simp only [Matrix.submatrix_apply, id_eq]
        have hsum_abs : (∑ j : Fin (i + 1), B a (Fin.castLE hm j) *
            (if j.val = i then digit b else digit (ε j))).natAbs ≤
            ∑ j : Fin (i + 1), (B a (Fin.castLE hm j) *
            (if j.val = i then digit b else digit (ε j))).natAbs := by
          have h := Finset.abs_sum_le_sum_abs
            (fun j : Fin (i + 1) => B a (Fin.castLE hm j) *
              (if j.val = i then digit b else digit (ε j))) Finset.univ
          have hl : |(∑ j : Fin (i + 1), B a (Fin.castLE hm j) *
              (if j.val = i then digit b else digit (ε j)))| =
              ((∑ j : Fin (i + 1), B a (Fin.castLE hm j) *
                (if j.val = i then digit b else digit (ε j))).natAbs : ℤ) :=
            (Int.natCast_natAbs _).symm
          have hr : (∑ j : Fin (i + 1), |B a (Fin.castLE hm j) *
              (if j.val = i then digit b else digit (ε j))|) =
              ((∑ j : Fin (i + 1), (B a (Fin.castLE hm j) *
                (if j.val = i then digit b else digit (ε j))).natAbs : ℕ) : ℤ) := by
            push_cast; rfl
          rw [hl, hr] at h
          exact_mod_cast h
        refine hsum_abs.trans ?_
        calc ∑ j : Fin (i + 1), (B a (Fin.castLE hm j) *
                (if j.val = i then digit b else digit (ε j))).natAbs
            ≤ ∑ _j : Fin (i + 1), 2 ^ (encode B).width := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [Int.natAbs_mul]
              have hd1 : (if j.val = i then digit b else digit (ε j)).natAbs ≤ 1 := by
                split_ifs
                · cases b <;> decide
                · cases ε j <;> decide
              have hBentry : (B a (Fin.castLE hm j)).natAbs ≤ 2 ^ (encode B).width :=
                (int_natAbs_le_two_pow_width _).trans
                  (Nat.pow_le_pow_right (by decide) (fin_matrix_entry_width B a _))
              calc (B a (Fin.castLE hm j)).natAbs *
                    (if j.val = i then digit b else digit (ε j)).natAbs
                  ≤ 2 ^ (encode B).width * 1 := Nat.mul_le_mul hBentry hd1
                _ = 2 ^ (encode B).width := mul_one _
          _ = (i + 1) * 2 ^ (encode B).width := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          _ ≤ r * 2 ^ (encode B).width := Nat.mul_le_mul_right _ hm
      exact (hpick.trans hcvp_le).trans (normSqD_le_of_coord_bound D _ hcoord)
    intro v hv
    simp only [buildVoronoiPrefix, buildNextVoronoiList, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at hv
    rcases hv with ⟨ε, _, rfl | rfl⟩
    · exact hcoset_bound ε
    · rw [normSqD_neg]; exact hcoset_bound ε

private theorem P_pickShortest (hr : P X r) (hsr : Small X r)
    {D : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℤ}
    {fallback : ∀ i, Vec (r i)} {xs : ∀ i, List (Vec (r i))}
    (hD : P X D) (hfb : P X fallback) (hxs : P X xs) :
    P X (fun i => pickShortest (D i) (fallback i) (xs i)) := by
  refine hxs.listCases ?_ ?_
  · intro J Y σ hσ hnil
    exact (hfb.pull hσ).congr fun t => by simp [pickShortest, hnil t]
  · intro J Y σ hσ a l hcons ha hl
    have hfold : P Y (fun t => (l t).foldl (fun best y =>
        if normSqD (D (σ t)) y < normSqD (D (σ t)) best then y else best) (a t)) := by
      refine hl.foldl ha ?_ ?_
      · intro K Z τ hτ best y hbest hy
        have hlt := (P_normSqD (hr.pull (hσ.trans hτ)) (hsr.pull (hσ.trans hτ))
          (hD.pull (hσ.trans hτ)) hy).ilt
          (P_normSqD (hr.pull (hσ.trans hτ)) (hsr.pull (hσ.trans hτ))
            (hD.pull (hσ.trans hτ)) hbest)
        exact hlt.ite hy hbest
      · obtain ⟨k, hk⟩ := (hxs.pull hσ).width
        refine ⟨k, fun t j hj => ?_⟩
        have hmem_or : ∀ (ys : List (Vec (r (σ t)))) (acc : Vec (r (σ t))),
            let res := ys.foldl (fun best y =>
              if normSqD (D (σ t)) y < normSqD (D (σ t)) best then y else best) acc
            res = acc ∨ res ∈ ys := fun ys acc => (foldl_shortest_spec_mem (D (σ t)) ys acc)
        rcases hmem_or ((l t).take j) (a t) with heq | hmem
        · rw [heq]
          have ha_mem : a t ∈ xs (σ t) := by rw [hcons t]; exact List.mem_cons_self
          exact (width_encode_of_mem ha_mem).trans (hk t)
        · have hy_mem : ((l t).take j).foldl (fun best y =>
              if normSqD (D (σ t)) y < normSqD (D (σ t)) best then y else best) (a t) ∈ xs (σ t) := by
            rw [hcons t]
            exact List.mem_cons_of_mem (a t) (List.mem_of_mem_take hmem)
          exact (width_encode_of_mem hy_mem).trans (hk t)
    exact hfold.congr fun t => by simp [pickShortest, hcons t]
where
  foldl_shortest_spec_mem {m : ℕ} (D : Matrix (Fin m) (Fin m) ℤ)
      (ys : List (Vec m)) (acc : Vec m) :
      let res := ys.foldl (fun best y => if normSqD D y < normSqD D best then y else best) acc
      res = acc ∨ res ∈ ys := by
    induction ys generalizing acc with
    | nil => left; rfl
    | cons u rest ih =>
      simp only [List.foldl_cons]
      rcases ih (if normSqD D u < normSqD D acc then u else acc) with heq | hmem
      · rw [heq]
        split_ifs
        · exact Or.inr List.mem_cons_self
        · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem u hmem)

private theorem P_buildNextVoronoiList (hr : P X r) (hs2r : Small X (fun i => 2 ^ (2 * r i)))
    {D B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℤ}
    {idx : I → ℕ} (hidx : P X idx) (hidx_lt : ∀ i, idx i < r i)
    {prev : ∀ i, List (Vec (r i))}
    (hD : P X D) (hDpd : ∀ i, IntPD (D i))
    (hB : P X B)
    (hprev : P X prev) (hprev_nz : ∀ i, ∀ v ∈ prev i, v ≠ 0) :
    P X (fun i => buildNextVoronoiList (D i) (B i) (idx i) (hidx_lt i) (prev i)) := by
  have hsr : Small X r := hs2r.mono fun i =>
    (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hsidx : Small X idx := hsr.mono fun i => (hidx_lt i).le
  have hprev2 : P X (fun i => (prev i).map (fun v => (2 : ℤ) • v)) := by
    refine hprev.map ?_
    intro J Y σ hσ v _ hv
    refine Program.fin_vec (hr.pull hσ) (hsr.pull hσ) ?_
    intro K Z τ hτ a ha
    exact (P.const Z (2 : ℤ)).imul (Program.fin_entry (hv.pull hτ) ha)
  have hprev2_nz : ∀ i, ∀ v ∈ (prev i).map (fun v => (2 : ℤ) • v), v ≠ 0 := by
    intro i v hv
    rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
    intro h0
    apply hprev_nz i u hu
    ext a
    have ha : (2 : ℤ) * u a = 0 := by simpa using congrFun h0 a
    change u a = 0
    omega
  have hs2idx1 : Small X (fun i => 2 ^ (idx i + 1)) :=
    (hs2r.mul (Small.const X 2)).mono fun i => by
      have h1 : idx i + 1 ≤ r i := hidx_lt i
      have h2 : 2 ^ (idx i + 1) ≤ 2 ^ (2 * r i) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  have hpat := P_parityPatterns hidx.succ hs2idx1
  have hnzpat : P X (fun i => nonzeroParityPatterns (idx i + 1)) := by
    unfold nonzeroParityPatterns
    refine hpat.filter ?_
    intro J Y σ hσ ε _ hε
    have hisz : P Y (fun t => isZeroParity (ε t)) := by
      unfold isZeroParity
      refine ((hidx.pull hσ).succ.finRange (hsidx.pull hσ).succ).all ?_
      intro K Z τ hτ a _ ha
      exact (Program.fin_entry (hε.pull hτ) ha).bnot
    exact hisz.bnot
  unfold buildNextVoronoiList
  refine hnzpat.flatMap ?_
  intro J Y σ hσ ε _ hε
  have hr' := hr.pull hσ
  have hsr' := hsr.pull hσ
  have hs2r' := hs2r.pull hσ
  have hD' := hD.pull hσ
  have hB' := hB.pull hσ
  have hidx' := hidx.pull hσ
  have hsidx' := hsidx.pull hσ
  have hprev2' := hprev2.pull hσ
  have hK : P Y (fun t => Nat.sqrt (2 ^ (idx (σ t) + 1) - 1)) :=
    P.nsqrt (((P.const Y 2).npow hidx'.succ hsidx'.succ).nsub (P.const Y 1))
  have hsK : Small Y (fun t => Nat.sqrt (2 ^ (idx (σ t) + 1) - 1)) :=
    (hs2idx1.pull hσ).mono fun t => (Nat.sqrt_le_self _).trans (Nat.sub_le _ _)
  have hlast : P Y (fun t => ε t ⟨idx (σ t), Nat.lt_succ_self _⟩) :=
    Program.fin_entry hε (hidx'.finMk fun t => Nat.lt_succ_self _)
  have hdigit_last : P Y (fun t => digit (ε t ⟨idx (σ t), Nat.lt_succ_self _⟩)) :=
    hlast.bite (P.const Y (1 : ℤ)) (P.const Y (0 : ℤ))
  have hks : P Y (fun t => parityRange (Nat.sqrt (2 ^ (idx (σ t) + 1) - 1))
      (ε t ⟨idx (σ t), Nat.lt_succ_self _⟩)) := by
    unfold parityRange
    have hlen := ((P.const Y 2).nmul hK).succ
    have hslen := ((Small.const Y 2).mul hsK).succ
    have hraw : P Y (fun t => (List.range (2 * Nat.sqrt (2 ^ (idx (σ t) + 1) - 1) + 1)).map
        (fun u : ℕ => (u : ℤ) - (Nat.sqrt (2 ^ (idx (σ t) + 1) - 1) : ℤ))) := by
      refine (hlen.range hslen).map ?_
      intro K Z τ hτ u _ hu
      exact hu.intCast.isub (hK.pull hτ).intCast
    refine hraw.filter ?_
    intro K Z τ hτ k _ hk
    exact (hk.imod (P.const Z (2 : ℤ))).eq (hdigit_last.pull hτ)
  have htarget : PF Y (fun t (k : ℤ) => cosetTarget (B (σ t)) (idx (σ t)) (hidx_lt (σ t)) (ε t) k) := by
    intro K Z τ hτ k hk
    refine Program.fin_vec (hr'.pull hτ) (hsr'.pull hτ) ?_
    intro L W ρ hρ a ha
    refine ECSolve.Det.isumFin (hidx'.pull (hτ.trans hρ)).succ (hsidx'.pull (hτ.trans hρ)).succ ?_
    intro M U μ hμ b hb
    have hBval := Program.fin_matrix_entry (hB'.pull ((hτ.trans hρ).trans hμ))
      (ha.pull hμ) (hb.finVal.finMk fun u => by
        have h1 := (b u).isLt; have h2 := hidx_lt (σ (τ (ρ (μ u)))); omega)
    have hcoeff : P U (fun u => if (b u).val = idx (σ (τ (ρ (μ u)))) then
        k (ρ (μ u)) else digit (ε (τ (ρ (μ u))) (b u))) := by
      have heq := hb.finVal.eq (hidx'.pull ((hτ.trans hρ).trans hμ))
      have hdig := (Program.fin_entry (hε.pull ((hτ.trans hρ).trans hμ)) hb).bite
        (P.const U (1 : ℤ)) (P.const U (0 : ℤ))
      exact heq.ite (hk.pull (hρ.trans hμ)) hdig
    exact hBval.imul hcoeff
  have hcands : P Y (fun t => (parityRange (Nat.sqrt (2 ^ (idx (σ t) + 1) - 1))
      (ε t ⟨idx (σ t), Nat.lt_succ_self _⟩)).map (fun k =>
        cvp (D (σ t)) (idx (σ t)) ((prev (σ t)).map (fun v => (2 : ℤ) • v))
          (cosetTarget (B (σ t)) (idx (σ t)) (hidx_lt (σ t)) (ε t) k))) := by
    refine hks.map ?_
    intro K Z τ hτ k _ hk
    exact P_cvp (hr'.pull hτ) (hs2r'.pull hτ) (hD'.pull hτ) (fun u => hDpd (σ (τ u)))
      (hidx'.pull hτ) (fun u => (hidx_lt (σ (τ u))).le)
      (hprev2'.pull hτ) (fun u => hprev2_nz (σ (τ u))) (htarget hτ hk)
  have hw : P Y (fun t => buildCosetRep (D (σ t)) (B (σ t)) (idx (σ t)) (hidx_lt (σ t))
      ((prev (σ t)).map (fun v => (2 : ℤ) • v)) (ε t)) :=
    P_pickShortest hr' hsr' hD' (htarget (Sub.self Y) hdigit_last) hcands
  have hnegw : P Y (fun t => -buildCosetRep (D (σ t)) (B (σ t)) (idx (σ t)) (hidx_lt (σ t))
      ((prev (σ t)).map (fun v => (2 : ℤ) • v)) (ε t)) := by
    refine Program.fin_vec hr' hsr' ?_
    intro K Z τ hτ a ha
    exact (Program.fin_entry (hw.pull hτ) ha).ineg
  exact hw.cons (hnegw.singleton)

/-- `buildVoronoiList D B` is in `BinaryPT.P` when `Small X (fun i => 2 ^ (2 * r i))`
and `B` is LLL-reduced for `D`. -/
theorem P_buildVoronoiList (hr : P X r) (hs2r : Small X (fun i => 2 ^ (2 * r i)))
    {D B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℤ}
    (hD : P X D) (hDpd : ∀ i, IntPD (D i))
    (hB : P X B) (hBdet : ∀ i, (B i).det ≠ 0)
    (hBlll : ∀ i, ∃ R : DLog.Triangular.Mat (r i), IsLovaszReduced R ∧
      DLog.RationalGeometry.castMatrix (gramQMat (D i) (B i)) = Rᵀ * R) :
    P X (fun i => buildVoronoiList (D i) (B i)) := by
  have hsr : Small X r := hs2r.mono fun i =>
    (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_right (by decide) (by omega))
  let st (i : I) (j : ℕ) : List (Vec (r i)) :=
    buildVoronoiPrefix (D i) (B i) (min j (r i)) (Nat.min_le_right j (r i))
  refine (hr.loop hsr st ?_ (P.nil (A := fun i => Vec (r i))) ?_).congr fun i => by
    simp [st, buildVoronoiList]
  · -- Uniform width bound on `buildVoronoiPrefix D B m hm`:
    -- length `≤ 2^(r+1)` and each vector has `normSqD D v ≤ N`, so `N.size` is `Small X`!
    let Nsize (i : I) : ℕ :=
      2 * (r i).size + (encode (D i)).width + 2 * ((r i).size + (encode (B i)).width) + 10
    have hNsize_small : Small X Nsize :=
      ((((Small.const X 2).mul hsr.size).add hD.width).add
        ((Small.const X 2).mul (hsr.size.add hB.width))).add (Small.const X 10)
    have hvecW_small := vectorWidth_small hsr
      ((hNsize_small.add (hsr.mul (hsr.add hD.width))).add (Small.const X 5))
    have hlen_small : Small X (fun i => 2 ^ (r i + 1)) :=
      (hs2r.mul (Small.const X 2)).mono fun i => by
        rw [pow_succ]
        have : 2 ^ r i ≤ 2 ^ (2 * r i) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    obtain ⟨k, hk⟩ := (hlen_small.mul hvecW_small.succ).succ
    refine ⟨k, fun i j _ => ?_⟩
    obtain ⟨R, hR, hGR⟩ := hBlll i
    have hspec := buildVoronoiPrefix_spec (hDpd i) (hBdet i) hR hGR
      (min j (r i)) (Nat.min_le_right j (r i))
    have hlen_le : (st i j).length ≤ 2 ^ (r i + 1) :=
      hspec.2.trans (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (Nat.min_le_right j (r i))))
    set N : ℕ := r i * r i * 2 ^ (encode (D i)).width *
      (r i * 2 ^ (encode (B i)).width) * (r i * 2 ^ (encode (B i)).width)
    have hN_sz : N.size ≤ Nsize i := by
      have hrlt : r i < 2 ^ (r i).size := Nat.lt_size_self (r i)
      have hN_lt : N < 2 ^ Nsize i := by
        have hpos1 : 0 < 2 ^ (encode (D i)).width := by positivity
        have hpos2 : 0 < 2 ^ (encode (B i)).width := by positivity
        have hrb : r i * 2 ^ (encode (B i)).width < 2 ^ ((r i).size + (encode (B i)).width) := by
          rw [pow_add]; exact Nat.mul_lt_mul_of_pos_right hrlt hpos2
        have hrr : r i * r i < 2 ^ (2 * (r i).size) := by
          rw [two_mul, pow_add]; exact Nat.mul_lt_mul'' hrlt hrlt
        have h1 : r i * r i * 2 ^ (encode (D i)).width <
            2 ^ (2 * (r i).size + (encode (D i)).width) := by
          rw [pow_add]; exact Nat.mul_lt_mul_of_pos_right hrr hpos1
        have h2 : (r i * 2 ^ (encode (B i)).width) * (r i * 2 ^ (encode (B i)).width) <
            2 ^ (2 * ((r i).size + (encode (B i)).width)) := by
          rw [two_mul, pow_add]; exact Nat.mul_lt_mul'' hrb hrb
        have h3 : N < 2 ^ (2 * (r i).size + (encode (D i)).width +
            2 * ((r i).size + (encode (B i)).width)) := by
          rw [pow_add]
          have hN_eq : N = (r i * r i * 2 ^ (encode (D i)).width) *
              ((r i * 2 ^ (encode (B i)).width) * (r i * 2 ^ (encode (B i)).width)) := by
            dsimp [N]; ring
          rw [hN_eq]
          exact Nat.mul_lt_mul'' h1 h2
        exact h3.trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [Nsize]; omega))
      exact Nat.size_le.mpr hN_lt
    have hlist := width_encode_list_le (st i j)
      (w := vectorWidth (r i) (Nsize i + r i * (r i + (encode (D i)).width) + 5)) (fun v hv => by
        have hns := buildVoronoiPrefix_normSqD_le (hDpd i) (hBdet i) hR hGR
          (Nat.min_le_right j (r i)) v hv
        have hw := vec_width_of_normSqD (hDpd i) hns
        exact hw.trans (by unfold vectorWidth; gcongr))
    exact (hlist.trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ hlen_le))).trans (hk i)
  · intro J Y σ hσ j hjlt hj hst
    have hprev_nz : ∀ t, ∀ v ∈ st (σ t) (j t), v ≠ 0 := by
      intro t
      obtain ⟨R, hR, hGR⟩ := hBlll (σ t)
      exact (buildVoronoiPrefix_spec (hDpd (σ t)) (hBdet (σ t)) hR hGR _ _).1.ne_zero
    have hstep := P_buildNextVoronoiList (hr.pull hσ) (hs2r.pull hσ)
      hj hjlt (hD.pull hσ) (fun t => hDpd (σ t)) (hB.pull hσ) hst hprev_nz
    refine hstep.congr fun t => ?_
    have hmin1 : min (j t + 1) (r (σ t)) = j t + 1 := Nat.min_eq_left (hjlt t)
    have hmin0 : min (j t) (r (σ t)) = j t := Nat.min_eq_left (hjlt t).le
    dsimp only [st]
    have heq : ∀ (m : ℕ) (hm : m ≤ r (σ t)) (h : m = j t + 1),
        buildVoronoiPrefix (D (σ t)) (B (σ t)) m hm =
        buildNextVoronoiList (D (σ t)) (B (σ t)) (j t) (hjlt t)
          (buildVoronoiPrefix (D (σ t)) (B (σ t)) (j t) (hjlt t).le) := by
      rintro _ hm rfl; rfl
    have heq0 : ∀ (m : ℕ) (hm : m ≤ r (σ t)) (h : m = j t),
        buildVoronoiPrefix (D (σ t)) (B (σ t)) m hm =
        buildVoronoiPrefix (D (σ t)) (B (σ t)) (j t) (hjlt t).le := by
      rintro _ hm rfl; rfl
    rw [heq _ _ hmin1, heq0 _ _ hmin0]

/-- `preprocessVoronoi D B` is in `BinaryPT.P` when `Small X (fun i => 2 ^ (2 * r i))`,
`IntPD D`, and `B.det ≠ 0`. -/
theorem P_preprocessVoronoi (hr : P X r) (hs2r : Small X (fun i => 2 ^ (2 * r i)))
    {D B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℤ}
    (hD : P X D) (hDpd : ∀ i, IntPD (D i))
    (hB : P X B) (hBdet : ∀ i, (B i).det ≠ 0) :
    P X (fun i => preprocessVoronoi (D i) (B i)) := by
  have hsr : Small X r := hs2r.mono fun i =>
    (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hB' := P_lllBasis hr hsr hD hB hDpd hBdet
  have hA := P_buildVoronoiList hr hs2r hD hDpd hB'
    (fun i => lllBasis_det_ne_zero (hBdet i)) (fun i => lllBasis_lovasz (hDpd i) (hBdet i))
  exact hB'.pair hA

/-- `allMinCosetReps D B A x` is in `BinaryPT.P` when `Small X (fun i => 2 ^ (2 * r i))`,
`IntPD D`, and every vector in `A` is nonzero. -/
theorem P_allMinCosetReps (hr : P X r) (hs2r : Small X (fun i => 2 ^ (2 * r i)))
    {D B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℤ}
    {A : ∀ i, List (Vec (r i))} {x : ∀ i, Vec (r i)}
    (hD : P X D) (hDpd : ∀ i, IntPD (D i))
    (hB : P X B) (hA : P X A) (hAnz : ∀ i, ∀ v ∈ A i, v ≠ 0) (hx : P X x) :
    P X (fun i => allMinCosetReps (D i) (B i) (A i) (x i)) := by
  have hsr : Small X r := hs2r.mono fun i =>
    (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hs2r1 : Small X (fun i => 2 ^ (r i)) :=
    hs2r.mono fun i => Nat.pow_le_pow_right (by decide) (by omega)
  have hA2 : P X (fun i => (A i).map (fun v => (2 : ℤ) • v)) := by
    refine hA.map ?_
    intro J Y σ hσ v _ hv
    refine Program.fin_vec (hr.pull hσ) (hsr.pull hσ) ?_
    intro K Z τ hτ a ha
    exact (P.const Z (2 : ℤ)).imul (Program.fin_entry (hv.pull hτ) ha)
  have hA2nz : ∀ i, ∀ v ∈ (A i).map (fun v => (2 : ℤ) • v), v ≠ 0 := by
    intro i v hv
    rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
    intro h0
    apply hAnz i u hu
    ext a
    have ha : (2 : ℤ) * u a = 0 := by simpa using congrFun h0 a
    change u a = 0
    omega
  have hpat := P_parityPatterns hr hs2r1
  have hcands : P X (fun i => (parityPatterns (r i)).map (fun ε =>
      cvp (D i) (r i) ((A i).map (fun v => (2 : ℤ) • v))
        (x i + B i *ᵥ (fun j => digit (ε j))))) := by
    refine hpat.map ?_
    intro J Y σ hσ ε _ hε
    have hshift : P Y (fun t => x (σ t) + B (σ t) *ᵥ (fun j => digit (ε t j))) := by
      refine Program.fin_vec (hr.pull hσ) (hsr.pull hσ) ?_
      intro K Z τ hτ a ha
      have hBdig : P Z (fun u => ∑ j : Fin (r (σ (τ u))),
          B (σ (τ u)) (a u) j * digit (ε (τ u) j)) := by
        refine ECSolve.Det.isumFin (hr.pull (hσ.trans hτ)) (hsr.pull (hσ.trans hτ)) ?_
        intro L W ρ hρ j hj
        have hBj := Program.fin_matrix_entry (hB.pull ((hσ.trans hτ).trans hρ)) (ha.pull hρ) hj
        have hdj := (Program.fin_entry (hε.pull (hτ.trans hρ)) hj).bite
          (P.const W (1 : ℤ)) (P.const W (0 : ℤ))
        exact hBj.imul hdj
      exact (Program.fin_entry (hx.pull (hσ.trans hτ)) ha).iadd hBdig
    exact P_cvp (hr.pull hσ) (hs2r.pull hσ) (hD.pull hσ) (fun t => hDpd (σ t))
      (hr.pull hσ) (fun _ => le_rfl) (hA2.pull hσ) (fun t => hA2nz (σ t)) hshift
  have hdMin := P_normSqD hr hsr hD (P_cvp hr hs2r hD hDpd hr (fun _ => le_rfl) hA hAnz hx)
  unfold allMinCosetReps
  refine hcands.filter ?_
  intro J Y σ hσ y _ hy
  exact (P_normSqD (hr.pull hσ) (hsr.pull hσ) (hD.pull hσ) hy).eq (hdMin.pull hσ)

end VoronoiPT

end Sqrt12.VoronoiCVPPT

#print axioms Sqrt12.VoronoiCVPPT.qInv_eq
#print axioms Sqrt12.VoronoiCVPPT.posDef_dom_of_invNormExp
#print axioms Sqrt12.VoronoiCVPPT.P_qInv
#print axioms Sqrt12.VoronoiCVPPT.P_invNormExp
#print axioms Sqrt12.VoronoiCVPPT.P_cvp
#print axioms Sqrt12.VoronoiCVPPT.P_preprocessVoronoi
#print axioms Sqrt12.VoronoiCVPPT.P_allMinCosetReps
