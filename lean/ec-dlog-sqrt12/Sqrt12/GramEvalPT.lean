import Sqrt12.ApproxPT
import Sqrt12.VoronoiCVPPT
import Sqrt12.LinearPhasePT
import Sqrt12.QuadraticGaussFull
import ECIdentity.Gram
import ECIdentity.Poisson
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Polynomial-Time (`BinaryPT.P`) Gram Entry & Base-Case Evaluators for Appendix A

This module implements and certifies the per-level building blocks of the Appendix A
single-child Gram recursion (`gaussian.tex`, Theorem A.1):

1. **Symmetrization & Exact Nearest-Integer Rounding (`symMat`, `quadPhase`, `qRound`,
   `nearestRatVec`, `levelBaseEval`)**:
   - Symmetrizes any rational quadratic form `C` without changing `zᵀ C z`.
   - Computes `qRound q = (⌊2 * q⌋ + 1) / 2 = round (q : ℝ)` in `BinaryPT.P`.
   - Evaluates the stopping-rule base term `exp(-π ‖z_* - a_k‖_{A_k}^2) * ee(Q_{k,d}(z_*))`
     to error `≤ 2^(-m-2)` in `BinaryPT.P`.
2. **Rank-`2s` Bilinear-Poisson Gram Evaluator (`gramEntryEval`)**:
   - Uses `ECIdentity.Gram.sameParityEquiv`, `ECIdentity.Gram.parity_indicator`, and
     `Sqrt12.QuadraticGaussFull.general_bilinear_poisson` to express
     `childSum qA_k a_k Q_k ε * conj (childSum qA_k a_k Q_k η)` as the average over
     `ρ ∈ {0, 1}^s` of `((√(det B_pois))⁻¹ : ℂ) * ee(c' + f_ρᵀ a') * linearPhaseSum F G c ξ`
     in rank `2 * s`.
   - Evaluates each term via `Sqrt12.LinearPhasePT.linearPhaseEval`, `approxSqrt`, and
     `approxEE`, averages over `2^s` parity twists, and dyadic-rounds to `2*m + 2*s + 12` bits.
   - Proves `gramEntryEval_error` (error `≤ ((1 / 2^m) / (16 * 2^s))^2 / 4`),
     denominator & norm bounds, and `P_gramEntryEval` in `BinaryPT.P` when
     `Small X (fun i => 2 ^ (4 * s i))` and `Small X k`, `Small X m`, `Small X h`.
-/

namespace Sqrt12.GramEvalPT

open Finset Complex Real Matrix
open scoped ComplexConjugate
open ECSolve.TraceCRT.BinaryPT ECSolve.Integral ECSolve.Integral.Program
open ECIdentity.Poisson ECIdentity.Gram
open Sqrt12.DampedFilter Sqrt12.QuadraticGauss Sqrt12.QuadraticGaussFull
open Sqrt12.ApproxPT Sqrt12.VoronoiCVPPT Sqrt12.LinearPhasePT

/-! ## Section 1: Symmetrization, Quadratic Phase, and Base-Case Evaluation -/

section BaseAndPhase

/-- Symmetrize a rational matrix: `(C + Cᵀ) / 2`. -/
def symMat {s : ℕ} (C : Matrix (Fin s) (Fin s) ℚ) : Matrix (Fin s) (Fin s) ℚ :=
  Matrix.of fun i j => (C i j + C j i) / 2

theorem symMat_sym {s : ℕ} (C : Matrix (Fin s) (Fin s) ℚ) (i j : Fin s) :
    symMat C i j = symMat C j i := by
  simp only [symMat, Matrix.of_apply]; ring

/-- Rational quadratic phase `Q(z) = zᵀ C z + bᵀ z + c`. -/
def quadPhaseQ {s : ℕ} (C : Matrix (Fin s) (Fin s) ℚ) (b : Fin s → ℚ) (c : ℚ)
    (z : Fin s → ℤ) : ℚ :=
  (∑ i : Fin s, ∑ j : Fin s, (z i : ℚ) * C i j * (z j : ℚ)) +
  (∑ i : Fin s, b i * (z i : ℚ)) + c

/-- Real-valued quadratic phase `Q(z) = (quadPhaseQ C b c z : ℝ)`. -/
def quadPhase {s : ℕ} (C : Matrix (Fin s) (Fin s) ℚ) (b : Fin s → ℚ) (c : ℚ)
    (z : Fin s → ℤ) : ℝ :=
  (quadPhaseQ C b c z : ℝ)

theorem quadPhaseQ_symMat {s : ℕ} (C : Matrix (Fin s) (Fin s) ℚ) (b : Fin s → ℚ) (c : ℚ)
    (z : Fin s → ℤ) :
    quadPhaseQ (symMat C) b c z = quadPhaseQ C b c z := by
  unfold quadPhaseQ symMat
  congr 2
  have h1 : ∑ i : Fin s, ∑ j : Fin s, (z i : ℚ) * ((C i j + C j i) / 2) * (z j : ℚ) =
      (∑ i : Fin s, ∑ j : Fin s, (z i : ℚ) * C i j * (z j : ℚ)) / 2 +
      (∑ i : Fin s, ∑ j : Fin s, (z i : ℚ) * C j i * (z j : ℚ)) / 2 := by
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ i : Fin s, ∑ j : Fin s, (z i : ℚ) * C j i * (z j : ℚ) =
      ∑ i : Fin s, ∑ j : Fin s, (z i : ℚ) * C i j * (z j : ℚ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [Matrix.of_apply]
  rw [h1, h2]; ring

theorem quadPhase_symMat {s : ℕ} (C : Matrix (Fin s) (Fin s) ℚ) (b : Fin s → ℚ) (c : ℚ)
    (z : Fin s → ℤ) :
    quadPhase (symMat C) b c z = quadPhase C b c z := by
  unfold quadPhase; rw [quadPhaseQ_symMat]

/-- Exact computable rounding `qRound q = (⌊2 * q⌋ + 1) / 2 = round (q : ℝ)`. -/
def qRound (q : ℚ) : ℤ := (⌊2 * q⌋ + 1) / 2

theorem qRound_eq_round (q : ℚ) : qRound q = round (q : ℝ) := by
  rw [round_eq_div, qRound]
  have hfl : ⌊(2 : ℝ) * (q : ℝ)⌋ = ⌊(2 : ℚ) * q⌋ := by
    rw [show (2 : ℝ) * (q : ℝ) = (((2 : ℚ) * q : ℚ) : ℝ) by push_cast; rfl]
    exact Rat.floor_cast (2 * q)
  rw [hfl]

/-- Coordinatewise nearest integer vector to a rational shift `a : Fin s → ℚ`. -/
def nearestRatVec {s : ℕ} (a : Fin s → ℚ) : Fin s → ℤ :=
  fun i => qRound (a i)

theorem nearestRatVec_eq {s : ℕ} (a : Fin s → ℚ) :
    nearestRatVec a = nearestVec (fun i => (a i : ℝ)) := by
  funext i; exact qRound_eq_round (a i)

/-- Matrix at recursion depth `k`: `A_k = (4^k : ℚ) • A`. -/
def levelQuadMat {s : ℕ} (A : Matrix (Fin s) (Fin s) ℚ) (k : ℕ) : Matrix (Fin s) (Fin s) ℚ :=
  ((4 ^ k : ℕ) : ℚ) • A

/-- Shift vector at recursion node `(k, d)`: `a_{k,d} = (a - d) / 2^k`. -/
def levelShift {s : ℕ} (a : Fin s → ℚ) (k : ℕ) (d : Fin s → ℤ) : Fin s → ℚ :=
  fun i => (a i - (d i : ℚ)) / ((2 ^ k : ℕ) : ℚ)

/-- Phase function at recursion node `(k, d)`: `Q_{k,d}(x) = Q(2^k * x + d)`. -/
def levelPhase {s : ℕ} (C_sym : Matrix (Fin s) (Fin s) ℚ) (b : Fin s → ℚ) (c : ℚ)
    (k : ℕ) (d : Fin s → ℤ) (x : Fin s → ℤ) : ℝ :=
  quadPhase C_sym b c (fun i => ((2 ^ k : ℕ) : ℤ) * x i + d i)

/-- Real quadratic form `matQuad (levelQuadMat A k)` scales as `matQuad A (2^k • y)`. -/
theorem matQuad_levelQuadMat {s : ℕ} (A : Matrix (Fin s) (Fin s) ℚ) (k : ℕ) (x : Fin s → ℝ) :
    matQuad ((levelQuadMat A k).map (Rat.cast : ℚ → ℝ)) x =
      matQuad (A.map (Rat.cast : ℚ → ℝ)) (fun i => (2 : ℝ) ^ k * x i) := by
  unfold matQuad levelQuadMat
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast]
  have h4 : ((4 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
    push_cast; rw [← mul_pow]; norm_num
  rw [h4]; ring

/-- Stepping `levelQuadMat` by `y ↦ 2 * y` gives `levelQuadMat A (k + 1)`. -/
theorem matQuad_levelQuadMat_child {s : ℕ} (A : Matrix (Fin s) (Fin s) ℚ) (k : ℕ) (y : Fin s → ℝ) :
    matQuad ((levelQuadMat A k).map (Rat.cast : ℚ → ℝ)) (fun i => 2 * y i) =
      matQuad ((levelQuadMat A (k + 1)).map (Rat.cast : ℚ → ℝ)) y := by
  rw [matQuad_levelQuadMat, matQuad_levelQuadMat]
  congr 1; funext i; rw [pow_succ]; ring

/-- Child shift formula: `(a_{k,d} - ε) / 2 = a_{k+1, d + 2^k * ε}`. -/
theorem levelShift_child {s : ℕ} (a : Fin s → ℚ) (k : ℕ) (d : Fin s → ℤ) (ε : Fin s → Bool) :
    (fun i => ((levelShift a k d i : ℝ) - (if ε i then (1 : ℝ) else 0)) / 2) =
      fun i => (levelShift a (k + 1) (fun j => d j + ((2 ^ k : ℕ) : ℤ) * (if ε j then 1 else 0)) i : ℝ) := by
  funext i
  unfold levelShift
  have h2k : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [Rat.cast_div, Rat.cast_sub, Rat.cast_intCast, Rat.cast_natCast,
    Int.cast_add, Int.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
  split_ifs <;> push_cast <;> field_simp <;> ring

/-- Child phase formula: `Q_{k,d}(2*x + ε) = Q_{k+1, d + 2^k * ε}(x)`. -/
theorem levelPhase_child {s : ℕ} (C_sym : Matrix (Fin s) (Fin s) ℚ) (b : Fin s → ℚ) (c : ℚ)
    (k : ℕ) (d : Fin s → ℤ) (ε : Fin s → Bool) :
    (fun x => levelPhase C_sym b c k d (fun i => 2 * x i + (if ε i then 1 else 0))) =
      levelPhase C_sym b c (k + 1) (fun j => d j + ((2 ^ k : ℕ) : ℤ) * (if ε j then 1 else 0)) := by
  funext x
  unfold levelPhase
  congr 1; funext i
  push_cast [pow_succ]
  split_ifs <;> ring

/-- Eigenvalue lower bound at depth `k` from `invNormExp A`. -/
theorem levelQuadMat_dom {s : ℕ} {A : Matrix (Fin s) (Fin s) ℚ}
    (hA : (A.map (Rat.cast : ℚ → ℝ)).PosDef) (k : ℕ) :
    ∀ x : Fin s → ℝ,
      ((2 : ℝ) ^ (2 * k) / (2 : ℝ) ^ (invNormExp A)) * ∑ i : Fin s, (x i) ^ 2 ≤
        matQuad ((levelQuadMat A k).map (Rat.cast : ℚ → ℝ)) x := by
  induction k with
  | zero =>
    intro x
    have h0 := posDef_dom_of_invNormExp hA x
    rw [matQuad_levelQuadMat]
    simpa only [pow_zero, one_mul, mul_zero] using h0
  | succ k ih =>
    intro x
    rw [← matQuad_levelQuadMat_child]
    exact child_dom_bound ih x

/-- Executable base-case evaluator at node `(k, d)` with precision `m`:
approximates `exp(-π ‖z_* - a_{k,d}‖_{A_k}^2) * ee(Q_{k,d}(z_*))` to error `≤ 2^(-m-2)`. -/
def levelBaseEval {s : ℕ} (A : Matrix (Fin s) (Fin s) ℚ) (a : Fin s → ℚ)
    (C_sym : Matrix (Fin s) (Fin s) ℚ) (b : Fin s → ℚ) (c : ℚ)
    (k : ℕ) (d : Fin s → ℤ) (m : ℕ) : ℚ × ℚ :=
  let a_k := levelShift a k d
  let zStar := nearestRatVec a_k
  let Ak := levelQuadMat A k
  let qVal : ℚ := ∑ i : Fin s, ∑ j : Fin s,
    ((zStar i : ℚ) - a_k i) * Ak i j * ((zStar j : ℚ) - a_k j)
  let phVal : ℚ := quadPhaseQ C_sym b c (fun i => ((2 ^ k : ℕ) : ℤ) * zStar i + d i)
  let eHat := approxExpNegPi qVal (m + 5)
  let pHat := approxEE phVal (m + 5)
  dyadicRoundPair (cScale eHat pHat) (m + 5)

theorem levelBaseEval_error {s : ℕ} {A : Matrix (Fin s) (Fin s) ℚ}
    (hA : (A.map (Rat.cast : ℚ → ℝ)).PosDef)
    (a : Fin s → ℚ) (C_sym : Matrix (Fin s) (Fin s) ℚ) (b : Fin s → ℚ) (c : ℚ)
    (k : ℕ) (d : Fin s → ℤ) (m : ℕ) :
    ‖toComplex (levelBaseEval A a C_sym b c k d m) -
      (Real.exp (-Real.pi * matQuad ((levelQuadMat A k).map (Rat.cast : ℚ → ℝ))
        (fun i => (nearestVec (fun j => (levelShift a k d j : ℝ)) i : ℝ) - (levelShift a k d i : ℝ))) : ℂ) *
      ee (levelPhase C_sym b c k d (nearestVec (fun j => (levelShift a k d j : ℝ))))‖ ≤
      1 / (2 : ℝ) ^ (m + 2) := by
  set a_k := levelShift a k d
  set zStar := nearestRatVec a_k
  set Ak := levelQuadMat A k
  set qVal : ℚ := ∑ i : Fin s, ∑ j : Fin s,
    ((zStar i : ℚ) - a_k i) * Ak i j * ((zStar j : ℚ) - a_k j)
  set phVal : ℚ := quadPhaseQ C_sym b c (fun i => ((2 ^ k : ℕ) : ℤ) * zStar i + d i)
  set eHat := approxExpNegPi qVal (m + 5)
  set pHat := approxEE phVal (m + 5)
  have hz_eq : zStar = nearestVec (fun j => (a_k j : ℝ)) := nearestRatVec_eq a_k
  have hq_cast : (qVal : ℝ) =
      matQuad (Ak.map (Rat.cast : ℚ → ℝ))
        (fun i => (nearestVec (fun j => (a_k j : ℝ)) i : ℝ) - (a_k i : ℝ)) := by
    rw [← hz_eq]
    simp only [qVal, matQuad, Matrix.map_apply, Rat.cast_sum, Rat.cast_mul, Rat.cast_sub,
      Rat.cast_intCast]
  have hph_cast : (phVal : ℝ) =
      levelPhase C_sym b c k d (nearestVec (fun j => (a_k j : ℝ))) := by
    rw [← hz_eq]; rfl
  have hq_nn : (0 : ℚ) ≤ qVal := by
    have hdom := levelQuadMat_dom hA k (fun i => (zStar i : ℝ) - (a_k i : ℝ))
    have hnn_r : (0 : ℝ) ≤ (qVal : ℝ) := by
      rw [hq_cast, ← hz_eq]
      exact le_trans (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hdom
    exact_mod_cast hnn_r
  have he_err : |(eHat : ℝ) - Real.exp (-Real.pi * (qVal : ℝ))| ≤ 1 / (2 : ℝ) ^ (m + 5) :=
    approxExpNegPi_error hq_nn (m + 5)
  have he_abs : |(eHat : ℝ)| ≤ 1 := approxExpNegPi_abs_le_one qVal (m + 5)
  have hp_err : ‖toComplex pHat - ee (phVal : ℝ)‖ ≤ 1 / (2 : ℝ) ^ (m + 5) :=
    approxEE_error phVal (m + 5)
  have hr_err : ‖toComplex (levelBaseEval A a C_sym b c k d m) -
      toComplex (cScale eHat pHat)‖ ≤ 1 / (2 : ℝ) ^ (m + 5) :=
    dyadicRoundPair_error (cScale eHat pHat) (m + 5)
  have hmul_err : ‖toComplex (cScale eHat pHat) -
      ((Real.exp (-Real.pi * (qVal : ℝ)) : ℂ) * ee (phVal : ℝ))‖ ≤ 2 / (2 : ℝ) ^ (m + 5) := by
    rw [toComplex_cScale]
    have hdecomp : (eHat : ℂ) * toComplex pHat -
        ((Real.exp (-Real.pi * (qVal : ℝ)) : ℂ) * ee (phVal : ℝ)) =
        (((eHat : ℝ) - Real.exp (-Real.pi * (qVal : ℝ)) : ℝ) : ℂ) * ee (phVal : ℝ) +
        ((eHat : ℝ) : ℂ) * (toComplex pHat - ee (phVal : ℝ)) := by
      push_cast; ring
    rw [hdecomp]
    calc ‖(((eHat : ℝ) - Real.exp (-Real.pi * (qVal : ℝ)) : ℝ) : ℂ) * ee (phVal : ℝ) +
            ((eHat : ℝ) : ℂ) * (toComplex pHat - ee (phVal : ℝ))‖
        ≤ ‖(((eHat : ℝ) - Real.exp (-Real.pi * (qVal : ℝ)) : ℝ) : ℂ) * ee (phVal : ℝ)‖ +
          ‖((eHat : ℝ) : ℂ) * (toComplex pHat - ee (phVal : ℝ))‖ := norm_add_le _ _
      _ = |(eHat : ℝ) - Real.exp (-Real.pi * (qVal : ℝ))| * 1 +
          |(eHat : ℝ)| * ‖toComplex pHat - ee (phVal : ℝ)‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, norm_ee]
      _ ≤ 1 / (2 : ℝ) ^ (m + 5) * 1 + 1 * (1 / (2 : ℝ) ^ (m + 5)) := by
            gcongr
      _ = 2 / (2 : ℝ) ^ (m + 5) := by ring
  rw [← hq_cast, ← hph_cast]
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (toComplex (levelBaseEval A a C_sym b c k d m))
    (toComplex (cScale eHat pHat))
    ((Real.exp (-Real.pi * (qVal : ℝ)) : ℂ) * ee (phVal : ℝ))
  have hcomb : 1 / (2 : ℝ) ^ (m + 5) + 2 / (2 : ℝ) ^ (m + 5) ≤ 1 / (2 : ℝ) ^ (m + 2) := by
    have hpow : (2 : ℝ) ^ (m + 5) = 8 * (2 : ℝ) ^ (m + 2) := by
      rw [show m + 5 = (m + 2) + 3 by omega, pow_add]; ring
    rw [hpow]
    have hp2 : (0 : ℝ) < (2 : ℝ) ^ (m + 2) := by positivity
    rw [← add_div, div_le_div_iff₀ (by positivity) hp2]
    nlinarith
  linarith

theorem levelBaseEval_den_le {s : ℕ} (A : Matrix (Fin s) (Fin s) ℚ) (a : Fin s → ℚ)
    (C_sym : Matrix (Fin s) (Fin s) ℚ) (b : Fin s → ℚ) (c : ℚ)
    (k : ℕ) (d : Fin s → ℤ) (m : ℕ) :
    (levelBaseEval A a C_sym b c k d m).1.den ≤ 2 ^ (m + 6) ∧
    (levelBaseEval A a C_sym b c k d m).2.den ≤ 2 ^ (m + 6) :=
  ⟨dyadicRound_den_le _ (m + 6), dyadicRound_den_le _ (m + 6)⟩

theorem levelBaseEval_norm_le {s : ℕ} {A : Matrix (Fin s) (Fin s) ℚ}
    (hA : (A.map (Rat.cast : ℚ → ℝ)).PosDef)
    (a : Fin s → ℚ) (C_sym : Matrix (Fin s) (Fin s) ℚ) (b : Fin s → ℚ) (c : ℚ)
    (k : ℕ) (d : Fin s → ℤ) (m : ℕ) :
    ‖toComplex (levelBaseEval A a C_sym b c k d m)‖ ≤ 2 := by
  have herr := levelBaseEval_error hA a C_sym b c k d m
  set target : ℂ :=
    (Real.exp (-Real.pi * matQuad ((levelQuadMat A k).map (Rat.cast : ℚ → ℝ))
      (fun i => (nearestVec (fun j => (levelShift a k d j : ℝ)) i : ℝ) - (levelShift a k d i : ℝ))) : ℂ) *
    ee (levelPhase C_sym b c k d (nearestVec (fun j => (levelShift a k d j : ℝ))))
  have htarget_le : ‖target‖ ≤ 1 := by
    simp only [target, norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_one_iff.mpr
    have hdom := levelQuadMat_dom hA k
      (fun i => (nearestVec (fun j => (levelShift a k d j : ℝ)) i : ℝ) - (levelShift a k d i : ℝ))
    have hnn : 0 ≤ matQuad ((levelQuadMat A k).map (Rat.cast : ℚ → ℝ))
        (fun i => (nearestVec (fun j => (levelShift a k d j : ℝ)) i : ℝ) - (levelShift a k d i : ℝ)) :=
      le_trans (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hdom
    nlinarith [Real.pi_pos]
  have h1 : 1 / (2 : ℝ) ^ (m + 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.one_le_two_pow
  have htri := norm_le_norm_sub_add (toComplex (levelBaseEval A a C_sym b c k d m)) target
  linarith

section BasePT
variable {I : Type} {X : I → Tree}

theorem P_symMat {s : I → ℕ} {C : ∀ i, Matrix (Fin (s i)) (Fin (s i)) ℚ}
    (hs : P X s) (hss : Small X s) (hC : P X C) :
    P X (fun i => symMat (C i)) := by
  refine Program.fin_matrix hs hss hs hss ?_
  intro J Y σ hσ a b ha hb
  have h1 := Program.fin_matrix_entry (hC.pull hσ) ha hb
  have h2 := Program.fin_matrix_entry (hC.pull hσ) hb ha
  exact (h1.qadd h2).qdiv (P.const Y (2 : ℚ))

theorem P_qRound {q : I → ℚ} (hq : P X q) : P X (fun i => qRound (q i)) :=
  ((((P.const X (2 : ℚ)).qmul hq).qfloor).iadd (P.const X (1 : ℤ))).idiv (P.const X (2 : ℤ))

theorem P_nearestRatVec {s : I → ℕ} {a : ∀ i, Fin (s i) → ℚ}
    (hs : P X s) (hss : Small X s) (ha : P X a) :
    P X (fun i => nearestRatVec (a i)) := by
  refine Program.fin_vec hs hss ?_
  intro J Y σ hσ idx hidx
  exact P_qRound (Program.fin_entry (ha.pull hσ) hidx)

theorem P_quadPhaseQ {s : I → ℕ}
    {C : ∀ i, Matrix (Fin (s i)) (Fin (s i)) ℚ}
    {b : ∀ i, Fin (s i) → ℚ} {c : I → ℚ} {z : ∀ i, Fin (s i) → ℤ}
    (hs : P X s) (hss : Small X s) (hC : P X C) (hb : P X b) (hc : P X c) (hz : P X z) :
    P X (fun i => quadPhaseQ (C i) (b i) (c i) (z i)) := by
  have hquad : P X (fun i => ∑ a : Fin (s i), ∑ j : Fin (s i),
      (z i a : ℚ) * C i a j * (z i j : ℚ)) := by
    refine hs.qsumFin hss ?_
    intro J Y σ hσ a ha
    refine (hs.pull hσ).qsumFin (hss.pull hσ) ?_
    intro K Z τ hτ j hj
    have hza := (Program.fin_entry (hz.pull (hσ.trans hτ)) (ha.pull hτ)).qint
    have hzj := (Program.fin_entry (hz.pull (hσ.trans hτ)) hj).qint
    have hCaj := Program.fin_matrix_entry (hC.pull (hσ.trans hτ)) (ha.pull hτ) hj
    exact (hza.qmul hCaj).qmul hzj
  have hlin : P X (fun i => ∑ a : Fin (s i), b i a * (z i a : ℚ)) := by
    refine hs.qsumFin hss ?_
    intro J Y σ hσ a ha
    exact (Program.fin_entry (hb.pull hσ) ha).qmul (Program.fin_entry (hz.pull hσ) ha).qint
  exact (hquad.qadd hlin).qadd hc

theorem P_levelQuadMat {s : I → ℕ} {A : ∀ i, Matrix (Fin (s i)) (Fin (s i)) ℚ} {k : I → ℕ}
    (hs : P X s) (hss : Small X s) (hA : P X A) (hk : P X k) (hsk : Small X k) :
    P X (fun i => levelQuadMat (A i) (k i)) := by
  have h4k : P X (fun i => ((4 ^ (k i) : ℕ) : ℚ)) := ((P.const X 4).npow hk hsk).qnat
  refine Program.fin_matrix hs hss hs hss ?_
  intro J Y σ hσ a b ha hb
  exact (h4k.pull hσ).qmul (Program.fin_matrix_entry (hA.pull hσ) ha hb)

theorem P_levelShift {s : I → ℕ} {a : ∀ i, Fin (s i) → ℚ} {k : I → ℕ} {d : ∀ i, Fin (s i) → ℤ}
    (hs : P X s) (hss : Small X s) (ha : P X a) (hk : P X k) (hsk : Small X k) (hd : P X d) :
    P X (fun i => levelShift (a i) (k i) (d i)) := by
  have h2k : P X (fun i => ((2 ^ (k i) : ℕ) : ℚ)) := ((P.const X 2).npow hk hsk).qnat
  refine Program.fin_vec hs hss ?_
  intro J Y σ hσ idx hidx
  exact ((Program.fin_entry (ha.pull hσ) hidx).qsub (Program.fin_entry (hd.pull hσ) hidx).qint).qdiv
    (h2k.pull hσ)

theorem P_levelBaseEval {s : I → ℕ}
    {A : ∀ i, Matrix (Fin (s i)) (Fin (s i)) ℚ}
    {a : ∀ i, Fin (s i) → ℚ}
    {C_sym : ∀ i, Matrix (Fin (s i)) (Fin (s i)) ℚ}
    {b : ∀ i, Fin (s i) → ℚ} {c : I → ℚ}
    {k : I → ℕ} {d : ∀ i, Fin (s i) → ℤ} {m : I → ℕ}
    (hs : P X s) (hss : Small X s)
    (hA : P X A) (ha : P X a) (hC : P X C_sym) (hb : P X b) (hc : P X c)
    (hk : P X k) (hsk : Small X k) (hd : P X d) (hm : P X m) (hsm : Small X m) :
    P X (fun i => levelBaseEval (A i) (a i) (C_sym i) (b i) (c i) (k i) (d i) (m i)) := by
  have ha_k := P_levelShift hs hss ha hk hsk hd
  have hz := P_nearestRatVec hs hss ha_k
  have hAk := P_levelQuadMat hs hss hA hk hsk
  have hqVal : P X (fun i => ∑ u : Fin (s i), ∑ v : Fin (s i),
      ((nearestRatVec (levelShift (a i) (k i) (d i)) u : ℚ) - levelShift (a i) (k i) (d i) u) *
      levelQuadMat (A i) (k i) u v *
      ((nearestRatVec (levelShift (a i) (k i) (d i)) v : ℚ) - levelShift (a i) (k i) (d i) v)) := by
    refine hs.qsumFin hss ?_
    intro J Y σ hσ u hu
    refine (hs.pull hσ).qsumFin (hss.pull hσ) ?_
    intro K Z τ hτ v hv
    have hdu := (Program.fin_entry (hz.pull (hσ.trans hτ)) (hu.pull hτ)).qint.qsub
      (Program.fin_entry (ha_k.pull (hσ.trans hτ)) (hu.pull hτ))
    have hdv := (Program.fin_entry (hz.pull (hσ.trans hτ)) hv).qint.qsub
      (Program.fin_entry (ha_k.pull (hσ.trans hτ)) hv)
    have hAuv := Program.fin_matrix_entry (hAk.pull (hσ.trans hτ)) (hu.pull hτ) hv
    exact (hdu.qmul hAuv).qmul hdv
  have h2k_int : P X (fun i => ((2 ^ (k i) : ℕ) : ℤ)) := ((P.const X 2).npow hk hsk).intCast
  have hfullZ : P X (fun i => fun idx : Fin (s i) =>
      ((2 ^ (k i) : ℕ) : ℤ) * nearestRatVec (levelShift (a i) (k i) (d i)) idx + d i idx) := by
    refine Program.fin_vec hs hss ?_
    intro J Y σ hσ idx hidx
    exact ((h2k_int.pull hσ).imul (Program.fin_entry (hz.pull hσ) hidx)).iadd
      (Program.fin_entry (hd.pull hσ) hidx)
  have hphVal := P_quadPhaseQ hs hss hC hb hc hfullZ
  have hm5 := hm.nadd (P.const X 5)
  have hsm5 := hsm.add (Small.const X 5)
  have heHat := P_approxExpNegPi hqVal hm5 hsm5
  have hpHat := P_approxEE hphVal hm5 hsm5
  exact P_dyadicRoundPair (P_cScale heHat hpHat) hm5 hsm5

end BasePT

end BaseAndPhase

/-! ## Section 2: Rank-`2s` Bilinear-Poisson Gram Evaluator (`gramEntryEval`) -/

section GramPoisson

/-- Lower unit-triangular rank-`2s` basis matrix `[[I, 0], [-Dᵀ, I]]` in `Fin (s + s)`. -/
def gramF {s : ℕ} (D : Matrix (Fin s) (Fin s) ℚ) : Matrix (Fin (s + s)) (Fin (s + s)) ℚ :=
  Matrix.of fun i j =>
    if hi : i.val < s then
      if hj : j.val < s then (if i.val = j.val then 1 else 0) else 0
    else
      if hj : j.val < s then -D ⟨j.val, hj⟩ ⟨i.val - s, by omega⟩
      else (if i.val = j.val then 1 else 0)

/-- Block-diagonal rank-`2s` metric matrix `diag(B, Binv)` in `Fin (s + s)`. -/
def gramG {s : ℕ} (B Binv : Matrix (Fin s) (Fin s) ℚ) : Matrix (Fin (s + s)) (Fin (s + s)) ℚ :=
  Matrix.of fun i j =>
    if hi : i.val < s then
      if hj : j.val < s then B ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if hj : j.val < s then 0 else Binv ⟨i.val - s, by omega⟩ ⟨j.val - s, by omega⟩

/-- Shift vector `(-a', -g)` in `Fin (s + s)`. -/
def gramC {s : ℕ} (a' g : Fin s → ℚ) : Fin (s + s) → ℚ :=
  fun idx => if h : idx.val < s then -a' ⟨idx.val, h⟩ else -g ⟨idx.val - s, by omega⟩

/-- Frequency vector `(f, -b')` in `Fin (s + s)`. -/
def gramXi {s : ℕ} (f b' : Fin s → ℚ) : Fin (s + s) → ℚ :=
  fun idx => if h : idx.val < s then f ⟨idx.val, h⟩ else -b' ⟨idx.val - s, by omega⟩

theorem gramF_det_one {s : ℕ} (D : Matrix (Fin s) (Fin s) ℚ) : (gramF D).det = 1 := by
  have hlt : (gramF D).BlockTriangular (OrderDual.toDual : Fin (s + s) → (Fin (s + s))ᵒᵈ) := by
    intro i j hij
    have hlt_val : i.val < j.val := hij
    simp only [gramF, Matrix.of_apply]
    split_ifs with hi hj h1 <;> first | rfl | omega
  have hdet := Matrix.det_of_lowerTriangular (gramF D) hlt
  rw [hdet]
  refine Finset.prod_eq_one fun i _ => ?_
  simp only [gramF, Matrix.of_apply]
  split_ifs <;> rfl

theorem qInv_map_cast {s : ℕ} {A : Matrix (Fin s) (Fin s) ℚ}
    (hA : (A.map (Rat.cast : ℚ → ℝ)).PosDef) :
    (qInv A).map (Rat.cast : ℚ → ℝ) = (A.map (Rat.cast : ℚ → ℝ))⁻¹ := by
  have hAdet_R : (A.map (Rat.cast : ℚ → ℝ)).det ≠ 0 := hA.det_pos.ne'
  have hAdet_Q : A.det ≠ 0 := by
    intro h0; apply hAdet_R
    have hmap : (A.map (Rat.cast : ℚ → ℝ)).det = (A.det : ℝ) := by
      simpa using (RingHom.map_det (Rat.castHom ℝ) A).symm
    rw [hmap, h0, Rat.cast_zero]
  have hmulQ : A * qInv A = 1 := by
    rw [qInv_eq]; exact Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hAdet_Q)
  have hmulR : (A.map (Rat.cast : ℚ → ℝ)) * ((qInv A).map (Rat.cast : ℚ → ℝ)) = 1 := by
    ext i j
    have hij := congrFun (congrFun hmulQ i) j
    have hijR := congrArg (Rat.cast : ℚ → ℝ) hij
    simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.map_apply, Rat.cast_sum, Rat.cast_mul] at hijR ⊢
    convert hijR using 1
    split_ifs <;> simp
  exact (Matrix.inv_eq_right_inv hmulR).symm

theorem posDef_scale_pos {s : ℕ} {A : Matrix (Fin s) (Fin s) ℚ}
    (hA : (A.map (Rat.cast : ℚ → ℝ)).PosDef) {c : ℕ} (hc : 0 < c) :
    (((c : ℚ) • A).map (Rat.cast : ℚ → ℝ)).PosDef := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hA2 := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2
  have hEq : ((c : ℚ) • A).map (Rat.cast : ℚ → ℝ) = (c : ℝ) • (A.map (Rat.cast : ℚ → ℝ)) := by
    ext i j; simp
  rw [hEq, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · ext i j
    have hsym := congrFun (congrFun hA.isHermitian.eq i) j
    simpa [Matrix.conjTranspose, Matrix.smul_apply, smul_eq_mul] using
      congrArg ((c : ℝ) * ·) hsym
  · simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos hc_pos (hA2 hx)

theorem scale_qInv_map_cast {s : ℕ} {A : Matrix (Fin s) (Fin s) ℚ}
    (hA : (A.map (Rat.cast : ℚ → ℝ)).PosDef) {c : ℕ} (hc : 0 < c) :
    (((1 / (c : ℚ)) • qInv A).map (Rat.cast : ℚ → ℝ)) =
      (((c : ℚ) • A).map (Rat.cast : ℚ → ℝ))⁻¹ := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hA_det : IsUnit (A.map (Rat.cast : ℚ → ℝ)).det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hEq1 : ((c : ℚ) • A).map (Rat.cast : ℚ → ℝ) = (c : ℝ) • (A.map (Rat.cast : ℚ → ℝ)) := by
    ext i j; simp
  have hEq2 : ((1 / (c : ℚ)) • qInv A).map (Rat.cast : ℚ → ℝ) =
      (c : ℝ)⁻¹ • (A.map (Rat.cast : ℚ → ℝ))⁻¹ := by
    rw [← qInv_map_cast hA]; ext i j; simp
  have hmul : (((c : ℚ) • A).map (Rat.cast : ℚ → ℝ)) *
      (((1 / (c : ℚ)) • qInv A).map (Rat.cast : ℚ → ℝ)) = 1 := by
    rw [hEq1, hEq2, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ hc_pos.ne', one_smul, Matrix.mul_nonsing_inv _ hA_det]
  exact (Matrix.inv_eq_right_inv hmul).symm

theorem posDef_inv_of_posDef {s : ℕ} {B : Matrix (Fin s) (Fin s) ℝ} (hB : B.PosDef) :
    B⁻¹.PosDef := by
  have hdet : IsUnit B.det := isUnit_iff_ne_zero.mpr hB.det_pos.ne'
  have hsym : B.transpose = B := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hB.isHermitian.eq
  have hinv_sym : B⁻¹.transpose = B⁻¹ := by rw [Matrix.transpose_nonsing_inv, hsym]
  have hB2 := (Matrix.posDef_iff_dotProduct_mulVec.mp hB).2
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hinv_sym, fun x hx => ?_⟩
  let y := B⁻¹ *ᵥ x
  have hy_ne : y ≠ 0 := by
    intro hy0
    apply hx
    have : B *ᵥ y = B *ᵥ 0 := congrArg (B *ᵥ ·) hy0
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
    exact this
  have hpos := hB2 hy_ne
  have heq : star x ⬝ᵥ (B⁻¹ *ᵥ x) = star y ⬝ᵥ (B *ᵥ y) := by
    have hBy : B *ᵥ y = x := by
      dsimp only [y]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    rw [hBy]
    simp only [star_trivial]
    exact (dotProduct_comm y x).symm
  rw [heq]; exact hpos

theorem gramG_posDef {s : ℕ} {B Binv : Matrix (Fin s) (Fin s) ℚ}
    (hB : (B.map (Rat.cast : ℚ → ℝ)).PosDef)
    (hBinv : Binv.map (Rat.cast : ℚ → ℝ) = (B.map (Rat.cast : ℚ → ℝ))⁻¹) :
    ((gramG B Binv).map (Rat.cast : ℚ → ℝ)).PosDef := by
  have hBinv_pd : (Binv.map (Rat.cast : ℚ → ℝ)).PosDef := by
    rw [hBinv]; exact posDef_inv_of_posDef hB
  have hB2 := (Matrix.posDef_iff_dotProduct_mulVec.mp hB).2
  have hBinv2 := (Matrix.posDef_iff_dotProduct_mulVec.mp hBinv_pd).2
  have hBsym : ∀ i j : Fin s, B j i = B i j := fun i j => by
    have := congrFun (congrFun hB.isHermitian.eq i) j
    exact Rat.cast_inj.mp (by simpa [Matrix.conjTranspose, Matrix.map_apply] using this : ((B j i : ℚ) : ℝ) = (B i j : ℚ))
  have hBisym : ∀ i j : Fin s, Binv j i = Binv i j := fun i j => by
    have := congrFun (congrFun hBinv_pd.isHermitian.eq i) j
    exact Rat.cast_inj.mp (by simpa [Matrix.conjTranspose, Matrix.map_apply] using this : ((Binv j i : ℚ) : ℝ) = (Binv i j : ℚ))
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_trivial, gramG, Matrix.of_apply]
    split_ifs with h1 h2 h3 <;> try simp
    · exact hBsym _ _
    · exact hBisym _ _
  · intro x hx
    let x1 : Fin s → ℝ := fun i => x (Fin.castAdd s i)
    let x2 : Fin s → ℝ := fun j => x (Fin.natAdd s j)
    have hsplit : star x ⬝ᵥ (((gramG B Binv).map (Rat.cast : ℚ → ℝ)) *ᵥ x) =
        star x1 ⬝ᵥ ((B.map (Rat.cast : ℚ → ℝ)) *ᵥ x1) +
        star x2 ⬝ᵥ ((Binv.map (Rat.cast : ℚ → ℝ)) *ᵥ x2) := by
      simp only [star_trivial, dotProduct, mulVec, Matrix.map_apply, gramG, Matrix.of_apply]
      rw [Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        have h0 : ∀ j : Fin (s + s),
            ((if hi : (Fin.castAdd s i).val < s then
                if hj : j.val < s then B ⟨(Fin.castAdd s i).val, hi⟩ ⟨j.val, hj⟩ else 0
              else if hj : j.val < s then 0 else Binv ⟨(Fin.castAdd s i).val - s, by omega⟩ ⟨j.val - s, by omega⟩ : ℚ) : ℝ) =
            (if hi : (Fin.castAdd s i).val < s then
              if hj : j.val < s then (B ⟨(Fin.castAdd s i).val, hi⟩ ⟨j.val, hj⟩ : ℝ) else 0
            else 0) := by
          intro j; simp [i.isLt]; split_ifs <;> simp
        simp_rw [h0]
        rw [Fin.sum_univ_add]
        have hright : ∑ j : Fin s, (if h1 : (Fin.castAdd s i).val < s then
            if h2 : (Fin.natAdd s j).val < s then (B ⟨(Fin.castAdd s i).val, h1⟩ ⟨(Fin.natAdd s j).val, h2⟩ : ℝ)
            else (0 : ℝ) else 0) * x (Fin.natAdd s j) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          simp [i.isLt]
        have hleft : ∑ j : Fin s, (if h1 : (Fin.castAdd s i).val < s then
            if h2 : (Fin.castAdd s j).val < s then (B ⟨(Fin.castAdd s i).val, h1⟩ ⟨(Fin.castAdd s j).val, h2⟩ : ℝ)
            else (0 : ℝ) else 0) * x (Fin.castAdd s j) =
            ∑ j : Fin s, (B i j : ℝ) * x1 j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [x1]
        rw [hleft, hright, add_zero]
      · refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        have h0 : ∀ j : Fin (s + s),
            ((if hi : (Fin.natAdd s i).val < s then
                if hj : j.val < s then B ⟨(Fin.natAdd s i).val, hi⟩ ⟨j.val, hj⟩ else 0
              else if hj : j.val < s then 0 else Binv ⟨(Fin.natAdd s i).val - s, by omega⟩ ⟨j.val - s, by omega⟩ : ℚ) : ℝ) =
            (if hj : j.val < s then 0 else (Binv i ⟨j.val - s, by omega⟩ : ℝ)) := by
          intro j
          have hni : ¬ ((Fin.natAdd s i).val < s) := by simp
          simp only [hni, dite_false]
          split_ifs with hj
          · simp
          · congr 2; ext; simp
        simp_rw [h0]
        rw [Fin.sum_univ_add]
        have hleft : ∑ j : Fin s, (if hj : (Fin.castAdd s j).val < s then (0 : ℝ)
            else (Binv i ⟨(Fin.castAdd s j).val - s, by omega⟩ : ℝ)) * x (Fin.castAdd s j) = 0 := by
          refine Finset.sum_eq_zero fun j _ => by simp [j.isLt]
        have hright : ∑ j : Fin s, (if hj : (Fin.natAdd s j).val < s then (0 : ℝ)
            else (Binv i ⟨(Fin.natAdd s j).val - s, by omega⟩ : ℝ)) * x (Fin.natAdd s j) =
            ∑ j : Fin s, (Binv i j : ℝ) * x2 j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hnj : ¬ ((Fin.natAdd s j).val < s) := by simp
          simp only [hnj, dite_false, x2]
          have hj_eq : (⟨(Fin.natAdd s j).val - s, by omega⟩ : Fin s) = j := by ext; simp
          rw [hj_eq]
        rw [hleft, hright, zero_add]
    rw [hsplit]
    have h1nn : 0 ≤ star x1 ⬝ᵥ ((B.map (Rat.cast : ℚ → ℝ)) *ᵥ x1) := by
      by_cases h1 : x1 = 0
      · simp [h1]
      · exact (hB2 h1).le
    have h2nn : 0 ≤ star x2 ⬝ᵥ ((Binv.map (Rat.cast : ℚ → ℝ)) *ᵥ x2) := by
      by_cases h2 : x2 = 0
      · simp [h2]
      · exact (hBinv2 h2).le
    by_cases h1 : x1 = 0
    · have h2 : x2 ≠ 0 := by
        intro h2; apply hx; ext idx
        by_cases hlt : idx.val < s
        · have h1i := congrFun h1 ⟨idx.val, hlt⟩
          simpa [x1, Fin.castAdd] using h1i
        · have h2i := congrFun h2 ⟨idx.val - s, by omega⟩
          have hidx : Fin.natAdd s ⟨idx.val - s, by omega⟩ = idx := by ext; simp; omega
          change x idx = 0
          rw [← hidx]
          exact h2i
      linarith [hBinv2 h2]
    · linarith [hB2 h1]

/-- Equivalence between `Fin (s + s) → ℤ` and `(Fin s → ℤ) × (Fin s → ℤ)`. -/
def splitZEquiv (s : ℕ) : (Fin (s + s) → ℤ) ≃ (Fin s → ℤ) × (Fin s → ℤ) where
  toFun z := (fun i => z (Fin.castAdd s i), fun j => z (Fin.natAdd s j))
  invFun p := fun idx =>
    if h : idx.val < s then p.1 ⟨idx.val, h⟩ else p.2 ⟨idx.val - s, by omega⟩
  left_inv z := by
    funext idx
    dsimp only
    split_ifs with h
    · congr 1
    · congr 1; ext; simp; omega
  right_inv p := by
    apply Prod.ext <;> funext i
    · dsimp only; simp [i.isLt]
    · dsimp only
      have hni : ¬ ((Fin.natAdd s i).val < s) := by simp
      simp only [hni, dite_false]
      have hi_eq : (⟨(Fin.natAdd s i).val - s, by omega⟩ : Fin s) = i := by ext; simp
      rw [hi_eq]

/-- Clean expansion of `ECIdentity.Doubling.point` on `halfBasis F` at parity `0`:
`point (halfBasis F) c (fun _ => false) z i = c i + ∑ j, F i j * z j`. -/
theorem point_halfBasis_false {r : ℕ} (F : Matrix (Fin r) (Fin r) ℚ) (c : Fin r → ℚ)
    (z : Fin r → ℤ) (i : Fin r) :
    ECIdentity.Doubling.point (ECIdentity.Doubling.halfBasis (fun a b => (F a b : ℝ)))
      (fun a => (c a : ℝ)) (fun _ => false) z i =
      (c i : ℝ) + ∑ j : Fin r, (F i j : ℝ) * (z j : ℝ) := by
  simp only [ECIdentity.Doubling.point, ECIdentity.Doubling.halfBasis, ECIdentity.Doubling.code,
    ECIdentity.Doubling.digit, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast; ring

/-- Identification of `linearPhaseSum (gramF D) (gramG B Binv) (gramC a' g) (gramXi f b')`
with the Poisson dual sum `∑' p, rhsFn p` of `general_bilinear_poisson`. -/
theorem linearPhaseSum_gram_eq {s : ℕ}
    (B Binv D : Matrix (Fin s) (Fin s) ℚ) (a' b' f g : Fin s → ℚ)
    (hBinv : Binv.map (Rat.cast : ℚ → ℝ) = (B.map (Rat.cast : ℚ → ℝ))⁻¹) :
    linearPhaseSum (gramF D) (gramG B Binv) (gramC a' g) (gramXi f b') =
      ∑' p : (Fin s → ℤ) × (Fin s → ℤ),
        let ν := coords p.2 - frequency (fun i j => (D i j : ℝ)) (fun j => (g j : ℝ)) p.1
        wave (matQuad (B.map (Rat.cast : ℚ → ℝ)) (coords p.1 - fun i => (a' i : ℝ)) +
              matQuad (B.map (Rat.cast : ℚ → ℝ))⁻¹ ν)
             (dot (fun i => (f i : ℝ)) (coords p.1 - fun i => (a' i : ℝ)) -
              dot (fun i => (b' i : ℝ)) ν) := by
  unfold linearPhaseSum
  rw [← (splitZEquiv s).tsum_eq]
  refine tsum_congr fun z => ?_
  set u : Fin s → ℤ := (splitZEquiv s z).1
  set k : Fin s → ℤ := (splitZEquiv s z).2
  set pt := ECIdentity.Doubling.point (ECIdentity.Doubling.halfBasis (fun i j => (gramF D i j : ℝ)))
    (fun i => (gramC a' g i : ℝ)) (fun _ => false) z
  have hpt_top (i : Fin s) : pt (Fin.castAdd s i) = coords u i - (a' i : ℝ) := by
    rw [show pt (Fin.castAdd s i) =
        (gramC a' g (Fin.castAdd s i) : ℝ) +
          ∑ j : Fin (s + s), (gramF D (Fin.castAdd s i) j : ℝ) * (z j : ℝ) from
      point_halfBasis_false (gramF D) (gramC a' g) z (Fin.castAdd s i)]
    rw [Fin.sum_univ_add]
    have hc : (gramC a' g (Fin.castAdd s i) : ℝ) = -(a' i : ℝ) := by simp [gramC, i.isLt]
    have hleft : ∑ j : Fin s, (gramF D (Fin.castAdd s i) (Fin.castAdd s j) : ℝ) *
        (z (Fin.castAdd s j) : ℝ) = (z (Fin.castAdd s i) : ℝ) := by
      have hterm : ∀ j : Fin s, (gramF D (Fin.castAdd s i) (Fin.castAdd s j) : ℝ) *
          (z (Fin.castAdd s j) : ℝ) = if j = i then (z (Fin.castAdd s j) : ℝ) else 0 := by
        intro j
        by_cases hji : j = i
        · subst hji; simp [gramF, j.isLt]
        · have hne : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
          simp [gramF, i.isLt, j.isLt, hne, hji]
      simp_rw [hterm]; simp
    have hright : ∑ j : Fin s, (gramF D (Fin.castAdd s i) (Fin.natAdd s j) : ℝ) *
        (z (Fin.natAdd s j) : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [gramF, i.isLt]
    rw [hc, hleft, hright, add_zero]
    simp only [coords, u, splitZEquiv, Equiv.coe_fn_mk]; ring
  have hpt_bot (j : Fin s) :
      pt (Fin.natAdd s j) =
        (coords k - frequency (fun a b => (D a b : ℝ)) (fun b => (g b : ℝ)) u) j := by
    rw [show pt (Fin.natAdd s j) =
        (gramC a' g (Fin.natAdd s j) : ℝ) +
          ∑ l : Fin (s + s), (gramF D (Fin.natAdd s j) l : ℝ) * (z l : ℝ) from
      point_halfBasis_false (gramF D) (gramC a' g) z (Fin.natAdd s j)]
    rw [Fin.sum_univ_add]
    have hnj : ¬ ((Fin.natAdd s j).val < s) := by simp
    have hj_sub : (⟨(Fin.natAdd s j).val - s, by omega⟩ : Fin s) = j := by ext; simp
    have hc : (gramC a' g (Fin.natAdd s j) : ℝ) = -(g j : ℝ) := by
      simp only [gramC, hnj, dite_false, hj_sub, Rat.cast_neg]
    have hleft : ∑ i : Fin s, (gramF D (Fin.natAdd s j) (Fin.castAdd s i) : ℝ) *
        (z (Fin.castAdd s i) : ℝ) =
        -(∑ i : Fin s, (z (Fin.castAdd s i) : ℝ) * (D i j : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi_lt : (Fin.castAdd s i).val < s := i.isLt
      simp only [gramF, Matrix.of_apply, hnj, hi_lt, dite_false, dite_true, hj_sub, Rat.cast_neg]
      have hi_eq : (⟨(Fin.castAdd s i).val, hi_lt⟩ : Fin s) = i := by ext; simp
      rw [hi_eq]; ring
    have hright : ∑ l : Fin s, (gramF D (Fin.natAdd s j) (Fin.natAdd s l) : ℝ) *
        (z (Fin.natAdd s l) : ℝ) = (z (Fin.natAdd s j) : ℝ) := by
      have hterm : ∀ l : Fin s, (gramF D (Fin.natAdd s j) (Fin.natAdd s l) : ℝ) *
          (z (Fin.natAdd s l) : ℝ) = if l = j then (z (Fin.natAdd s l) : ℝ) else 0 := by
        intro l
        have hnl : ¬ ((Fin.natAdd s l).val < s) := by simp
        by_cases hlj : l = j
        · subst hlj; simp [gramF]
        · have hne : (Fin.natAdd s j).val ≠ (Fin.natAdd s l).val := by
            simp only [Fin.val_natAdd]; intro h; apply hlj; ext; omega
          simp only [gramF, Matrix.of_apply, hnj, hnl, dite_false, hne, hlj, ↓reduceIte,
            Rat.cast_zero, zero_mul]
      simp_rw [hterm]; simp
    rw [hc, hleft, hright]
    simp only [coords, frequency, Pi.sub_apply, u, k, splitZEquiv, Equiv.coe_fn_mk]
    ring
  set ν := coords k - frequency (fun a b => (D a b : ℝ)) (fun b => (g b : ℝ)) u
  have hQ_eq : ECIdentity.Doubling.matrixQ (fun i j => (gramG B Binv i j : ℝ)) pt =
      matQuad (B.map (Rat.cast : ℚ → ℝ)) (coords u - fun i => (a' i : ℝ)) +
      matQuad (B.map (Rat.cast : ℚ → ℝ))⁻¹ ν := by
    rw [← hBinv]
    unfold ECIdentity.Doubling.matrixQ matQuad
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_add]
      have hright : ∑ j : Fin s, pt (Fin.castAdd s i) *
          (gramG B Binv (Fin.castAdd s i) (Fin.natAdd s j) : ℝ) * pt (Fin.natAdd s j) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [gramG, i.isLt]
      rw [hright, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hpt_top i, hpt_top j]
      simp [gramG, i.isLt, j.isLt]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_add]
      have hleft : ∑ j : Fin s, pt (Fin.natAdd s i) *
          (gramG B Binv (Fin.natAdd s i) (Fin.castAdd s j) : ℝ) * pt (Fin.castAdd s j) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [gramG, j.isLt]
      rw [hleft, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hpt_bot i, hpt_bot j]
      have hni : ¬ ((Fin.natAdd s i).val < s) := by simp
      have hnj : ¬ ((Fin.natAdd s j).val < s) := by simp
      simp only [gramG, Matrix.of_apply, Matrix.map_apply, hni, hnj, dite_false]
      have hi_eq : (⟨(Fin.natAdd s i).val - s, by omega⟩ : Fin s) = i := by ext; simp
      have hj_eq : (⟨(Fin.natAdd s j).val - s, by omega⟩ : Fin s) = j := by ext; simp
      rw [hi_eq, hj_eq]
  have hP_eq : ∑ idx : Fin (s + s), (gramXi f b' idx : ℝ) * pt idx =
      dot (fun i => (f i : ℝ)) (coords u - fun i => (a' i : ℝ)) -
      dot (fun i => (b' i : ℝ)) ν := by
    rw [Fin.sum_univ_add]
    have h1 : ∑ i : Fin s, (gramXi f b' (Fin.castAdd s i) : ℝ) * pt (Fin.castAdd s i) =
        dot (fun i => (f i : ℝ)) (coords u - fun i => (a' i : ℝ)) := by
      unfold dot
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hpt_top i]
      simp [gramXi, i.isLt]
    have h2 : ∑ j : Fin s, (gramXi f b' (Fin.natAdd s j) : ℝ) * pt (Fin.natAdd s j) =
        -dot (fun j => (b' j : ℝ)) ν := by
      unfold dot
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hpt_bot j]
      have hnj : ¬ ((Fin.natAdd s j).val < s) := by simp
      simp only [gramXi, hnj, dite_false, Rat.cast_neg]
      have hj_eq : (⟨(Fin.natAdd s j).val - s, by omega⟩ : Fin s) = j := by ext; simp
      rw [hj_eq]; ring
    rw [h1, h2]; ring
  rw [hQ_eq, hP_eq]
  unfold wave ee
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Helper: child parameters `(a_ε, b_ε, c_ε)` at depth `k`, digit `d`, parity child `ε`. -/
def childShift {s : ℕ} (a : Fin s → ℚ) (k : ℕ) (d : Fin s → ℤ) (ε : Fin s → Bool) : Fin s → ℚ :=
  fun i => (levelShift a k d i - (if ε i then 1 else 0)) / 2

def childLinPhase {s : ℕ} (C_sym : Matrix (Fin s) (Fin s) ℚ) (b : Fin s → ℚ)
    (k : ℕ) (d : Fin s → ℤ) (ε : Fin s → Bool) : Fin s → ℚ :=
  let Ck := ((4 ^ k : ℕ) : ℚ) • C_sym
  let bk : Fin s → ℚ := fun i =>
    ((2 ^ (k + 1) : ℕ) : ℚ) * (∑ j : Fin s, C_sym i j * (d j : ℚ)) + ((2 ^ k : ℕ) : ℚ) * b i
  fun i => 4 * (∑ j : Fin s, Ck i j * (if ε j then (1 : ℚ) else 0)) + 2 * bk i

def childConstPhase {s : ℕ} (C_sym : Matrix (Fin s) (Fin s) ℚ) (b : Fin s → ℚ) (c : ℚ)
    (k : ℕ) (d : Fin s → ℤ) (ε : Fin s → Bool) : ℚ :=
  let Ck := ((4 ^ k : ℕ) : ℚ) • C_sym
  let bk : Fin s → ℚ := fun i =>
    ((2 ^ (k + 1) : ℕ) : ℚ) * (∑ j : Fin s, C_sym i j * (d j : ℚ)) + ((2 ^ k : ℕ) : ℚ) * b i
  let ck : ℚ := quadPhaseQ C_sym b c d
  (∑ i : Fin s, ∑ j : Fin s, (if ε i then (1 : ℚ) else 0) * Ck i j * (if ε j then 1 else 0)) +
  (∑ i : Fin s, bk i * (if ε i then 1 else 0)) + ck

theorem levelPhase_child_expand {s : ℕ}
    {C_sym : Matrix (Fin s) (Fin s) ℚ} (hCsym : ∀ i j, C_sym i j = C_sym j i)
    (b : Fin s → ℚ) (c : ℚ) (k : ℕ) (d : Fin s → ℤ) (ε : Fin s → Bool) (x : Fin s → ℤ) :
    levelPhase C_sym b c k d (fun i => 2 * x i + (if ε i then 1 else 0)) =
      ((4 * ECIdentity.Gram.bilinear Finset.univ (fun i j => ((4 ^ k : ℕ) : ℚ) * C_sym i j)
          (fun i => (x i : ℚ)) (fun i => (x i : ℚ)) +
        (∑ i : Fin s, childLinPhase C_sym b k d ε i * (x i : ℚ)) +
        childConstPhase C_sym b c k d ε : ℚ) : ℝ) := by
  unfold levelPhase quadPhase
  congr 1
  have h1 : quadPhaseQ C_sym b c (fun i => ((2 ^ k : ℕ) : ℤ) * (2 * x i + (if ε i then 1 else 0)) + d i) =
      ECIdentity.Gram.bilinear Finset.univ (fun i j => ((4 ^ k : ℕ) : ℚ) * C_sym i j)
        (fun i => 2 * (x i : ℚ) + (if ε i then 1 else 0))
        (fun i => 2 * (x i : ℚ) + (if ε i then 1 else 0)) +
      (∑ i : Fin s,
        (((2 ^ (k + 1) : ℕ) : ℚ) * (∑ j : Fin s, C_sym i j * (d j : ℚ)) + ((2 ^ k : ℕ) : ℚ) * b i) *
          (2 * (x i : ℚ) + (if ε i then 1 else 0))) +
      quadPhaseQ C_sym b c d := by
    unfold quadPhaseQ ECIdentity.Gram.bilinear
    set y : Fin s → ℚ := fun i => 2 * (x i : ℚ) + (if ε i then 1 else 0)
    have hcast : ∀ i : Fin s,
        ((((2 ^ k : ℕ) : ℤ) * (2 * x i + (if ε i then 1 else 0)) + d i : ℤ) : ℚ) =
        ((2 ^ k : ℕ) : ℚ) * y i + (d i : ℚ) := by
      intro i; dsimp only [y]; split_ifs <;> push_cast <;> ring
    simp_rw [hcast]
    have h4k : ((4 ^ k : ℕ) : ℚ) = ((2 ^ k : ℕ) : ℚ) * ((2 ^ k : ℕ) : ℚ) := by
      push_cast; rw [← mul_pow]; norm_num
    have h2k1 : ((2 ^ (k + 1) : ℕ) : ℚ) = 2 * ((2 ^ k : ℕ) : ℚ) := by
      push_cast [pow_succ]; ring
    have hq_exp :
        ∑ i : Fin s, ∑ j : Fin s, (((2 ^ k : ℕ) : ℚ) * y i + (d i : ℚ)) * C_sym i j *
          (((2 ^ k : ℕ) : ℚ) * y j + (d j : ℚ)) =
        (∑ i : Fin s, ∑ j : Fin s, y i * (((4 ^ k : ℕ) : ℚ) * C_sym i j) * y j) +
        (∑ i : Fin s, (((2 ^ (k + 1) : ℕ) : ℚ) * (∑ j : Fin s, C_sym i j * (d j : ℚ))) * y i) +
        (∑ i : Fin s, ∑ j : Fin s, (d i : ℚ) * C_sym i j * (d j : ℚ)) := by
      have hcross : ∑ i : Fin s, ∑ j : Fin s, (d i : ℚ) * C_sym i j * (((2 ^ k : ℕ) : ℚ) * y j) =
          ∑ i : Fin s, ∑ j : Fin s, (((2 ^ k : ℕ) : ℚ) * y i) * C_sym i j * (d j : ℚ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hCsym j i]; ring
      have hstep :
          ∑ i : Fin s, ∑ j : Fin s, (((2 ^ k : ℕ) : ℚ) * y i + (d i : ℚ)) * C_sym i j *
            (((2 ^ k : ℕ) : ℚ) * y j + (d j : ℚ)) =
          (∑ i : Fin s, ∑ j : Fin s, (((2 ^ k : ℕ) : ℚ) * y i) * C_sym i j * (((2 ^ k : ℕ) : ℚ) * y j)) +
          (∑ i : Fin s, ∑ j : Fin s, (((2 ^ k : ℕ) : ℚ) * y i) * C_sym i j * (d j : ℚ)) +
          (∑ i : Fin s, ∑ j : Fin s, (d i : ℚ) * C_sym i j * (((2 ^ k : ℕ) : ℚ) * y j)) +
          (∑ i : Fin s, ∑ j : Fin s, (d i : ℚ) * C_sym i j * (d j : ℚ)) := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hstep, hcross]
      have ha : ∑ i : Fin s, ∑ j : Fin s, (((2 ^ k : ℕ) : ℚ) * y i) * C_sym i j * (((2 ^ k : ℕ) : ℚ) * y j) =
          ∑ i : Fin s, ∑ j : Fin s, y i * (((4 ^ k : ℕ) : ℚ) * C_sym i j) * y j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [h4k]; ring
      have hb : (∑ i : Fin s, ∑ j : Fin s, (((2 ^ k : ℕ) : ℚ) * y i) * C_sym i j * (d j : ℚ)) +
          (∑ i : Fin s, ∑ j : Fin s, (((2 ^ k : ℕ) : ℚ) * y i) * C_sym i j * (d j : ℚ)) =
          ∑ i : Fin s, (((2 ^ (k + 1) : ℕ) : ℚ) * (∑ j : Fin s, C_sym i j * (d j : ℚ))) * y i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [h2k1]; ring
      rw [ha, add_assoc (∑ i, ∑ j, y i * (((4 ^ k : ℕ) : ℚ) * C_sym i j) * y j), hb]
    have hlin_exp : ∑ i : Fin s, b i * (((2 ^ k : ℕ) : ℚ) * y i + (d i : ℚ)) =
        (∑ i : Fin s, (((2 ^ k : ℕ) : ℚ) * b i) * y i) + ∑ i : Fin s, b i * (d i : ℚ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hcomb : ∑ i : Fin s,
        (((2 ^ (k + 1) : ℕ) : ℚ) * (∑ j : Fin s, C_sym i j * (d j : ℚ)) + ((2 ^ k : ℕ) : ℚ) * b i) * y i =
        (∑ i : Fin s, (((2 ^ (k + 1) : ℕ) : ℚ) * (∑ j : Fin s, C_sym i j * (d j : ℚ))) * y i) +
        (∑ i : Fin s, (((2 ^ k : ℕ) : ℚ) * b i) * y i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hq_exp, hlin_exp, hcomb]; ring
  rw [h1]
  have h2 := ECIdentity.Gram.child_phase (fun i j => ((4 ^ k : ℕ) : ℚ) * C_sym i j)
    (fun i j => by rw [hCsym i j]) Finset.univ (fun i => (x i : ℚ))
    (fun i => if ε i then 1 else 0)
    (fun i => ((2 ^ (k + 1) : ℕ) : ℚ) * (∑ j : Fin s, C_sym i j * (d j : ℚ)) + ((2 ^ k : ℕ) : ℚ) * b i)
    (quadPhaseQ C_sym b c d)
  rw [h2]
  rfl

/-- Parallelogram law for real quadratic forms:
`matQuad B (p + q) + matQuad B (p - q) = 2 * matQuad B p + 2 * matQuad B q`. -/
theorem matQuad_parallelogram {s : ℕ} (B : Matrix (Fin s) (Fin s) ℝ)
    (p q : Fin s → ℝ) :
    matQuad B (p + q) + matQuad B (p - q) = 2 * matQuad B p + 2 * matQuad B q := by
  unfold matQuad
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- Gaussian norm bound for any `PosDef` matrix dominating `μ • I`:
`∑' z, exp(-π * matQuad B (z - a)) ≤ (2 + 1 / √μ)^s`. -/
theorem tsum_gaussian_norm_le {s : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (qA : (Fin s → ℝ) → ℝ) (a : Fin s → ℝ)
    (hdom : ∀ x : Fin s → ℝ, μ * ∑ i, (x i) ^ 2 ≤ qA x) :
    Summable (fun z : Fin s → ℤ => Real.exp (-Real.pi * qA (fun i => (z i : ℝ) - a i))) ∧
    (∑' z : Fin s → ℤ, Real.exp (-Real.pi * qA (fun i => (z i : ℝ) - a i))) ≤ (2 + 1 / √μ) ^ s := by
  have h1d (i : Fin s) := tsum_int_gaussian_le hμ (a i)
  let maj (z : Fin s → ℤ) : ℝ := ∏ i : Fin s, Real.exp (-Real.pi * μ * ((z i : ℝ) - a i) ^ 2)
  have hmaj_eq (z : Fin s → ℤ) :
      maj z = Real.exp (-Real.pi * μ * ∑ i : Fin s, ((z i : ℝ) - a i) ^ 2) := by
    unfold maj; rw [← Real.exp_sum, Finset.mul_sum]
  have hmaj_fin (S : Finset (Fin s → ℤ)) : ∑ z ∈ S, maj z ≤ (2 + 1 / √μ) ^ s := by
    let T (i : Fin s) : Finset ℤ := S.image (fun z => z i)
    let box : Finset (Fin s → ℤ) := Fintype.piFinset T
    have hSbox : S ⊆ box := fun z hz => Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem _ hz
    calc ∑ z ∈ S, maj z
        ≤ ∑ z ∈ box, maj z :=
          Finset.sum_le_sum_of_subset_of_nonneg hSbox
            (fun _ _ _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
      _ = ∏ i : Fin s, ∑ k ∈ T i, Real.exp (-Real.pi * μ * ((k : ℝ) - a i) ^ 2) := by
          symm
          exact Finset.prod_univ_sum (t := T)
            (f := fun i k => Real.exp (-Real.pi * μ * ((k : ℝ) - a i) ^ 2))
      _ ≤ ∏ i : Fin s, ∑' k : ℤ, Real.exp (-Real.pi * μ * ((k : ℝ) - a i) ^ 2) :=
          Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) fun i _ =>
            (h1d i).1.sum_le_tsum (T i) (fun _ _ => (Real.exp_pos _).le)
      _ ≤ ∏ _i : Fin s, (2 + 1 / √μ) :=
          Finset.prod_le_prod₀ (fun _ _ => tsum_nonneg fun _ => (Real.exp_pos _).le) fun i _ => (h1d i).2
      _ = (2 + 1 / √μ) ^ s := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hmaj_sum : Summable maj :=
    summable_of_sum_le (fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) hmaj_fin
  have hle_maj (z : Fin s → ℤ) :
      Real.exp (-Real.pi * qA (fun i => (z i : ℝ) - a i)) ≤ maj z := by
    rw [hmaj_eq]
    apply Real.exp_le_exp.mpr
    have hd := hdom (fun i => (z i : ℝ) - a i)
    have hmul := mul_le_mul_of_nonneg_left hd Real.pi_pos.le
    linarith
  have hsum : Summable (fun z : Fin s → ℤ => Real.exp (-Real.pi * qA (fun i => (z i : ℝ) - a i))) :=
    Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hle_maj hmaj_sum
  refine ⟨hsum, ?_⟩
  have htsum_le : (∑' z : Fin s → ℤ, Real.exp (-Real.pi * qA (fun i => (z i : ℝ) - a i))) ≤
      ∑' z : Fin s → ℤ, maj z := hsum.tsum_le_tsum hle_maj hmaj_sum
  exact htsum_le.trans (hmaj_sum.tsum_le_of_sum_le hmaj_fin)

/-- Bound on `‖quadGaussSum qA a Q‖` from eigenvalue lower bound `μ > 0`. -/
theorem norm_quadGaussSum_le {s : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (qA : (Fin s → ℝ) → ℝ) (a : Fin s → ℝ) (Q : (Fin s → ℤ) → ℝ)
    (hdom : ∀ x : Fin s → ℝ, μ * ∑ i, (x i) ^ 2 ≤ qA x) :
    ‖quadGaussSum qA a Q‖ ≤ (2 + 1 / √μ) ^ s := by
  have hmaj := tsum_gaussian_norm_le hμ qA a hdom
  unfold quadGaussSum
  calc ‖∑' z : Fin s → ℤ, (Real.exp (-Real.pi * qA (fun i => (z i : ℝ) - a i)) : ℂ) * ee (Q z)‖
      ≤ ∑' z : Fin s → ℤ, ‖(Real.exp (-Real.pi * qA (fun i => (z i : ℝ) - a i)) : ℂ) * ee (Q z)‖ :=
        norm_tsum_le_tsum_norm (by
          refine hmaj.1.congr fun z => ?_
          rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _)])
    _ = ∑' z : Fin s → ℤ, Real.exp (-Real.pi * qA (fun i => (z i : ℝ) - a i)) := by
        refine tsum_congr fun z => ?_
        rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _)]
    _ ≤ (2 + 1 / √μ) ^ s := hmaj.2

/-- **Exact Gram-Poisson Identity:**
Expresses `childSum ε * conj (childSum η)` at node `(k, d)` as the average over `ρ : Fin s → Bool`
of `((√(det B_pois))⁻¹ : ℂ) * ee(c' + f_ρᵀ a') * linearPhaseSum (gramF D_pois) (gramG B_pois B_pois_inv) (gramC a' g_ρ) (gramXi f_ρ b')`. -/
theorem childSum_mul_conj_eq_avg_poisson {s : ℕ}
    {A : Matrix (Fin s) (Fin s) ℚ} (hA : (A.map (Rat.cast : ℚ → ℝ)).PosDef)
    (a : Fin s → ℚ) {C_sym : Matrix (Fin s) (Fin s) ℚ} (hCsym : ∀ i j, C_sym i j = C_sym j i)
    (b : Fin s → ℚ) (c : ℚ) (k : ℕ) (d : Fin s → ℤ) (ε η : Fin s → Bool) :
    let B_pois : Matrix (Fin s) (Fin s) ℚ := ((2 * 4 ^ k : ℕ) : ℚ) • A
    let B_pois_inv : Matrix (Fin s) (Fin s) ℚ := (1 / ((2 * 4 ^ k : ℕ) : ℚ)) • qInv A
    let D_pois : Matrix (Fin s) (Fin s) ℚ := ((4 ^ (k + 1) : ℕ) : ℚ) • C_sym
    let aε := childShift a k d ε
    let aη := childShift a k d η
    let bε := childLinPhase C_sym b k d ε
    let bη := childLinPhase C_sym b k d η
    let cε := childConstPhase C_sym b c k d ε
    let cη := childConstPhase C_sym b c k d η
    let a' : Fin s → ℚ := fun i => aε i + aη i
    let b' : Fin s → ℚ := fun i => aε i - aη i
    let c' : ℚ := cε - cη
    let fρ (ρ : Fin s → Bool) : Fin s → ℚ := fun i => (bε i - bη i) / 2 + (if ρ i then 1 / 2 else 0)
    let gρ (ρ : Fin s → Bool) : Fin s → ℚ := fun i => (bε i + bη i) / 2 - (if ρ i then 1 / 2 else 0)
    childSum (matQuad ((levelQuadMat A k).map (Rat.cast : ℚ → ℝ)))
      (fun i => (levelShift a k d i : ℝ)) (levelPhase C_sym b c k d) ε *
    conj (childSum (matQuad ((levelQuadMat A k).map (Rat.cast : ℚ → ℝ)))
      (fun i => (levelShift a k d i : ℝ)) (levelPhase C_sym b c k d) η) =
    (∑ ρ : Fin s → Bool,
      ((Real.sqrt (B_pois.map (Rat.cast : ℚ → ℝ)).det : ℝ) : ℂ)⁻¹ *
      ee (((c' + ∑ i : Fin s, fρ ρ i * a' i : ℚ) : ℝ)) *
      linearPhaseSum (gramF D_pois) (gramG B_pois B_pois_inv) (gramC a' (gρ ρ)) (gramXi (fρ ρ) b')) /
      ((2 ^ s : ℕ) : ℂ) := by
  intro B_pois B_pois_inv D_pois aε aη bε bη cε cη a' b' c' fρ gρ
  set AkR := (levelQuadMat A k).map (Rat.cast : ℚ → ℝ)
  set BR := B_pois.map (Rat.cast : ℚ → ℝ)
  have h24k_pos : 0 < 2 * 4 ^ k := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have hBR_pd : BR.PosDef := posDef_scale_pos hA h24k_pos
  have hBinv_eq : B_pois_inv.map (Rat.cast : ℚ → ℝ) = BR⁻¹ := scale_qInv_map_cast hA h24k_pos
  -- Step 1: Express `childSum ε * conj (childSum η)` as a double `tsum` over `(x, y)`
  have hdom_child : ∀ y : Fin s → ℝ,
      ((2 : ℝ) ^ (2 * (k + 1)) / (2 : ℝ) ^ (invNormExp A)) * ∑ i, (y i) ^ 2 ≤
        matQuad AkR (fun i => 2 * y i) :=
    child_dom_bound (levelQuadMat_dom hA k)
  have hμ_child : (0 : ℝ) < (2 : ℝ) ^ (2 * (k + 1)) / (2 : ℝ) ^ (invNormExp A) := by positivity
  let termE (x : Fin s → ℤ) : ℂ :=
    (Real.exp (-Real.pi * matQuad AkR (fun i => 2 * ((x i : ℝ) - (aε i : ℝ)))) : ℂ) *
    ee (levelPhase C_sym b c k d (fun i => 2 * x i + (if ε i then 1 else 0)))
  let termH (y : Fin s → ℤ) : ℂ :=
    (Real.exp (-Real.pi * matQuad AkR (fun i => 2 * ((y i : ℝ) - (aη i : ℝ)))) : ℂ) *
    ee (levelPhase C_sym b c k d (fun i => 2 * y i + (if η i then 1 else 0)))
  have hchildE_eq : childSum (matQuad AkR) (fun i => (levelShift a k d i : ℝ))
      (levelPhase C_sym b c k d) ε = ∑' x : Fin s → ℤ, termE x := by
    unfold childSum quadGaussSum termE
    refine tsum_congr fun x => ?_
    refine congrArg₂ (fun (p : ℝ) (q : ℂ) => (Real.exp p : ℂ) * q) ?_ rfl
    refine congrArg (fun q : ℝ => -Real.pi * q) ?_
    dsimp only
    refine congrArg (matQuad AkR) (funext fun i => ?_)
    simp only [aε, childShift, Rat.cast_div, Rat.cast_sub]
    split_ifs <;> push_cast <;> ring
  have hchildH_eq : childSum (matQuad AkR) (fun i => (levelShift a k d i : ℝ))
      (levelPhase C_sym b c k d) η = ∑' y : Fin s → ℤ, termH y := by
    unfold childSum quadGaussSum termH
    refine tsum_congr fun y => ?_
    refine congrArg₂ (fun (p : ℝ) (q : ℂ) => (Real.exp p : ℂ) * q) ?_ rfl
    refine congrArg (fun q : ℝ => -Real.pi * q) ?_
    dsimp only
    refine congrArg (matQuad AkR) (funext fun i => ?_)
    simp only [aη, childShift, Rat.cast_div, Rat.cast_sub]
    split_ifs <;> push_cast <;> ring
  have hsumE : Summable (fun x => ‖termE x‖) := by
    have h := (tsum_gaussian_norm_le hμ_child (fun y => matQuad AkR (fun i => 2 * y i))
      (fun i => (aε i : ℝ)) hdom_child).1
    exact h.congr fun x => by
      simp only [termE, norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
  have hsumH : Summable (fun y => ‖conj (termH y)‖) := by
    have h := (tsum_gaussian_norm_le hμ_child (fun y => matQuad AkR (fun i => 2 * y i))
      (fun i => (aη i : ℝ)) hdom_child).1
    exact h.congr fun y => by
      simp only [Complex.norm_conj, termH, norm_mul, norm_ee, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hprod : (∑' x, termE x) * conj (∑' y, termH y) =
      ∑' p : (Fin s → ℤ) × (Fin s → ℤ), termE p.1 * conj (termH p.2) := by
    rw [show conj (∑' y, termH y) = ∑' y, conj (termH y) from Complex.conjCLE.map_tsum]
    exact tsum_mul_tsum_of_summable_norm hsumE hsumH
  rw [hchildE_eq, hchildH_eq, hprod]
  -- Step 2: Reindex via `sameParityEquiv` and replace parity indicator with average over `ρ`
  let baseTerm (p : (Fin s → ℤ) × (Fin s → ℤ)) : ℂ :=
    wave (matQuad BR (coords p.1 - fun i => (a' i : ℝ)) +
          matQuad BR (coords p.2 - fun i => (b' i : ℝ)))
         ((c' : ℝ) +
          dot (fun i => (((bε i - bη i) / 2 : ℚ) : ℝ)) (coords p.1) +
          dot (frequency (fun i j => (D_pois i j : ℝ))
                (fun i => (((bε i + bη i) / 2 : ℚ) : ℝ)) p.1) (coords p.2))
  let rhoTerm (ρ : Fin s → Bool) (p : (Fin s → ℤ) × (Fin s → ℤ)) : ℂ :=
    wave (matQuad BR (coords p.1 - fun i => (a' i : ℝ)) +
          matQuad BR (coords p.2 - fun i => (b' i : ℝ)))
         ((c' : ℝ) +
          dot (fun i => (fρ ρ i : ℝ)) (coords p.1) +
          dot (frequency (fun i j => (D_pois i j : ℝ)) (fun i => (gρ ρ i : ℝ)) p.1) (coords p.2))
  -- Algebraic identity: `termE x * conj (termH y) = baseTerm (x + y, x - y)`
  have hxy_eq (x y : Fin s → ℤ) :
      termE x * conj (termH y) = baseTerm (fun i => x i + y i, fun i => x i - y i) := by
    have hconj_ee : ∀ t : ℝ, conj (ee t) = ee (-t) := fun t => by
      unfold ee
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      push_cast; ring
    have hnorm_id :
        matQuad AkR (fun i => 2 * ((x i : ℝ) - (aε i : ℝ))) +
        matQuad AkR (fun i => 2 * ((y i : ℝ) - (aη i : ℝ))) =
        matQuad BR (coords (fun i => x i + y i) - fun i => (a' i : ℝ)) +
        matQuad BR (coords (fun i => x i - y i) - fun i => (b' i : ℝ)) := by
      let p : Fin s → ℝ := fun i => ((x i : ℝ) + (y i : ℝ) - (a' i : ℝ)) / 2
      let q : Fin s → ℝ := fun i => ((x i : ℝ) - (y i : ℝ) - (b' i : ℝ)) / 2
      have hpq1 : (fun i => 2 * ((x i : ℝ) - (aε i : ℝ))) = fun i => 2 * (p + q) i := by
        funext i; simp only [p, q, a', b', Pi.add_apply, Rat.cast_add, Rat.cast_sub]; ring
      have hpq2 : (fun i => 2 * ((y i : ℝ) - (aη i : ℝ))) = fun i => 2 * (p - q) i := by
        funext i; simp only [p, q, a', b', Pi.sub_apply, Rat.cast_add, Rat.cast_sub]; ring
      have hscale : ∀ v : Fin s → ℝ, matQuad AkR (fun i => 2 * v i) = 4 * matQuad AkR v := by
        intro v; unfold matQuad; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hBR_2Ak : ∀ v : Fin s → ℝ, matQuad BR v = 2 * matQuad AkR v := by
        intro v; unfold matQuad; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [BR, AkR, B_pois, levelQuadMat, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
          Rat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        ring
      have h2p : (fun i => 2 * p i) = coords (fun i => x i + y i) - fun i => (a' i : ℝ) := by
        funext i; simp only [p, coords, Pi.sub_apply, Int.cast_add]; ring
      have h2q : (fun i => 2 * q i) = coords (fun i => x i - y i) - fun i => (b' i : ℝ) := by
        funext i; simp only [q, coords, Pi.sub_apply, Int.cast_sub]; ring
      rw [hpq1, hpq2, hscale (p + q), hscale (p - q), ← mul_add,
        matQuad_parallelogram AkR p q, hBR_2Ak, hBR_2Ak, ← h2p, ← h2q, hscale p, hscale q]
      ring
    have hphase_id :
        levelPhase C_sym b c k d (fun i => 2 * x i + (if ε i then 1 else 0)) -
        levelPhase C_sym b c k d (fun i => 2 * y i + (if η i then 1 else 0)) =
        (c' : ℝ) +
          dot (fun i => (((bε i - bη i) / 2 : ℚ) : ℝ)) (coords (fun i => x i + y i)) +
          dot (frequency (fun i j => (D_pois i j : ℝ))
                (fun i => (((bε i + bη i) / 2 : ℚ) : ℝ)) (fun i => x i + y i))
              (coords (fun i => x i - y i)) := by
      rw [levelPhase_child_expand hCsym b c k d ε x, levelPhase_child_expand hCsym b c k d η y]
      have hpd := ECIdentity.Gram.phase_difference (fun i j => ((4 ^ k : ℕ) : ℚ) * C_sym i j)
        (fun i j => by rw [hCsym i j]) Finset.univ (fun i => (x i : ℚ)) (fun i => (y i : ℚ))
        bε bη cε cη
      rw [← Rat.cast_sub, hpd]
      simp only [c', D_pois, dot, frequency, coords, ECIdentity.Gram.bilinear, Matrix.smul_apply,
        smul_eq_mul, Pi.add_apply, Pi.sub_apply, Rat.cast_add, Rat.cast_sub, Rat.cast_mul,
        Rat.cast_div, Rat.cast_sum, Rat.cast_intCast, Rat.cast_natCast, Rat.cast_ofNat,
        Int.cast_add, Int.cast_sub]
      have h4k1 : ((4 ^ (k + 1) : ℕ) : ℝ) = 4 * ((4 ^ k : ℕ) : ℝ) := by
        push_cast [pow_succ]; ring
      have hbil : 4 * ∑ i : Fin s, ∑ j : Fin s,
          ((x i : ℝ) + (y i : ℝ)) * (((4 ^ k : ℕ) : ℝ) * (C_sym i j : ℝ)) * ((x j : ℝ) - (y j : ℝ)) =
          ∑ j : Fin s, (∑ i : Fin s, ((x i : ℝ) + (y i : ℝ)) * (((4 ^ (k + 1) : ℕ) : ℝ) * (C_sym i j : ℝ))) *
            ((x j : ℝ) - (y j : ℝ)) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [h4k1]; ring
      have hsum_add : ∑ j : Fin s,
          ((∑ i : Fin s, ((x i : ℝ) + (y i : ℝ)) * (((4 ^ (k + 1) : ℕ) : ℝ) * (C_sym i j : ℝ))) +
            ((bε j : ℝ) + (bη j : ℝ)) / 2) * ((x j : ℝ) - (y j : ℝ)) =
          (∑ j : Fin s, (∑ i : Fin s, ((x i : ℝ) + (y i : ℝ)) * (((4 ^ (k + 1) : ℕ) : ℝ) * (C_sym i j : ℝ))) *
            ((x j : ℝ) - (y j : ℝ))) +
          ∑ j : Fin s, (((bε j : ℝ) + (bη j : ℝ)) * ((x j : ℝ) - (y j : ℝ)) / 2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hlin1 : ∑ i : Fin s, ((bε i : ℝ) - (bη i : ℝ)) / 2 * ((x i : ℝ) + (y i : ℝ)) =
          ∑ i : Fin s, ((bε i : ℝ) - (bη i : ℝ)) * ((x i : ℝ) + (y i : ℝ)) / 2 := by
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum_add, ← hbil, hlin1]; ring
    simp only [termE, termH, baseTerm, map_mul, Complex.conj_ofReal, hconj_ee]
    unfold wave ee
    rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1
    rw [← hnorm_id, ← hphase_id]
    push_cast; ring
  -- Express `rhoTerm ρ p` as `baseTerm p * exp(∑ i, (if ρ i then p.1 i - p.2 i else 0) * π * I)`
  have hrho_eq (ρ : Fin s → Bool) (p : (Fin s → ℤ) × (Fin s → ℤ)) :
      rhoTerm ρ p = baseTerm p *
        Complex.exp (∑ i : Fin s, ((if ρ i then p.1 i - p.2 i else 0 : ℤ) : ℂ) * (Real.pi * Complex.I)) := by
    simp only [rhoTerm, baseTerm, wave]
    rw [← Complex.exp_add]
    congr 1
    have hph :
        dot (fun i => (fρ ρ i : ℝ)) (coords p.1) +
        dot (frequency (fun i j => (D_pois i j : ℝ)) (fun i => (gρ ρ i : ℝ)) p.1) (coords p.2) =
        dot (fun i => (((bε i - bη i) / 2 : ℚ) : ℝ)) (coords p.1) +
        dot (frequency (fun i j => (D_pois i j : ℝ))
              (fun i => (((bε i + bη i) / 2 : ℚ) : ℝ)) p.1) (coords p.2) +
        ∑ i : Fin s, (if ρ i then (1 / 2 : ℝ) else 0) * ((p.1 i : ℝ) - (p.2 i : ℝ)) := by
      simp only [dot, frequency, coords, fρ, gρ, Rat.cast_add, Rat.cast_sub, Rat.cast_div,
        Rat.cast_ofNat]
      have h1 : ∑ i : Fin s, (((bε i : ℝ) - (bη i : ℝ)) / 2 + ((if ρ i then (1 : ℚ) / 2 else 0 : ℚ) : ℝ)) * (p.1 i : ℝ) =
          (∑ i : Fin s, (((bε i : ℝ) - (bη i : ℝ)) / 2) * (p.1 i : ℝ)) +
          ∑ i : Fin s, (if ρ i then (1 / 2 : ℝ) else 0) * (p.1 i : ℝ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by split_ifs <;> push_cast <;> ring
      have h2 : ∑ j : Fin s,
          ((∑ i : Fin s, (p.1 i : ℝ) * (D_pois i j : ℝ)) +
            (((bε j : ℝ) + (bη j : ℝ)) / 2 - ((if ρ j then (1 : ℚ) / 2 else 0 : ℚ) : ℝ))) * (p.2 j : ℝ) =
          (∑ j : Fin s, ((∑ i : Fin s, (p.1 i : ℝ) * (D_pois i j : ℝ)) +
            ((bε j : ℝ) + (bη j : ℝ)) / 2) * (p.2 j : ℝ)) -
          ∑ j : Fin s, (if ρ j then (1 / 2 : ℝ) else 0) * (p.2 j : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> push_cast <;> ring
      rw [h1, h2]
      have h3 : (∑ i : Fin s, (if ρ i then (1 / 2 : ℝ) else 0) * (p.1 i : ℝ)) -
          (∑ j : Fin s, (if ρ j then (1 / 2 : ℝ) else 0) * (p.2 j : ℝ)) =
          ∑ i : Fin s, (if ρ i then (1 / 2 : ℝ) else 0) * ((p.1 i : ℝ) - (p.2 i : ℝ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    have hsum_cast : ((2 * Real.pi * ∑ i : Fin s, (if ρ i then (1 / 2 : ℝ) else 0) * ((p.1 i : ℝ) - (p.2 i : ℝ)) : ℝ) : ℂ) * Complex.I =
        ∑ i : Fin s, ((if ρ i then p.1 i - p.2 i else 0 : ℤ) : ℂ) * (Real.pi * Complex.I) := by
      rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> push_cast <;> ring
    rw [add_assoc (c' : ℝ), hph, ← add_assoc (c' : ℝ), ← hsum_cast]
    push_cast; ring
  -- Apply `general_bilinear_poisson` to each `ρ`!
  have hpois (ρ : Fin s → Bool) := general_bilinear_poisson hBR_pd
    (fun i => (a' i : ℝ)) (fun i => (b' i : ℝ)) (fun i => (fρ ρ i : ℝ))
    (fun i => (gρ ρ i : ℝ)) (fun i j => (D_pois i j : ℝ)) (c' : ℝ)
  -- Summability of `rhoTerm ρ` gives summability of `baseTerm` (since `‖rhoTerm ρ p‖ = ‖baseTerm p‖`)
  have hsum_rho (ρ : Fin s → Bool) : Summable (rhoTerm ρ) := (hpois ρ).1
  have hsum_filt : Summable (fun p : (Fin s → ℤ) × (Fin s → ℤ) =>
      if ∀ i, p.1 i % 2 = p.2 i % 2 then baseTerm p else 0) := by
    have hsum_avg : Summable (fun p : (Fin s → ℤ) × (Fin s → ℤ) =>
        (∑ ρ : Fin s → Bool, rhoTerm ρ p) / ((2 ^ s : ℕ) : ℂ)) :=
      (summable_sum (fun ρ (_ : ρ ∈ Finset.univ) => hsum_rho ρ)).div_const _
    refine hsum_avg.congr fun p => ?_
    simp_rw [hrho_eq]
    rw [← Finset.mul_sum, mul_div_assoc]
    have hpi := ECIdentity.Gram.parity_indicator p.1 p.2
    simp only [Fintype.card_fin] at hpi
    have hcast2 : ((2 ^ s : ℕ) : ℂ) = (2 : ℂ) ^ s := by push_cast; rfl
    rw [hcast2, hpi]
    split_ifs <;> simp
  -- Connect LHS `∑' p, termE p.1 * conj (termH p.2)` to `∑' p, if sameParity p then baseTerm p else 0`
  have hlhs_eq : (∑' p : (Fin s → ℤ) × (Fin s → ℤ), termE p.1 * conj (termH p.2)) =
      ∑' p : (Fin s → ℤ) × (Fin s → ℤ),
        if ∀ i, p.1 i % 2 = p.2 i % 2 then baseTerm p else 0 := by
    have h1 : (∑' p : (Fin s → ℤ) × (Fin s → ℤ), termE p.1 * conj (termH p.2)) =
        ∑' q : {p : (Fin s → ℤ) × (Fin s → ℤ) // ∀ i, p.1 i % 2 = p.2 i % 2}, baseTerm q.1 := by
      rw [← (ECIdentity.Gram.sameParityEquiv (Fin s)).tsum_eq]
      refine tsum_congr fun p => ?_
      exact hxy_eq p.1 p.2
    rw [h1]
    have h2 : (∑' p : (Fin s → ℤ) × (Fin s → ℤ),
        if ∀ i, p.1 i % 2 = p.2 i % 2 then baseTerm p else 0) =
        ∑' q : {p : (Fin s → ℤ) × (Fin s → ℤ) // ∀ i, p.1 i % 2 = p.2 i % 2}, baseTerm q.1 := by
      rw [← tsum_subtype_eq_of_support_subset (s := {p | ∀ i, p.1 i % 2 = p.2 i % 2})]
      · refine tsum_congr fun q => by exact if_pos q.2
      · intro p hp
        simp only [Function.mem_support, ne_eq] at hp
        by_contra h
        exact hp (if_neg h)
    exact h2.symm
  rw [hlhs_eq]
  -- Swap `∑' p` and `∑ ρ` using `tsum_sum`!
  have havg_eq : (∑' p : (Fin s → ℤ) × (Fin s → ℤ),
      if ∀ i, p.1 i % 2 = p.2 i % 2 then baseTerm p else 0) =
      (∑ ρ : Fin s → Bool, ∑' p, rhoTerm ρ p) / ((2 ^ s : ℕ) : ℂ) := by
    have hpt : (fun p : (Fin s → ℤ) × (Fin s → ℤ) =>
        if ∀ i, p.1 i % 2 = p.2 i % 2 then baseTerm p else 0) =
        fun p => (∑ ρ : Fin s → Bool, rhoTerm ρ p) / ((2 ^ s : ℕ) : ℂ) := by
      funext p
      simp_rw [hrho_eq]
      rw [← Finset.mul_sum, mul_div_assoc]
      have hpi := ECIdentity.Gram.parity_indicator p.1 p.2
      simp only [Fintype.card_fin] at hpi
      have hcast2 : ((2 ^ s : ℕ) : ℂ) = (2 : ℂ) ^ s := by push_cast; rfl
      rw [hcast2, hpi]
      split_ifs <;> simp
    rw [hpt, tsum_div_const, Summable.tsum_finsetSum (fun ρ _ => hsum_rho ρ)]
  rw [havg_eq]
  congr 1
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have hp_eq := (hpois ρ).2.2
  rw [hp_eq]
  rw [linearPhaseSum_gram_eq B_pois B_pois_inv D_pois a' b' (fρ ρ) (gρ ρ) hBinv_eq]
  have hwave_ee : wave 0 ((c' : ℝ) + dot (fun i => (fρ ρ i : ℝ)) (fun i => (a' i : ℝ))) =
      ee (((c' + ∑ i : Fin s, fρ ρ i * a' i : ℚ) : ℝ)) := by
    unfold wave ee dot
    simp only [mul_zero, Complex.ofReal_zero, zero_add, Rat.cast_add, Rat.cast_sum, Rat.cast_mul]
    congr 1; push_cast; ring
  rw [hwave_ee]

/-- Exponent `M_exp = 2 * s * (h + 2)` bounding `‖∑' p, lhsFn p‖ ≤ 2^M_exp`. -/
def gramMassExp (s h : ℕ) : ℕ := 2 * s * (h + 2)

/-- Precision for `approxSqrt` and `approxEE` in `gramTermEval`. -/
def gramFacPrec (s h m e_inv e_det : ℕ) : ℕ :=
  (2 * m + 2 * s + 10) + e_inv + e_det + gramMassExp s h + 4

/-- Precision for `linearPhaseEval` in `gramTermEval`. -/
def gramLPPrec (s m e_inv : ℕ) : ℕ :=
  (2 * m + 2 * s + 10) + e_inv + 5

/-- Evaluate one `ρ`-twist term of the Gram entry `G_{ε,η}` via rank-`2s` `linearPhaseEval`. -/
def gramTermEval {s : ℕ} (A Ainv : Matrix (Fin s) (Fin s) ℚ) (detA : ℚ) (h : ℕ)
    (a : Fin s → ℚ) (C_sym : Matrix (Fin s) (Fin s) ℚ) (b : Fin s → ℚ) (c : ℚ)
    (k : ℕ) (d : Fin s → ℤ) (m : ℕ) (ε η ρ : Fin s → Bool) : ℚ × ℚ :=
  let scale : ℚ := ((2 * 4 ^ k : ℕ) : ℚ)
  let B_pois : Matrix (Fin s) (Fin s) ℚ := scale • A
  let B_pois_inv : Matrix (Fin s) (Fin s) ℚ := (1 / scale) • Ainv
  let det_B : ℚ := scale ^ s * detA
  let invDet_B : ℚ := 1 / det_B
  let e_inv : ℕ := Nat.clog 2 (⌈qAbs invDet_B⌉.toNat + 1)
  let e_det : ℕ := Nat.clog 2 (⌈qAbs det_B⌉.toNat + 1)
  let l_fac : ℕ := gramFacPrec s h m e_inv e_det
  let t_lp : ℕ := gramLPPrec s m e_inv
  let D_pois : Matrix (Fin s) (Fin s) ℚ := ((4 ^ (k + 1) : ℕ) : ℚ) • C_sym
  let aε := childShift a k d ε
  let aη := childShift a k d η
  let bε := childLinPhase C_sym b k d ε
  let bη := childLinPhase C_sym b k d η
  let cε := childConstPhase C_sym b c k d ε
  let cη := childConstPhase C_sym b c k d η
  let a' : Fin s → ℚ := fun i => aε i + aη i
  let b' : Fin s → ℚ := fun i => aε i - aη i
  let c' : ℚ := cε - cη
  let fρ : Fin s → ℚ := fun i => (bε i - bη i) / 2 + (if ρ i then 1 / 2 else 0)
  let gρ : Fin s → ℚ := fun i => (bε i + bη i) / 2 - (if ρ i then 1 / 2 else 0)
  let alphaHat := approxSqrt invDet_B l_fac
  let phaseHat := approxEE (c' + ∑ i : Fin s, fρ i * a' i) l_fac
  let lpHat := linearPhaseEval (gramF D_pois) (gramG B_pois B_pois_inv)
    (gramC a' gρ) (gramXi fρ b') t_lp
  cScale alphaHat (cMul phaseHat lpHat)

/-- Executable Gram matrix entry `G_{ε,η} ≈ childSum ε * conj (childSum η)` at node `(k, d)`. -/
def gramEntryEval {s : ℕ} (A Ainv : Matrix (Fin s) (Fin s) ℚ) (detA : ℚ) (h : ℕ)
    (a : Fin s → ℚ) (C_sym : Matrix (Fin s) (Fin s) ℚ) (b : Fin s → ℚ) (c : ℚ)
    (k : ℕ) (d : Fin s → ℤ) (m : ℕ) (ε η : Fin s → Bool) : ℚ × ℚ :=
  let sumAll : ℚ × ℚ :=
    ∑ idx : Fin (2 ^ s), gramTermEval A Ainv detA h a C_sym b c k d m ε η (natToBits s idx.val)
  let avg := cDivReal sumAll ((2 ^ s : ℕ) : ℚ)
  dyadicRoundPair avg (2 * m + 2 * s + 12)

/-- Helper: `|q| ≤ 2^(Nat.clog 2 (⌈qAbs q⌉.toNat + 1))`. -/
theorem abs_le_two_pow_clog_qAbs (q : ℚ) :
    |(q : ℝ)| ≤ (2 : ℝ) ^ (Nat.clog 2 (⌈qAbs q⌉.toNat + 1)) := by
  have h1 : 0 ≤ qAbs q := by rw [qAbs_eq_abs]; exact abs_nonneg _
  have h2 : (0 : ℤ) ≤ ⌈qAbs q⌉ := Int.ceil_nonneg h1
  have h3 : |(q : ℝ)| ≤ (⌈qAbs q⌉.toNat : ℝ) := by
    have hle : qAbs q ≤ (⌈qAbs q⌉ : ℚ) := Int.le_ceil _
    have hcast : (⌈qAbs q⌉.toNat : ℤ) = ⌈qAbs q⌉ := Int.toNat_of_nonneg h2
    rw [← hcast] at hle
    have hqr : (qAbs q : ℝ) = |(q : ℝ)| := by rw [qAbs_eq_abs]; simp
    rw [← hqr]
    exact_mod_cast hle
  have hpow : ⌈qAbs q⌉.toNat + 1 ≤ 2 ^ (Nat.clog 2 (⌈qAbs q⌉.toNat + 1)) :=
    Nat.le_pow_clog (by decide : 1 < 2) _
  have hpowr : (⌈qAbs q⌉.toNat : ℝ) + 1 ≤ (2 : ℝ) ^ (Nat.clog 2 (⌈qAbs q⌉.toNat + 1)) := by
    exact_mod_cast hpow
  linarith

/-- **Accuracy Theorem for `gramEntryEval`:**
Approximates `childSum ε * conj (childSum η)` within `((1 / 2^m) / (16 * 2^s))^2 / 4`,
with denominator dividing `2^(2*m + 2*s + 12)` and norm `≤ 2^(2*s*(h+2)) + 1`. -/
theorem gramEntryEval_error {s : ℕ}
    {A : Matrix (Fin s) (Fin s) ℚ} (hA : (A.map (Rat.cast : ℚ → ℝ)).PosDef)
    (a : Fin s → ℚ) {C_sym : Matrix (Fin s) (Fin s) ℚ} (hCsym : ∀ i j, C_sym i j = C_sym j i)
    (b : Fin s → ℚ) (c : ℚ) (k : ℕ) (d : Fin s → ℤ) (m : ℕ) (ε η : Fin s → Bool) :
    ‖toComplex (gramEntryEval A (qInv A) (qDet A) (invNormExp A) a C_sym b c k d m ε η) -
      childSum (matQuad ((levelQuadMat A k).map (Rat.cast : ℚ → ℝ)))
        (fun i => (levelShift a k d i : ℝ)) (levelPhase C_sym b c k d) ε *
      conj (childSum (matQuad ((levelQuadMat A k).map (Rat.cast : ℚ → ℝ)))
        (fun i => (levelShift a k d i : ℝ)) (levelPhase C_sym b c k d) η)‖ ≤
      ((1 / (2 : ℝ) ^ m) / (16 * (2 : ℝ) ^ s)) ^ 2 / 4 := by
  set h := invNormExp A
  set scale : ℚ := ((2 * 4 ^ k : ℕ) : ℚ)
  set B_pois : Matrix (Fin s) (Fin s) ℚ := scale • A
  set B_pois_inv : Matrix (Fin s) (Fin s) ℚ := (1 / scale) • qInv A
  set det_B : ℚ := scale ^ s * qDet A
  set invDet_B : ℚ := 1 / det_B
  set e_inv : ℕ := Nat.clog 2 (⌈qAbs invDet_B⌉.toNat + 1)
  set e_det : ℕ := Nat.clog 2 (⌈qAbs det_B⌉.toNat + 1)
  set l_fac : ℕ := gramFacPrec s h m e_inv e_det
  set t_lp : ℕ := gramLPPrec s m e_inv
  set D_pois : Matrix (Fin s) (Fin s) ℚ := ((4 ^ (k + 1) : ℕ) : ℚ) • C_sym
  set aε := childShift a k d ε
  set aη := childShift a k d η
  set bε := childLinPhase C_sym b k d ε
  set bη := childLinPhase C_sym b k d η
  set cε := childConstPhase C_sym b c k d ε
  set cη := childConstPhase C_sym b c k d η
  set a' : Fin s → ℚ := fun i => aε i + aη i
  set b' : Fin s → ℚ := fun i => aε i - aη i
  set c' : ℚ := cε - cη
  let fρ (ρ : Fin s → Bool) : Fin s → ℚ := fun i => (bε i - bη i) / 2 + (if ρ i then 1 / 2 else 0)
  let gρ (ρ : Fin s → Bool) : Fin s → ℚ := fun i => (bε i + bη i) / 2 - (if ρ i then 1 / 2 else 0)
  set BR := B_pois.map (Rat.cast : ℚ → ℝ)
  have h24k_pos : 0 < 2 * 4 ^ k := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have hBR_eq : BR = ((2 * 4 ^ k : ℕ) : ℝ) • (A.map (Rat.cast : ℚ → ℝ)) := by
    ext i j; simp [BR, B_pois, scale]
  have hBR_pd : BR.PosDef := posDef_scale_pos hA h24k_pos
  have hBinv_eq : B_pois_inv.map (Rat.cast : ℚ → ℝ) = BR⁻¹ := scale_qInv_map_cast hA h24k_pos
  have hdet_cast : (det_B : ℝ) = BR.det := by
    rw [hBR_eq, Matrix.det_smul, Fintype.card_fin]
    have hA_det_cast : ((qDet A : ℚ) : ℝ) = (A.map (Rat.cast : ℚ → ℝ)).det := by
      rw [qDet_eq]
      simpa using (RingHom.map_det (Rat.castHom ℝ) A)
    simp only [det_B, scale, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, hA_det_cast]
  have hdet_pos : (0 : ℝ) < BR.det := hBR_pd.det_pos
  have hinvDet_nn : (0 : ℚ) ≤ invDet_B := by
    have hr : (0 : ℝ) < (invDet_B : ℝ) := by
      simp only [invDet_B, Rat.cast_div, Rat.cast_one, hdet_cast]; positivity
    exact_mod_cast hr.le
  have hinvDet_cast : (invDet_B : ℝ) = (BR.det)⁻¹ := by
    simp only [invDet_B, one_div, Rat.cast_inv, hdet_cast]
  have hsqrt_inv : Real.sqrt (invDet_B : ℝ) = (Real.sqrt BR.det)⁻¹ := by
    rw [hinvDet_cast, Real.sqrt_inv]
  -- Bounds on `α = (√(det BR))⁻¹`, `α̂`, `√(det BR)`, and `‖S‖`:
  have halpha_le : (Real.sqrt BR.det)⁻¹ ≤ (2 : ℝ) ^ e_inv := by
    have h1 : (invDet_B : ℝ) ≤ (2 : ℝ) ^ e_inv := by
      have habs := abs_le_two_pow_clog_qAbs invDet_B
      rw [abs_of_nonneg (by exact_mod_cast hinvDet_nn)] at habs
      exact habs
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ e_inv := by exact_mod_cast Nat.one_le_two_pow
    rw [← hsqrt_inv]
    calc Real.sqrt (invDet_B : ℝ)
        ≤ Real.sqrt ((2 : ℝ) ^ e_inv) := Real.sqrt_le_sqrt h1
      _ ≤ (2 : ℝ) ^ e_inv := by
          have : (Real.sqrt ((2 : ℝ) ^ e_inv)) ^ 2 ≤ ((2 : ℝ) ^ e_inv) ^ 2 := by
            rw [Real.sq_sqrt (by positivity)]; nlinarith
          nlinarith [Real.sqrt_nonneg ((2 : ℝ) ^ e_inv)]
  have hsqrtDet_le : Real.sqrt BR.det ≤ (2 : ℝ) ^ e_det := by
    have h1 : BR.det ≤ (2 : ℝ) ^ e_det := by
      have habs := abs_le_two_pow_clog_qAbs det_B
      rw [hdet_cast, abs_of_pos hdet_pos] at habs
      exact habs
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ e_det := by exact_mod_cast Nat.one_le_two_pow
    calc Real.sqrt BR.det
        ≤ Real.sqrt ((2 : ℝ) ^ e_det) := Real.sqrt_le_sqrt h1
      _ ≤ (2 : ℝ) ^ e_det := by
          have : (Real.sqrt ((2 : ℝ) ^ e_det)) ^ 2 ≤ ((2 : ℝ) ^ e_det) ^ 2 := by
            rw [Real.sq_sqrt (by positivity)]; nlinarith
          nlinarith [Real.sqrt_nonneg ((2 : ℝ) ^ e_det)]
  have hdom_BR : ∀ x : Fin s → ℝ, ((1 : ℝ) / (2 : ℝ) ^ h) * ∑ i, (x i) ^ 2 ≤ matQuad BR x := by
    intro x
    have h0 := posDef_dom_of_invNormExp hA x
    simp only [mul_zero, pow_zero] at h0
    have hscale : matQuad BR x = ((2 * 4 ^ k : ℕ) : ℝ) * matQuad (A.map (Rat.cast : ℚ → ℝ)) x := by
      unfold matQuad; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hBR_eq, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hscale]
    have hge1 : (1 : ℝ) ≤ ((2 * 4 ^ k : ℕ) : ℝ) := by
      have : 1 ≤ 2 * 4 ^ k := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
      exact_mod_cast this
    have hnn : 0 ≤ matQuad (A.map (Rat.cast : ℚ → ℝ)) x :=
      le_trans (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) h0
    nlinarith
  -- Per-`ρ` error bound: `≤ 1 / 2^(2*m + 2*s + 11)`
  set t_gram := 2 * m + 2 * s + 10
  have hterm_err (ρ : Fin s → Bool) :
      ‖toComplex (gramTermEval A (qInv A) (qDet A) h a C_sym b c k d m ε η ρ) -
        ((Real.sqrt BR.det : ℝ) : ℂ)⁻¹ *
          ee (((c' + ∑ i : Fin s, fρ ρ i * a' i : ℚ) : ℝ)) *
          linearPhaseSum (gramF D_pois) (gramG B_pois B_pois_inv)
            (gramC a' (gρ ρ)) (gramXi (fρ ρ) b')‖ ≤
        1 / (2 : ℝ) ^ (t_gram + 1) := by
    set alphaHat := approxSqrt invDet_B l_fac
    set phaseHat := approxEE (c' + ∑ i : Fin s, fρ ρ i * a' i) l_fac
    set lpHat := linearPhaseEval (gramF D_pois) (gramG B_pois B_pois_inv)
      (gramC a' (gρ ρ)) (gramXi (fρ ρ) b') t_lp
    set α : ℝ := (Real.sqrt BR.det)⁻¹
    set φ : ℂ := ee (((c' + ∑ i : Fin s, fρ ρ i * a' i : ℚ) : ℝ))
    set S : ℂ := linearPhaseSum (gramF D_pois) (gramG B_pois B_pois_inv)
      (gramC a' (gρ ρ)) (gramXi (fρ ρ) b')
    -- Bound `‖S‖ ≤ 2^(e_det + gramMassExp s h)` using `general_bilinear_poisson`!
    have hpois := general_bilinear_poisson hBR_pd
      (fun i => (a' i : ℝ)) (fun i => (b' i : ℝ)) (fun i => (fρ ρ i : ℝ))
      (fun i => (gρ ρ i : ℝ)) (fun i j => (D_pois i j : ℝ)) (c' : ℝ)
    have hS_norm : ‖S‖ ≤ (2 : ℝ) ^ (e_det + gramMassExp s h) := by
      have hlhs_norm : ‖∑' p : (Fin s → ℤ) × (Fin s → ℤ),
          wave (matQuad BR (coords p.1 - fun i => (a' i : ℝ)) +
                matQuad BR (coords p.2 - fun i => (b' i : ℝ)))
               ((c' : ℝ) + dot (fun i => (fρ ρ i : ℝ)) (coords p.1) +
                dot (frequency (fun i j => (D_pois i j : ℝ)) (fun i => (gρ ρ i : ℝ)) p.1) (coords p.2))‖ ≤
          (2 : ℝ) ^ gramMassExp s h := by
        have hμ : (0 : ℝ) < (1 : ℝ) / (2 : ℝ) ^ h := by positivity
        have h1 := tsum_gaussian_norm_le hμ (matQuad BR) (fun i => (a' i : ℝ)) hdom_BR
        have h2 := tsum_gaussian_norm_le hμ (matQuad BR) (fun i => (b' i : ℝ)) hdom_BR
        let g1 (u : Fin s → ℤ) : ℝ := Real.exp (-Real.pi * matQuad BR (coords u - fun i => (a' i : ℝ)))
        let g2 (v : Fin s → ℤ) : ℝ := Real.exp (-Real.pi * matQuad BR (coords v - fun i => (b' i : ℝ)))
        have hprod_sum : Summable (fun p : (Fin s → ℤ) × (Fin s → ℤ) => g1 p.1 * g2 p.2) :=
          h1.1.mul_of_nonneg h2.1 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
        have hnorm_eq : ∀ p : (Fin s → ℤ) × (Fin s → ℤ),
            ‖wave (matQuad BR (coords p.1 - fun i => (a' i : ℝ)) +
                   matQuad BR (coords p.2 - fun i => (b' i : ℝ)))
                  ((c' : ℝ) + dot (fun i => (fρ ρ i : ℝ)) (coords p.1) +
                   dot (frequency (fun i j => (D_pois i j : ℝ)) (fun i => (gρ ρ i : ℝ)) p.1) (coords p.2))‖ =
              g1 p.1 * g2 p.2 := fun p => by
          rw [norm_wave, mass_add]; rfl
        have hnorm_sum : Summable (fun p : (Fin s → ℤ) × (Fin s → ℤ) =>
            ‖wave (matQuad BR (coords p.1 - fun i => (a' i : ℝ)) +
                   matQuad BR (coords p.2 - fun i => (b' i : ℝ)))
                  ((c' : ℝ) + dot (fun i => (fρ ρ i : ℝ)) (coords p.1) +
                   dot (frequency (fun i j => (D_pois i j : ℝ)) (fun i => (gρ ρ i : ℝ)) p.1) (coords p.2))‖) :=
          hprod_sum.congr fun p => (hnorm_eq p).symm
        have h1norm : Summable (fun u => ‖g1 u‖) :=
          h1.1.congr fun u => by
            dsimp only [g1]; rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; rfl
        have h2norm : Summable (fun v => ‖g2 v‖) :=
          h2.1.congr fun v => by
            dsimp only [g2]; rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; rfl
        calc ‖∑' p, _‖
            ≤ ∑' p, ‖wave _ _‖ := norm_tsum_le_tsum_norm hnorm_sum
          _ = ∑' p : (Fin s → ℤ) × (Fin s → ℤ), g1 p.1 * g2 p.2 := tsum_congr hnorm_eq
          _ = (∑' u, g1 u) * (∑' v, g2 v) := (tsum_mul_tsum_of_summable_norm h1norm h2norm).symm
          _ ≤ (2 + 1 / Real.sqrt (1 / (2 : ℝ) ^ h)) ^ s * (2 + 1 / Real.sqrt (1 / (2 : ℝ) ^ h)) ^ s :=
              mul_le_mul h1.2 h2.2 (tsum_nonneg fun _ => (Real.exp_pos _).le) (by positivity)
          _ = (2 + 1 / Real.sqrt (1 / (2 : ℝ) ^ h)) ^ (2 * s) := by
              rw [← pow_add, show s + s = 2 * s by omega]
          _ ≤ ((2 : ℝ) ^ (h + 2)) ^ (2 * s) := by
              apply pow_le_pow_left₀ (by positivity)
              have hsq : 1 / Real.sqrt (1 / (2 : ℝ) ^ h) = Real.sqrt ((2 : ℝ) ^ h) := by
                rw [one_div, one_div, Real.sqrt_inv, inv_inv]
              rw [hsq]
              have hle : Real.sqrt ((2 : ℝ) ^ h) ≤ (2 : ℝ) ^ h := by
                have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ h := by exact_mod_cast Nat.one_le_two_pow
                have : (Real.sqrt ((2 : ℝ) ^ h)) ^ 2 ≤ ((2 : ℝ) ^ h) ^ 2 := by
                  rw [Real.sq_sqrt (by positivity)]; nlinarith
                nlinarith [Real.sqrt_nonneg ((2 : ℝ) ^ h)]
              have h2h : (2 : ℝ) ^ (h + 2) = 4 * (2 : ℝ) ^ h := by rw [pow_add]; ring
              have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ h := by exact_mod_cast Nat.one_le_two_pow
              linarith
          _ = (2 : ℝ) ^ gramMassExp s h := by
              rw [← pow_mul, gramMassExp]; congr 1; ring
      have hp_eq := hpois.2.2
      rw [← linearPhaseSum_gram_eq B_pois B_pois_inv D_pois a' b' (fρ ρ) (gρ ρ) hBinv_eq] at hp_eq
      have hnorm_rhs : ‖∑' p : (Fin s → ℤ) × (Fin s → ℤ),
          wave (matQuad BR (coords p.1 - fun i => (a' i : ℝ)) +
                matQuad BR (coords p.2 - fun i => (b' i : ℝ)))
               ((c' : ℝ) + dot (fun i => (fρ ρ i : ℝ)) (coords p.1) +
                dot (frequency (fun i j => (D_pois i j : ℝ)) (fun i => (gρ ρ i : ℝ)) p.1) (coords p.2))‖ =
          (Real.sqrt BR.det)⁻¹ * ‖S‖ := by
        rw [hp_eq, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.sqrt_pos.mpr hdet_pos), norm_wave, mass_zero, mul_one]
      rw [hnorm_rhs] at hlhs_norm
      have hS_eq : ‖S‖ = Real.sqrt BR.det * ((Real.sqrt BR.det)⁻¹ * ‖S‖) := by
        rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hdet_pos).ne', one_mul]
      rw [hS_eq, pow_add]
      exact mul_le_mul hsqrtDet_le hlhs_norm (by positivity) (by positivity)
    -- Approximate component error bounds:
    have ha_err : |(alphaHat : ℝ) - α| ≤ 1 / (2 : ℝ) ^ l_fac := by
      rw [show α = Real.sqrt (invDet_B : ℝ) from hsqrt_inv.symm]
      exact approxSqrt_error hinvDet_nn l_fac
    have ha_nn : (0 : ℝ) ≤ (alphaHat : ℝ) := by exact_mod_cast approxSqrt_nonneg invDet_B l_fac
    have ha_le : (alphaHat : ℝ) ≤ (2 : ℝ) ^ (e_inv + 1) := by
      have h1 : (alphaHat : ℝ) - α ≤ 1 := (le_abs_self _).trans (ha_err.trans (by
        rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_two_pow))
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ e_inv := by exact_mod_cast Nat.one_le_two_pow
      rw [pow_succ]; linarith
    have hp_err : ‖toComplex phaseHat - φ‖ ≤ 1 / (2 : ℝ) ^ l_fac :=
      approxEE_error _ l_fac
    have hp_norm : ‖toComplex phaseHat‖ ≤ 2 := approxEE_norm_le _ l_fac
    have hlp_err : ‖toComplex lpHat - S‖ < 1 / (2 : ℝ) ^ t_lp := by
      have hF_det : (gramF D_pois).det ≠ 0 := by rw [gramF_det_one]; exact one_ne_zero
      have hG_pd := gramG_posDef hBR_pd hBinv_eq
      exact linearPhaseEval_correct hF_det hG_pd (gramC a' (gρ ρ)) (gramXi (fρ ρ) b') t_lp
    -- Combine via 3-term triangle inequality!
    have hLHS_eq : toComplex (gramTermEval A (qInv A) (qDet A) h a C_sym b c k d m ε η ρ) =
        ((alphaHat : ℝ) : ℂ) * toComplex phaseHat * toComplex lpHat := by
      change toComplex (cScale alphaHat (cMul phaseHat lpHat)) = _
      rw [toComplex_cScale, toComplex_cMul, mul_assoc]
      push_cast; rfl
    rw [hLHS_eq]
    have hdecomp : ((alphaHat : ℝ) : ℂ) * toComplex phaseHat * toComplex lpHat -
        ((α : ℝ) : ℂ) * φ * S =
        (((alphaHat : ℝ) - α : ℝ) : ℂ) * φ * S +
        ((alphaHat : ℝ) : ℂ) * (toComplex phaseHat - φ) * S +
        ((alphaHat : ℝ) : ℂ) * toComplex phaseHat * (toComplex lpHat - S) := by
      push_cast; ring
    have hcast_alpha : ((Real.sqrt BR.det : ℝ) : ℂ)⁻¹ = ((α : ℝ) : ℂ) := by
      simp [α]
    rw [hcast_alpha, hdecomp]
    have hT1 : ‖(((alphaHat : ℝ) - α : ℝ) : ℂ) * φ * S‖ ≤ 1 / (2 : ℝ) ^ (t_gram + 4) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_ee, mul_one]
      calc |(alphaHat : ℝ) - α| * ‖S‖
          ≤ (1 / (2 : ℝ) ^ l_fac) * (2 : ℝ) ^ (e_det + gramMassExp s h) :=
            mul_le_mul ha_err hS_norm (norm_nonneg _) (by positivity)
        _ ≤ 1 / (2 : ℝ) ^ (t_gram + 4) := by
            have hl : l_fac = (t_gram + 4) + (e_det + gramMassExp s h) + e_inv := by
              dsimp only [l_fac, gramFacPrec, t_gram]; omega
            rw [hl, pow_add, pow_add]
            have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ e_inv := by exact_mod_cast Nat.one_le_two_pow
            have hp1 : (0 : ℝ) < (2 : ℝ) ^ (t_gram + 4) := by positivity
            have hp2 : (0 : ℝ) < (2 : ℝ) ^ (e_det + gramMassExp s h) := by positivity
            rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) hp1]
            nlinarith [mul_pos hp1 hp2]
    have hT2 : ‖((alphaHat : ℝ) : ℂ) * (toComplex phaseHat - φ) * S‖ ≤ 1 / (2 : ℝ) ^ (t_gram + 3) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha_nn]
      calc (alphaHat : ℝ) * ‖toComplex phaseHat - φ‖ * ‖S‖
          ≤ (2 : ℝ) ^ (e_inv + 1) * (1 / (2 : ℝ) ^ l_fac) * (2 : ℝ) ^ (e_det + gramMassExp s h) := by
            gcongr
        _ = 1 / (2 : ℝ) ^ (t_gram + 3) := by
            have hl : l_fac = (t_gram + 3) + (e_inv + 1) + (e_det + gramMassExp s h) := by
              dsimp only [l_fac, gramFacPrec, t_gram]; omega
            rw [hl, pow_add, pow_add]
            field_simp; ring
    have hT3 : ‖((alphaHat : ℝ) : ℂ) * toComplex phaseHat * (toComplex lpHat - S)‖ ≤
        1 / (2 : ℝ) ^ (t_gram + 3) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha_nn]
      calc (alphaHat : ℝ) * ‖toComplex phaseHat‖ * ‖toComplex lpHat - S‖
          ≤ (2 : ℝ) ^ (e_inv + 1) * 2 * (1 / (2 : ℝ) ^ t_lp) := by
            gcongr
        _ = 1 / (2 : ℝ) ^ (t_gram + 3) := by
            have ht : t_lp = (t_gram + 3) + (e_inv + 1) + 1 := by
              dsimp only [t_lp, gramLPPrec, t_gram]; omega
            rw [ht, pow_add, pow_add, pow_one]
            field_simp; ring
    have hsum_3 : 1 / (2 : ℝ) ^ (t_gram + 4) + 1 / (2 : ℝ) ^ (t_gram + 3) +
        1 / (2 : ℝ) ^ (t_gram + 3) ≤ 1 / (2 : ℝ) ^ (t_gram + 1) := by
      have hp : (0 : ℝ) < (2 : ℝ) ^ t_gram := by positivity
      rw [pow_add (2 : ℝ) t_gram 4, pow_add (2 : ℝ) t_gram 3, pow_add (2 : ℝ) t_gram 1]
      field_simp; norm_num
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      (by linarith)
  -- Combine via `childSum_mul_conj_eq_avg_poisson` + `average_error` + `dyadicRoundPair_error`!
  rw [childSum_mul_conj_eq_avg_poisson hA a hCsym b c k d ε η]
  set sumAll : ℚ × ℚ :=
    ∑ idx : Fin (2 ^ s), gramTermEval A (qInv A) (qDet A) h a C_sym b c k d m ε η (natToBits s idx.val)
  set avg := cDivReal sumAll ((2 ^ s : ℕ) : ℚ)
  have havg_toC : toComplex avg =
      (∑ ρ : Fin s → Bool, toComplex (gramTermEval A (qInv A) (qDet A) h a C_sym b c k d m ε η ρ)) /
        ((2 ^ s : ℕ) : ℂ) := by
    rw [show avg = cDivReal sumAll ((2 ^ s : ℕ) : ℚ) from rfl, toComplex_cDivReal]
    have hsumC : toComplex sumAll =
        ∑ idx : Fin (2 ^ s), toComplex (gramTermEval A (qInv A) (qDet A) h a C_sym b c k d m ε η (natToBits s idx.val)) := by
      apply Complex.ext <;> simp [toComplex, sumAll, Prod.fst_sum, Prod.snd_sum]
    rw [hsumC]
    have hcast2 : (((2 ^ s : ℕ) : ℚ) : ℂ) = ((2 ^ s : ℕ) : ℂ) := by push_cast; rfl
    rw [hcast2]
    congr 1
    exact Fintype.sum_equiv (bitsEquivFin s).symm _ _ fun idx => rfl
  have havg_err : ‖toComplex avg -
      (∑ ρ : Fin s → Bool,
        ((Real.sqrt BR.det : ℝ) : ℂ)⁻¹ *
        ee (((c' + ∑ i : Fin s, fρ ρ i * a' i : ℚ) : ℝ)) *
        linearPhaseSum (gramF D_pois) (gramG B_pois B_pois_inv) (gramC a' (gρ ρ)) (gramXi (fρ ρ) b')) /
        ((2 ^ s : ℕ) : ℂ)‖ ≤ 1 / (2 : ℝ) ^ (t_gram + 1) := by
    rw [havg_toC]
    have hcard : ((Finset.univ : Finset (Fin s → Bool)).card : ℂ) = ((2 ^ s : ℕ) : ℂ) := by
      simp
    rw [← hcard]
    exact ECIdentity.Gram.average_error Finset.univ_nonempty (fun ρ _ => hterm_err ρ)
  have hround_err : ‖toComplex (gramEntryEval A (qInv A) (qDet A) h a C_sym b c k d m ε η) -
      toComplex avg‖ ≤ 1 / (2 : ℝ) ^ (t_gram + 2) :=
    dyadicRoundPair_error avg (t_gram + 2)
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (toComplex (gramEntryEval A (qInv A) (qDet A) h a C_sym b c k d m ε η))
    (toComplex avg)
    ((∑ ρ : Fin s → Bool,
        ((Real.sqrt BR.det : ℝ) : ℂ)⁻¹ *
        ee (((c' + ∑ i : Fin s, fρ ρ i * a' i : ℚ) : ℝ)) *
        linearPhaseSum (gramF D_pois) (gramG B_pois B_pois_inv) (gramC a' (gρ ρ)) (gramXi (fρ ρ) b')) /
        ((2 ^ s : ℕ) : ℂ))
  have hbit := (ECIdentity.Gram.bit_allocation s m).2
  have ht_eq : 2 * (m + s + 4) + 2 = t_gram := by dsimp only [t_gram]; omega
  rw [hbit, ht_eq]
  have hcomb : 1 / (2 : ℝ) ^ (t_gram + 2) + 1 / (2 : ℝ) ^ (t_gram + 1) ≤
      1 / (2 : ℝ) ^ t_gram := by
    have hp : (0 : ℝ) < (2 : ℝ) ^ t_gram := by positivity
    rw [pow_add (2 : ℝ) t_gram 2, pow_add (2 : ℝ) t_gram 1]
    field_simp; norm_num
  linarith

theorem dyadicRoundPair_den_le (z : ℚ × ℚ) (p : ℕ) :
    (dyadicRoundPair z p).1.den ≤ 2 ^ (p + 1) ∧ (dyadicRoundPair z p).2.den ≤ 2 ^ (p + 1) :=
  ⟨dyadicRound_den_le z.1 (p + 1), dyadicRound_den_le z.2 (p + 1)⟩

theorem gramEntryEval_den_le {s : ℕ} (A Ainv : Matrix (Fin s) (Fin s) ℚ) (detA : ℚ) (h : ℕ)
    (a : Fin s → ℚ) (C_sym : Matrix (Fin s) (Fin s) ℚ) (b : Fin s → ℚ) (c : ℚ)
    (k : ℕ) (d : Fin s → ℤ) (m : ℕ) (ε η : Fin s → Bool) :
    (gramEntryEval A Ainv detA h a C_sym b c k d m ε η).1.den ≤ 2 ^ (2 * m + 2 * s + 13) ∧
    (gramEntryEval A Ainv detA h a C_sym b c k d m ε η).2.den ≤ 2 ^ (2 * m + 2 * s + 13) := by
  rw [show 2 * m + 2 * s + 13 = (2 * m + 2 * s + 12) + 1 by omega]
  unfold gramEntryEval
  exact dyadicRoundPair_den_le _ (2 * m + 2 * s + 12)

theorem gramEntryEval_norm_le {s : ℕ}
    {A : Matrix (Fin s) (Fin s) ℚ} (hA : (A.map (Rat.cast : ℚ → ℝ)).PosDef)
    (a : Fin s → ℚ) {C_sym : Matrix (Fin s) (Fin s) ℚ} (hCsym : ∀ i j, C_sym i j = C_sym j i)
    (b : Fin s → ℚ) (c : ℚ) (k : ℕ) (d : Fin s → ℤ) (m : ℕ) (ε η : Fin s → Bool) :
    ‖toComplex (gramEntryEval A (qInv A) (qDet A) (invNormExp A) a C_sym b c k d m ε η)‖ ≤
      (2 : ℝ) ^ (2 * s * (invNormExp A + 2)) + 1 := by
  have herr := gramEntryEval_error hA a hCsym b c k d m ε η
  set h := invNormExp A
  set cE := childSum (matQuad ((levelQuadMat A k).map (Rat.cast : ℚ → ℝ)))
    (fun i => (levelShift a k d i : ℝ)) (levelPhase C_sym b c k d) ε
  set cH := childSum (matQuad ((levelQuadMat A k).map (Rat.cast : ℚ → ℝ)))
    (fun i => (levelShift a k d i : ℝ)) (levelPhase C_sym b c k d) η
  have hdom_child : ∀ y : Fin s → ℝ,
      ((1 : ℝ) / (2 : ℝ) ^ h) * ∑ i, (y i) ^ 2 ≤
        matQuad ((levelQuadMat A k).map (Rat.cast : ℚ → ℝ)) (fun i => 2 * y i) := by
    intro y
    have hc := child_dom_bound (levelQuadMat_dom hA k) y
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * (k + 1)) := by exact_mod_cast Nat.one_le_two_pow
    have hsum_nn : 0 ≤ ∑ i : Fin s, (y i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hle : ((1 : ℝ) / (2 : ℝ) ^ h) * ∑ i, (y i) ^ 2 ≤
        ((2 : ℝ) ^ (2 * (k + 1)) / (2 : ℝ) ^ h) * ∑ i, (y i) ^ 2 := by
      gcongr
    exact hle.trans hc
  have hμ : (0 : ℝ) < 1 / (2 : ℝ) ^ h := by positivity
  have hsq : 1 / Real.sqrt (1 / (2 : ℝ) ^ h) = Real.sqrt ((2 : ℝ) ^ h) := by
    rw [one_div, one_div, Real.sqrt_inv, inv_inv]
  have hbase_le : 2 + 1 / Real.sqrt (1 / (2 : ℝ) ^ h) ≤ (2 : ℝ) ^ (h + 2) := by
    rw [hsq]
    have hle : Real.sqrt ((2 : ℝ) ^ h) ≤ (2 : ℝ) ^ h := by
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ h := by exact_mod_cast Nat.one_le_two_pow
      have : (Real.sqrt ((2 : ℝ) ^ h)) ^ 2 ≤ ((2 : ℝ) ^ h) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]; nlinarith
      nlinarith [Real.sqrt_nonneg ((2 : ℝ) ^ h)]
    have h2h : (2 : ℝ) ^ (h + 2) = 4 * (2 : ℝ) ^ h := by rw [pow_add]; ring
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ h := by exact_mod_cast Nat.one_le_two_pow
    linarith
  have hcE_le : ‖cE‖ ≤ (2 : ℝ) ^ (s * (h + 2)) := by
    refine (norm_quadGaussSum_le hμ _ _ _ hdom_child).trans ?_
    rw [show (2 : ℝ) ^ (s * (h + 2)) = ((2 : ℝ) ^ (h + 2)) ^ s by rw [← pow_mul, mul_comm]]
    exact pow_le_pow_left₀ (by positivity) hbase_le s
  have hcH_le : ‖cH‖ ≤ (2 : ℝ) ^ (s * (h + 2)) := by
    refine (norm_quadGaussSum_le hμ _ _ _ hdom_child).trans ?_
    rw [show (2 : ℝ) ^ (s * (h + 2)) = ((2 : ℝ) ^ (h + 2)) ^ s by rw [← pow_mul, mul_comm]]
    exact pow_le_pow_left₀ (by positivity) hbase_le s
  have hprod_le : ‖cE * conj cH‖ ≤ (2 : ℝ) ^ (2 * s * (h + 2)) := by
    rw [norm_mul, Complex.norm_conj]
    calc ‖cE‖ * ‖cH‖ ≤ (2 : ℝ) ^ (s * (h + 2)) * (2 : ℝ) ^ (s * (h + 2)) :=
          mul_le_mul hcE_le hcH_le (norm_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (2 * s * (h + 2)) := by rw [← pow_add]; congr 1; ring
  have herr_le1 : ((1 / (2 : ℝ) ^ m) / (16 * (2 : ℝ) ^ s)) ^ 2 / 4 ≤ 1 := by
    rw [(ECIdentity.Gram.bit_allocation s m).2, div_le_one (by positivity)]
    exact_mod_cast Nat.one_le_two_pow
  have htri := norm_le_norm_sub_add
    (toComplex (gramEntryEval A (qInv A) (qDet A) h a C_sym b c k d m ε η)) (cE * conj cH)
  linarith

section GramPT
variable {I : Type} {X : I → Tree}

theorem P_gramF {s : I → ℕ} {D : ∀ i, Matrix (Fin (s i)) (Fin (s i)) ℚ}
    (hs : P X s) (hss : Small X s) (hD : P X D) :
    P X (fun i => gramF (D i)) := by
  have h2s := hs.nadd hs
  have hs2s := hss.add hss
  refine Program.fin_matrix h2s hs2s h2s hs2s ?_
  intro J Y σ hσ a b ha hb
  have hs' := hs.pull hσ
  have hD' := hD.pull hσ
  have haV := ha.finVal
  have hbV := hb.finVal
  have hltA := haV.nlt hs'
  have hltB := hbV.nlt hs'
  have heqAB := (haV.eq hbV).ite (P.const Y (1 : ℚ)) (P.const Y (0 : ℚ))
  have hbClamp : P Y (fun t => (⟨if (b t).val < s (σ t) then (b t).val else 0,
      by have := (b t).isLt; split_ifs <;> omega⟩ : Fin (s (σ t)))) :=
    P.finMk (hltB.ite hbV (P.const Y 0)) fun t => by have := (b t).isLt; split_ifs <;> omega
  have haSub : P Y (fun t => (⟨if (a t).val < s (σ t) then 0 else (a t).val - s (σ t),
      by have := (a t).isLt; split_ifs <;> omega⟩ : Fin (s (σ t)))) :=
    P.finMk (hltA.ite (P.const Y 0) (haV.nsub hs')) fun t => by have := (a t).isLt; split_ifs <;> omega
  have hnegD := (Program.fin_matrix_entry hD' hbClamp haSub).qneg
  have htop := hltB.ite heqAB (P.const Y (0 : ℚ))
  have hbot := hltB.ite hnegD heqAB
  refine (hltA.ite htop hbot).congr fun t => ?_
  simp only [gramF, Matrix.of_apply]
  by_cases hi : (a t).val < s (σ t) <;> by_cases hj : (b t).val < s (σ t) <;> simp [hi, hj]

theorem P_gramG {s : I → ℕ} {B Binv : ∀ i, Matrix (Fin (s i)) (Fin (s i)) ℚ}
    (hs : P X s) (hss : Small X s) (hB : P X B) (hBinv : P X Binv) :
    P X (fun i => gramG (B i) (Binv i)) := by
  have h2s := hs.nadd hs
  have hs2s := hss.add hss
  refine Program.fin_matrix h2s hs2s h2s hs2s ?_
  intro J Y σ hσ a b ha hb
  have hs' := hs.pull hσ
  have haV := ha.finVal
  have hbV := hb.finVal
  have hltA := haV.nlt hs'
  have hltB := hbV.nlt hs'
  have haTop : P Y (fun t => (⟨if (a t).val < s (σ t) then (a t).val else 0,
      by have := (a t).isLt; split_ifs <;> omega⟩ : Fin (s (σ t)))) :=
    P.finMk (hltA.ite haV (P.const Y 0)) fun t => by have := (a t).isLt; split_ifs <;> omega
  have hbTop : P Y (fun t => (⟨if (b t).val < s (σ t) then (b t).val else 0,
      by have := (b t).isLt; split_ifs <;> omega⟩ : Fin (s (σ t)))) :=
    P.finMk (hltB.ite hbV (P.const Y 0)) fun t => by have := (b t).isLt; split_ifs <;> omega
  have haBot : P Y (fun t => (⟨if (a t).val < s (σ t) then 0 else (a t).val - s (σ t),
      by have := (a t).isLt; split_ifs <;> omega⟩ : Fin (s (σ t)))) :=
    P.finMk (hltA.ite (P.const Y 0) (haV.nsub hs')) fun t => by have := (a t).isLt; split_ifs <;> omega
  have hbBot : P Y (fun t => (⟨if (b t).val < s (σ t) then 0 else (b t).val - s (σ t),
      by have := (b t).isLt; split_ifs <;> omega⟩ : Fin (s (σ t)))) :=
    P.finMk (hltB.ite (P.const Y 0) (hbV.nsub hs')) fun t => by have := (b t).isLt; split_ifs <;> omega
  have htop := hltB.ite (Program.fin_matrix_entry (hB.pull hσ) haTop hbTop) (P.const Y (0 : ℚ))
  have hbot := hltB.ite (P.const Y (0 : ℚ)) (Program.fin_matrix_entry (hBinv.pull hσ) haBot hbBot)
  refine (hltA.ite htop hbot).congr fun t => ?_
  simp only [gramG, Matrix.of_apply]
  by_cases hi : (a t).val < s (σ t) <;> by_cases hj : (b t).val < s (σ t) <;> simp [hi, hj]

theorem P_gramC {s : I → ℕ} {a' g : ∀ i, Fin (s i) → ℚ}
    (hs : P X s) (hss : Small X s) (ha' : P X a') (hg : P X g) :
    P X (fun i => gramC (a' i) (g i)) := by
  have h2s := hs.nadd hs
  have hs2s := hss.add hss
  refine Program.fin_vec h2s hs2s ?_
  intro J Y σ hσ idx hidx
  have hs' := hs.pull hσ
  have hiV := hidx.finVal
  have hlt := hiV.nlt hs'
  have hiTop : P Y (fun t => (⟨if (idx t).val < s (σ t) then (idx t).val else 0,
      by have := (idx t).isLt; split_ifs <;> omega⟩ : Fin (s (σ t)))) :=
    P.finMk (hlt.ite hiV (P.const Y 0)) fun t => by have := (idx t).isLt; split_ifs <;> omega
  have hiBot : P Y (fun t => (⟨if (idx t).val < s (σ t) then 0 else (idx t).val - s (σ t),
      by have := (idx t).isLt; split_ifs <;> omega⟩ : Fin (s (σ t)))) :=
    P.finMk (hlt.ite (P.const Y 0) (hiV.nsub hs')) fun t => by have := (idx t).isLt; split_ifs <;> omega
  refine (hlt.ite (Program.fin_entry (ha'.pull hσ) hiTop).qneg
    (Program.fin_entry (hg.pull hσ) hiBot).qneg).congr fun t => ?_
  simp only [gramC]
  by_cases h : (idx t).val < s (σ t) <;> simp [h]

theorem P_gramXi {s : I → ℕ} {f b' : ∀ i, Fin (s i) → ℚ}
    (hs : P X s) (hss : Small X s) (hf : P X f) (hb' : P X b') :
    P X (fun i => gramXi (f i) (b' i)) := by
  have h2s := hs.nadd hs
  have hs2s := hss.add hss
  refine Program.fin_vec h2s hs2s ?_
  intro J Y σ hσ idx hidx
  have hs' := hs.pull hσ
  have hiV := hidx.finVal
  have hlt := hiV.nlt hs'
  have hiTop : P Y (fun t => (⟨if (idx t).val < s (σ t) then (idx t).val else 0,
      by have := (idx t).isLt; split_ifs <;> omega⟩ : Fin (s (σ t)))) :=
    P.finMk (hlt.ite hiV (P.const Y 0)) fun t => by have := (idx t).isLt; split_ifs <;> omega
  have hiBot : P Y (fun t => (⟨if (idx t).val < s (σ t) then 0 else (idx t).val - s (σ t),
      by have := (idx t).isLt; split_ifs <;> omega⟩ : Fin (s (σ t)))) :=
    P.finMk (hlt.ite (P.const Y 0) (hiV.nsub hs')) fun t => by have := (idx t).isLt; split_ifs <;> omega
  refine (hlt.ite (Program.fin_entry (hf.pull hσ) hiTop)
    (Program.fin_entry (hb'.pull hσ) hiBot).qneg).congr fun t => ?_
  simp only [gramXi]
  by_cases h : (idx t).val < s (σ t) <;> simp [h]

theorem P_childShift {s : I → ℕ} {a : ∀ i, Fin (s i) → ℚ} {k : I → ℕ}
    {d : ∀ i, Fin (s i) → ℤ} {ε : ∀ i, Fin (s i) → Bool}
    (hs : P X s) (hss : Small X s) (ha : P X a) (hk : P X k) (hsk : Small X k)
    (hd : P X d) (hε : P X ε) :
    P X (fun i => childShift (a i) (k i) (d i) (ε i)) := by
  have ha_k := P_levelShift hs hss ha hk hsk hd
  refine Program.fin_vec hs hss ?_
  intro J Y σ hσ idx hidx
  have he := (Program.fin_entry (hε.pull hσ) hidx).bite (P.const Y (1 : ℚ)) (P.const Y (0 : ℚ))
  exact ((Program.fin_entry (ha_k.pull hσ) hidx).qsub he).qdiv (P.const Y (2 : ℚ))

theorem P_childLinPhase {s : I → ℕ}
    {C_sym : ∀ i, Matrix (Fin (s i)) (Fin (s i)) ℚ}
    {b : ∀ i, Fin (s i) → ℚ} {k : I → ℕ}
    {d : ∀ i, Fin (s i) → ℤ} {ε : ∀ i, Fin (s i) → Bool}
    (hs : P X s) (hss : Small X s) (hC : P X C_sym) (hb : P X b)
    (hk : P X k) (hsk : Small X k) (hd : P X d) (hε : P X ε) :
    P X (fun i => childLinPhase (C_sym i) (b i) (k i) (d i) (ε i)) := by
  have h4k : P X (fun i => ((4 ^ (k i) : ℕ) : ℚ)) := ((P.const X 4).npow hk hsk).qnat
  have h2k : P X (fun i => ((2 ^ (k i) : ℕ) : ℚ)) := ((P.const X 2).npow hk hsk).qnat
  have h2k1 : P X (fun i => ((2 ^ (k i + 1) : ℕ) : ℚ)) := ((P.const X 2).npow hk.succ hsk.succ).qnat
  refine Program.fin_vec hs hss ?_
  intro J Y σ hσ idx hidx
  have hCsumE : P Y (fun t => ∑ j : Fin (s (σ t)),
      (((4 ^ (k (σ t)) : ℕ) : ℚ) * C_sym (σ t) (idx t) j) * (if ε (σ t) j then (1 : ℚ) else 0)) := by
    refine (hs.pull hσ).qsumFin (hss.pull hσ) ?_
    intro K Z τ hτ j hj
    have h4' := h4k.pull (hσ.trans hτ)
    have hCij := Program.fin_matrix_entry (hC.pull (hσ.trans hτ)) (hidx.pull hτ) hj
    have hej := (Program.fin_entry (hε.pull (hσ.trans hτ)) hj).bite (P.const Z (1 : ℚ)) (P.const Z (0 : ℚ))
    exact (h4'.qmul hCij).qmul hej
  have hCsumD : P Y (fun t => ∑ j : Fin (s (σ t)), C_sym (σ t) (idx t) j * (d (σ t) j : ℚ)) := by
    refine (hs.pull hσ).qsumFin (hss.pull hσ) ?_
    intro K Z τ hτ j hj
    exact (Program.fin_matrix_entry (hC.pull (hσ.trans hτ)) (hidx.pull hτ) hj).qmul
      (Program.fin_entry (hd.pull (hσ.trans hτ)) hj).qint
  have hbk := ((h2k1.pull hσ).qmul hCsumD).qadd ((h2k.pull hσ).qmul (Program.fin_entry (hb.pull hσ) hidx))
  exact ((P.const Y (4 : ℚ)).qmul hCsumE).qadd ((P.const Y (2 : ℚ)).qmul hbk)

theorem P_childConstPhase {s : I → ℕ}
    {C_sym : ∀ i, Matrix (Fin (s i)) (Fin (s i)) ℚ}
    {b : ∀ i, Fin (s i) → ℚ} {c : I → ℚ} {k : I → ℕ}
    {d : ∀ i, Fin (s i) → ℤ} {ε : ∀ i, Fin (s i) → Bool}
    (hs : P X s) (hss : Small X s) (hC : P X C_sym) (hb : P X b) (hc : P X c)
    (hk : P X k) (hsk : Small X k) (hd : P X d) (hε : P X ε) :
    P X (fun i => childConstPhase (C_sym i) (b i) (c i) (k i) (d i) (ε i)) := by
  have h4k : P X (fun i => ((4 ^ (k i) : ℕ) : ℚ)) := ((P.const X 4).npow hk hsk).qnat
  have h2k : P X (fun i => ((2 ^ (k i) : ℕ) : ℚ)) := ((P.const X 2).npow hk hsk).qnat
  have h2k1 : P X (fun i => ((2 ^ (k i + 1) : ℕ) : ℚ)) := ((P.const X 2).npow hk.succ hsk.succ).qnat
  have hck := P_quadPhaseQ hs hss hC hb hc hd
  have hquad : P X (fun i => ∑ u : Fin (s i), ∑ v : Fin (s i),
      (if ε i u then (1 : ℚ) else 0) * (((4 ^ (k i) : ℕ) : ℚ) * C_sym i u v) *
        (if ε i v then 1 else 0)) := by
    refine hs.qsumFin hss ?_
    intro J Y σ hσ u hu
    refine (hs.pull hσ).qsumFin (hss.pull hσ) ?_
    intro K Z τ hτ v hv
    have heu := (Program.fin_entry (hε.pull (hσ.trans hτ)) (hu.pull hτ)).bite
      (P.const Z (1 : ℚ)) (P.const Z (0 : ℚ))
    have hev := (Program.fin_entry (hε.pull (hσ.trans hτ)) hv).bite
      (P.const Z (1 : ℚ)) (P.const Z (0 : ℚ))
    have hCuv := (h4k.pull (hσ.trans hτ)).qmul
      (Program.fin_matrix_entry (hC.pull (hσ.trans hτ)) (hu.pull hτ) hv)
    exact (heu.qmul hCuv).qmul hev
  have hlin : P X (fun i => ∑ u : Fin (s i),
      (((2 ^ (k i + 1) : ℕ) : ℚ) * (∑ j : Fin (s i), C_sym i u j * (d i j : ℚ)) +
        ((2 ^ (k i) : ℕ) : ℚ) * b i u) * (if ε i u then (1 : ℚ) else 0)) := by
    refine hs.qsumFin hss ?_
    intro J Y σ hσ u hu
    have hCsumD : P Y (fun t => ∑ j : Fin (s (σ t)), C_sym (σ t) (u t) j * (d (σ t) j : ℚ)) := by
      refine (hs.pull hσ).qsumFin (hss.pull hσ) ?_
      intro K Z τ hτ j hj
      exact (Program.fin_matrix_entry (hC.pull (hσ.trans hτ)) (hu.pull hτ) hj).qmul
        (Program.fin_entry (hd.pull (hσ.trans hτ)) hj).qint
    have hbk := ((h2k1.pull hσ).qmul hCsumD).qadd ((h2k.pull hσ).qmul (Program.fin_entry (hb.pull hσ) hu))
    have heu := (Program.fin_entry (hε.pull hσ) hu).bite (P.const Y (1 : ℚ)) (P.const Y (0 : ℚ))
    exact hbk.qmul heu
  exact (hquad.qadd hlin).qadd hck

theorem P_gramTermEval {s : I → ℕ}
    {A : ∀ i, Matrix (Fin (s i)) (Fin (s i)) ℚ}
    {a : ∀ i, Fin (s i) → ℚ}
    {C_sym : ∀ i, Matrix (Fin (s i)) (Fin (s i)) ℚ}
    {b : ∀ i, Fin (s i) → ℚ} {c : I → ℚ}
    {k : I → ℕ} {d : ∀ i, Fin (s i) → ℤ} {m : I → ℕ}
    {ε η ρ : ∀ i, Fin (s i) → Bool}
    (hs : P X s) (hs4 : Small X (fun i => 2 ^ (4 * s i)))
    (hA : P X A) (hApd : ∀ i, ((A i).map (Rat.cast : ℚ → ℝ)).PosDef)
    (ha : P X a) (hC : P X C_sym) (hb : P X b) (hc : P X c)
    (hk : P X k) (hsk : Small X k) (hd : P X d) (hm : P X m) (hsm : Small X m)
    (hε : P X ε) (hη : P X η) (hρ : P X ρ) :
    P X (fun i => gramTermEval (A i) (qInv (A i)) (qDet (A i)) (invNormExp (A i))
      (a i) (C_sym i) (b i) (c i) (k i) (d i) (m i) (ε i) (η i) (ρ i)) := by
  have hss : Small X s := hs4.mono fun i =>
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hAinv := P_qInv hs hss hA
  have hdetA := P_qDet hs hss hA
  have hh := P_invNormExp hs hss hA
  have hsh := small_invNormExp hs hss hA
  have hscaleN : P X (fun i => 2 * 4 ^ (k i)) := (P.const X 2).nmul ((P.const X 4).npow hk hsk)
  have hscale : P X (fun i => ((2 * 4 ^ (k i) : ℕ) : ℚ)) := hscaleN.qnat
  have hBpois : P X (fun i => ((2 * 4 ^ (k i) : ℕ) : ℚ) • A i) := by
    refine Program.fin_matrix hs hss hs hss ?_
    intro J Y σ hσ u v hu hv
    exact (hscale.pull hσ).qmul (Program.fin_matrix_entry (hA.pull hσ) hu hv)
  have hBpoisInv : P X (fun i => (1 / ((2 * 4 ^ (k i) : ℕ) : ℚ)) • qInv (A i)) := by
    refine Program.fin_matrix hs hss hs hss ?_
    intro J Y σ hσ u v hu hv
    exact ((P.const Y (1 : ℚ)).qdiv (hscale.pull hσ)).qmul (Program.fin_matrix_entry (hAinv.pull hσ) hu hv)
  have hdetB : P X (fun i => ((2 * 4 ^ (k i) : ℕ) : ℚ) ^ (s i) * qDet (A i)) :=
    ((hscaleN.npow hs hss).qnat.congr fun i => by push_cast; rfl).qmul hdetA
  have hinvDetB : P X (fun i => 1 / (((2 * 4 ^ (k i) : ℕ) : ℚ) ^ (s i) * qDet (A i))) :=
    (P.const X (1 : ℚ)).qdiv hdetB
  have he_inv : P X (fun i => Nat.clog 2 (⌈qAbs (1 / (((2 * 4 ^ (k i) : ℕ) : ℚ) ^ (s i) * qDet (A i)))⌉.toNat + 1)) :=
    ((P_qAbs hinvDetB).qceil.itoNat.succ).clog_two
  have hse_inv : Small X (fun i => Nat.clog 2 (⌈qAbs (1 / (((2 * 4 ^ (k i) : ℕ) : ℚ) ^ (s i) * qDet (A i)))⌉.toNat + 1)) :=
    ((P_qAbs hinvDetB).qceil.itoNat.succ).small_clog_two
  have he_det : P X (fun i => Nat.clog 2 (⌈qAbs (((2 * 4 ^ (k i) : ℕ) : ℚ) ^ (s i) * qDet (A i))⌉.toNat + 1)) :=
    ((P_qAbs hdetB).qceil.itoNat.succ).clog_two
  have hse_det : Small X (fun i => Nat.clog 2 (⌈qAbs (((2 * 4 ^ (k i) : ℕ) : ℚ) ^ (s i) * qDet (A i))⌉.toNat + 1)) :=
    ((P_qAbs hdetB).qceil.itoNat.succ).small_clog_two
  have ht_gram := (((P.const X 2).nmul hm).nadd ((P.const X 2).nmul hs)).nadd (P.const X 10)
  have hst_gram := (((Small.const X 2).mul hsm).add ((Small.const X 2).mul hss)).add (Small.const X 10)
  have hMexp : P X (fun i => gramMassExp (s i) (invNormExp (A i))) :=
    ((P.const X 2).nmul hs).nmul (hh.nadd (P.const X 2))
  have hsMexp : Small X (fun i => gramMassExp (s i) (invNormExp (A i))) :=
    ((Small.const X 2).mul hss).mul (hsh.add (Small.const X 2))
  have hl_fac := (((ht_gram.nadd he_inv).nadd he_det).nadd hMexp).nadd (P.const X 4)
  have hsl_fac := (((hst_gram.add hse_inv).add hse_det).add hsMexp).add (Small.const X 4)
  have ht_lp := (ht_gram.nadd he_inv).nadd (P.const X 5)
  have hst_lp := (hst_gram.add hse_inv).add (Small.const X 5)
  have h4k1 : P X (fun i => ((4 ^ (k i + 1) : ℕ) : ℚ)) := ((P.const X 4).npow hk.succ hsk.succ).qnat
  have hDpois : P X (fun i => ((4 ^ (k i + 1) : ℕ) : ℚ) • C_sym i) := by
    refine Program.fin_matrix hs hss hs hss ?_
    intro J Y σ hσ u v hu hv
    exact (h4k1.pull hσ).qmul (Program.fin_matrix_entry (hC.pull hσ) hu hv)
  have haε := P_childShift hs hss ha hk hsk hd hε
  have haη := P_childShift hs hss ha hk hsk hd hη
  have hbε := P_childLinPhase hs hss hC hb hk hsk hd hε
  have hbη := P_childLinPhase hs hss hC hb hk hsk hd hη
  have hcε := P_childConstPhase hs hss hC hb hc hk hsk hd hε
  have hcη := P_childConstPhase hs hss hC hb hc hk hsk hd hη
  have ha' : P X (fun i => fun idx : Fin (s i) => childShift (a i) (k i) (d i) (ε i) idx +
      childShift (a i) (k i) (d i) (η i) idx) :=
    Program.fin_vec hs hss fun {_ _ _} hσ {_} idx =>
      (Program.fin_entry (haε.pull hσ) idx).qadd (Program.fin_entry (haη.pull hσ) idx)
  have hb' : P X (fun i => fun idx : Fin (s i) => childShift (a i) (k i) (d i) (ε i) idx -
      childShift (a i) (k i) (d i) (η i) idx) :=
    Program.fin_vec hs hss fun {_ _ _} hσ {_} idx =>
      (Program.fin_entry (haε.pull hσ) idx).qsub (Program.fin_entry (haη.pull hσ) idx)
  have hc' := hcε.qsub hcη
  have hfρ : P X (fun i => fun idx : Fin (s i) =>
      (childLinPhase (C_sym i) (b i) (k i) (d i) (ε i) idx -
        childLinPhase (C_sym i) (b i) (k i) (d i) (η i) idx) / 2 +
      (if ρ i idx then (1 : ℚ) / 2 else 0)) :=
    Program.fin_vec hs hss fun {_ _ _} hσ {_} idx =>
      (((Program.fin_entry (hbε.pull hσ) idx).qsub (Program.fin_entry (hbη.pull hσ) idx)).qdiv
        (P.const _ (2 : ℚ))).qadd
      ((Program.fin_entry (hρ.pull hσ) idx).bite (P.const _ ((1 : ℚ) / 2)) (P.const _ (0 : ℚ)))
  have hgρ : P X (fun i => fun idx : Fin (s i) =>
      (childLinPhase (C_sym i) (b i) (k i) (d i) (ε i) idx +
        childLinPhase (C_sym i) (b i) (k i) (d i) (η i) idx) / 2 -
      (if ρ i idx then (1 : ℚ) / 2 else 0)) :=
    Program.fin_vec hs hss fun {_ _ _} hσ {_} idx =>
      (((Program.fin_entry (hbε.pull hσ) idx).qadd (Program.fin_entry (hbη.pull hσ) idx)).qdiv
        (P.const _ (2 : ℚ))).qsub
      ((Program.fin_entry (hρ.pull hσ) idx).bite (P.const _ ((1 : ℚ) / 2)) (P.const _ (0 : ℚ)))
  have halpha := P_approxSqrt hinvDetB hl_fac hsl_fac
  have hdot : P X (fun i => ∑ idx : Fin (s i),
      ((childLinPhase (C_sym i) (b i) (k i) (d i) (ε i) idx -
        childLinPhase (C_sym i) (b i) (k i) (d i) (η i) idx) / 2 +
        (if ρ i idx then (1 : ℚ) / 2 else 0)) *
      (childShift (a i) (k i) (d i) (ε i) idx + childShift (a i) (k i) (d i) (η i) idx)) := by
    refine hs.qsumFin hss ?_
    intro J Y σ hσ idx hidx
    exact (Program.fin_entry (hfρ.pull hσ) hidx).qmul (Program.fin_entry (ha'.pull hσ) hidx)
  have hphase := P_approxEE (hc'.qadd hdot) hl_fac hsl_fac
  have hF := P_gramF hs hss hDpois
  have hG := P_gramG hs hss hBpois hBpoisInv
  have hCvec := P_gramC hs hss ha' hgρ
  have hXivec := P_gramXi hs hss hfρ hb'
  have hs22s : Small X (fun i => 2 ^ (2 * (s i + s i))) :=
    hs4.mono fun i => le_of_eq (by congr 1; omega)
  have hLP := linearPhaseEval_P (hs.nadd hs) hs22s hF
    (fun i => by rw [gramF_det_one]; exact one_ne_zero)
    hG (fun i => by
      have h24k_pos : 0 < 2 * 4 ^ (k i) := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
      exact gramG_posDef (posDef_scale_pos (hApd i) h24k_pos) (scale_qInv_map_cast (hApd i) h24k_pos))
    hCvec hXivec ht_lp hst_lp
  exact P_cScale halpha (P_cMul hphase hLP)

theorem P_gramEntryEval {s : I → ℕ}
    {A : ∀ i, Matrix (Fin (s i)) (Fin (s i)) ℚ}
    {a : ∀ i, Fin (s i) → ℚ}
    {C_sym : ∀ i, Matrix (Fin (s i)) (Fin (s i)) ℚ}
    {b : ∀ i, Fin (s i) → ℚ} {c : I → ℚ}
    {k : I → ℕ} {d : ∀ i, Fin (s i) → ℤ} {m : I → ℕ}
    {ε η : ∀ i, Fin (s i) → Bool}
    (hs : P X s) (hs4 : Small X (fun i => 2 ^ (4 * s i)))
    (hA : P X A) (hApd : ∀ i, ((A i).map (Rat.cast : ℚ → ℝ)).PosDef)
    (ha : P X a) (hC : P X C_sym) (hb : P X b) (hc : P X c)
    (hk : P X k) (hsk : Small X k) (hd : P X d) (hm : P X m) (hsm : Small X m)
    (hε : P X ε) (hη : P X η) :
    P X (fun i => gramEntryEval (A i) (qInv (A i)) (qDet (A i)) (invNormExp (A i))
      (a i) (C_sym i) (b i) (c i) (k i) (d i) (m i) (ε i) (η i)) := by
  have hss : Small X s := hs4.mono fun i =>
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hs2s : Small X (fun i => 2 ^ (s i)) :=
    hs4.mono fun i => Nat.pow_le_pow_right (by decide) (by omega)
  have h2s : P X (fun i => 2 ^ (s i)) := (P.const X 2).npow hs hss
  have hsum : P X (fun i =>
      ∑ idx : Fin (2 ^ (s i)),
          gramTermEval (A i) (qInv (A i)) (qDet (A i)) (invNormExp (A i))
            (a i) (C_sym i) (b i) (c i) (k i) (d i) (m i) (ε i) (η i)
            (natToBits (s i) idx.val)) := by
    refine h2s.qpairSumFin hs2s ?_
    intro J Y σ hσ idx hidx
    have hρ := P_natToBits (hs.pull hσ) (hss.pull hσ) hidx.finVal
    exact P_gramTermEval (hs.pull hσ) (hs4.pull hσ) (hA.pull hσ) (fun t => hApd (σ t))
      (ha.pull hσ) (hC.pull hσ) (hb.pull hσ) (hc.pull hσ)
      (hk.pull hσ) (hsk.pull hσ) (hd.pull hσ) (hm.pull hσ) (hsm.pull hσ)
      (hε.pull hσ) (hη.pull hσ) hρ
  have havg := P_cDivReal hsum h2s.qnat
  have hprec := (((P.const X 2).nmul hm).nadd ((P.const X 2).nmul hs)).nadd (P.const X 12)
  have hsprec := (((Small.const X 2).mul hsm).add ((Small.const X 2).mul hss)).add (Small.const X 12)
  exact P_dyadicRoundPair havg hprec hsprec

end GramPT

end GramPoisson

end Sqrt12.GramEvalPT

#print axioms Sqrt12.GramEvalPT.levelBaseEval_error
#print axioms Sqrt12.GramEvalPT.gramEntryEval_error
#print axioms Sqrt12.GramEvalPT.P_levelBaseEval
#print axioms Sqrt12.GramEvalPT.P_gramEntryEval

