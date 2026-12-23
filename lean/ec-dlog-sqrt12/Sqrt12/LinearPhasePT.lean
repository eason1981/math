import Sqrt12.ApproxPT
import Sqrt12.VoronoiCVPPT
import Sqrt12.DampedFilter
import ECIdentity.Doubling
import Mathlib.Analysis.Matrix.PosDef

/-!
# Executable Linear-Phase Doubling Evaluator (`linearPhaseEval`) in `BinaryPT.P`

Implements Part 2 of the executable Appendix A solver:
Given rational nonsingular `F : Matrix (Fin r) (Fin r) ℚ`, rational SPD `G : Matrix (Fin r) (Fin r) ℚ`,
rational shift `c : Fin r → ℚ`, rational frequency `ξ : Fin r → ℚ`, and target precision `t : ℕ`:

1. Clears denominators `d₀`, `g₀`, `R_nat = g₀ * d₀^2`, forming exact integral metric `D`,
   integral basis `B_int`, half-basis `B_half`, and shift `h_int`.
2. Calls `VoronoiCVP.preprocessVoronoi D B_int` and `VoronoiCVP.allMinCosetReps` on all `2 * 2^r`
   half-translates `(cb, a)` to obtain exact minimal squared norms `d_{cb,a}` and tie sets.
3. Runs the `J` doubling levels of `ECIdentity.Doubling`, using `approxExpNegPi`, `approxSqrt`,
   `approxEE`, and `dyadicRound` / `dyadicRoundPair`.
4. Proves:
   - `linearPhaseEval_correct`: `‖toComplex (linearPhaseEval F G c ξ t) - linearPhaseSum F G c ξ‖ < 1 / 2^t`
   - `linearPhaseEval_P`: `BinaryPT.P X (fun i => linearPhaseEval ...)` when
     `Small X (fun i => 2 ^ (2 * r i))` and `Small X t`.
-/

namespace Sqrt12.LinearPhasePT

open Matrix Finset
open ECSolve.TraceCRT.BinaryPT ECSolve.Integral ECSolve.Integral.Program
open Sqrt12.ApproxPT Sqrt12.VoronoiCVP Sqrt12.VoronoiCVPPT Sqrt12.DampedFilter
open ECIdentity.Doubling

/-! ## Section 1: Bit-Vector ↔ `Fin (2^r)` Indexing in `BinaryPT.P` -/

section BitIndexing

/-- Convert a bit vector `a : Fin r → Bool` to its integer index in `Fin (2^r)`. -/
def bitsToNat {r : ℕ} (a : Fin r → Bool) : ℕ :=
  ∑ j : Fin r, if a j then 2 ^ j.val else 0

theorem bitsToNat_lt {r : ℕ} (a : Fin r → Bool) : bitsToNat a < 2 ^ r := by
  induction r with
  | zero => simp [bitsToNat]
  | succ r ih =>
    unfold bitsToNat
    rw [Fin.sum_univ_castSucc]
    have h1 := ih (fun j => a j.castSucc)
    have h2 : (if a (Fin.last r) then 2 ^ (Fin.last r).val else 0) ≤ 2 ^ r := by
      simp only [Fin.val_last]; split_ifs <;> omega
    rw [pow_succ]
    unfold bitsToNat at h1
    simp only [Fin.val_castSucc] at h1 ⊢
    omega

def bitsToFin {r : ℕ} (a : Fin r → Bool) : Fin (2 ^ r) :=
  ⟨bitsToNat a, bitsToNat_lt a⟩

/-- Convert an index `n : ℕ` to a bit vector `Fin r → Bool`. -/
def natToBits (r : ℕ) (n : ℕ) : Fin r → Bool :=
  fun j => n.testBit j.val

theorem testBit_bitsToNat {r : ℕ} (a : Fin r → Bool) (k : ℕ) :
    (bitsToNat a).testBit k = if h : k < r then a ⟨k, h⟩ else false := by
  induction r generalizing k with
  | zero => simp [bitsToNat]
  | succ r ih =>
    have hsplit : bitsToNat a =
        bitsToNat (fun j : Fin r => a j.castSucc) +
        (if a (Fin.last r) then 2 ^ r else 0) := by
      unfold bitsToNat
      rw [Fin.sum_univ_castSucc]
      simp [Fin.val_castSucc, Fin.val_last]
    rw [hsplit]
    set lo := bitsToNat (fun j : Fin r => a j.castSucc)
    have hlo : lo < 2 ^ r := bitsToNat_lt _
    by_cases hkr : k < r
    · have hk1 : k < r + 1 := by omega
      simp only [hk1, ↓reduceDIte]
      have hhi : (if a (Fin.last r) then 2 ^ r else 0) =
          (if a (Fin.last r) then 1 else 0) * 2 ^ r := by split_ifs <;> simp
      rw [hhi]
      have htb : (lo + (if a (Fin.last r) then 1 else 0) * 2 ^ r).testBit k = lo.testBit k := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : (lo + (if a (Fin.last r) then 1 else 0) * 2 ^ r) / 2 ^ k =
            lo / 2 ^ k + (if a (Fin.last r) then 1 else 0) * 2 ^ (r - k) := by
          have hpow : 2 ^ r = 2 ^ (r - k) * 2 ^ k := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          rw [hpow, ← mul_assoc, Nat.add_mul_div_right _ _ (by positivity)]
        rw [hdiv]
        have heven : 2 ∣ 2 ^ (r - k) := dvd_pow_self 2 (by omega)
        obtain ⟨m, hm⟩ := heven
        rw [hm]
        congr 1
        have : (if a (Fin.last r) then 1 else 0) * (2 * m) =
            2 * ((if a (Fin.last r) then 1 else 0) * m) := by ring
        rw [this, Nat.add_mul_mod_self_left]
      rw [htb, ih]
      simp [hkr]
    · by_cases hkeq : k = r
      · subst hkeq
        simp only [Nat.lt_succ_self, ↓reduceDIte]
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : (lo + (if a (Fin.last k) then 2 ^ k else 0)) / 2 ^ k =
            if a (Fin.last k) then 1 else 0 := by
          split_ifs with h
          · rw [show lo + 2 ^ k = lo + 1 * 2 ^ k by ring,
              Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo, zero_add]
          · rw [add_zero, Nat.div_eq_of_lt hlo]
        rw [hdiv]
        have hlast : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k := rfl
        rw [hlast]
        cases h : a (Fin.last k) <;> simp
      · have hgt : r < k := by omega
        have hnot : ¬ k < r + 1 := by omega
        simp only [hnot, ↓reduceDIte]
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hlt : lo + (if a (Fin.last r) then 2 ^ r else 0) < 2 ^ k := by
          have h1 : lo + (if a (Fin.last r) then 2 ^ r else 0) < 2 ^ (r + 1) := by
            rw [pow_succ]; split_ifs <;> omega
          exact h1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.div_eq_of_lt hlt]
        rfl

theorem natToBits_bitsToNat {r : ℕ} (a : Fin r → Bool) :
    natToBits r (bitsToNat a) = a := by
  ext j
  simp [natToBits, testBit_bitsToNat, j.isLt]

theorem bitsToNat_natToBits {r n : ℕ} (hn : n < 2 ^ r) :
    bitsToNat (natToBits r n) = n := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_bitsToNat]
  by_cases hk : k < r
  · simp [hk, natToBits]
  · simp only [hk, ↓reduceDIte]
    symm
    rw [Nat.testBit_eq_decide_div_mod_eq,
      Nat.div_eq_of_lt (hn.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
    rfl

def bitsEquivFin (r : ℕ) : (Fin r → Bool) ≃ Fin (2 ^ r) where
  toFun := bitsToFin
  invFun i := natToBits r i.val
  left_inv := natToBits_bitsToNat
  right_inv i := Fin.ext (bitsToNat_natToBits i.isLt)

theorem P_natToBits {I : Type} {X : I → Tree} {r n : I → ℕ}
    (hr : P X r) (hsr : Small X r) (hn : P X n) :
    P X (fun i => natToBits (r i) (n i)) := by
  refine Program.fin_vec hr hsr ?_
  intro J Y σ hσ j hj
  exact (hn.pull hσ).testBit hj.finVal

theorem P_bitsToFin {I : Type} {X : I → Tree} {r : I → ℕ} {a : ∀ i, Fin (r i) → Bool}
    (hr : P X r) (hsr : Small X r) (ha : P X a) :
    P X (fun i => bitsToFin (a i)) := by
  have hsum : P X (fun i => bitsToNat (a i)) := by
    have hlist : P X (fun i => List.ofFn (fun j : Fin (r i) => if a i j then 2 ^ j.val else 0)) := by
      refine hr.ofFn hsr ?_
      intro J Y σ hσ j hj
      have hb := Program.fin_entry (ha.pull hσ) hj
      have hsj : Small Y (fun t => (j t).val) := (hsr.pull hσ).mono fun t => (j t).isLt.le
      exact hb.bite ((P.const Y 2).npow hj.finVal hsj) (P.const Y 0)
    exact (ECSolve.Scalar.list_nsum hlist).congr fun i => List.sum_ofFn
  exact hsum.finMk fun i => bitsToNat_lt (a i)

end BitIndexing

/-! ## Section 2: Exact Denominator Clearing & Voronoi Bridge -/

section DenominatorClearing

/-- Common denominator `d₀` clearing `F / 2` and `c`. -/
def basisDenom {r : ℕ} (F : Matrix (Fin r) (Fin r) ℚ) (c : Fin r → ℚ) : ℕ :=
  2 * (∏ i : Fin r, ∏ j : Fin r, (F i j).den) * (∏ i : Fin r, (c i).den)

/-- Common denominator `g₀` clearing `G`. -/
def metricDenom {r : ℕ} (G : Matrix (Fin r) (Fin r) ℚ) : ℕ :=
  ∏ i : Fin r, ∏ j : Fin r, (G i j).den

theorem basisDenom_pos {r : ℕ} (F : Matrix (Fin r) (Fin r) ℚ) (c : Fin r → ℚ) :
    0 < basisDenom F c := by
  unfold basisDenom
  have h1 : 0 < ∏ i : Fin r, ∏ j : Fin r, (F i j).den :=
    Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Rat.den_pos _
  have h2 : 0 < ∏ i : Fin r, (c i).den := Finset.prod_pos fun _ _ => Rat.den_pos _
  positivity

theorem metricDenom_pos {r : ℕ} (G : Matrix (Fin r) (Fin r) ℚ) :
    0 < metricDenom G :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Rat.den_pos _

theorem two_mul_F_den_dvd_basisDenom {r : ℕ} (F : Matrix (Fin r) (Fin r) ℚ) (c : Fin r → ℚ)
    (i j : Fin r) : 2 * (F i j).den ∣ basisDenom F c := by
  unfold basisDenom
  have hd1 : (F i j).den ∣ ∏ b : Fin r, (F i b).den :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  have hd2 : (∏ b : Fin r, (F i b).den) ∣ ∏ a : Fin r, ∏ b : Fin r, (F a b).den :=
    Finset.dvd_prod_of_mem (fun a : Fin r => ∏ b : Fin r, (F a b).den) (Finset.mem_univ i)
  have hd := hd1.trans hd2
  exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left 2 hd) _

theorem c_den_dvd_basisDenom {r : ℕ} (F : Matrix (Fin r) (Fin r) ℚ) (c : Fin r → ℚ) (i : Fin r) :
    (c i).den ∣ basisDenom F c := by
  unfold basisDenom
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _

theorem G_den_dvd_metricDenom {r : ℕ} (G : Matrix (Fin r) (Fin r) ℚ) (i j : Fin r) :
    (G i j).den ∣ metricDenom G := by
  unfold metricDenom
  exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans
    (Finset.dvd_prod_of_mem (fun a : Fin r => ∏ b : Fin r, (G a b).den) (Finset.mem_univ i))

/-- Integral metric `D = g₀ • G`. -/
def intMetric {r : ℕ} (G : Matrix (Fin r) (Fin r) ℚ) : Matrix (Fin r) (Fin r) ℤ :=
  let g₀ := metricDenom G
  Matrix.of fun i j => (G i j).num * ((g₀ / (G i j).den : ℕ) : ℤ)

/-- Integral half-basis `B_half = (d₀ / 2) • F`. -/
def intHalfBasis {r : ℕ} (F : Matrix (Fin r) (Fin r) ℚ) (c : Fin r → ℚ) :
    Matrix (Fin r) (Fin r) ℤ :=
  let d₀ := basisDenom F c
  Matrix.of fun i j => (F i j).num * ((d₀ / (2 * (F i j).den) : ℕ) : ℤ)

/-- Integral full basis `B_int = d₀ • F = 2 • B_half`. -/
def intFullBasis {r : ℕ} (F : Matrix (Fin r) (Fin r) ℚ) (c : Fin r → ℚ) :
    Matrix (Fin r) (Fin r) ℤ :=
  (2 : ℤ) • intHalfBasis F c

/-- Integral shift `h_int = d₀ • c`. -/
def intShift {r : ℕ} (F : Matrix (Fin r) (Fin r) ℚ) (c : Fin r → ℚ) : Vec r :=
  let d₀ := basisDenom F c
  fun i => (c i).num * ((d₀ / (c i).den : ℕ) : ℤ)

theorem intMetric_cast {r : ℕ} (G : Matrix (Fin r) (Fin r) ℚ) (i j : Fin r) :
    ((intMetric G i j : ℤ) : ℝ) = (metricDenom G : ℝ) * (G i j : ℝ) := by
  have hdvd := G_den_dvd_metricDenom G i j
  have hmul : (metricDenom G / (G i j).den) * (G i j).den = metricDenom G :=
    Nat.div_mul_cancel hdvd
  have hden_ne : ((G i j).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (G i j).den_pos.ne'
  simp only [intMetric, Matrix.of_apply, Int.cast_mul, Int.cast_natCast, Rat.cast_def]
  field_simp [hden_ne]
  have hmulR : ((metricDenom G / (G i j).den : ℕ) : ℝ) * ((G i j).den : ℝ) = (metricDenom G : ℝ) := by
    exact_mod_cast hmul
  linear_combination ((G i j).num : ℝ) * hmulR

theorem intHalfBasis_cast {r : ℕ} (F : Matrix (Fin r) (Fin r) ℚ) (c : Fin r → ℚ) (i j : Fin r) :
    ((intHalfBasis F c i j : ℤ) : ℝ) = (basisDenom F c : ℝ) * ((F i j : ℝ) / 2) := by
  have hdvd := two_mul_F_den_dvd_basisDenom F c i j
  have hmul : (basisDenom F c / (2 * (F i j).den)) * (2 * (F i j).den) = basisDenom F c :=
    Nat.div_mul_cancel hdvd
  have hden_ne : ((F i j).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (F i j).den_pos.ne'
  simp only [intHalfBasis, Matrix.of_apply, Int.cast_mul, Int.cast_natCast, Rat.cast_def]
  field_simp [hden_ne]
  have hmulR : ((basisDenom F c / (2 * (F i j).den) : ℕ) : ℝ) * (2 * ((F i j).den : ℝ)) =
      (basisDenom F c : ℝ) := by
    exact_mod_cast hmul
  linear_combination ((F i j).num : ℝ) * hmulR

theorem intFullBasis_cast {r : ℕ} (F : Matrix (Fin r) (Fin r) ℚ) (c : Fin r → ℚ) (i j : Fin r) :
    ((intFullBasis F c i j : ℤ) : ℝ) = (basisDenom F c : ℝ) * (F i j : ℝ) := by
  simp only [intFullBasis, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_ofNat,
    intHalfBasis_cast]
  ring

theorem intShift_cast {r : ℕ} (F : Matrix (Fin r) (Fin r) ℚ) (c : Fin r → ℚ) (i : Fin r) :
    ((intShift F c i : ℤ) : ℝ) = (basisDenom F c : ℝ) * (c i : ℝ) := by
  have hdvd := c_den_dvd_basisDenom F c i
  have hmul : (basisDenom F c / (c i).den) * (c i).den = basisDenom F c :=
    Nat.div_mul_cancel hdvd
  have hden_ne : ((c i).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (c i).den_pos.ne'
  simp only [intShift, Int.cast_mul, Int.cast_natCast, Rat.cast_def]
  field_simp [hden_ne]
  have hmulR : ((basisDenom F c / (c i).den : ℕ) : ℝ) * ((c i).den : ℝ) = (basisDenom F c : ℝ) := by
    exact_mod_cast hmul
  linear_combination ((c i).num : ℝ) * hmulR

theorem intMetric_intPD {r : ℕ} {G : Matrix (Fin r) (Fin r) ℚ}
    (hG : (G.map (Rat.cast : ℚ → ℝ)).PosDef) :
    IntPD (intMetric G) := by
  have hg_pos : (0 : ℝ) < (metricDenom G : ℝ) := Nat.cast_pos.mpr (metricDenom_pos G)
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply]
    have hsymR : ((G j i : ℚ) : ℝ) = ((G i j : ℚ) : ℝ) := by
      have h := congrFun (congrFun hG.isHermitian.eq i) j
      simpa [Matrix.conjTranspose] using h
    have heqR : ((intMetric G j i : ℤ) : ℝ) = ((intMetric G i j : ℤ) : ℝ) := by
      rw [intMetric_cast, intMetric_cast, hsymR]
    exact_mod_cast heqR
  · intro x hx
    let xR : Fin r → ℝ := fun i => (x i : ℝ)
    have hxR : xR ≠ 0 := by
      intro h0
      apply hx; ext i
      have hi : (x i : ℝ) = 0 := congrFun h0 i
      exact_mod_cast hi
    have hdom := posDef_dom_of_invNormExp hG xR
    have hsum_pos : 0 < ∑ i : Fin r, (xR i) ^ 2 := by
      have hex : ∃ i : Fin r, xR i ≠ 0 := by
        by_contra hall; push Not at hall; exact hxR (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
        (Finset.single_le_sum (f := fun i => (xR i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i₀))
    have hpos : 0 < QuadraticGaussFull.matQuad (G.map (Rat.cast : ℚ → ℝ)) xR := by
      have hc : (0 : ℝ) < (2 : ℝ) ^ (2 * 0) / (2 : ℝ) ^ (invNormExp G) := by positivity
      exact lt_of_lt_of_le (mul_pos hc hsum_pos) hdom
    have hnsR : (normSqD (intMetric G) x : ℝ) =
        (metricDenom G : ℝ) * QuadraticGaussFull.matQuad (G.map (Rat.cast : ℚ → ℝ)) xR := by
      simp only [normSqD, innerD, dotProduct, mulVec, QuadraticGaussFull.matQuad, Int.cast_sum,
        Int.cast_mul, intMetric_cast, Matrix.map_apply, xR, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have hposR : (0 : ℝ) < (normSqD (intMetric G) x : ℝ) := by
      rw [hnsR]; exact mul_pos hg_pos hpos
    exact_mod_cast hposR

theorem intFullBasis_det_ne_zero {r : ℕ} {F : Matrix (Fin r) (Fin r) ℚ}
    (hF : F.det ≠ 0) (c : Fin r → ℚ) :
    (intFullBasis F c).det ≠ 0 := by
  have hd_pos : (0 : ℝ) < (basisDenom F c : ℝ) := Nat.cast_pos.mpr (basisDenom_pos F c)
  have hmap : (intFullBasis F c).map (Int.cast : ℤ → ℝ) =
      (basisDenom F c : ℝ) • F.map (Rat.cast : ℚ → ℝ) := by
    ext i j
    simp [intFullBasis_cast]
  have hdetR : ((intFullBasis F c).det : ℝ) =
      (basisDenom F c : ℝ) ^ r * ((F.det : ℚ) : ℝ) := by
    have h1 : ((intFullBasis F c).map (Int.cast : ℤ → ℝ)).det = ((intFullBasis F c).det : ℝ) :=
      (RingHom.map_det (Int.castRingHom ℝ) (intFullBasis F c)).symm
    have h2 : (F.map (Rat.cast : ℚ → ℝ)).det = ((F.det : ℚ) : ℝ) :=
      (RingHom.map_det (Rat.castHom ℝ) F).symm
    rw [← h1, hmap, Matrix.det_smul, Fintype.card_fin, h2]
  intro h0
  rw [h0, Int.cast_zero] at hdetR
  have hpow_ne : (basisDenom F c : ℝ) ^ r ≠ 0 := pow_ne_zero r hd_pos.ne'
  have hF0 : ((F.det : ℚ) : ℝ) = 0 := (mul_eq_zero.mp hdetR.symm).resolve_left hpow_ne
  exact hF (by exact_mod_cast hF0)

/-- The target vector `x_{cb, a} ∈ ℤ^r` corresponding to half-translate `(cb, a)`. -/
def halfTranslateVec {r : ℕ} (F : Matrix (Fin r) (Fin r) ℚ) (c : Fin r → ℚ)
    (cb : Bool) (a : Fin r → Bool) : Vec r :=
  (if cb then intShift F c else 0) +
    intHalfBasis F c *ᵥ (fun j => VoronoiCVP.digit (a j))

theorem halfTranslate_point_eq {r : ℕ} (F : Matrix (Fin r) (Fin r) ℚ) (c : Fin r → ℚ)
    (cb : Bool) (a : Fin r → Bool) (k : Fin r → ℤ) (i : Fin r) :
    (((halfTranslateVec F c cb a + intFullBasis F c *ᵥ k) i : ℤ) : ℝ) =
      (basisDenom F c : ℝ) *
        point (halfBasis (fun u v => (F u v : ℝ))) (anchor (fun u => (c u : ℝ)) cb) a k i := by
  rw [point_matrix]
  simp only [halfTranslateVec, Pi.add_apply, mulVec, dotProduct, Int.cast_add, Int.cast_sum,
    Int.cast_mul, intHalfBasis_cast, intFullBasis_cast, Finset.mul_sum, mul_add]
  have hanchor : ((if cb then intShift F c else 0) i : ℝ) =
      (basisDenom F c : ℝ) * anchor (fun u => (c u : ℝ)) cb i := by
    cases cb <;> simp [anchor, intShift_cast]
  rw [hanchor, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd : (VoronoiCVP.digit (a j) : ℝ) = (ECIdentity.Doubling.digit (a j) : ℝ) := by
    cases a j <;> simp [VoronoiCVP.digit, ECIdentity.Doubling.digit]
  rw [hd]; ring

theorem normSqD_eq_R_mul_matrixQ {r : ℕ} (F G : Matrix (Fin r) (Fin r) ℚ) (c : Fin r → ℚ)
    (cb : Bool) (a : Fin r → Bool) (k : Fin r → ℤ) :
    (normSqD (intMetric G) (halfTranslateVec F c cb a + intFullBasis F c *ᵥ k) : ℝ) =
      ((metricDenom G * basisDenom F c ^ 2 : ℕ) : ℝ) *
        matrixQ (fun u v => (G u v : ℝ))
          (point (halfBasis (fun u v => (F u v : ℝ))) (anchor (fun u => (c u : ℝ)) cb) a k) := by
  simp only [normSqD, innerD, dotProduct, mulVec, matrixQ, Int.cast_sum, Int.cast_mul,
    intMetric_cast, halfTranslate_point_eq, Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end DenominatorClearing

/-! ## Section 3: Executable Linear-Phase Doubling Evaluator (`linearPhaseEval`) -/

section LinearPhaseAlg

/-- Target complex linear-phase lattice Gaussian sum:
`∑' z : Fin r → ℤ, exp(-π ‖F z + c‖_G^2) * ee(ξᵀ (F z + c))`. -/
noncomputable def linearPhaseSum {r : ℕ} (F G : Matrix (Fin r) (Fin r) ℚ)
    (c ξ : Fin r → ℚ) : ℂ :=
  ∑' z : Fin r → ℤ,
    (Real.exp (-Real.pi * matrixQ (fun i j => (G i j : ℝ))
      (point (halfBasis (fun i j => (F i j : ℝ))) (fun i => (c i : ℝ)) (fun _ => false) z)) : ℂ) *
    ee (∑ i : Fin r, (ξ i : ℝ) *
      point (halfBasis (fun i j => (F i j : ℝ))) (fun i => (c i : ℝ)) (fun _ => false) z i)

/-- Rational clamp to `[1, U]`. -/
def qClamp (U x : ℚ) : ℚ := max (1 : ℚ) (min U x)

theorem qClamp_cast (U x : ℚ) :
    ((qClamp U x : ℚ) : ℝ) = ECIdentity.Doubling.clamp (U : ℝ) (x : ℝ) := by
  simp [qClamp, ECIdentity.Doubling.clamp]

/-- Doubling parameters `(u, v, J, p₀)` computed directly from `(r, R_nat, t)`. -/
def doublingU (r R_nat : ℕ) : ℕ :=
  r + r * r + (r + 1) * (1 + R_nat).size

def doublingV (r u : ℕ) : ℕ := r + 3 * u + 12

def doublingJ (t u v R_nat : ℕ) : ℕ :=
  2 * max 3 (Nat.clog 2 (1 + R_nat * (t + u + 5 * v + 4)))

def doublingP0 (t J v : ℕ) : ℕ := t + (J + 5) * v

theorem massCap_le_two_pow_doublingU (r R_nat : ℕ) :
    massCap r (R_nat : ℝ) ≤ (2 : ℝ) ^ (doublingU r R_nat) := by
  unfold massCap doublingU
  have hfac : (r.factorial : ℝ) ≤ (2 : ℝ) ^ (r * r) := by
    have h1 : r.factorial ≤ 2 ^ (r * r) :=
      (Nat.factorial_le_pow r).trans
        ((Nat.pow_le_pow_left Nat.lt_two_pow_self.le r).trans_eq (pow_mul 2 r r).symm)
    exact_mod_cast h1
  have h1R : (1 + (R_nat : ℝ)) ≤ (2 : ℝ) ^ (1 + R_nat).size := by
    have h1 : 1 + R_nat < 2 ^ (1 + R_nat).size := Nat.lt_size_self _
    exact_mod_cast h1.le
  have hpow : (1 + (R_nat : ℝ)) ^ (r + 1) ≤ (2 : ℝ) ^ ((r + 1) * (1 + R_nat).size) := by
    calc (1 + (R_nat : ℝ)) ^ (r + 1)
        ≤ ((2 : ℝ) ^ (1 + R_nat).size) ^ (r + 1) := pow_le_pow_left₀ (by positivity) h1R _
      _ = (2 : ℝ) ^ ((r + 1) * (1 + R_nat).size) := by rw [← pow_mul, mul_comm]
  calc (2 : ℝ) ^ r * (r.factorial : ℝ) * (1 + (R_nat : ℝ)) ^ (r + 1)
      ≤ (2 : ℝ) ^ r * (2 : ℝ) ^ (r * r) * (2 : ℝ) ^ ((r + 1) * (1 + R_nat).size) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hfac (by positivity)) hpow (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (r + r * r + (r + 1) * (1 + R_nat).size) := by rw [pow_add, pow_add]

/-- Table storing `(m, z)` for all `2 * 2^r` half-translates: `.1` is `cb = false`, `.2` is `cb = true`. -/
abbrev DoublingLayer (r : ℕ) :=
  (Fin (2 ^ r) → ℚ × (ℚ × ℚ)) × (Fin (2 ^ r) → ℚ × (ℚ × ℚ))

/-- Read `(m, z)` from a `DoublingLayer` at `(cb, a)`. -/
def readLayer {r : ℕ} (L : DoublingLayer r) (cb : Bool) (a : Fin r → Bool) : ℚ × (ℚ × ℚ) :=
  if cb then L.2 (bitsToFin a) else L.1 (bitsToFin a)

/-- Table of exact minimal squared norms `d_{cb, a} ∈ ℚ` for all `2 * 2^r` half-translates. -/
abbrev MinNormTable (r : ℕ) :=
  (Fin (2 ^ r) → ℚ) × (Fin (2 ^ r) → ℚ)

def readMinNorm {r : ℕ} (dTab : MinNormTable r) (cb : Bool) (a : Fin r → Bool) : ℚ :=
  if cb then dTab.2 (bitsToFin a) else dTab.1 (bitsToFin a)

/-- Compute the minimal norm and initial `(m_0, z_0)` entry at half-translate `(cb, a)`. -/
def seedEntry {r : ℕ} (F : Matrix (Fin r) (Fin r) ℚ) (c ξ : Fin r → ℚ)
    (D B' : Matrix (Fin r) (Fin r) ℤ) (A_vor : List (Vec r)) (d₀ R_nat p₀ : ℕ)
    (cb : Bool) (a : Fin r → Bool) : ℚ × (ℚ × (ℚ × ℚ)) :=
  let x := halfTranslateVec F c cb a
  let dMinInt := normSqD D (cvp D r A_vor x)
  let dMinQ := mkRat dMinInt R_nat
  let ties := allMinCosetReps D B' A_vor x
  let m0 : ℚ := (ties.length : ℚ)
  let phaseTerms : List (ℚ × ℚ) := ties.map fun y =>
    let angle : ℚ := (∑ i : Fin r, ξ i * (y i : ℚ)) / (d₀ : ℚ)
    approxEE angle (p₀ + r + 4)
  let z0 : ℚ × ℚ := dyadicRoundPair phaseTerms.sum (p₀ + 1)
  (dMinQ, (m0, z0))

/-- One doubling step advancing `DoublingLayer r` from level `i` to level `i + 1` (`i < J`). -/
def doublingStep {r : ℕ} (dTab : MinNormTable r) (J u p₀ : ℕ)
    (i : ℕ) (L : DoublingLayer r) : DoublingLayer r :=
  let scale : ℚ := ((2 ^ (J - i) : ℕ) : ℚ)
  let U : ℚ := ((2 ^ u : ℕ) : ℚ)
  let buildHalf (cb : Bool) : Fin (2 ^ r) → ℚ × (ℚ × ℚ) := fun aIdx =>
    let a := natToBits r aIdx.val
    let dca := readMinNorm dTab cb a
    let Y : ℚ := ∑ bIdx : Fin (2 ^ r),
      let b := natToBits r bIdx.val
      let ab := plusBits a b
      let arg := scale * (readMinNorm dTab cb ab + readMinNorm dTab false b - dca)
      let w := approxExpNegPi arg p₀
      w * ((readLayer L cb ab).1 * (readLayer L false b).1)
    let rawM := approxSqrt Y p₀
    let newM := qClamp U rawM
    let rhsZ : ℚ × ℚ := ∑ bIdx : Fin (2 ^ r),
      let b := natToBits r bIdx.val
      let ab := plusBits a b
      let arg := scale * (readMinNorm dTab cb ab + readMinNorm dTab false b - dca)
      let w := approxExpNegPi arg p₀
      cScale w (cMul (readLayer L cb ab).2 (readLayer L false b).2)
    let newZ := dyadicRoundPair (cDivReal rhsZ newM) p₀
    (newM, newZ)
  (buildHalf false, buildHalf true)

/-- Run `n` doubling steps starting from `L0` (indices `0, 1, ..., n - 1`). -/
def doublingLoop {r : ℕ} (dTab : MinNormTable r) (J u p₀ : ℕ) (L0 : DoublingLayer r) :
    ℕ → DoublingLayer r
  | 0 => L0
  | i + 1 => doublingStep dTab J u p₀ i (doublingLoop dTab J u p₀ L0 i)

/-- Seed half-table for `linearPhaseEval` at anchor `cb : Bool`. -/
def lpSeedHalf {r : ℕ} (F G : Matrix (Fin r) (Fin r) ℚ) (c ξ : Fin r → ℚ) (t : ℕ) (cb : Bool) :
    Fin (2 ^ r) → ℚ × (ℚ × (ℚ × ℚ)) :=
  let d₀ := basisDenom F c
  let g₀ := metricDenom G
  let R_nat := g₀ * d₀ ^ 2
  let u := doublingU r R_nat
  let v := doublingV r u
  let J := doublingJ t u v R_nat
  let p₀ := doublingP0 t J v
  let D := intMetric G
  let pre := preprocessVoronoi D (intFullBasis F c)
  fun aIdx => seedEntry F c ξ D pre.1 pre.2 d₀ R_nat p₀ cb (natToBits r aIdx.val)

/-- Exact minimal-norm table for `linearPhaseEval`. -/
def lpDTab {r : ℕ} (F G : Matrix (Fin r) (Fin r) ℚ) (c ξ : Fin r → ℚ) (t : ℕ) : MinNormTable r :=
  (fun idx => (lpSeedHalf F G c ξ t false idx).1, fun idx => (lpSeedHalf F G c ξ t true idx).1)

/-- Initial doubling layer `L0` for `linearPhaseEval`. -/
def lpL0 {r : ℕ} (F G : Matrix (Fin r) (Fin r) ℚ) (c ξ : Fin r → ℚ) (t : ℕ) : DoublingLayer r :=
  (fun idx => (lpSeedHalf F G c ξ t false idx).2, fun idx => (lpSeedHalf F G c ξ t true idx).2)

/-- **Executable Linear-Phase Doubling Evaluator (`linearPhaseEval`):**
approximates `∑' z : Fin r → ℤ, exp(-π ‖F z + c‖_G^2) * ee(ξᵀ (F z + c))`
to complex error `< 2^(-t)` in `BinaryPT.P` (when `Small X (2^(2*r))` and `Small X t`). -/
def linearPhaseEval {r : ℕ} (F G : Matrix (Fin r) (Fin r) ℚ)
    (c ξ : Fin r → ℚ) (t : ℕ) : ℚ × ℚ :=
  let R_nat := metricDenom G * basisDenom F c ^ 2
  let u := doublingU r R_nat
  let v := doublingV r u
  let J := doublingJ t u v R_nat
  let p₀ := doublingP0 t J v
  let dTab := lpDTab F G c ξ t
  let L0 := lpL0 F G c ξ t
  let LJ := doublingLoop dTab J u p₀ L0 J
  let dTrue0 := readMinNorm dTab true (fun _ => false)
  let factor := approxExpNegPi dTrue0 p₀
  let zJ := (readLayer LJ true (fun _ => false)).2
  dyadicRoundPair (cScale factor zJ) (t + 2)

end LinearPhaseAlg

/-! ## Section 4: Correctness Proof (`linearPhaseEval_correct`) and Uniform Layer Bound -/

section Correctness

private theorem parityPatterns_nodup (r : ℕ) : (parityPatterns r).Nodup := by
  induction r with
  | zero => simp [parityPatterns]
  | succ r ih =>
    unfold parityPatterns
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · refine ih.map ?_
      intro a b h
      ext j
      have hj := congrFun h j.castSucc
      simpa [Fin.snoc] using hj
    · refine ih.map ?_
      intro a b h
      ext j
      have hj := congrFun h j.castSucc
      simpa [Fin.snoc] using hj
    · intro x hx y hy heq
      rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
      have hlast := congrFun heq (Fin.last r)
      simp [Fin.snoc] at hlast

/-- `allMinCosetReps D B' A x` has no duplicate elements whenever `B'.det ≠ 0` and
`IsVoronoiList D B' A`. -/
theorem allMinCosetReps_nodup {r : ℕ} {D B' : Matrix (Fin r) (Fin r) ℤ}
    (hD : IntPD D) (hB' : B'.det ≠ 0) {A : List (Vec r)} (hA : IsVoronoiList D B' A)
    (x : Vec r) : (allMinCosetReps D B' A x).Nodup := by
  unfold allMinCosetReps
  apply List.Nodup.filter
  refine (parityPatterns_nodup r).map_on ?_
  intro ε₁ _ ε₂ _ heq
  set A2 := A.map (fun v => (2 : ℤ) • v)
  have hA2 : IsVoronoiList D ((2 : ℤ) • B') A2 := hA.scale (by norm_num)
  have h1 := (cvp_spec hD hA2 (x + B' *ᵥ (fun j => VoronoiCVP.digit (ε₁ j)))).2.1
  have h2 := (cvp_spec hD hA2 (x + B' *ᵥ (fun j => VoronoiCVP.digit (ε₂ j)))).2.1
  rw [(cvp_spec hD hA2 _).1] at h1
  rw [(cvp_spec hD hA2 _).1] at h2
  have hdiff : inLattice ((2 : ℤ) • B')
      ((x + B' *ᵥ (fun j => VoronoiCVP.digit (ε₁ j)) -
          cvp D r A2 (x + B' *ᵥ (fun j => VoronoiCVP.digit (ε₁ j)))) -
       (x + B' *ᵥ (fun j => VoronoiCVP.digit (ε₂ j)) -
          cvp D r A2 (x + B' *ᵥ (fun j => VoronoiCVP.digit (ε₂ j))))) :=
    inLattice_sub h1 h2
  rw [heq] at hdiff
  rcases hdiff with ⟨q, hq⟩
  have hsimp : (x + B' *ᵥ (fun j => VoronoiCVP.digit (ε₁ j)) -
        cvp D r A2 (x + B' *ᵥ (fun j => VoronoiCVP.digit (ε₂ j)))) -
      (x + B' *ᵥ (fun j => VoronoiCVP.digit (ε₂ j)) -
        cvp D r A2 (x + B' *ᵥ (fun j => VoronoiCVP.digit (ε₂ j)))) =
      B' *ᵥ (fun j => VoronoiCVP.digit (ε₁ j) - VoronoiCVP.digit (ε₂ j)) := by
    have h1 : (x + B' *ᵥ (fun j => VoronoiCVP.digit (ε₁ j)) -
        cvp D r A2 (x + B' *ᵥ (fun j => VoronoiCVP.digit (ε₂ j)))) -
      (x + B' *ᵥ (fun j => VoronoiCVP.digit (ε₂ j)) -
        cvp D r A2 (x + B' *ᵥ (fun j => VoronoiCVP.digit (ε₂ j)))) =
      B' *ᵥ (fun j => VoronoiCVP.digit (ε₁ j)) - B' *ᵥ (fun j => VoronoiCVP.digit (ε₂ j)) := by
      ext i; simp
    rw [h1, ← mulVec_sub]; rfl
  rw [hsimp, smul_mulVec, ← mulVec_smul] at hq
  have hinj := fullColRank_of_det_ne_zero hB' hq
  ext j
  have hj := congrFun hinj j
  simp only [Pi.smul_apply, smul_eq_mul] at hj
  cases hε1 : ε₁ j <;> cases hε2 : ε₂ j <;> simp [VoronoiCVP.digit, hε1, hε2] at hj ⊢ <;> omega

/-- Explicit `ECIdentity.Doubling.Family` constructed directly from `VoronoiCVP`. -/
noncomputable def voronoiFamily {r : ℕ} {F G : Matrix (Fin r) (Fin r) ℚ}
    (hF : F.det ≠ 0) (hG : (G.map (Rat.cast : ℚ → ℝ)).PosDef) (c : Fin r → ℚ) :
    Family (halfBasis (fun i j => (F i j : ℝ)))
      (matrixQ (fun i j => (G i j : ℝ)))
      (fun i => (c i : ℝ))
      ((metricDenom G * basisDenom F c ^ 2 : ℕ) : ℝ) :=
  let D := intMetric G
  let B_int := intFullBasis F c
  let pre := preprocessVoronoi D B_int
  let A_vor := pre.2
  let R_nat := metricDenom G * basisDenom F c ^ 2
  have hD : IntPD D := intMetric_intPD hG
  have hB : B_int.det ≠ 0 := intFullBasis_det_ne_zero hF c
  have hpre := preprocessVoronoi_spec hD hB
  have hA : IsVoronoiList D B_int A_vor := hpre.2.2.1
  have hR_pos : (0 : ℝ) < (R_nat : ℝ) := by
    have h1 := metricDenom_pos G
    have h2 := basisDenom_pos F c
    exact_mod_cast (Nat.mul_pos h1 (pow_pos h2 2))
  { d := fun cb a =>
      ((mkRat (normSqD D (cvp D r A_vor (halfTranslateVec F c cb a))) R_nat : ℚ) : ℝ)
    labels := fun cb a k =>
      (normSqD D (halfTranslateVec F c cb a + B_int *ᵥ k) -
        normSqD D (cvp D r A_vor (halfTranslateVec F c cb a))).toNat
    cert := fun cb a => by
      have hcvp := cvp_spec hD hA (halfTranslateVec F c cb a)
      dsimp only at hcvp
      set x := halfTranslateVec F c cb a
      set y := cvp D r A_vor x
      have hy_eq : (cvpWithSteps D r A_vor x).1 = y := hcvp.1
      rw [hy_eq] at hcvp
      have hd_eq : ((mkRat (normSqD D y) R_nat : ℚ) : ℝ) = (normSqD D y : ℝ) / (R_nat : ℝ) := by
        rw [Rat.mkRat_eq_div]; push_cast; rfl
      have hmin_k : ∀ k : Fin r → ℤ, normSqD D y ≤ normSqD D (x + B_int *ᵥ k) := by
        intro k
        have hlat : inLattice B_int (B_int *ᵥ (-k)) := ⟨-k, rfl⟩
        have h1 := hcvp.2.2.2.1 _ hlat
        have hsub : x - B_int *ᵥ (-k) = x + B_int *ᵥ k := by
          rw [mulVec_neg, sub_neg_eq_add]
        rwa [hsub] at h1
      have hex_k : ∃ k : Fin r → ℤ, normSqD D (x + B_int *ᵥ k) = normSqD D y := by
        rcases hcvp.2.1 with ⟨k, hk⟩
        refine ⟨-k, ?_⟩
        have heq : x + B_int *ᵥ (-k) = y := by
          rw [mulVec_neg, ← sub_eq_add_neg, hk]
          ext i; simp
        rw [heq]
      refine ⟨hR_pos, ?_, ?_, ?_⟩
      · -- `sep`
        intro t ht
        have hcode : code (fun _ => false) t = t + t := by
          ext i; simp [ECIdentity.Doubling.code, ECIdentity.Doubling.digit, two_mul]
        have hpt : ECIdentity.Doubling.point (halfBasis (fun u v => (F u v : ℝ))) (anchor (fun u => (c u : ℝ)) false)
            (fun _ => false) t =
            halfBasis (fun u v => (F u v : ℝ)) t + halfBasis (fun u v => (F u v : ℝ)) t := by
          rw [ECIdentity.Doubling.point, hcode, map_add, show anchor (fun u => (c u : ℝ)) false = 0 by rfl, zero_add]
        have hns := normSqD_eq_R_mul_matrixQ F G c false (fun _ => false) t
        rw [hpt] at hns
        have hht0 : halfTranslateVec F c false (fun _ => false) = 0 := by
          ext i; simp [halfTranslateVec, VoronoiCVP.digit, mulVec, dotProduct]
        rw [hht0, zero_add] at hns
        rw [← hns]
        have hBt_ne : B_int *ᵥ t ≠ 0 := by
          intro h0
          exact ht (fullColRank_of_det_ne_zero hB (by rw [h0, mulVec_zero]))
        exact_mod_cast normSqD_ge_one hD hBt_ne
      · -- `least`
        constructor
        · intro k
          rw [hd_eq, div_le_iff₀ hR_pos, mul_comm, ← normSqD_eq_R_mul_matrixQ]
          exact_mod_cast hmin_k k
        · rcases hex_k with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          rw [hd_eq, eq_div_iff hR_pos.ne', mul_comm, ← normSqD_eq_R_mul_matrixQ, hk]
      · -- `gap`
        intro k
        rw [mul_sub, ← normSqD_eq_R_mul_matrixQ, hd_eq, mul_div_cancel₀ _ hR_pos.ne']
        have hnn : 0 ≤ normSqD D (x + B_int *ᵥ k) - normSqD D y := by linarith [hmin_k k]
        have htoNat : (((normSqD D (x + B_int *ᵥ k) - normSqD D y).toNat : ℕ) : ℤ) =
            normSqD D (x + B_int *ᵥ k) - normSqD D y := Int.toNat_of_nonneg hnn
        have hcastR : ((normSqD D (x + B_int *ᵥ k) - normSqD D y).toNat : ℝ) =
            (normSqD D (x + B_int *ᵥ k) : ℝ) - (normSqD D y : ℝ) := by
          rw [← Int.cast_natCast, htoNat, Int.cast_sub]
        exact hcastR.symm }

/-- Full accuracy & intermediate-level invariant of `linearPhaseEval`:
proves both `Accurate` at EVERY level `0 ≤ i ≤ J` (giving the `2^u + 1` bound for `BinaryPT.P`!)
and the final error `< 2^(-t)` against `linearPhaseSum F G c ξ`! -/
theorem linearPhaseEval_levels_and_correct {r : ℕ}
    {F G : Matrix (Fin r) (Fin r) ℚ}
    (hF : F.det ≠ 0) (hG : (G.map (Rat.cast : ℚ → ℝ)).PosDef)
    (c ξ : Fin r → ℚ) (t : ℕ) :
    let R_nat := metricDenom G * basisDenom F c ^ 2
    let u := doublingU r R_nat
    let v := doublingV r u
    let J := doublingJ t u v R_nat
    let p₀ := doublingP0 t J v
    let dTab := lpDTab F G c ξ t
    let L0 := lpL0 F G c ξ t
    (∀ i ≤ J, ∀ cb a,
      1 ≤ (readLayer (doublingLoop dTab J u p₀ L0 i) cb a).1 ∧
      (readLayer (doublingLoop dTab J u p₀ L0 i) cb a).1 ≤ ((2 ^ u : ℕ) : ℚ) ∧
      ‖toComplex (readLayer (doublingLoop dTab J u p₀ L0 i) cb a).2‖ ≤ (2 : ℝ) ^ u + 1) ∧
    ‖toComplex (linearPhaseEval F G c ξ t) - linearPhaseSum F G c ξ‖ < 1 / (2 : ℝ) ^ t := by
  intro R_nat u v J p₀ dTab L0
  set d₀ := basisDenom F c
  set g₀ := metricDenom G
  set D := intMetric G
  set B_int := intFullBasis F c
  set pre := preprocessVoronoi D B_int
  set B' := pre.1
  set A_vor := pre.2
  have hD : IntPD D := intMetric_intPD hG
  have hB : B_int.det ≠ 0 := intFullBasis_det_ne_zero hF c
  have hpre := preprocessVoronoi_spec hD hB
  have hB'_det : B'.det ≠ 0 := hpre.1
  have hsame : ∀ w, inLattice B' w ↔ inLattice B_int w := hpre.2.1
  have hA : IsVoronoiList D B_int A_vor := hpre.2.2.1
  have hA_B' : IsVoronoiList D B' A_vor := by
    refine ⟨fun v hv => (hsame v).mpr (hA.mem_lattice v hv), hA.ne_zero, hA.neg_closed, ?_⟩
    intro w hw hnot2
    have hwB : inLattice B_int w := (hsame w).mp hw
    have hnot2B : ¬ inScaledLattice B_int 2 w := by
      rintro ⟨z, hz, rfl⟩; exact hnot2 ⟨z, (hsame z).mpr hz, rfl⟩
    obtain ⟨v, hv, ⟨z, hz, hz_eq⟩, hns⟩ := hA.coset_min w hwB hnot2B
    exact ⟨v, hv, ⟨z, (hsame z).mpr hz, hz_eq⟩, hns⟩
  let S := voronoiFamily hF hG c
  let ξHom : (Fin r → ℝ) →+ ℝ :=
    { toFun := fun x => ∑ i : Fin r, (ξ i : ℝ) * x i
      map_zero' := by simp
      map_add' := fun x y => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib] }
  let D_approx : ECIdentity.Doubling.Approx (Fin r) :=
    { m := fun i cb a => ((readLayer (doublingLoop dTab J u p₀ L0 i) cb a).1 : ℝ)
      z := fun i cb a => toComplex (readLayer (doublingLoop dTab J u p₀ L0 i) cb a).2
      coeff := fun i cb a b =>
        ((approxExpNegPi (((2 ^ (J - i) : ℕ) : ℚ) *
          (readMinNorm dTab cb (plusBits a b) + readMinNorm dTab false b -
            readMinNorm dTab cb a)) p₀ : ℚ) : ℝ) }
  have hdTab_eq : ∀ cb a, ((readMinNorm dTab cb a : ℚ) : ℝ) = S.d cb a := by
    intro cb a
    cases cb <;> simp [readMinNorm, dTab, lpDTab, lpSeedHalf, seedEntry, S, voronoiFamily,
      bitsToFin, natToBits_bitsToNat]
  have hQ : Parallelogram (matrixQ (fun i j => (G i j : ℝ))) := matrix_parallelogram _
  have hv : v = Fintype.card (Fin r) + 3 * u + 12 := by simp [v, doublingV]
  have hU : massCap (Fintype.card (Fin r)) (R_nat : ℝ) ≤ (2 : ℝ) ^ u := by
    rw [Fintype.card_fin]; exact massCap_le_two_pow_doublingU r R_nat
  have hJ : (1 : ℝ) + (R_nat : ℝ) * ((↑(t + (J + 5) * v) : ℝ) + u + 4) ≤ (2 : ℝ) ^ J :=
    ECIdentity.Doubling.depth_bound t u v R_nat
  -- Verify `Seeded S ξHom D_approx (budget t J v 0)`!
  have hseed : Seeded S ξHom D_approx (budget t J v 0) := by
    classical
    intro cb a
    set x := halfTranslateVec F c cb a
    set ties := allMinCosetReps D B' A_vor x
    have hties_nodup : ties.Nodup := allMinCosetReps_nodup hD hB'_det hA_B' x
    have hties_spec := allMinCosetReps_spec hD hA_B' x
    have hcvp := cvp_spec hD hA x
    dsimp only at hcvp
    rw [hcvp.1] at hcvp
    -- Build the exact `Finset` of `k : Fin r → ℤ` corresponding to `ties`:
    have hlat_of_mem : ∀ y ∈ ties, ∃ k : Fin r → ℤ, x + B_int *ᵥ k = y := by
      intro y hy
      have hy_lat : inLattice B_int (y - x) := (hsame _).mp ((hties_spec y).mp hy).1
      rcases hy_lat with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      ext i; have hi := congrFun hk i; simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢; omega
    -- Use `Classical.choose` to extract `kOf y` for `y ∈ ties` (only in the proof!)
    let kOf : Vec r → (Fin r → ℤ) := fun y =>
      if h : ∃ k : Fin r → ℤ, x + B_int *ᵥ k = y then Classical.choose h else 0
    have hkOf_spec : ∀ y ∈ ties, x + B_int *ᵥ (kOf y) = y := by
      intro y hy
      have hex := hlat_of_mem y hy
      simp only [kOf, dif_pos hex]
      exact Classical.choose_spec hex
    have hkOf_inj : ∀ y₁ ∈ ties, ∀ y₂ ∈ ties, kOf y₁ = kOf y₂ → y₁ = y₂ := by
      intro y₁ hy₁ y₂ hy₂ hEq
      rw [← hkOf_spec y₁ hy₁, ← hkOf_spec y₂ hy₂, hEq]
    let near : Finset (Fin r → ℤ) := (ties.map kOf).toFinset
    have hmap_nodup : (ties.map kOf).Nodup := hties_nodup.map_on hkOf_inj
    have hnear_card : near.card = ties.length := by
      rw [List.toFinset_card_of_nodup hmap_nodup, List.length_map]
    have hnear_iff : ∀ k : Fin r → ℤ, k ∈ near ↔ S.labels cb a k = 0 := by
      intro k
      simp only [near, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hy_min := ((hties_spec y).mp hy).2
        have hns_le : normSqD D y ≤ normSqD D (cvp D r A_vor x) := by
          have h1 := hy_min (x - cvp D r A_vor x) ((hsame _).mpr hcvp.2.1)
          have hsub : x - (x - cvp D r A_vor x) = cvp D r A_vor x := by ext i; simp
          rwa [hsub] at h1
        have hns_ge : normSqD D (cvp D r A_vor x) ≤ normSqD D y := by
          have hy_lat : inLattice B_int (x - y) := by
            have h1 := (hsame _).mp ((hties_spec y).mp hy).1
            have hneg : x - y = -(y - x) := by ext i; simp
            rw [hneg]; exact inLattice_neg h1
          have h1 := hcvp.2.2.2.1 (x - y) hy_lat
          have hsub : x - (x - y) = y := by ext i; simp
          rwa [hsub] at h1
        have hns_eq : normSqD D (x + B_int *ᵥ kOf y) = normSqD D (cvp D r A_vor x) := by
          rw [hkOf_spec y hy]; exact le_antisymm hns_le hns_ge
        change (normSqD D (x + B_int *ᵥ kOf y) - normSqD D (cvp D r A_vor x)).toNat = 0
        rw [hns_eq, sub_self]; rfl
      · intro hlab
        have hns_le : normSqD D (x + B_int *ᵥ k) ≤ normSqD D (cvp D r A_vor x) := by
          change (normSqD D (x + B_int *ᵥ k) - normSqD D (cvp D r A_vor x)).toNat = 0 at hlab
          omega
        set y := x + B_int *ᵥ k
        have hy_mem : y ∈ ties := by
          rw [hties_spec]
          refine ⟨(hsame _).mpr ⟨k, by ext i; simp [y]⟩, ?_⟩
          intro w hw
          exact hns_le.trans (hcvp.2.2.2.1 w ((hsame w).mp hw))
        refine ⟨y, hy_mem, ?_⟩
        have heq := hkOf_spec y hy_mem
        have hdiff : B_int *ᵥ kOf y = B_int *ᵥ k := by
          ext i
          have hi : x i + (B_int *ᵥ kOf y) i = x i + (B_int *ᵥ k) i := congrFun heq i
          omega
        exact fullColRank_of_det_ne_zero hB hdiff
    let angleOf : (Fin r → ℤ) → ℚ := fun k =>
      (∑ i : Fin r, ξ i * ((x + B_int *ᵥ k) i : ℚ)) / (d₀ : ℚ)
    let values : (Fin r → ℤ) → ℂ := fun k =>
      toComplex (approxEE (angleOf k) (p₀ + r + 4))
    refine ⟨near, values, hnear_iff, ?_, ?_, ?_⟩
    · -- `D_approx.m 0 cb a = near.card`
      rw [hnear_card]
      cases cb <;> simp [D_approx, doublingLoop, readLayer, L0, lpL0, lpSeedHalf, seedEntry,
        bitsToFin, natToBits_bitsToNat, ties, x, D, B', A_vor, pre, B_int]
    · -- `∀ k ∈ near, ‖values k - phase ξHom (point ...)‖ ≤ budget t J v 0 / (16 * 2^r)`
      intro k _
      have hang : ((angleOf k : ℚ) : ℝ) =
          ξHom (point (halfBasis (fun u v => (F u v : ℝ))) (anchor (fun u => (c u : ℝ)) cb) a k) := by
        have hd_pos : (0 : ℝ) < (d₀ : ℝ) := Nat.cast_pos.mpr (basisDenom_pos F c)
        simp only [angleOf, ξHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Rat.cast_div, Rat.cast_sum,
          Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast]
        have hpt : ∀ i : Fin r,
            ((x + B_int *ᵥ k) i : ℝ) = (d₀ : ℝ) *
              point (halfBasis (fun u v => (F u v : ℝ))) (anchor (fun u => (c u : ℝ)) cb) a k i :=
          halfTranslate_point_eq F c cb a k
        simp_rw [hpt]
        have hpull : ∑ i : Fin r, (ξ i : ℝ) * ((d₀ : ℝ) *
            point (halfBasis (fun u v => (F u v : ℝ))) (anchor (fun u => (c u : ℝ)) cb) a k i) =
            (d₀ : ℝ) * ∑ i : Fin r, (ξ i : ℝ) *
              point (halfBasis (fun u v => (F u v : ℝ))) (anchor (fun u => (c u : ℝ)) cb) a k i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hpull, mul_div_cancel_left₀ _ hd_pos.ne']
      have herr := approxEE_error_phase ξHom _ (angleOf k) hang (p₀ + r + 4)
      refine herr.trans ?_
      rw [budget_zero, Fintype.card_fin]
      show 1 / (2 : ℝ) ^ (p₀ + r + 4) ≤ (1 / (2 : ℝ) ^ p₀) / (16 * (2 : ℝ) ^ r)
      rw [pow_add, pow_add]
      field_simp
      norm_num
    · -- `‖D_approx.z 0 cb a - ∑ k ∈ near, values k‖ ≤ 3 * budget t J v 0 / 4`
      have hsum_eq' : ∑ k ∈ near, values k =
          toComplex ((ties.map fun y =>
            approxEE ((∑ i : Fin r, ξ i * (y i : ℚ)) / (d₀ : ℚ)) (p₀ + r + 4)).sum) := by
        rw [toComplex_list_sum, List.map_map]
        have h1 : (ties.map kOf).map values =
            ties.map (toComplex ∘ fun y => approxEE ((∑ i : Fin r, ξ i * (y i : ℚ)) / (d₀ : ℚ))
              (p₀ + r + 4)) := by
          rw [List.map_map]
          refine List.map_congr_left fun y hy => ?_
          simp only [Function.comp_apply, values, angleOf, hkOf_spec y hy]
        rw [← h1, ← List.sum_toFinset _ hmap_nodup]
      have hz0_eq : D_approx.z 0 cb a =
          toComplex (dyadicRoundPair ((ties.map fun y =>
            approxEE ((∑ i : Fin r, ξ i * (y i : ℚ)) / (d₀ : ℚ)) (p₀ + r + 4)).sum) (p₀ + 1)) := by
        cases cb <;> simp [D_approx, doublingLoop, readLayer, L0, lpL0, lpSeedHalf, seedEntry,
          bitsToFin, natToBits_bitsToNat, ties, x, D, B', A_vor, pre, B_int, d₀, R_nat, p₀, J, v, u]
      rw [hz0_eq, hsum_eq']
      refine (dyadicRoundPair_error _ (p₀ + 1)).trans ?_
      rw [budget_zero]
      show 1 / (2 : ℝ) ^ (p₀ + 1) ≤ 3 * (1 / (2 : ℝ) ^ p₀) / 4
      rw [pow_succ]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ p₀ := by positivity
      field_simp
      norm_num
  -- Verify `∀ i < J, Rounded S D_approx J i (budget t J v 0) (2^u)`!
  have hsteps : ∀ i < J, Rounded S D_approx J i (budget t J v 0) ((2 : ℝ) ^ u) := by
    intro i hi cb a
    have hcoeff_spec : ∀ b : Fin r → Bool,
        0 ≤ D_approx.coeff i cb a b ∧ D_approx.coeff i cb a b ≤ 1 ∧
        |D_approx.coeff i cb a b - edge S J i cb a b| ≤ budget t J v 0 := by
      intro b
      set argQ : ℚ := ((2 ^ (J - i) : ℕ) : ℚ) *
        (readMinNorm dTab cb (plusBits a b) + readMinNorm dTab false b - readMinNorm dTab cb a)
      have harg_nnR : (0 : ℝ) ≤ (argQ : ℝ) := by
        simp only [argQ, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_natCast, hdTab_eq]
        exact mul_nonneg (by positivity)
          (minimum_gap hQ (S.cert cb a).least (S.cert cb (plusBits a b)).least (S.cert false b).least)
      have harg_nn : 0 ≤ argQ := by exact_mod_cast harg_nnR
      obtain ⟨h0, h1⟩ := approxExpNegPi_bounds argQ p₀
      have hedge_eq : edge S J i cb a b = Real.exp (-Real.pi * (argQ : ℝ)) := by
        unfold edge ECIdentity.Doubling.weight ECIdentity.Doubling.time
        simp only [argQ, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_natCast, hdTab_eq]
        congr 1
        have hpow : (2 : ℝ) * (2 : ℝ) ^ (J - (i + 1)) = (2 : ℝ) ^ (J - i) := by
          rw [← pow_succ', show J - (i + 1) + 1 = J - i by omega]
        push_cast
        linear_combination -(Real.pi * (S.d cb (plusBits a b) + S.d false b - S.d cb a)) * hpow
      refine ⟨show (0 : ℝ) ≤ (approxExpNegPi argQ p₀ : ℝ) by exact_mod_cast h0,
        show (approxExpNegPi argQ p₀ : ℝ) ≤ 1 by exact_mod_cast h1, ?_⟩
      rw [hedge_eq, budget_zero]
      exact approxExpNegPi_error harg_nn p₀
    -- Sum reindexing helper between `Fin (2^r)` and `Fin r → Bool`:
    have hsum_bits_real : ∀ (f : (Fin r → Bool) → ℝ),
        (∑ bIdx : Fin (2 ^ r), f (natToBits r bIdx.val)) = ∑ b : Fin r → Bool, f b := by
      intro f
      exact Fintype.sum_equiv (bitsEquivFin r).symm _ f fun _ => rfl
    have hsum_bits_complex : ∀ (f : (Fin r → Bool) → ℂ),
        (∑ bIdx : Fin (2 ^ r), f (natToBits r bIdx.val)) = ∑ b : Fin r → Bool, f b := by
      intro f
      exact Fintype.sum_equiv (bitsEquivFin r).symm _ f fun _ => rfl
    set L := doublingLoop dTab J u p₀ L0 i
    set Y : ℚ := ∑ bIdx : Fin (2 ^ r),
      let b := natToBits r bIdx.val
      let ab := plusBits a b
      let arg := ((2 ^ (J - i) : ℕ) : ℚ) *
        (readMinNorm dTab cb ab + readMinNorm dTab false b - readMinNorm dTab cb a)
      approxExpNegPi arg p₀ * ((readLayer L cb ab).1 * (readLayer L false b).1)
    set rhsZ : ℚ × ℚ := ∑ bIdx : Fin (2 ^ r),
      let b := natToBits r bIdx.val
      let ab := plusBits a b
      let arg := ((2 ^ (J - i) : ℕ) : ℚ) *
        (readMinNorm dTab cb ab + readMinNorm dTab false b - readMinNorm dTab cb a)
      cScale (approxExpNegPi arg p₀) (cMul (readLayer L cb ab).2 (readLayer L false b).2)
    have hY_cast : (Y : ℝ) = ∑ b : Fin r → Bool,
        D_approx.coeff i cb a b * (D_approx.m i cb (plusBits a b) * D_approx.m i false b) := by
      simp only [Y, Rat.cast_sum, Rat.cast_mul]
      exact hsum_bits_real (fun b =>
        D_approx.coeff i cb a b * (D_approx.m i cb (plusBits a b) * D_approx.m i false b))
    have hrhsZ_cast : toComplex rhsZ = ∑ b : Fin r → Bool,
        (D_approx.coeff i cb a b : ℂ) * (D_approx.z i cb (plusBits a b) * D_approx.z i false b) := by
      simp only [rhsZ, toComplex_finsetSum, toComplex_cScale, toComplex_cMul]
      exact hsum_bits_complex (fun b =>
        (D_approx.coeff i cb a b : ℂ) * (D_approx.z i cb (plusBits a b) * D_approx.z i false b))
    -- Need `0 ≤ Y`! Prove by showing every mass in `L` is `≥ 0`!
    have hm_nn : ∀ cb' a', 0 ≤ (readLayer L cb' a').1 := by
      intro cb' a'
      cases i with
      | zero =>
        cases cb' <;> simp [L, doublingLoop, readLayer, L0, lpL0, lpSeedHalf, seedEntry]
      | succ i' =>
        cases cb' <;>
          simp [L, doublingLoop, doublingStep, readLayer, qClamp]
    have hY_nn : 0 ≤ Y := by
      refine Finset.sum_nonneg fun bIdx _ => ?_
      exact mul_nonneg (approxExpNegPi_bounds _ p₀).1 (mul_nonneg (hm_nn cb _) (hm_nn false _))
    have hm_next : D_approx.m (i + 1) cb a =
        ECIdentity.Doubling.clamp ((2 : ℝ) ^ u) ((approxSqrt Y p₀ : ℚ) : ℝ) := by
      have h1 : (readLayer (doublingLoop dTab J u p₀ L0 (i + 1)) cb a).1 =
          qClamp ((2 ^ u : ℕ) : ℚ) (approxSqrt Y p₀) := by
        cases cb <;> simp [doublingLoop, doublingStep, readLayer, bitsToFin, natToBits_bitsToNat,
          Y, L]
      change ((readLayer (doublingLoop dTab J u p₀ L0 (i + 1)) cb a).1 : ℝ) = _
      rw [h1, qClamp_cast]
      push_cast; rfl
    have hz_next : D_approx.z (i + 1) cb a =
        toComplex (dyadicRoundPair (cDivReal rhsZ (qClamp ((2 ^ u : ℕ) : ℚ) (approxSqrt Y p₀))) p₀) := by
      cases cb <;> simp [D_approx, doublingLoop, doublingStep, readLayer, bitsToFin,
        natToBits_bitsToNat, Y, rhsZ, L]
    refine ⟨hcoeff_spec, ⟨((approxSqrt Y p₀ : ℚ) : ℝ), ?_, hm_next⟩, ?_⟩
    · rw [← hY_cast, budget_zero]
      exact approxSqrt_error hY_nn p₀
    · rw [hz_next, ← hrhsZ_cast, hm_next]
      have hcl_cast : ((qClamp ((2 ^ u : ℕ) : ℚ) (approxSqrt Y p₀) : ℚ) : ℂ) =
          (ECIdentity.Doubling.clamp ((2 : ℝ) ^ u) ((approxSqrt Y p₀ : ℚ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_ratCast, qClamp_cast]; push_cast; rfl
      rw [← hcl_cast, ← toComplex_cDivReal, budget_zero]
      exact dyadicRoundPair_error _ p₀
  -- Now apply `ECIdentity.Doubling.all_levels` and `ECIdentity.Doubling.recovered_sum`!
  have hall := ECIdentity.Doubling.all_levels hQ hv hU hJ hseed hsteps
  refine ⟨?_, ?_⟩
  · -- Part A: uniform layer bounds at every `i ≤ J`!
    intro i hi cb a
    have hacc := hall i hi cb a
    obtain ⟨_, hM_le, hZ_le⟩ := entry_bounds S ξHom hQ J i cb a
    have hbud : budget t J v i ≤ 1 := budget_one t J v hi
    have hM_u : entryM S J i cb a ≤ (2 : ℝ) ^ u := hM_le.trans hU
    have h1 : 1 ≤ (readLayer (doublingLoop dTab J u p₀ L0 i) cb a).1 := by
      have hacc1 : (1 : ℝ) ≤ ((readLayer (doublingLoop dTab J u p₀ L0 i) cb a).1 : ℝ) := hacc.1
      exact_mod_cast hacc1
    have h2 : (readLayer (doublingLoop dTab J u p₀ L0 i) cb a).1 ≤ ((2 ^ u : ℕ) : ℚ) := by
      cases i with
      | zero =>
        -- At `i = 0`, `m_0 = ties.length ≤ 2^r ≤ 2^u`!
        have hlen : (allMinCosetReps D B' A_vor (halfTranslateVec F c cb a)).length ≤ 2 ^ r := by
          unfold allMinCosetReps
          exact (List.length_filter_le _ _).trans
            (by rw [List.length_map, parityPatterns_length])
        have hle_u : 2 ^ r ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) (by dsimp [u, doublingU]; omega)
        have h0_eq : (readLayer (doublingLoop dTab J u p₀ L0 0) cb a).1 =
            ((allMinCosetReps D B' A_vor (halfTranslateVec F c cb a)).length : ℚ) := by
          cases cb <;> simp [doublingLoop, readLayer, L0, lpL0, lpSeedHalf, seedEntry,
            bitsToFin, natToBits_bitsToNat, D, B', A_vor, pre, B_int]
        rw [h0_eq]
        exact_mod_cast hlen.trans hle_u
      | succ i' =>
        have hle : (readLayer (doublingLoop dTab J u p₀ L0 (i' + 1)) cb a).1 ≤ ((2 ^ u : ℕ) : ℚ) := by
          cases cb <;> (simp [doublingLoop, doublingStep, readLayer, qClamp]; exact_mod_cast Nat.one_le_two_pow)
        exact hle
    have h3 : ‖toComplex (readLayer (doublingLoop dTab J u p₀ L0 i) cb a).2‖ ≤ (2 : ℝ) ^ u + 1 := by
      have htri := norm_le_norm_sub_add (D_approx.z i cb a) (entryZ S ξHom J i cb a)
      linarith [hacc.2.2, hZ_le]
    exact ⟨h1, h2, h3⟩
  · -- Part B: final error `< 1 / 2^t` via `ECIdentity.Doubling.recovered_sum`!
    set dTrue0 := readMinNorm dTab true (fun _ => false)
    set factor := approxExpNegPi dTrue0 p₀
    set zJ := (readLayer (doublingLoop dTab J u p₀ L0 J) true (fun _ => false)).2
    have hd_nn : 0 ≤ dTrue0 := by
      have h1 : 0 ≤ normSqD D (cvp D r A_vor (halfTranslateVec F c true (fun _ => false))) :=
        normSqD_nonneg hD _
      have h2 : dTrue0 = mkRat (normSqD D (cvp D r A_vor (halfTranslateVec F c true (fun _ => false)))) R_nat := by
        simp [dTrue0, readMinNorm, dTab, lpDTab, lpSeedHalf, seedEntry, bitsToFin, natToBits_bitsToNat,
          D, A_vor, pre, B_int, R_nat]
      rw [h2, Rat.mkRat_eq_div]
      have h1q : (0 : ℚ) ≤ (normSqD D (cvp D r A_vor (halfTranslateVec F c true (fun _ => false))) : ℚ) := by
        exact_mod_cast h1
      positivity
    have hrec := ECIdentity.Doubling.recovered_sum (S := S) hQ (t := t) (J := J) (u := u) (v := v)
      (ξ := ξHom) (D := D_approx) hv hU hJ hseed hsteps true (fun _ => false)
      (factor : ℝ) (toComplex (linearPhaseEval F G c ξ t))
      (approxExpNegPi_abs_le_one dTrue0 p₀)
      (by
        rw [← hdTab_eq true (fun _ => false), budget_zero, show -(Real.pi * (dTrue0 : ℝ)) = -Real.pi * (dTrue0 : ℝ) by ring]
        exact approxExpNegPi_error hd_nn p₀)
      (by
        have hlin : toComplex (linearPhaseEval F G c ξ t) =
            toComplex (dyadicRoundPair (cScale factor zJ) (t + 2)) := rfl
        rw [hlin, show ((factor : ℝ) : ℂ) * D_approx.z J true (fun _ => false) =
            toComplex (cScale factor zJ) by rw [toComplex_cScale]; rfl]
        refine (dyadicRoundPair_error (cScale factor zJ) (t + 2)).trans ?_
        rw [pow_add]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
        field_simp
        norm_num)
    refine hrec.trans_eq' ?_
    refine congrArg (fun s : ℂ => ‖toComplex (linearPhaseEval F G c ξ t) - s‖) ?_
    unfold linearPhaseSum
    refine tsum_congr fun k => ?_
    have hph : ECIdentity.Doubling.phase ξHom
        (point (halfBasis (fun i j => (F i j : ℝ))) (anchor (fun i => (c i : ℝ)) true)
          (fun _ => false) k) =
        ee (∑ i : Fin r, (ξ i : ℝ) *
          point (halfBasis (fun i j => (F i j : ℝ))) (fun i => (c i : ℝ)) (fun _ => false) k i) := by
      unfold ECIdentity.Doubling.phase ee ξHom anchor
      simp only [↓reduceIte, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      congr 1; push_cast; ring
    rw [hph]
    simp [anchor, neg_mul]

/-- **Main Accuracy Theorem for Part 2 (`linearPhaseEval_correct`):** -/
theorem linearPhaseEval_correct {r : ℕ}
    {F G : Matrix (Fin r) (Fin r) ℚ}
    (hF : F.det ≠ 0) (hG : (G.map (Rat.cast : ℚ → ℝ)).PosDef)
    (c ξ : Fin r → ℚ) (t : ℕ) :
    ‖toComplex (linearPhaseEval F G c ξ t) - linearPhaseSum F G c ξ‖ < 1 / (2 : ℝ) ^ t :=
  (linearPhaseEval_levels_and_correct hF hG c ξ t).2

end Correctness

/-! ## Section 5: Polynomial-Time Proof (`linearPhaseEval_P`) -/

section LinearPhasePT

variable {I : Type} {X : I → Tree} {r : I → ℕ}

private theorem P_basisDenom (hr : P X r) (hsr : Small X r)
    {F : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℚ} {c : ∀ i, Fin (r i) → ℚ}
    (hF : P X F) (hc : P X c) :
    P X (fun i => basisDenom (F i) (c i)) := by
  have hFprod : P X (fun i => ∏ a : Fin (r i), ∏ b : Fin (r i), (F i a b).den) := by
    have hrows : P X (fun i => List.ofFn (fun a : Fin (r i) => ∏ b : Fin (r i), (F i a b).den)) := by
      refine hr.ofFn hsr ?_
      intro J Y σ hσ a ha
      have hrow : P Y (fun t => List.ofFn (fun b : Fin (r (σ t)) => (F (σ t) (a t) b).den)) := by
        refine (hr.pull hσ).ofFn (hsr.pull hσ) ?_
        intro K Z τ hτ b hb
        exact (Program.fin_matrix_entry (hF.pull (hσ.trans hτ)) (ha.pull hτ) hb).qden
      exact (ECSolve.Scalar.list_nprod hrow).congr fun t => List.prod_ofFn
    exact (ECSolve.Scalar.list_nprod hrows).congr fun i => List.prod_ofFn
  have hcprod : P X (fun i => ∏ a : Fin (r i), (c i a).den) := by
    have hlist : P X (fun i => List.ofFn (fun a : Fin (r i) => (c i a).den)) := by
      refine hr.ofFn hsr ?_
      intro J Y σ hσ a ha
      exact (Program.fin_entry (hc.pull hσ) ha).qden
    exact (ECSolve.Scalar.list_nprod hlist).congr fun i => List.prod_ofFn
  exact ((P.const X 2).nmul hFprod).nmul hcprod

private theorem P_metricDenom (hr : P X r) (hsr : Small X r)
    {G : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℚ} (hG : P X G) :
    P X (fun i => metricDenom (G i)) := by
  have hrows : P X (fun i => List.ofFn (fun a : Fin (r i) => ∏ b : Fin (r i), (G i a b).den)) := by
    refine hr.ofFn hsr ?_
    intro J Y σ hσ a ha
    have hrow : P Y (fun t => List.ofFn (fun b : Fin (r (σ t)) => (G (σ t) (a t) b).den)) := by
      refine (hr.pull hσ).ofFn (hsr.pull hσ) ?_
      intro K Z τ hτ b hb
      exact (Program.fin_matrix_entry (hG.pull (hσ.trans hτ)) (ha.pull hτ) hb).qden
    exact (ECSolve.Scalar.list_nprod hrow).congr fun t => List.prod_ofFn
  exact (ECSolve.Scalar.list_nprod hrows).congr fun i => List.prod_ofFn

private theorem P_qClamp {U x : I → ℚ} (hU : P X U) (hx : P X x) :
    P X (fun i => qClamp (U i) (x i)) := by
  have hmin := (hU.qle hx).ite hU hx
  refine (((P.const X (1 : ℚ)).qle hmin).ite hmin (P.const X (1 : ℚ))).congr fun i => ?_
  simp only [qClamp, min_def, max_def]

private theorem qClamp_den_le {U x : ℚ} {D : ℕ} (hU : U.den = 1) (hx : x.den ≤ D) (hD : 1 ≤ D) :
    (qClamp U x).den ≤ D := by
  unfold qClamp
  simp only [min_def, max_def]
  split_ifs <;> first | exact hD | exact hx | (rw [hU]; exact hD)

private theorem approxSqrt_den_le (q : ℚ) (l : ℕ) : (approxSqrt q l).den ≤ 2 ^ l := by
  unfold approxSqrt
  split_ifs
  · exact Nat.one_le_two_pow
  · rw [Rat.den_mkRat, if_neg (by positivity)]
    exact Nat.div_le_self _ _

private theorem ratBound_of_abs_and_den {q : ℚ} {u p : ℕ}
    (hq : |(q : ℝ)| ≤ (2 : ℝ) ^ u + 1) (hden : q.den ≤ 2 ^ p) :
    RatBound q (u + p + 4) := by
  refine ⟨?_, hden.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
  have hq2 : |q| ≤ ((2 ^ (u + 1) : ℕ) : ℚ) := by
    have h1 : (2 : ℝ) ^ u + 1 ≤ (2 : ℝ) ^ (u + 1) := by
      rw [pow_succ]; linarith [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := u)]
    have h2 : |(q : ℝ)| ≤ ((2 ^ (u + 1) : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h2
  have hnum : |q.num| ≤ ((2 ^ (u + 1) : ℕ) : ℤ) * (q.den : ℤ) := by
    have h1 := mul_le_mul_of_nonneg_right hq2 (Nat.cast_nonneg q.den)
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℚ) q.den), ← abs_mul,
      Rat.mul_den_eq_num] at h1
    exact_mod_cast h1
  have hnat : q.num.natAbs ≤ 2 ^ (u + 1) * q.den := by
    have : ((q.num.natAbs : ℕ) : ℤ) ≤ ((2 ^ (u + 1) * q.den : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs, Nat.cast_mul]; exact hnum
    exact_mod_cast this
  calc q.num.natAbs ≤ 2 ^ (u + 1) * q.den := hnat
    _ ≤ 2 ^ (u + 1) * 2 ^ p := Nat.mul_le_mul_left _ hden
    _ = 2 ^ (u + p + 1) := by rw [← pow_add]; congr 1; omega
    _ ≤ 2 ^ (u + p + 4) := Nat.pow_le_pow_right (by decide) (by omega)

private theorem doublingLayer_width_le {r J u p₀ j : ℕ}
    (dTab : MinNormTable r) (L0 : DoublingLayer r)
    (hL0_den : ∀ cb a,
      (readLayer L0 cb a).1.den ≤ 2 ^ p₀ ∧
      (readLayer L0 cb a).2.1.den ≤ 2 ^ (p₀ + 2) ∧
      (readLayer L0 cb a).2.2.den ≤ 2 ^ (p₀ + 2))
    (hinv : ∀ cb a,
      1 ≤ (readLayer (doublingLoop dTab J u p₀ L0 j) cb a).1 ∧
      (readLayer (doublingLoop dTab J u p₀ L0 j) cb a).1 ≤ ((2 ^ u : ℕ) : ℚ) ∧
      ‖toComplex (readLayer (doublingLoop dTab J u p₀ L0 j) cb a).2‖ ≤ (2 : ℝ) ^ u + 1) :
    let entryW := (2 * (u + p₀ + 4) + 8) + (4 * (u + p₀ + 6) + 17) + 1
    (encode (doublingLoop dTab J u p₀ L0 j)).width ≤
      vectorWidth (2 ^ r) entryW + vectorWidth (2 ^ r) entryW + 1 := by
  intro entryW
  have hhalf_w (cb : Bool) :
      (encode (if cb then (doublingLoop dTab J u p₀ L0 j).2
               else (doublingLoop dTab J u p₀ L0 j).1)).width ≤
      vectorWidth (2 ^ r) entryW := by
    refine fin_width _ fun aIdx => ?_
    set a := natToBits r aIdx.val
    have hidx_eq : bitsToFin a = aIdx := Fin.ext (bitsToNat_natToBits aIdx.isLt)
    obtain ⟨hm1, hmu, hz_bd⟩ := hinv cb a
    have hread : readLayer (doublingLoop dTab J u p₀ L0 j) cb a =
        (if cb then (doublingLoop dTab J u p₀ L0 j).2
         else (doublingLoop dTab J u p₀ L0 j).1) aIdx := by
      cases cb <;> simp [readLayer, hidx_eq]
    rw [hread] at hm1 hmu hz_bd
    set ent := (if cb then (doublingLoop dTab J u p₀ L0 j).2
                else (doublingLoop dTab J u p₀ L0 j).1) aIdx
    have hm_den : ent.1.den ≤ 2 ^ p₀ := by
      cases j with
      | zero =>
        rw [show ent = readLayer L0 cb a from hread.symm]
        exact (hL0_den cb a).1
      | succ j' =>
        have hstep : ∃ q : ℚ, ent.1 = qClamp ((2 ^ u : ℕ) : ℚ) (approxSqrt q p₀) := by
          cases cb <;> exact ⟨_, rfl⟩
        rcases hstep with ⟨q, hq⟩
        rw [hq]
        exact qClamp_den_le (Rat.den_natCast _) (approxSqrt_den_le q p₀) Nat.one_le_two_pow
    have hz_den : ent.2.1.den ≤ 2 ^ (p₀ + 2) ∧ ent.2.2.den ≤ 2 ^ (p₀ + 2) := by
      cases j with
      | zero =>
        rw [show ent = readLayer L0 cb a from hread.symm]
        exact (hL0_den cb a).2
      | succ j' =>
        have hstep : ∃ z : ℚ × ℚ, ent.2 = dyadicRoundPair z p₀ := by
          cases cb <;> exact ⟨_, rfl⟩
        rcases hstep with ⟨z, hz⟩
        rw [hz]
        exact ⟨(dyadicRound_den_le z.1 (p₀ + 1)).trans (Nat.pow_le_pow_right (by decide) (by omega)),
          (dyadicRound_den_le z.2 (p₀ + 1)).trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
    have hm_abs : |(ent.1 : ℝ)| ≤ (2 : ℝ) ^ u + 1 := by
      have h0 : (0 : ℝ) ≤ (ent.1 : ℝ) := by
        have : (0 : ℚ) ≤ ent.1 := le_trans (by norm_num) hm1
        exact_mod_cast this
      rw [abs_of_nonneg h0]
      have hmuR : (ent.1 : ℝ) ≤ (2 : ℝ) ^ u := by exact_mod_cast hmu
      linarith
    have hm_w : (encode ent.1).width ≤ 2 * (u + p₀ + 4) + 8 := by
      have := (ratBound_of_abs_and_den hm_abs hm_den).width; omega
    have hre_le : |(ent.2.1 : ℝ)| ≤ (2 : ℝ) ^ u + 1 := by
      have h1 := Complex.abs_re_le_norm (toComplex ent.2)
      rw [toComplex_re] at h1
      exact h1.trans hz_bd
    have him_le : |(ent.2.2 : ℝ)| ≤ (2 : ℝ) ^ u + 1 := by
      have h1 := Complex.abs_im_le_norm (toComplex ent.2)
      rw [toComplex_im] at h1
      exact h1.trans hz_bd
    have hz_w : (encode ent.2).width ≤ 4 * (u + p₀ + 6) + 17 := by
      rw [width_encode_prod]
      have w1 := (ratBound_of_abs_and_den hre_le hz_den.1).width
      have w2 := (ratBound_of_abs_and_den him_le hz_den.2).width
      omega
    rw [width_encode_prod]
    dsimp only [entryW]
    omega
  rw [width_encode_prod]
  have w0 := hhalf_w false
  have w1 := hhalf_w true
  simp only [Bool.false_eq_true, ↓reduceIte] at w0
  simp only [↓reduceIte] at w1
  exact Nat.succ_le_succ (Nat.add_le_add w0 w1)

private theorem P_doublingStep (hr : P X r) (hs2r1 : Small X (fun i => 2 ^ (r i)))
    {dTab : ∀ i, MinNormTable (r i)} {J u p₀ idx : I → ℕ} {L : ∀ i, DoublingLayer (r i)}
    (hdTab : P X dTab) (hJ : P X J) (hsJ : Small X J)
    (hu : P X u) (hsu : Small X u) (hp₀ : P X p₀) (hsp₀ : Small X p₀)
    (hidx : P X idx) (hL : P X L) :
    P X (fun i => doublingStep (dTab i) (J i) (u i) (p₀ i) (idx i) (L i)) := by
  have hsr : Small X r := hs2r1.mono fun i => Nat.lt_two_pow_self.le
  have h2r : P X (fun i => 2 ^ (r i)) := (P.const X 2).npow hr hsr
  have hscale : P X (fun i => ((2 ^ (J i - idx i) : ℕ) : ℚ)) :=
    ((P.const X 2).npow (hJ.nsub hidx) (hsJ.sub idx)).qnat
  have hU : P X (fun i => ((2 ^ (u i) : ℕ) : ℚ)) :=
    ((P.const X 2).npow hu hsu).qnat
  have hbuildHalf (cb : Bool) : P X (fun i =>
      if cb then (doublingStep (dTab i) (J i) (u i) (p₀ i) (idx i) (L i)).2
      else (doublingStep (dTab i) (J i) (u i) (p₀ i) (idx i) (L i)).1) := by
    refine Program.fin_vec h2r hs2r1 ?_
    intro K Z τ hτ aIdx haIdx
    have hr' := hr.pull hτ
    have hsr' := hsr.pull hτ
    have h2r' := h2r.pull hτ
    have hs2r1' := hs2r1.pull hτ
    have hdTab' := hdTab.pull hτ
    have hL' := hL.pull hτ
    have hscale' := hscale.pull hτ
    have hU' := hU.pull hτ
    have hp₀' := hp₀.pull hτ
    have hsp₀' := hsp₀.pull hτ
    have ha := P_natToBits hr' hsr' haIdx.finVal
    have hdca : P Z (fun v => readMinNorm (dTab (τ v)) cb (natToBits (r (τ v)) (aIdx v).val)) := by
      cases cb
      · exact Program.fin_entry hdTab'.fst (P_bitsToFin hr' hsr' ha)
      · exact Program.fin_entry hdTab'.snd (P_bitsToFin hr' hsr' ha)
    have hYval : P Z (fun v => ∑ bIdx : Fin (2 ^ (r (τ v))),
        let a := natToBits (r (τ v)) (aIdx v).val
        let b := natToBits (r (τ v)) bIdx.val
        let ab := plusBits a b
        let arg := ((2 ^ (J (τ v) - idx (τ v)) : ℕ) : ℚ) *
          (readMinNorm (dTab (τ v)) cb ab + readMinNorm (dTab (τ v)) false b -
            readMinNorm (dTab (τ v)) cb a)
        approxExpNegPi arg (p₀ (τ v)) *
          ((readLayer (L (τ v)) cb ab).1 * (readLayer (L (τ v)) false b).1)) := by
      refine h2r'.qsumFin hs2r1' ?_
      intro L' W ρ hρ bIdx hbIdx
      have hb := P_natToBits (hr'.pull hρ) (hsr'.pull hρ) hbIdx.finVal
      have hab : P W (fun v => plusBits (natToBits (r (τ (ρ v))) (aIdx (ρ v)).val)
          (natToBits (r (τ (ρ v))) (bIdx v).val)) := by
        refine Program.fin_vec (hr'.pull hρ) (hsr'.pull hρ) ?_
        intro M U μ hμ pos hpos
        have h1 := Program.fin_entry (ha.pull (hρ.trans hμ)) hpos
        have h2 := Program.fin_entry (hb.pull hμ) hpos
        exact (h1.bite h2.bnot h2).congr fun v => by
          dsimp only [plusBits]
          cases natToBits (r (τ (ρ (μ v)))) (aIdx (ρ (μ v))).val (pos v) <;>
          cases natToBits (r (τ (ρ (μ v)))) (bIdx (μ v)).val (pos v) <;> rfl
      have habFin := P_bitsToFin (hr'.pull hρ) (hsr'.pull hρ) hab
      have hbFin := P_bitsToFin (hr'.pull hρ) (hsr'.pull hρ) hb
      have hdab : P W (fun v => readMinNorm (dTab (τ (ρ v))) cb
          (plusBits (natToBits (r (τ (ρ v))) (aIdx (ρ v)).val)
            (natToBits (r (τ (ρ v))) (bIdx v).val))) := by
        cases cb
        · exact Program.fin_entry (hdTab'.pull hρ).fst habFin
        · exact Program.fin_entry (hdTab'.pull hρ).snd habFin
      have hdb := Program.fin_entry (hdTab'.pull hρ).fst hbFin
      have harg := (hscale'.pull hρ).qmul ((hdab.qadd hdb).qsub (hdca.pull hρ))
      have hw := P_approxExpNegPi harg (hp₀'.pull hρ) (hsp₀'.pull hρ)
      have hm1 : P W (fun v => (readLayer (L (τ (ρ v))) cb
          (plusBits (natToBits (r (τ (ρ v))) (aIdx (ρ v)).val)
            (natToBits (r (τ (ρ v))) (bIdx v).val))).1) := by
        cases cb
        · exact (Program.fin_entry (hL'.pull hρ).fst habFin).fst
        · exact (Program.fin_entry (hL'.pull hρ).snd habFin).fst
      have hm2 := (Program.fin_entry (hL'.pull hρ).fst hbFin).fst
      exact hw.qmul (hm1.qmul hm2)
    have hnewM := P_qClamp hU' (P_approxSqrt hYval hp₀' hsp₀')
    have hrhsZ : P Z (fun v => ∑ bIdx : Fin (2 ^ (r (τ v))),
        let a := natToBits (r (τ v)) (aIdx v).val
        let b := natToBits (r (τ v)) bIdx.val
        let ab := plusBits a b
        let arg := ((2 ^ (J (τ v) - idx (τ v)) : ℕ) : ℚ) *
          (readMinNorm (dTab (τ v)) cb ab + readMinNorm (dTab (τ v)) false b -
            readMinNorm (dTab (τ v)) cb a)
        cScale (approxExpNegPi arg (p₀ (τ v)))
          (cMul (readLayer (L (τ v)) cb ab).2 (readLayer (L (τ v)) false b).2)) := by
      refine h2r'.qpairSumFin hs2r1' ?_
      intro L' W ρ hρ bIdx hbIdx
      have hb := P_natToBits (hr'.pull hρ) (hsr'.pull hρ) hbIdx.finVal
      have hab : P W (fun v => plusBits (natToBits (r (τ (ρ v))) (aIdx (ρ v)).val)
          (natToBits (r (τ (ρ v))) (bIdx v).val)) := by
        refine Program.fin_vec (hr'.pull hρ) (hsr'.pull hρ) ?_
        intro M U μ hμ pos hpos
        have h1 := Program.fin_entry (ha.pull (hρ.trans hμ)) hpos
        have h2 := Program.fin_entry (hb.pull hμ) hpos
        exact (h1.bite h2.bnot h2).congr fun v => by
          dsimp only [plusBits]
          cases natToBits (r (τ (ρ (μ v)))) (aIdx (ρ (μ v))).val (pos v) <;>
          cases natToBits (r (τ (ρ (μ v)))) (bIdx (μ v)).val (pos v) <;> rfl
      have habFin := P_bitsToFin (hr'.pull hρ) (hsr'.pull hρ) hab
      have hbFin := P_bitsToFin (hr'.pull hρ) (hsr'.pull hρ) hb
      have hdab : P W (fun v => readMinNorm (dTab (τ (ρ v))) cb
          (plusBits (natToBits (r (τ (ρ v))) (aIdx (ρ v)).val)
            (natToBits (r (τ (ρ v))) (bIdx v).val))) := by
        cases cb
        · exact Program.fin_entry (hdTab'.pull hρ).fst habFin
        · exact Program.fin_entry (hdTab'.pull hρ).snd habFin
      have hdb := Program.fin_entry (hdTab'.pull hρ).fst hbFin
      have harg := (hscale'.pull hρ).qmul ((hdab.qadd hdb).qsub (hdca.pull hρ))
      have hw := P_approxExpNegPi harg (hp₀'.pull hρ) (hsp₀'.pull hρ)
      have hz1 : P W (fun v => (readLayer (L (τ (ρ v))) cb
          (plusBits (natToBits (r (τ (ρ v))) (aIdx (ρ v)).val)
            (natToBits (r (τ (ρ v))) (bIdx v).val))).2) := by
        cases cb
        · exact (Program.fin_entry (hL'.pull hρ).fst habFin).snd
        · exact (Program.fin_entry (hL'.pull hρ).snd habFin).snd
      have hz2 := (Program.fin_entry (hL'.pull hρ).fst hbFin).snd
      exact P_cScale hw (P_cMul hz1 hz2)
    have hnewZ := P_dyadicRoundPair (P_cDivReal hrhsZ hnewM) hp₀' hsp₀'
    exact (hnewM.pair hnewZ).congr fun v => by cases cb <;> rfl
  exact (hbuildHalf false).pair (hbuildHalf true)

private theorem P_doublingLoop (hr : P X r) (hs2r1 : Small X (fun i => 2 ^ (r i)))
    {dTab : ∀ i, MinNormTable (r i)} {J u p₀ : I → ℕ} {L0 : ∀ i, DoublingLayer (r i)}
    (hdTab : P X dTab) (hJ : P X J) (hsJ : Small X J)
    (hu : P X u) (hsu : Small X u) (hp₀ : P X p₀) (hsp₀ : Small X p₀)
    (hL0 : P X L0)
    (hL0_den : ∀ i cb a,
      (readLayer (L0 i) cb a).1.den ≤ 2 ^ (p₀ i) ∧
      (readLayer (L0 i) cb a).2.1.den ≤ 2 ^ (p₀ i + 2) ∧
      (readLayer (L0 i) cb a).2.2.den ≤ 2 ^ (p₀ i + 2))
    (hinv : ∀ i, ∀ j ≤ J i, ∀ cb a,
      1 ≤ (readLayer (doublingLoop (dTab i) (J i) (u i) (p₀ i) (L0 i) j) cb a).1 ∧
      (readLayer (doublingLoop (dTab i) (J i) (u i) (p₀ i) (L0 i) j) cb a).1 ≤ ((2 ^ (u i) : ℕ) : ℚ) ∧
      ‖toComplex (readLayer (doublingLoop (dTab i) (J i) (u i) (p₀ i) (L0 i) j) cb a).2‖ ≤
        (2 : ℝ) ^ (u i) + 1) :
    P X (fun i => doublingLoop (dTab i) (J i) (u i) (p₀ i) (L0 i) (J i)) := by
  refine hJ.loop hsJ (fun i j => doublingLoop (dTab i) (J i) (u i) (p₀ i) (L0 i) j) ?_ hL0 ?_
  · let entryW (i : I) : ℕ :=
      (2 * (u i + p₀ i + 4) + 8) + (4 * (u i + p₀ i + 6) + 17) + 1
    have hentryW_small : Small X entryW := by
      have hup : Small X (fun i => u i + p₀ i) := hsu.add hsp₀
      exact ((((Small.const X 2).mul (hup.add (Small.const X 4))).add (Small.const X 8)).add
        (((Small.const X 4).mul (hup.add (Small.const X 6))).add (Small.const X 17))).succ
    obtain ⟨k, hk⟩ := ((vectorWidth_small hs2r1 hentryW_small).add
      (vectorWidth_small hs2r1 hentryW_small)).succ
    exact ⟨k, fun i j hj => (doublingLayer_width_le (dTab i) (L0 i) (hL0_den i) (hinv i j hj)).trans (hk i)⟩
  · intro J' Y σ hσ idx _ hidx hL
    exact P_doublingStep (hr.pull hσ) (hs2r1.pull hσ) (hdTab.pull hσ) (hJ.pull hσ) (hsJ.pull hσ)
      (hu.pull hσ) (hsu.pull hσ) (hp₀.pull hσ) (hsp₀.pull hσ) hidx hL

private theorem lpL0_den_le {r : ℕ} (F G : Matrix (Fin r) (Fin r) ℚ) (c ξ : Fin r → ℚ) (t : ℕ)
    (cb : Bool) (a : Fin r → Bool) :
    let R_nat := metricDenom G * basisDenom F c ^ 2
    let u := doublingU r R_nat
    let v := doublingV r u
    let J := doublingJ t u v R_nat
    let p₀ := doublingP0 t J v
    (readLayer (lpL0 F G c ξ t) cb a).1.den ≤ 2 ^ p₀ ∧
    (readLayer (lpL0 F G c ξ t) cb a).2.1.den ≤ 2 ^ (p₀ + 2) ∧
    (readLayer (lpL0 F G c ξ t) cb a).2.2.den ≤ 2 ^ (p₀ + 2) := by
  intro R_nat u v J p₀
  have h1 : (readLayer (lpL0 F G c ξ t) cb a).1.den = 1 := by
    cases cb <;> simp [readLayer, lpL0, lpSeedHalf, seedEntry]
  have h2 : ∃ z : ℚ × ℚ, (readLayer (lpL0 F G c ξ t) cb a).2 = dyadicRoundPair z (p₀ + 1) := by
    cases cb <;> exact ⟨_, rfl⟩
  rcases h2 with ⟨z, hz⟩
  rw [h1, hz]
  refine ⟨Nat.one_le_two_pow, ?_, ?_⟩
  · change (dyadicRound z.1 (p₀ + 1 + 1)).den ≤ 2 ^ (p₀ + 2)
    simpa only [Nat.add_assoc] using dyadicRound_den_le z.1 (p₀ + 1 + 1)
  · change (dyadicRound z.2 (p₀ + 1 + 1)).den ≤ 2 ^ (p₀ + 2)
    simpa only [Nat.add_assoc] using dyadicRound_den_le z.2 (p₀ + 1 + 1)

/-- **Main Polynomial-Time Theorem for Part 2 (`linearPhaseEval_P`):**
`linearPhaseEval` is in `BinaryPT.P` whenever `Small X (fun i => 2 ^ (2 * r i))` and `Small X t`! -/
theorem linearPhaseEval_P
    (hr : P X r) (hs2r : Small X (fun i => 2 ^ (2 * r i)))
    {F G : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℚ}
    {c ξ : ∀ i, Fin (r i) → ℚ} {t : I → ℕ}
    (hF : P X F) (hFdet : ∀ i, (F i).det ≠ 0)
    (hG : P X G) (hGpd : ∀ i, ((G i).map (Rat.cast : ℚ → ℝ)).PosDef)
    (hc : P X c) (hξ : P X ξ) (ht : P X t) (hst : Small X t) :
    P X (fun i => linearPhaseEval (F i) (G i) (c i) (ξ i) (t i)) := by
  have hsr : Small X r := hs2r.mono fun i =>
    (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hs2r1 : Small X (fun i => 2 ^ (r i)) :=
    hs2r.mono fun i => Nat.pow_le_pow_right (by decide) (by omega)
  have h2r : P X (fun i => 2 ^ (r i)) := (P.const X 2).npow hr hsr
  have hd₀ := P_basisDenom hr hsr hF hc
  have hg₀ := P_metricDenom hr hsr hG
  have hR_eq : P X (fun i => metricDenom (G i) * basisDenom (F i) (c i) ^ 2) :=
    (hg₀.nmul (hd₀.nmul hd₀)).congr fun i => by ring
  let uF (i : I) := doublingU (r i) (metricDenom (G i) * basisDenom (F i) (c i) ^ 2)
  let vF (i : I) := doublingV (r i) (uF i)
  let JF (i : I) := doublingJ (t i) (uF i) (vF i) (metricDenom (G i) * basisDenom (F i) (c i) ^ 2)
  let p0F (i : I) := doublingP0 (t i) (JF i) (vF i)
  have hu : P X uF := (hr.nadd (hr.nmul hr)).nadd (hr.succ.nmul ((P.const X 1).nadd hR_eq).size)
  have hsu : Small X uF :=
    (hsr.add (hsr.mul hsr)).add (hsr.succ.mul ((P.const X 1).nadd hR_eq).bitSize)
  have hv : P X vF := (hr.nadd ((P.const X 3).nmul hu)).nadd (P.const X 12)
  have hsv : Small X vF := (hsr.add ((Small.const X 3).mul hsu)).add (Small.const X 12)
  have hJarg : P X (fun i => 1 + (metricDenom (G i) * basisDenom (F i) (c i) ^ 2) *
      (t i + uF i + 5 * vF i + 4)) :=
    (P.const X 1).nadd (hR_eq.nmul (((ht.nadd hu).nadd ((P.const X 5).nmul hv)).nadd (P.const X 4)))
  have hJ : P X JF := (P.const X 2).nmul ((P.const X 3).nmax hJarg.clog_two)
  have hsJ : Small X JF := (Small.const X 2).mul ((Small.const X 3).max hJarg.small_clog_two)
  have hp₀ : P X p0F := ht.nadd ((hJ.nadd (P.const X 5)).nmul hv)
  have hsp₀ : Small X p0F := hst.add ((hsJ.add (Small.const X 5)).mul hsv)
  have hD : P X (fun i => intMetric (G i)) := by
    refine Program.fin_matrix hr hsr hr hsr ?_
    intro J' Y σ hσ a b ha hb
    have hGij := Program.fin_matrix_entry (hG.pull hσ) ha hb
    exact hGij.qnum.imul ((hg₀.pull hσ).ndiv hGij.qden).intCast
  have hBhalf : P X (fun i => intHalfBasis (F i) (c i)) := by
    refine Program.fin_matrix hr hsr hr hsr ?_
    intro J' Y σ hσ a b ha hb
    have hFij := Program.fin_matrix_entry (hF.pull hσ) ha hb
    exact hFij.qnum.imul ((hd₀.pull hσ).ndiv ((P.const Y 2).nmul hFij.qden)).intCast
  have hBint : P X (fun i => intFullBasis (F i) (c i)) := by
    refine Program.fin_matrix hr hsr hr hsr ?_
    intro J' Y σ hσ a b ha hb
    exact (P.const Y (2 : ℤ)).imul (Program.fin_matrix_entry (hBhalf.pull hσ) ha hb)
  have hShift : P X (fun i => intShift (F i) (c i)) := by
    refine Program.fin_vec hr hsr ?_
    intro J' Y σ hσ a ha
    have hci := Program.fin_entry (hc.pull hσ) ha
    exact hci.qnum.imul ((hd₀.pull hσ).ndiv hci.qden).intCast
  have hpre := P_preprocessVoronoi hr hs2r hD (fun i => intMetric_intPD (hGpd i))
    hBint (fun i => intFullBasis_det_ne_zero (hFdet i) (c i))
  have hB' := hpre.fst
  have hAvor := hpre.snd
  have hAnz : ∀ i, ∀ w ∈ (preprocessVoronoi (intMetric (G i)) (intFullBasis (F i) (c i))).2, w ≠ 0 :=
    fun i => (preprocessVoronoi_spec (intMetric_intPD (hGpd i))
      (intFullBasis_det_ne_zero (hFdet i) (c i))).2.2.1.ne_zero
  have hSeedHalf (cb : Bool) : P X (fun i => lpSeedHalf (F i) (G i) (c i) (ξ i) (t i) cb) := by
    refine Program.fin_vec h2r hs2r1 ?_
    intro J' Y σ hσ aIdx haIdx
    have hr' := hr.pull hσ
    have hsr' := hsr.pull hσ
    have hs2r' := hs2r.pull hσ
    have hD' := hD.pull hσ
    have hBhalf' := hBhalf.pull hσ
    have hShift' := hShift.pull hσ
    have hB'' := hB'.pull hσ
    have hAvor' := hAvor.pull hσ
    have hd₀' := hd₀.pull hσ
    have hR' := hR_eq.pull hσ
    have hp₀' := hp₀.pull hσ
    have hsp₀' := hsp₀.pull hσ
    have hξ' := hξ.pull hσ
    have ha := P_natToBits hr' hsr' haIdx.finVal
    have hx : P Y (fun u => halfTranslateVec (F (σ u)) (c (σ u)) cb (natToBits (r (σ u)) (aIdx u).val)) := by
      refine Program.fin_vec hr' hsr' ?_
      intro K Z τ hτ idx hidx
      have hterm1 : P Z (fun u => (if cb then intShift (F (σ (τ u))) (c (σ (τ u))) else 0) (idx u)) := by
        cases cb
        · exact P.const Z (0 : ℤ)
        · exact Program.fin_entry (hShift'.pull hτ) hidx
      have hterm2 : P Z (fun u => ∑ j : Fin (r (σ (τ u))),
          intHalfBasis (F (σ (τ u))) (c (σ (τ u))) (idx u) j *
            VoronoiCVP.digit (natToBits (r (σ (τ u))) (aIdx (τ u)).val j)) := by
        refine ECSolve.Det.isumFin (hr'.pull hτ) (hsr'.pull hτ) ?_
        intro L W ρ hρ j hj
        have hM := Program.fin_matrix_entry (hBhalf'.pull (hτ.trans hρ)) (hidx.pull hρ) hj
        have hdig := (Program.fin_entry (ha.pull (hτ.trans hρ)) hj).bite
          (P.const W (1 : ℤ)) (P.const W (0 : ℤ))
        exact hM.imul hdig
      exact hterm1.iadd hterm2
    have hcvp := P_cvp hr' hs2r' hD' (fun u => intMetric_intPD (hGpd (σ u)))
      hr' (fun _ => le_rfl) hAvor' (fun u => hAnz (σ u)) hx
    have hdMinQ := (P_normSqD hr' hsr' hD' hcvp).qmk hR'
    have hties := P_allMinCosetReps hr' hs2r' hD' (fun u => intMetric_intPD (hGpd (σ u)))
      hB'' hAvor' (fun u => hAnz (σ u)) hx
    have hm0 := hties.length.qnat
    have hphases : P Y (fun u => (allMinCosetReps (intMetric (G (σ u)))
        (preprocessVoronoi (intMetric (G (σ u))) (intFullBasis (F (σ u)) (c (σ u)))).1
        (preprocessVoronoi (intMetric (G (σ u))) (intFullBasis (F (σ u)) (c (σ u)))).2
        (halfTranslateVec (F (σ u)) (c (σ u)) cb (natToBits (r (σ u)) (aIdx u).val))).map fun y =>
          approxEE ((∑ idx : Fin (r (σ u)), ξ (σ u) idx * (y idx : ℚ)) / (basisDenom (F (σ u)) (c (σ u)) : ℚ))
            (p0F (σ u) + r (σ u) + 4)) := by
      refine hties.map ?_
      intro K Z τ hτ y _ hy
      have hdot : P Z (fun u => ∑ idx : Fin (r (σ (τ u))), ξ (σ (τ u)) idx * (y u idx : ℚ)) := by
        refine (hr'.pull hτ).qsumFin (hsr'.pull hτ) ?_
        intro L W ρ hρ idx hidx
        exact (Program.fin_entry (hξ'.pull (hτ.trans hρ)) hidx).qmul
          (Program.fin_entry (hy.pull hρ) hidx).qint
      have hangle := hdot.qdiv (hd₀'.pull hτ).qnat
      have hprec := ((hp₀'.pull hτ).nadd (hr'.pull hτ)).nadd (P.const Z 4)
      have hsprec := ((hsp₀'.pull hτ).add (hsr'.pull hτ)).add (Small.const Z 4)
      exact P_approxEE hangle hprec hsprec
    have hz0 := P_dyadicRoundPair hphases.qpairSum hp₀'.succ hsp₀'.succ
    exact hdMinQ.pair (hm0.pair hz0)
  have hsF := hSeedHalf false
  have hsT := hSeedHalf true
  have hdTab : P X (fun i => lpDTab (F i) (G i) (c i) (ξ i) (t i)) :=
    (Program.fin_vec h2r hs2r1 fun {_ _ _} hσ {_} idx =>
      (Program.fin_entry (hsF.pull hσ) idx).fst).pair
    (Program.fin_vec h2r hs2r1 fun {_ _ _} hσ {_} idx =>
      (Program.fin_entry (hsT.pull hσ) idx).fst)
  have hL0 : P X (fun i => lpL0 (F i) (G i) (c i) (ξ i) (t i)) :=
    (Program.fin_vec h2r hs2r1 fun {_ _ _} hσ {_} idx =>
      (Program.fin_entry (hsF.pull hσ) idx).snd).pair
    (Program.fin_vec h2r hs2r1 fun {_ _ _} hσ {_} idx =>
      (Program.fin_entry (hsT.pull hσ) idx).snd)
  have hLJ := P_doublingLoop hr hs2r1 hdTab hJ hsJ hu hsu hp₀ hsp₀ hL0
    (fun i cb a => lpL0_den_le (F i) (G i) (c i) (ξ i) (t i) cb a)
    (fun i => (linearPhaseEval_levels_and_correct (hFdet i) (hGpd i) (c i) (ξ i) (t i)).1)
  have hzeroIdx : P X (fun i => bitsToFin (fun _ : Fin (r i) => false)) :=
    P_bitsToFin hr hsr (Program.fin_vec hr hsr fun {_ _ _} _ {_} _ => P.const _ false)
  have hdTrue0 := Program.fin_entry hdTab.snd hzeroIdx
  have hfactor := P_approxExpNegPi hdTrue0 hp₀ hsp₀
  have hzJ := (Program.fin_entry hLJ.snd hzeroIdx).snd
  exact P_dyadicRoundPair (P_cScale hfactor hzJ) (ht.nadd (P.const X 2)) (hst.add (Small.const X 2))

end LinearPhasePT

end Sqrt12.LinearPhasePT

#print axioms Sqrt12.LinearPhasePT.linearPhaseEval_correct
#print axioms Sqrt12.LinearPhasePT.linearPhaseEval_P
