import ECSolve.IntegralTaylorProgram
import ECSolve.IntegralRat
import ECSolve.IntegralRatList
import Sqrt12.PTKit
import Sqrt12.DampedFilter
import ECIdentity.Doubling
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Certified Polynomial-Time (`BinaryPT.P`) Dyadic & Transcendental Primitives

Implements Part 1 of the executable Appendix A solver:
1. Rational complex arithmetic on `ℚ × ℚ` (`cAdd`, `cSub`, `cMul`, `cConj`, `cDiv`, `cScale`)
   and its complex embedding `toComplex`.
2. `dyadicRound (q : ℚ) (p : ℕ) : ℚ` and `dyadicRoundPair (z : ℚ × ℚ) (p : ℕ) : ℚ × ℚ`:
   rounding to the grid `2^(-p)` with denominator dividing `2^p` and controlled bit-width.
3. `approxSqrt (q : ℚ) (l : ℕ) : ℚ`: scaled integer square root approximating `√q` to `≤ 2^(-l)`.
4. `approxEE (t : ℚ) (l : ℕ) : ℚ × ℚ`: approximates `exp(2πi t)` to complex error `≤ 2^(-l)`.
5. `approxExpNegPi (z : ℚ) (l : ℕ) : ℚ`: approximates `exp(-π z)` (for `z ≥ 0`) to error `≤ 2^(-l)`,
   always lying in `[0, 1]`.

Every operation is 100% computable, proved accurate against `ℝ` / `ℂ`, and proved in `BinaryPT.P`.
-/

namespace Sqrt12.ApproxPT

open ECSolve.TraceCRT.BinaryPT ECSolve.Integral ECSolve.Integral.Program
open BinaryEC BinaryEC.ThetaBox Sqrt12.PTKit

/-! ## Section 1: Rational Complex Arithmetic on `ℚ × ℚ` -/

/-- Embed a rational pair `(a, b)` into `ℂ` as `a + b * I`. -/
noncomputable def toComplex (z : ℚ × ℚ) : ℂ :=
  (z.1 : ℂ) + (z.2 : ℂ) * Complex.I

theorem toComplex_eq_embed (z : ℚ × ℚ) :
    toComplex z = BinaryEC.Moment.embed (BinaryEC.ThetaBox.embedPair z) :=
  (BinaryEC.ThetaBox.pair_formula z).symm

@[simp] theorem toComplex_re (z : ℚ × ℚ) : (toComplex z).re = (z.1 : ℝ) := by
  simp [toComplex]

@[simp] theorem toComplex_im (z : ℚ × ℚ) : (toComplex z).im = (z.2 : ℝ) := by
  simp [toComplex]

def cZero : ℚ × ℚ := (0, 0)
def cOne : ℚ × ℚ := (1, 0)
def cAdd (a b : ℚ × ℚ) : ℚ × ℚ := (a.1 + b.1, a.2 + b.2)
def cSub (a b : ℚ × ℚ) : ℚ × ℚ := (a.1 - b.1, a.2 - b.2)
def cMul (a b : ℚ × ℚ) : ℚ × ℚ := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
def cConj (a : ℚ × ℚ) : ℚ × ℚ := (a.1, -a.2)
def cScale (q : ℚ) (a : ℚ × ℚ) : ℚ × ℚ := (q * a.1, q * a.2)
def cDiv (a b : ℚ × ℚ) : ℚ × ℚ :=
  let d := b.1 * b.1 + b.2 * b.2
  ((a.1 * b.1 + a.2 * b.2) / d, (a.2 * b.1 - a.1 * b.2) / d)
def cDivReal (a : ℚ × ℚ) (r : ℚ) : ℚ × ℚ := (a.1 / r, a.2 / r)

@[simp] theorem toComplex_cZero : toComplex cZero = 0 := by simp [toComplex, cZero]
@[simp] theorem toComplex_cOne : toComplex cOne = 1 := by simp [toComplex, cOne]

theorem toComplex_cAdd (a b : ℚ × ℚ) :
    toComplex (cAdd a b) = toComplex a + toComplex b := by
  simp only [toComplex, cAdd, Rat.cast_add]; ring

theorem toComplex_cSub (a b : ℚ × ℚ) :
    toComplex (cSub a b) = toComplex a - toComplex b := by
  simp only [toComplex, cSub, Rat.cast_sub]; ring

theorem toComplex_cMul (a b : ℚ × ℚ) :
    toComplex (cMul a b) = toComplex a * toComplex b := by
  simpa only [toComplex_eq_embed, cMul, ECSolve.Integral.times] using ECSolve.Integral.times_formula a b

theorem toComplex_cConj (a : ℚ × ℚ) :
    toComplex (cConj a) = starRingEnd ℂ (toComplex a) := by
  apply Complex.ext <;> simp [toComplex, cConj]

theorem toComplex_cScale (q : ℚ) (a : ℚ × ℚ) :
    toComplex (cScale q a) = (q : ℂ) * toComplex a := by
  simp only [toComplex, cScale, Rat.cast_mul]; ring

theorem toComplex_cDivReal (a : ℚ × ℚ) (r : ℚ) :
    toComplex (cDivReal a r) = toComplex a / (r : ℂ) := by
  simp only [toComplex, cDivReal, Rat.cast_div]
  ring

theorem toComplex_cDiv (a b : ℚ × ℚ) (hb : toComplex b ≠ 0) :
    toComplex (cDiv a b) = toComplex a / toComplex b := by
  have hd_ne : ((b.1 * b.1 + b.2 * b.2 : ℚ) : ℂ) ≠ 0 := by
    intro h0
    have hq : b.1 * b.1 + b.2 * b.2 = 0 := by exact_mod_cast h0
    have h1 : b.1 = 0 := by nlinarith
    have h2 : b.2 = 0 := by nlinarith
    exact hb (by simp [toComplex, h1, h2])
  have hprod : toComplex b * toComplex (cConj b) = ((b.1 * b.1 + b.2 * b.2 : ℚ) : ℂ) := by
    rw [← toComplex_cMul]
    apply Complex.ext
    · simp [toComplex, cMul, cConj]
    · simp [toComplex, cMul, cConj]; ring
  rw [eq_div_iff hb]
  calc
    toComplex (cDiv a b) * toComplex b
      = (toComplex (cMul a (cConj b)) / ((b.1 * b.1 + b.2 * b.2 : ℚ) : ℂ)) * toComplex b := by
          congr 1
          simp only [toComplex, cDiv, cMul, cConj, Rat.cast_div, Rat.cast_add, Rat.cast_sub,
            Rat.cast_mul, Rat.cast_neg]
          ring
    _ = toComplex a * (toComplex b * toComplex (cConj b)) / ((b.1 * b.1 + b.2 * b.2 : ℚ) : ℂ) := by
          rw [toComplex_cMul]; ring
    _ = toComplex a := by
          rw [hprod, mul_div_cancel_right₀ _ hd_ne]

theorem toComplex_list_sum (xs : List (ℚ × ℚ)) :
    toComplex xs.sum = (xs.map toComplex).sum := by
  induction xs with
  | nil => simp [toComplex]
  | cons x xs ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons, ← ih]
    change toComplex (cAdd x xs.sum) = _
    exact toComplex_cAdd x xs.sum

theorem toComplex_finsetSum {α : Type*} (s : Finset α) (f : α → ℚ × ℚ) :
    toComplex (∑ i ∈ s, f i) = ∑ i ∈ s, toComplex (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [toComplex]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    change toComplex (cAdd (f a) (∑ i ∈ s, f i)) = _
    exact toComplex_cAdd _ _

section ComplexPT
variable {I : Type} {X : I → Tree} {a b : I → ℚ × ℚ} {q : I → ℚ}

theorem P_cAdd (ha : P X a) (hb : P X b) : P X (fun i => cAdd (a i) (b i)) :=
  (ha.fst.qadd hb.fst).pair (ha.snd.qadd hb.snd)

theorem P_cSub (ha : P X a) (hb : P X b) : P X (fun i => cSub (a i) (b i)) :=
  (ha.fst.qsub hb.fst).pair (ha.snd.qsub hb.snd)

theorem P_cMul (ha : P X a) (hb : P X b) : P X (fun i => cMul (a i) (b i)) :=
  ((ha.fst.qmul hb.fst).qsub (ha.snd.qmul hb.snd)).pair
    ((ha.fst.qmul hb.snd).qadd (ha.snd.qmul hb.fst))

theorem P_cConj (ha : P X a) : P X (fun i => cConj (a i)) :=
  ha.fst.pair ha.snd.qneg

theorem P_cScale (hq : P X q) (ha : P X a) : P X (fun i => cScale (q i) (a i)) :=
  (hq.qmul ha.fst).pair (hq.qmul ha.snd)

theorem P_cDiv (ha : P X a) (hb : P X b) : P X (fun i => cDiv (a i) (b i)) := by
  have hd := (hb.fst.qmul hb.fst).qadd (hb.snd.qmul hb.snd)
  exact (((ha.fst.qmul hb.fst).qadd (ha.snd.qmul hb.snd)).qdiv hd).pair
    (((ha.snd.qmul hb.fst).qsub (ha.fst.qmul hb.snd)).qdiv hd)

theorem P_cDivReal (ha : P X a) (hq : P X q) : P X (fun i => cDivReal (a i) (q i)) :=
  (ha.fst.qdiv hq).pair (ha.snd.qdiv hq)

end ComplexPT

/-! ## Section 2: Dyadic Rounding (`dyadicRound` and `dyadicRoundPair`) -/

/-- Round a rational `q` downward to the dyadic grid `2^(-p) ℤ`. -/
def dyadicRound (q : ℚ) (p : ℕ) : ℚ :=
  mkRat ⌊q * ((2 ^ p : ℕ) : ℚ)⌋ (2 ^ p)

theorem dyadicRound_eq_div (q : ℚ) (p : ℕ) :
    dyadicRound q p = (⌊q * ((2 ^ p : ℕ) : ℚ)⌋ : ℚ) / ((2 ^ p : ℕ) : ℚ) := by
  rw [dyadicRound, Rat.mkRat_eq_div]

theorem dyadicRound_le (q : ℚ) (p : ℕ) : dyadicRound q p ≤ q := by
  rw [dyadicRound_eq_div]
  have hp : (0 : ℚ) < ((2 ^ p : ℕ) : ℚ) := by positivity
  rw [div_le_iff₀ hp]
  exact Int.floor_le (q * ((2 ^ p : ℕ) : ℚ))

theorem dyadicRound_nonneg {q : ℚ} (hq : 0 ≤ q) (p : ℕ) : 0 ≤ dyadicRound q p := by
  rw [dyadicRound_eq_div]
  have hfl : (0 : ℤ) ≤ ⌊q * ((2 ^ p : ℕ) : ℚ)⌋ := Int.floor_nonneg.mpr (by positivity)
  have hflq : (0 : ℚ) ≤ (⌊q * ((2 ^ p : ℕ) : ℚ)⌋ : ℚ) := by exact_mod_cast hfl
  positivity

theorem dyadicRound_le_one {q : ℚ} (hq : q ≤ 1) (p : ℕ) : dyadicRound q p ≤ 1 :=
  (dyadicRound_le q p).trans hq

theorem dyadicRound_error (q : ℚ) (p : ℕ) :
    |((dyadicRound q p : ℚ) : ℝ) - (q : ℝ)| ≤ 1 / (2 : ℝ) ^ p := by
  have h1 : (⌊q * ((2 ^ p : ℕ) : ℚ)⌋ : ℚ) ≤ q * ((2 ^ p : ℕ) : ℚ) := Int.floor_le _
  have h2 : q * ((2 ^ p : ℕ) : ℚ) < (⌊q * ((2 ^ p : ℕ) : ℚ)⌋ : ℚ) + 1 := Int.lt_floor_add_one _
  have hp_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have hcast : ((dyadicRound q p : ℚ) : ℝ) =
      ((⌊q * ((2 ^ p : ℕ) : ℚ)⌋ : ℤ) : ℝ) / (2 : ℝ) ^ p := by
    rw [dyadicRound_eq_div]
    push_cast
    rfl
  have h1r : ((⌊q * ((2 ^ p : ℕ) : ℚ)⌋ : ℤ) : ℝ) ≤ (q : ℝ) * (2 : ℝ) ^ p := by
    exact_mod_cast h1
  have h2r : (q : ℝ) * (2 : ℝ) ^ p < ((⌊q * ((2 ^ p : ℕ) : ℚ)⌋ : ℤ) : ℝ) + 1 := by
    exact_mod_cast h2
  rw [hcast, abs_sub_comm]
  rw [abs_of_nonneg (by rw [sub_nonneg, div_le_iff₀ hp_pos]; exact h1r)]
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hp_pos]
  linarith

theorem dyadicRound_den_dvd (q : ℚ) (p : ℕ) : (dyadicRound q p).den ∣ 2 ^ p := by
  unfold dyadicRound
  have hne : (2 ^ p : ℕ) ≠ 0 := by positivity
  rw [Rat.den_mkRat, if_neg hne]
  exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

theorem dyadicRound_den_le (q : ℚ) (p : ℕ) : (dyadicRound q p).den ≤ 2 ^ p :=
  Nat.le_of_dvd (by positivity) (dyadicRound_den_dvd q p)

theorem dyadicRound_ratBound {q : ℚ} {B : ℕ} (hq : |q| ≤ (B : ℚ)) (p : ℕ) :
    RatBound (dyadicRound q p) (B.size + p + 1) := by
  unfold dyadicRound
  refine RatBound.of_mkRat ?_ ?_ (by positivity)
  · have h1 : (⌊q * ((2 ^ p : ℕ) : ℚ)⌋ : ℚ) ≤ (B : ℚ) * ((2 ^ p : ℕ) : ℚ) := by
      calc (⌊q * ((2 ^ p : ℕ) : ℚ)⌋ : ℚ) ≤ q * ((2 ^ p : ℕ) : ℚ) := Int.floor_le _
        _ ≤ (B : ℚ) * ((2 ^ p : ℕ) : ℚ) :=
            mul_le_mul_of_nonneg_right (le_trans (le_abs_self q) hq) (by positivity)
    have h2 : -((B : ℚ) * ((2 ^ p : ℕ) : ℚ)) - 1 < (⌊q * ((2 ^ p : ℕ) : ℚ)⌋ : ℚ) := by
      have hlo : -(B : ℚ) ≤ q := (abs_le.mp hq).1
      have hm : -(B : ℚ) * ((2 ^ p : ℕ) : ℚ) ≤ q * ((2 ^ p : ℕ) : ℚ) :=
        mul_le_mul_of_nonneg_right hlo (by positivity)
      have hlt := Int.lt_floor_add_one (q * ((2 ^ p : ℕ) : ℚ))
      linarith
    have h1q : ((⌊q * ((2 ^ p : ℕ) : ℚ)⌋ : ℤ) : ℚ) ≤ (((B * 2 ^ p : ℕ) : ℤ) : ℚ) := by
      simpa [Nat.cast_mul] using h1
    have h2q : ((-((B * 2 ^ p : ℕ) : ℤ) - 1 : ℤ) : ℚ) < ((⌊q * ((2 ^ p : ℕ) : ℚ)⌋ : ℤ) : ℚ) := by
      simpa [Nat.cast_mul] using h2
    have h1z : ⌊q * ((2 ^ p : ℕ) : ℚ)⌋ ≤ ((B * 2 ^ p : ℕ) : ℤ) := Int.cast_le.mp h1q
    have h2z : -((B * 2 ^ p : ℕ) : ℤ) - 1 < ⌊q * ((2 ^ p : ℕ) : ℚ)⌋ := Int.cast_lt.mp h2q
    have habs : ⌊q * ((2 ^ p : ℕ) : ℚ)⌋.natAbs ≤ B * 2 ^ p + 1 := by omega
    have hB : B < 2 ^ B.size := Nat.lt_size_self B
    calc ⌊q * ((2 ^ p : ℕ) : ℚ)⌋.natAbs
        ≤ B * 2 ^ p + 1 := habs
      _ ≤ (2 ^ B.size - 1) * 2 ^ p + 1 := by
          have : B ≤ 2 ^ B.size - 1 := by omega
          exact Nat.add_le_add_right (Nat.mul_le_mul_right _ this) 1
      _ ≤ 2 ^ B.size * 2 ^ p + 2 ^ (B.size + p) := by
          have hle1 : (2 ^ B.size - 1) * 2 ^ p ≤ 2 ^ B.size * 2 ^ p :=
            Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          have hle2 : 1 ≤ 2 ^ (B.size + p) := Nat.one_le_two_pow
          omega
      _ = 2 ^ (B.size + p + 1) := by rw [pow_succ, pow_add]; ring
  · exact Nat.pow_le_pow_right (by decide) (by omega)

theorem dyadicRound_width_le {q : ℚ} {B : ℕ} (hq : |q| ≤ (B : ℚ)) (p : ℕ) :
    (encode (dyadicRound q p)).width ≤ 2 * (B.size + p + 1) + 8 := by
  have h := (dyadicRound_ratBound hq p).width
  omega

theorem P_dyadicRound {I : Type} {X : I → Tree} {q : I → ℚ} {p : I → ℕ}
    (hq : P X q) (hp : P X p) (hsp : Small X p) :
    P X (fun i => dyadicRound (q i) (p i)) := by
  have hpow : P X (fun i => (2 : ℕ) ^ (p i)) := (P.const X 2).npow hp hsp
  exact (hq.qmul hpow.qnat).qfloor.qmk hpow

/-- Round a rational complex pair to `2^(-p)` complex error (rounding each coordinate to `p+1` bits). -/
def dyadicRoundPair (z : ℚ × ℚ) (p : ℕ) : ℚ × ℚ :=
  (dyadicRound z.1 (p + 1), dyadicRound z.2 (p + 1))

theorem dyadicRoundPair_error (z : ℚ × ℚ) (p : ℕ) :
    ‖toComplex (dyadicRoundPair z p) - toComplex z‖ ≤ 1 / (2 : ℝ) ^ p := by
  have hdiff : toComplex (dyadicRoundPair z p) - toComplex z =
      (((dyadicRound z.1 (p + 1) : ℚ) : ℝ) - (z.1 : ℝ) : ℂ) +
      (((dyadicRound z.2 (p + 1) : ℚ) : ℝ) - (z.2 : ℝ) : ℂ) * Complex.I := by
    simp only [toComplex, dyadicRoundPair]
    push_cast
    ring
  rw [hdiff]
  calc ‖(((dyadicRound z.1 (p + 1) : ℚ) : ℝ) - (z.1 : ℝ) : ℂ) +
        (((dyadicRound z.2 (p + 1) : ℚ) : ℝ) - (z.2 : ℝ) : ℂ) * Complex.I‖
      ≤ ‖(((dyadicRound z.1 (p + 1) : ℚ) : ℝ) - (z.1 : ℝ) : ℂ)‖ +
        ‖(((dyadicRound z.2 (p + 1) : ℚ) : ℝ) - (z.2 : ℝ) : ℂ) * Complex.I‖ :=
        norm_add_le _ _
    _ = |((dyadicRound z.1 (p + 1) : ℚ) : ℝ) - (z.1 : ℝ)| +
        |((dyadicRound z.2 (p + 1) : ℚ) : ℝ) - (z.2 : ℝ)| := by
        rw [norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 1 / (2 : ℝ) ^ (p + 1) + 1 / (2 : ℝ) ^ (p + 1) :=
        add_le_add (dyadicRound_error z.1 (p + 1)) (dyadicRound_error z.2 (p + 1))
    _ = 1 / (2 : ℝ) ^ p := by rw [pow_succ]; ring

theorem dyadicRoundPair_width_le {z : ℚ × ℚ} {B : ℕ}
    (h1 : |z.1| ≤ (B : ℚ)) (h2 : |z.2| ≤ (B : ℚ)) (p : ℕ) :
    (encode (dyadicRoundPair z p)).width ≤ 4 * (B.size + p + 2) + 17 := by
  rw [dyadicRoundPair, width_encode_prod]
  dsimp only
  have w1 := dyadicRound_width_le h1 (p + 1)
  have w2 := dyadicRound_width_le h2 (p + 1)
  omega

theorem P_dyadicRoundPair {I : Type} {X : I → Tree} {z : I → ℚ × ℚ} {p : I → ℕ}
    (hz : P X z) (hp : P X p) (hsp : Small X p) :
    P X (fun i => dyadicRoundPair (z i) (p i)) :=
  (P_dyadicRound hz.fst hp.succ hsp.succ).pair (P_dyadicRound hz.snd hp.succ hsp.succ)

/-! ## Section 3: Scaled Integer Square Root (`approxSqrt`) -/

/-- Approximate `√q` for `q ≥ 0` to error `≤ 2^(-l)` via scaled integer square root. -/
def approxSqrt (q : ℚ) (l : ℕ) : ℚ :=
  if q ≤ 0 then 0
  else mkRat (Nat.sqrt ⌊q * ((2 ^ (2 * l) : ℕ) : ℚ)⌋.toNat : ℤ) (2 ^ l)

theorem approxSqrt_nonneg (q : ℚ) (l : ℕ) : 0 ≤ approxSqrt q l := by
  unfold approxSqrt
  split_ifs
  · exact le_rfl
  · rw [Rat.mkRat_eq_div]
    positivity

theorem approxSqrt_error {q : ℚ} (hq : 0 ≤ q) (l : ℕ) :
    |((approxSqrt q l : ℚ) : ℝ) - Real.sqrt (q : ℝ)| ≤ 1 / (2 : ℝ) ^ l := by
  unfold approxSqrt
  split_ifs with hle
  · have hq0 : q = 0 := le_antisymm hle hq
    subst hq0
    simp only [Rat.cast_zero, Real.sqrt_zero, sub_self, abs_zero]
    positivity
  · set N : ℕ := ⌊q * ((2 ^ (2 * l) : ℕ) : ℚ)⌋.toNat
    set s : ℕ := Nat.sqrt N
    have hfl_nn : (0 : ℤ) ≤ ⌊q * ((2 ^ (2 * l) : ℕ) : ℚ)⌋ := Int.floor_nonneg.mpr (by positivity)
    have hN_cast : (N : ℤ) = ⌊q * ((2 ^ (2 * l) : ℕ) : ℚ)⌋ := Int.toNat_of_nonneg hfl_nn
    have hN_le : (N : ℝ) ≤ (q : ℝ) * (2 : ℝ) ^ (2 * l) := by
      have h1 : (⌊q * ((2 ^ (2 * l) : ℕ) : ℚ)⌋ : ℚ) ≤ q * ((2 ^ (2 * l) : ℕ) : ℚ) :=
        Int.floor_le _
      rw [← hN_cast] at h1
      exact_mod_cast h1
    have hN_lt : (q : ℝ) * (2 : ℝ) ^ (2 * l) < (N : ℝ) + 1 := by
      have h2 : q * ((2 ^ (2 * l) : ℕ) : ℚ) < (⌊q * ((2 ^ (2 * l) : ℕ) : ℚ)⌋ : ℚ) + 1 :=
        Int.lt_floor_add_one _
      rw [← hN_cast] at h2
      exact_mod_cast h2
    have hs_lo : (s : ℝ) ^ 2 ≤ (N : ℝ) := by
      have h : s * s ≤ N := Nat.sqrt_le N
      rw [sq]; exact_mod_cast h
    have hs_hi : (N : ℝ) + 1 ≤ ((s : ℝ) + 1) ^ 2 := by
      have h : N + 1 ≤ (s + 1) * (s + 1) := Nat.lt_succ_sqrt N
      rw [sq]; exact_mod_cast h
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
    have h2l_sq : ((Real.sqrt (q : ℝ)) * (2 : ℝ) ^ l) ^ 2 = (q : ℝ) * (2 : ℝ) ^ (2 * l) := by
      rw [mul_pow, Real.sq_sqrt hq_nn, ← pow_mul, mul_comm l 2]
    have hlo_sq : (s : ℝ) ^ 2 ≤ (Real.sqrt (q : ℝ) * (2 : ℝ) ^ l) ^ 2 := by
      rw [h2l_sq]; linarith
    have hhi_sq : (Real.sqrt (q : ℝ) * (2 : ℝ) ^ l) ^ 2 < ((s : ℝ) + 1) ^ 2 := by
      rw [h2l_sq]; linarith
    have hnn : 0 ≤ Real.sqrt (q : ℝ) * (2 : ℝ) ^ l := mul_nonneg (Real.sqrt_nonneg _) h2l_pos.le
    have hlo : (s : ℝ) ≤ Real.sqrt (q : ℝ) * (2 : ℝ) ^ l := by
      nlinarith [Nat.cast_nonneg (α := ℝ) s]
    have hhi : Real.sqrt (q : ℝ) * (2 : ℝ) ^ l < (s : ℝ) + 1 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) s]
    have hres : ((mkRat (s : ℤ) (2 ^ l) : ℚ) : ℝ) = (s : ℝ) / (2 : ℝ) ^ l := by
      rw [Rat.mkRat_eq_div]; push_cast; rfl
    rw [hres, abs_sub_comm]
    rw [abs_of_nonneg (by rw [sub_nonneg, div_le_iff₀ h2l_pos]; exact hlo)]
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ h2l_pos]
    linarith

theorem P_approxSqrt {I : Type} {X : I → Tree} {q : I → ℚ} {l : I → ℕ}
    (hq : P X q) (hl : P X l) (hsl : Small X l) :
    P X (fun i => approxSqrt (q i) (l i)) := by
  have h2l := (P.const X 2).nmul hl
  have hs2l := (Small.const X 2).mul hsl
  have hpow2l := (P.const X 2).npow h2l hs2l
  have hpowl := (P.const X 2).npow hl hsl
  have hN := (hq.qmul hpow2l.qnat).qfloor.itoNat
  have hsqrt := P.nsqrt hN
  exact (hq.qle (P.const X (0 : ℚ))).ite (P.const X (0 : ℚ)) (hsqrt.intCast.qmk hpowl)

/-! ## Section 4: Complex Phase `approxEE` (`exp(2πi t)`) -/

/-- Approximate `exp(2πi t)` to complex error `≤ 2^(-l)` via range reduction mod `1`,
Machin `π`, Taylor series, and dyadic rounding. -/
def approxEE (t : ℚ) (l : ℕ) : ℚ × ℚ :=
  let frac := t - (⌊t⌋ : ℚ)
  let piHat := BinaryEC.PiSeries.approx (l + 2)
  let arg : ℚ × ℚ := (0, 2 * piHat * frac)
  dyadicRoundPair (ECSolve.Integral.taylor arg (l + 33)) (l + 1)

theorem approxEE_taylor_eq_unitPhase (t : ℚ) (l : ℕ) :
    toComplex (ECSolve.Integral.taylor (0, 2 * BinaryEC.PiSeries.approx (l + 2) * (t - (⌊t⌋ : ℚ)))
      (l + 33)) =
    BinaryEC.Moment.embed (BinaryEC.ThetaBox.unitPhase (l + 1) t) := by
  rw [toComplex_eq_embed, ECSolve.Integral.taylor_formula, BinaryEC.ThetaBox.unitPhase_formula]
  rw [show BinaryEC.ThetaBox.phaseTerms (l + 1) = (l + 33) + 1 by
    simp [BinaryEC.ThetaBox.phaseTerms]]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [BinaryEC.ThetaBox.pair_formula]
  simp only [Rat.cast_zero, zero_add, BinaryEC.ThetaBox.phaseCoefficient,
    BinaryEC.ThetaBox.phaseFraction]

theorem approxEE_error (t : ℚ) (l : ℕ) :
    ‖toComplex (approxEE t l) - Sqrt12.DampedFilter.ee (t : ℝ)‖ ≤ 1 / (2 : ℝ) ^ l := by
  have hee : Sqrt12.DampedFilter.ee (t : ℝ) = BinaryEC.ThetaPoisson.E ((t : ℝ) : ℂ) := rfl
  rw [hee]
  unfold approxEE
  dsimp only
  set raw := ECSolve.Integral.taylor (0, 2 * BinaryEC.PiSeries.approx (l + 2) * (t - (⌊t⌋ : ℚ)))
    (l + 33)
  have h1 : ‖toComplex (dyadicRoundPair raw (l + 1)) - toComplex raw‖ ≤ 1 / (2 : ℝ) ^ (l + 1) :=
    dyadicRoundPair_error raw (l + 1)
  have h2 : ‖toComplex raw - BinaryEC.ThetaPoisson.E ((t : ℝ) : ℂ)‖ ≤ 1 / (2 : ℝ) ^ (l + 1) := by
    rw [approxEE_taylor_eq_unitPhase, norm_sub_rev]
    exact BinaryEC.ThetaBox.unitPhase_error (l + 1) t
  calc ‖toComplex (dyadicRoundPair raw (l + 1)) - BinaryEC.ThetaPoisson.E ((t : ℝ) : ℂ)‖
      ≤ ‖toComplex (dyadicRoundPair raw (l + 1)) - toComplex raw‖ +
        ‖toComplex raw - BinaryEC.ThetaPoisson.E ((t : ℝ) : ℂ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 1 / (2 : ℝ) ^ (l + 1) + 1 / (2 : ℝ) ^ (l + 1) := add_le_add h1 h2
    _ = 1 / (2 : ℝ) ^ l := by rw [pow_succ]; ring

theorem approxEE_error_phase {V : Type*} [AddCommGroup V] (ξ : V →+ ℝ) (u : V)
    (t : ℚ) (ht : (t : ℝ) = ξ u) (l : ℕ) :
    ‖toComplex (approxEE t l) - ECIdentity.Doubling.phase ξ u‖ ≤ 1 / (2 : ℝ) ^ l := by
  have hph : ECIdentity.Doubling.phase ξ u = Sqrt12.DampedFilter.ee (t : ℝ) := by
    unfold ECIdentity.Doubling.phase Sqrt12.DampedFilter.ee
    rw [ht]
    congr 1
    push_cast
    ring
  rw [hph]
  exact approxEE_error t l

theorem approxEE_norm_le (t : ℚ) (l : ℕ) : ‖toComplex (approxEE t l)‖ ≤ 2 := by
  have h := approxEE_error t l
  have h1 : ‖Sqrt12.DampedFilter.ee (t : ℝ)‖ = 1 := Sqrt12.DampedFilter.norm_ee _
  have h2 : 1 / (2 : ℝ) ^ l ≤ 1 := div_le_self zero_le_one (one_le_pow₀ (by norm_num))
  have h3 := norm_le_norm_sub_add (toComplex (approxEE t l)) (Sqrt12.DampedFilter.ee (t : ℝ))
  linarith

theorem P_piSeries_approx {I : Type} {X : I → Tree} {n : I → ℕ}
    (hn : P X n) (hsn : Small X n) :
    P X (fun i => BinaryEC.PiSeries.approx (n i)) := by
  unfold BinaryEC.PiSeries.approx BinaryEC.PiSeries.length
  have ht := ((P.const X 25).nmul hn).nadd (P.const X 3)
  have hu := ((Small.const X 25).mul hsn).add (Small.const X 3)
  exact (P.const X (4 : ℚ)).qmul ((piPartial_program 2 ht hu).qadd (piPartial_program 3 ht hu))

theorem P_approxEE {I : Type} {X : I → Tree} {t : I → ℚ} {l : I → ℕ}
    (ht : P X t) (hl : P X l) (hsl : Small X l) :
    P X (fun i => approxEE (t i) (l i)) := by
  have hfrac := ht.qsub ht.qfloor.qint
  have hpi := P_piSeries_approx (hl.nadd (P.const X 2)) (hsl.add (Small.const X 2))
  have harg := (P.const X (0 : ℚ)).pair (((P.const X (2 : ℚ)).qmul hpi).qmul hfrac)
  have hN := hl.nadd (P.const X 33)
  have hsN := hsl.add (Small.const X 33)
  exact P_dyadicRoundPair (taylor_program harg hN hsN) hl.succ hsl.succ

/-! ## Section 5: Real Gaussian Weight `approxExpNegPi` (`exp(-π z)`) -/

/-- Approximate `Real.exp (-π * z)` for `z ≥ 0` to error `≤ 2^(-l)`, always returning a value
in `[0, 1]` on the dyadic grid `2^(-(l+2))`. -/
def approxExpNegPi (z : ℚ) (l : ℕ) : ℚ :=
  if z ≤ 0 then 1
  else if (l : ℚ) ≤ z then 0
  else
    let piHat := BinaryEC.PiSeries.approx (l + 2)
    let raw := (ECSolve.Integral.taylor (-piHat * z, 0) (17 * l + 4)).1
    let clamped := max (0 : ℚ) (min (1 : ℚ) raw)
    dyadicRound clamped (l + 2)

theorem approxExpNegPi_bounds (z : ℚ) (l : ℕ) :
    0 ≤ approxExpNegPi z l ∧ approxExpNegPi z l ≤ 1 := by
  unfold approxExpNegPi
  split_ifs
  · exact ⟨by norm_num, le_rfl⟩
  · exact ⟨le_rfl, by norm_num⟩
  · dsimp only
    refine ⟨dyadicRound_nonneg (le_max_left _ _) _,
      dyadicRound_le_one (max_le (by norm_num) (min_le_left _ _)) _⟩

theorem approxExpNegPi_abs_le_one (z : ℚ) (l : ℕ) :
    |((approxExpNegPi z l : ℚ) : ℝ)| ≤ 1 := by
  obtain ⟨h0, h1⟩ := approxExpNegPi_bounds z l
  rw [abs_of_nonneg (by exact_mod_cast h0)]
  exact_mod_cast h1

private theorem exp_neg_pi_of_ge {z : ℝ} {l : ℕ} (hz : (l : ℝ) ≤ z) :
    Real.exp (-Real.pi * z) ≤ 1 / (2 : ℝ) ^ l := by
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have h1 : (l : ℝ) ≤ Real.pi * z := by
    have hl_nn : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
    nlinarith
  have h2 : (2 : ℝ) ^ l ≤ Real.exp (Real.pi * z) := by
    calc (2 : ℝ) ^ l ≤ (Real.exp 1) ^ l :=
          pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le l
      _ = Real.exp (l : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ Real.exp (Real.pi * z) := Real.exp_le_exp.mpr h1
  rw [show -Real.pi * z = -(Real.pi * z) by ring, Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) h2

private theorem clamp01_error {x y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |max 0 (min 1 x) - y| ≤ |x - y| := by
  rcases le_total 1 x with h1 | h1
  · rw [min_eq_left h1, max_eq_right (by norm_num : (0 : ℝ) ≤ 1),
      abs_of_nonneg (sub_nonneg.mpr hy1), abs_of_nonneg (sub_nonneg.mpr (hy1.trans h1))]
    linarith
  · rw [min_eq_right h1]
    rcases le_total 0 x with h0 | h0
    · rw [max_eq_right h0]
    · rw [max_eq_left h0, abs_of_nonpos (sub_nonpos.mpr hy0),
        abs_of_nonpos (sub_nonpos.mpr (h0.trans hy0))]
      linarith

set_option maxRecDepth 1024 in
theorem approxExpNegPi_error {z : ℚ} (hz : 0 ≤ z) (l : ℕ) :
    |((approxExpNegPi z l : ℚ) : ℝ) - Real.exp (-Real.pi * (z : ℝ))| ≤ 1 / (2 : ℝ) ^ l := by
  unfold approxExpNegPi
  split_ifs with hle0 hgel
  · have hz0 : z = 0 := le_antisymm hle0 hz
    subst hz0
    simp only [Rat.cast_one, Rat.cast_zero, mul_zero, Real.exp_zero, sub_self, abs_zero]
    positivity
  · rw [Rat.cast_zero, zero_sub, abs_neg, abs_of_pos (Real.exp_pos _)]
    exact exp_neg_pi_of_ge (by exact_mod_cast hgel)
  · dsimp only
    push Not at hle0 hgel
    set piHat : ℚ := BinaryEC.PiSeries.approx (l + 2)
    set N : ℕ := 17 * l + 4
    set raw : ℚ := (ECSolve.Integral.taylor (-piHat * z, 0) N).1
    set clamped : ℚ := max (0 : ℚ) (min (1 : ℚ) raw)
    obtain ⟨hpi_pos, hpi_lt4, hpi_err⟩ := BinaryEC.PiSeries.spec (l + 2)
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hle0
    have hz_lt : (z : ℝ) < (l : ℝ) := by exact_mod_cast hgel
    -- Step 1: Taylor error for `exp(-(piHat * z))`
    have hraw_re : (raw : ℝ) =
        (∑ j ∈ Finset.range (N + 1), ((-((piHat : ℝ) * (z : ℝ)) : ℂ)) ^ j / (j.factorial : ℂ)).re := by
      have htf := ECSolve.Integral.taylor_formula (-piHat * z, 0) N
      rw [← toComplex_eq_embed] at htf
      have harg : BinaryEC.Moment.embed (BinaryEC.ThetaBox.embedPair (-piHat * z, 0)) =
          (-((piHat : ℝ) * (z : ℝ)) : ℂ) := by
        rw [BinaryEC.ThetaBox.pair_formula]
        simp only [Rat.cast_mul, Rat.cast_neg, Rat.cast_zero, zero_mul, add_zero]
        push_cast; ring
      rw [harg] at htf
      have hre := congrArg Complex.re htf
      simpa only [toComplex_re, raw] using hre
    have hexp_re : Real.exp (-(piHat : ℝ) * (z : ℝ)) =
        (Complex.exp ((-((piHat : ℝ) * (z : ℝ)) : ℂ))).re := by
      rw [show (-((piHat : ℝ) * (z : ℝ)) : ℂ) = (((-(piHat : ℝ) * (z : ℝ)) : ℝ) : ℂ) by
        push_cast; ring, ← Complex.ofReal_exp, Complex.ofReal_re]
    have htail_c :
        ‖Complex.exp ((-((piHat : ℝ) * (z : ℝ)) : ℂ)) -
          ∑ j ∈ Finset.range (N + 1), ((-((piHat : ℝ) * (z : ℝ)) : ℂ)) ^ j / (j.factorial : ℂ)‖ ≤
        1 / (2 : ℝ) ^ (l + 5) := by
      apply (BinaryEC.Moment.exp_tail _ (N + 1)).trans
      have hnorm_arg : ‖(-((piHat : ℝ) * (z : ℝ)) : ℂ)‖ ≤ 4 * (l : ℝ) := by
        rw [norm_neg, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (mul_pos hpi_pos hz_pos)]
        nlinarith
      have hexp_bd : Real.exp (2 * ‖(-((piHat : ℝ) * (z : ℝ)) : ℂ)‖) ≤ (2 : ℝ) ^ (16 * l) := by
        calc Real.exp (2 * ‖(-((piHat : ℝ) * (z : ℝ)) : ℂ)‖)
            ≤ Real.exp (8 * (l : ℝ)) := Real.exp_le_exp.mpr (by linarith)
          _ = (Real.exp 1) ^ (8 * l) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
          _ ≤ ((2 : ℝ) ^ 2) ^ (8 * l) :=
              pow_le_pow_left₀ (Real.exp_nonneg _) (by linarith [Real.exp_one_lt_three]) _
          _ = (2 : ℝ) ^ (16 * l) := by rw [← pow_mul]; congr 1; omega
      refine (div_le_div_of_nonneg_right hexp_bd (by positivity)).trans ?_
      rw [show N + 1 = 16 * l + (l + 5) by omega, pow_add]
      exact le_of_eq (by field_simp)
    have htail : |(raw : ℝ) - Real.exp (-(piHat : ℝ) * (z : ℝ))| ≤ 1 / (2 : ℝ) ^ (l + 5) := by
      rw [abs_sub_comm, hexp_re, hraw_re, ← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans htail_c
    -- Step 2: `π` approximation error
    have hexp_lip : ∀ {a b : ℝ}, a ≤ 0 → b ≤ 0 → |Real.exp a - Real.exp b| ≤ |a - b| := by
      intro a b ha hb
      have hle : ∀ {u v : ℝ}, u ≤ v → v ≤ 0 → Real.exp v - Real.exp u ≤ v - u := by
        intro u v huv hv
        have h1 : 1 + (u - v) ≤ Real.exp (u - v) := by linarith [Real.add_one_le_exp (u - v)]
        have h2 : Real.exp v ≤ 1 := Real.exp_le_one_iff.mpr hv
        have h3 : Real.exp u = Real.exp v * Real.exp (u - v) := by
          rw [← Real.exp_add]; congr 1; ring
        have h4 : 0 ≤ 1 - Real.exp (u - v) := by
          have : Real.exp (u - v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          linarith
        nlinarith [Real.exp_pos v]
      rcases le_total a b with hab | hba
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab)),
          abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
        exact hle hab hb
      · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)),
          abs_of_nonneg (sub_nonneg.mpr hba)]
        exact hle hba ha
    have hpi_diff :
        |Real.exp (-(piHat : ℝ) * (z : ℝ)) - Real.exp (-Real.pi * (z : ℝ))| ≤
        1 / (2 : ℝ) ^ (l + 5) := by
      have hlip := hexp_lip (a := -(piHat : ℝ) * (z : ℝ)) (b := -Real.pi * (z : ℝ))
        (by nlinarith) (by nlinarith [Real.pi_pos])
      refine hlip.trans ?_
      have heq : -(piHat : ℝ) * (z : ℝ) - (-Real.pi * (z : ℝ)) =
          (Real.pi - (piHat : ℝ)) * (z : ℝ) := by ring
      rw [heq, abs_mul, abs_of_pos hz_pos]
      have hl_pow : (l : ℝ) ≤ (2 : ℝ) ^ l := by exact_mod_cast Nat.lt_two_pow_self.le
      calc |Real.pi - (piHat : ℝ)| * (z : ℝ)
          ≤ (1 / (2 : ℝ) ^ (50 * (l + 2))) * (2 : ℝ) ^ l :=
            mul_le_mul hpi_err.le (hz_lt.le.trans hl_pow) hz_pos.le (by positivity)
        _ ≤ 1 / (2 : ℝ) ^ (l + 5) := by
            rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
              ← pow_add]
            exact pow_le_pow_right₀ (by norm_num) (by omega)
    -- Step 3: combine raw error, clamping, and dyadic rounding
    have hraw_err : |(raw : ℝ) - Real.exp (-Real.pi * (z : ℝ))| ≤ 1 / (2 : ℝ) ^ (l + 4) := by
      have htri := abs_sub_le (raw : ℝ) (Real.exp (-(piHat : ℝ) * (z : ℝ)))
        (Real.exp (-Real.pi * (z : ℝ)))
      have hsum : 1 / (2 : ℝ) ^ (l + 5) + 1 / (2 : ℝ) ^ (l + 5) = 1 / (2 : ℝ) ^ (l + 4) := by
        rw [show l + 5 = (l + 4) + 1 by omega, pow_succ]; ring
      linarith
    have hexp_le1 : Real.exp (-Real.pi * (z : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
    have hclamp_cast : ((clamped : ℚ) : ℝ) = max 0 (min 1 (raw : ℝ)) := by
      simp [clamped]
    have hclamp_err : |((clamped : ℚ) : ℝ) - Real.exp (-Real.pi * (z : ℝ))| ≤
        1 / (2 : ℝ) ^ (l + 4) := by
      rw [hclamp_cast]
      exact (clamp01_error (Real.exp_pos _).le hexp_le1).trans hraw_err
    have hround_err : |((dyadicRound clamped (l + 2) : ℚ) : ℝ) - ((clamped : ℚ) : ℝ)| ≤
        1 / (2 : ℝ) ^ (l + 2) := dyadicRound_error clamped (l + 2)
    have htri := abs_sub_le ((dyadicRound clamped (l + 2) : ℚ) : ℝ)
      ((clamped : ℚ) : ℝ) (Real.exp (-Real.pi * (z : ℝ)))
    have hpow : 1 / (2 : ℝ) ^ (l + 2) + 1 / (2 : ℝ) ^ (l + 4) ≤ 1 / (2 : ℝ) ^ l := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
      rw [pow_add, pow_add]
      field_simp
      norm_num
    linarith

theorem approxExpNegPi_width_le (z : ℚ) (l : ℕ) :
    (encode (approxExpNegPi z l)).width ≤ 2 * (l + 4) + 8 := by
  unfold approxExpNegPi
  split_ifs
  · have h1 : (encode (1 : ℚ)).width ≤ 16 := by decide
    omega
  · have h0 : (encode (0 : ℚ)).width ≤ 16 := by decide
    omega
  · dsimp only
    set clamped := max (0 : ℚ) (min (1 : ℚ)
      (ECSolve.Integral.taylor (-BinaryEC.PiSeries.approx (l + 2) * z, 0) (17 * l + 4)).1)
    have hc0 : 0 ≤ clamped := le_max_left _ _
    have hc1 : clamped ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    have habs : |clamped| ≤ (1 : ℕ) := by
      rw [abs_of_nonneg hc0]; simpa using hc1
    have hw := dyadicRound_width_le habs (l + 2)
    have h1size : (1 : ℕ).size = 1 := by decide
    rw [h1size] at hw
    omega

theorem P_approxExpNegPi {I : Type} {X : I → Tree} {z : I → ℚ} {l : I → ℕ}
    (hz : P X z) (hl : P X l) (hsl : Small X l) :
    P X (fun i => approxExpNegPi (z i) (l i)) := by
  have hcond1 := hz.qle (P.const X (0 : ℚ))
  have hcond2 := hl.qnat.qle hz
  have hpi := P_piSeries_approx (hl.nadd (P.const X 2)) (hsl.add (Small.const X 2))
  have harg := (hpi.qneg.qmul hz).pair (P.const X (0 : ℚ))
  have hN := ((P.const X 17).nmul hl).nadd (P.const X 4)
  have hsN := ((Small.const X 17).mul hsl).add (Small.const X 4)
  have hraw := (taylor_program harg hN hsN).fst
  have hmin1 := ((P.const X (1 : ℚ)).qle hraw).ite (P.const X (1 : ℚ)) hraw
  have hclamp : P X (fun i => max (0 : ℚ) (min (1 : ℚ)
      (ECSolve.Integral.taylor (-BinaryEC.PiSeries.approx (l i + 2) * z i, 0)
        (17 * l i + 4)).1)) := by
    refine (((P.const X (0 : ℚ)).qle hmin1).ite hmin1 (P.const X (0 : ℚ))).congr fun i => ?_
    simp only [min_def, max_def]
  have hres := P_dyadicRound hclamp (hl.nadd (P.const X 2)) (hsl.add (Small.const X 2))
  exact hcond1.ite (P.const X (1 : ℚ)) (hcond2.ite (P.const X (0 : ℚ)) hres)

end Sqrt12.ApproxPT

#print axioms Sqrt12.ApproxPT.dyadicRound_error
#print axioms Sqrt12.ApproxPT.P_dyadicRound
#print axioms Sqrt12.ApproxPT.dyadicRoundPair_error
#print axioms Sqrt12.ApproxPT.P_dyadicRoundPair
#print axioms Sqrt12.ApproxPT.approxSqrt_error
#print axioms Sqrt12.ApproxPT.P_approxSqrt
#print axioms Sqrt12.ApproxPT.approxEE_error
#print axioms Sqrt12.ApproxPT.P_approxEE
#print axioms Sqrt12.ApproxPT.approxExpNegPi_error
#print axioms Sqrt12.ApproxPT.P_approxExpNegPi
