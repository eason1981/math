import ECSolve.Integral

/-!
# Common denominators and operand sizes

Separating the common denominator from the magnitude is important for
sums over the grid. A partial sum keeps the same denominator regardless
of the order in which its entries are read.
-/

namespace ECSolve.Integral

open Finset BinaryEC BinaryEC.Moment BinaryEC.ThetaBox

/-- The exact denominator d is positive and fits the exponent H. -/
structure Denom (d H : ℕ) : Prop where
  pos : 0 < d
  size : d ≤ 2^H

/-- The multiplication by d in this predicate is only for the proof. -/
structure Height (d B : ℕ) (x : ℂ) : Prop where
  cleared : (d : ℂ) * x ∈ GaussianInt.toComplex.range
  size : ‖x‖ ≤ (2 : ℝ)^B

/-- Reduced binary fractions for the two coordinates. -/
def PairBits (x : Pair) (H : ℕ) : Prop := FractionBits x.1 H ∧ FractionBits x.2 H

theorem PairBits.mono {x : Pair} {H K : ℕ} (hx : PairBits x H) (h : H ≤ K) : PairBits x K :=
  ⟨hx.1.mono h, hx.2.mono h⟩

namespace Denom

variable {d e H K : ℕ}

theorem one : Denom 1 0 := ⟨Nat.one_pos, le_rfl⟩

theorem nat (n : ℕ) (hn : 0 < n) : Denom n n := ⟨hn, Nat.lt_two_pow_self.le⟩

theorem factorial (n : ℕ) : Denom n.factorial (n*n) := by
  refine ⟨Nat.factorial_pos _, ?_⟩
  rw [pow_mul]
  exact (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

theorem mul (hd : Denom d H) (he : Denom e K) : Denom (d*e) (H+K) := by
  refine ⟨Nat.mul_pos hd.pos he.pos, ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul hd.size he.size

theorem pow (hd : Denom d H) (n : ℕ) : Denom (d^n) (H*n) := by
  refine ⟨Nat.pow_pos hd.pos, ?_⟩
  rw [pow_mul]
  exact Nat.pow_le_pow_left hd.size n

theorem mono (hd : Denom d H) (h : H ≤ K) : Denom d K :=
  ⟨hd.pos, hd.size.trans (Nat.pow_le_pow_right (by decide) h)⟩

theorem pi (P : ℕ) :
    Denom (ThetaPoisson.piApprox P).den (6*(25*P+3)^2+2) :=
  ⟨Rat.den_pos _, (ThetaPoisson.piApprox_bits P).2.le⟩

end Denom

namespace Height

variable {d e B C H : ℕ} {x y : ℂ}

theorem mono (hx : Height d B x) (h : B ≤ C) : Height d C x :=
  ⟨hx.cleared, hx.size.trans (pow_le_pow_right₀ (by norm_num) h)⟩

theorem enlarge (hx : Height d B x) (h : d ∣ e) : Height e B x := by
  obtain ⟨k,rfl⟩ := h
  refine ⟨?_,hx.size⟩
  rw [Nat.cast_mul, mul_comm (d : ℂ), mul_assoc]
  exact GaussianInt.toComplex.range.mul_mem (natCast_mem _ _) hx.cleared

theorem mul (hx : Height d B x) (hy : Height e C y) : Height (d*e) (B+C) (x*y) := by
  constructor
  · rw [Nat.cast_mul, mul_mul_mul_comm]
    exact GaussianInt.toComplex.range.mul_mem hx.cleared hy.cleared
  · rw [norm_mul, pow_add]
    exact mul_le_mul hx.size hy.size (norm_nonneg _) (by positivity)

theorem pow (hx : Height d B x) (j : ℕ) : Height (d^j) (B*j) (x^j) := by
  constructor
  · rw [Nat.cast_pow, ← mul_pow]
    exact GaussianInt.toComplex.range.pow_mem hx.cleared j
  · rw [norm_pow, pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) hx.size _

theorem prod {ι : Type*} (s : Finset ι) {f : ι → ℂ}
    (hf : ∀ i ∈ s, Height d B (f i)) :
    Height (d^s.card) (B*s.card) (∏ i ∈ s, f i) := by
  constructor
  · rw [Nat.cast_pow, ← prod_const (s := s), ← prod_mul_distrib]
    exact GaussianInt.toComplex.range.prod_mem fun i hi => (hf i hi).cleared
  · rw [norm_prod, pow_mul, ← prod_const (s := s)]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i hi => (hf i hi).size

theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℂ}
    (hs : s.card ≤ 2^C) (hf : ∀ i ∈ s, Height d B (f i)) :
    Height d (C+B) (∑ i ∈ s, f i) := by
  constructor
  · rw [mul_sum]
    exact GaussianInt.toComplex.range.sum_mem fun i hi => (hf i hi).cleared
  · apply (norm_sum_le s f).trans
    apply (sum_le_sum fun i hi => (hf i hi).size).trans
    rw [sum_const, nsmul_eq_mul, pow_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)

theorem integer {n : ℤ} (hn : |n| ≤ (2 : ℤ)^B) : Height 1 B (n : ℂ) := by
  constructor
  · rw [Nat.cast_one, one_mul]
    exact intCast_mem _ _
  · rw [Complex.norm_intCast]
    exact_mod_cast hn

theorem inv_integer {n : ℤ} (hn : n ≠ 0) (hd : n ∣ (d : ℤ)) :
    Height d 0 (n : ℂ)⁻¹ := by
  constructor
  · obtain ⟨k,hk⟩ := hd
    have he : (d : ℂ) = (n : ℂ) * (k : ℂ) := by exact_mod_cast hk
    rw [he, mul_comm (n : ℂ), mul_assoc, mul_inv_cancel₀ (Int.cast_ne_zero.mpr hn), mul_one]
    exact intCast_mem _ _
  · rw [pow_zero, norm_inv, Complex.norm_intCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_abs hn)

theorem inv_nat {n : ℕ} (hn : 0 < n) (hd : n ∣ d) :
    Height d 0 (n : ℂ)⁻¹ := by
  simpa only [Int.cast_natCast] using inv_integer (d := d) (n := (n : ℤ))
    (by exact_mod_cast hn.ne') (by exact_mod_cast hd)

theorem pi (P : ℕ) : Height (ThetaPoisson.piApprox P).den 2
    (ThetaPoisson.piApprox P : ℂ) := by
  constructor
  · have he := congrArg (fun q : ℚ => (q : ℂ))
      (Rat.den_mul_eq_num (ThetaPoisson.piApprox P))
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at he
    rw [he]
    exact intCast_mem _ _
  · obtain ⟨hl,hu,_⟩ := ThetaPoisson.piApprox_spec P
    rw [Complex.norm_ratCast, abs_of_pos hl]
    exact hu.le.trans (by norm_num)

theorem entry (hx : Height d B x) (hd : Denom d H) : ClearedEntry d (H+B) x := by
  refine ⟨hx.cleared, ?_⟩
  rw [norm_mul, Complex.norm_natCast, pow_add]
  exact mul_le_mul (by exact_mod_cast hd.size) hx.size (norm_nonneg _) (by positivity)

theorem pair {q : Pair} (hx : Height d B (embed (embedPair q))) (hd : Denom d H) :
    PairBits q (H+B) :=
  pair_fractions hd.pos (hd.mono (Nat.le_add_right H B)).size (hx.entry hd)

theorem fraction {q : ℚ} (hx : Height d B (q : ℂ)) (hd : Denom d H) :
    FractionBits q (H+B) := by
  have he : embed (embedPair (q,0)) = (q : ℂ) := by simp [pair_formula]
  rw [← he] at hx
  exact (hx.pair hd).1

end Height

end ECSolve.Integral
