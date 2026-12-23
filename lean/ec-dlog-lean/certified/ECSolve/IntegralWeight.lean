import ECSolve.IntegralHeight

/-!
# Sizes for integer rows and products of quadrature weights

A single denominator clears every weight at a given degree. It is
enough to clear each nonzero integer gap separately by a factorial.
-/

namespace ECSolve.Integral

open Finset BinaryEC BinaryEC.Moment BinaryEC.ThetaBox

variable {D : ℕ}

/-- Exponent for the integers in the row after k affine factors. -/
def rowBits (D k : ℕ) := (D+1)*(D+1) + (D+2)*k

theorem rowBits_step (D k : ℕ) : rowBits D (k+1) = D+1 + rowBits D k + 1 := by
  unfold rowBits
  ring

theorem rowBits_mono {k l : ℕ} (h : k ≤ l) : rowBits D k ≤ rowBits D l :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _

theorem row_mul_size {m : ℕ} (hm : m ≤ D+1) {z : ℤ} {B : ℕ} (hz : |z| ≤ (2 : ℤ)^B) :
    |(m : ℤ)*z| ≤ (2 : ℤ)^(D+1+B) := by
  have he : m ≤ 2^(D+1) := hm.trans Nat.lt_two_pow_self.le
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg m), pow_add]
  exact mul_le_mul (by exact_mod_cast he) hz (abs_nonneg _) (by positivity)

/-- The bound covers all stored indices and the zero padding at D + 1. -/
theorem row_size_bound (l : List (Fin (D+1))) (k : ℕ) :
    |read (row D l) k| ≤ (2 : ℤ)^(rowBits D l.length) := by
  induction l generalizing k with
  | nil =>
    by_cases hk : k ≤ D
    · have hb := (Nat.div_le_self (D+1).factorial (k+1)).trans (Denom.factorial (D+1)).size
      rw [row_nil k hk, abs_of_nonneg (Int.natCast_nonneg _)]
      simp only [rowBits, List.length_nil, Nat.mul_zero, Nat.add_zero]
      exact_mod_cast hb
    · rw [read, Array.getElem?_eq_none (by rw [row_size]; omega), Option.getD_none, abs_zero]
      positivity
  | cons j l ih =>
    by_cases hk : k ≤ D
    · rw [row_cons _ _ k hk, List.length_cons, rowBits_step]
      apply (abs_sub _ _).trans
      apply (add_le_add (row_mul_size (D := D) le_rfl (ih (k+1)))
        (row_mul_size j.isLt.le (ih k))).trans
      rw [pow_succ, mul_two]
    · rw [read, Array.getElem?_eq_none (by rw [row_size]; omega), Option.getD_none, abs_zero]
      positivity

theorem row_operand_size (l : List (Fin (D+1))) (hl : l.length < D)
    (k m : ℕ) (hm : m ≤ D+1) :
    |(m : ℤ)*read (row D l) k| ≤ (2 : ℤ)^(rowBits D D) := by
  apply (row_mul_size hm (row_size_bound l k)).trans
  apply pow_le_pow_right₀ (by norm_num)
  exact (Nat.le_succ _).trans ((rowBits_step D l.length).symm.le.trans (rowBits_mono hl))

theorem difference_bound (i j : Fin (D+1)) :
    |(i.val : ℤ) - (j.val : ℤ)| ≤ ((D+1 : ℕ) : ℤ) := by
  rw [abs_sub_le_iff]
  constructor <;> omega

theorem gap_product_size (i : Fin (D+1)) (s : Finset (Fin (D+1))) :
    |∏ j ∈ s, ((i.val : ℤ) - (j.val : ℤ))| ≤ (2 : ℤ)^((D+1)*s.card) := by
  rw [abs_prod, pow_mul, ← prod_const (s := s)]
  apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro j _
  apply (difference_bound i j).trans
  exact_mod_cast (Nat.lt_two_pow_self (n := D+1)).le

theorem gap_size (i : Fin (D+1)) : |gap i| ≤ (2 : ℤ)^((D+1)*D) := by
  simpa only [gap, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
    Nat.add_sub_cancel] using gap_product_size i (univ.erase i)

theorem gap_dvd (i : Fin (D+1)) :
    gap i ∣ (((D+1).factorial^D : ℕ) : ℤ) := by
  have hcard : (univ.erase i).card = D := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  have hc := prod_const (s := univ.erase i) ((D+1).factorial : ℤ)
  rw [hcard] at hc
  rw [gap, Nat.cast_pow, ← hc]
  apply prod_dvd_prod_of_dvd
  intro j hj
  rw [Int.dvd_natCast]
  apply Nat.dvd_factorial
  · rw [Int.natAbs_pos, sub_ne_zero]
    exact fun he => (mem_erase.mp hj).1 (Fin.ext (Int.ofNat_inj.mp he)).symm
  · apply Int.ofNat_le.mp
    rw [Int.natCast_natAbs]
    exact difference_bound i j

def weightDen (D : ℕ) := (D+1).factorial * (D+1).factorial^D

def weightDenBits (D : ℕ) := (D+1)*(D+1) + ((D+1)*(D+1))*D

def weightBits (D : ℕ) := weightDenBits D + rowBits D D

theorem weight_denom (D : ℕ) : Denom (weightDen D) (weightDenBits D) :=
  (Denom.factorial (D+1)).mul ((Denom.factorial (D+1)).pow D)

theorem raw_weight_height (i : Fin (D+1)) :
    Height (D+1).factorial (rowBits D D)
      ((read (row D (others i)) 0 : ℂ) / ((D+1).factorial : ℂ)) := by
  have hb := row_size_bound (others i) 0
  rw [others_length] at hb
  have he := (Height.integer hb).mul
    (Height.inv_nat (Nat.factorial_pos (D+1)) (dvd_refl _))
  simpa only [div_eq_mul_inv, one_mul, Nat.add_zero] using he

theorem weight_height (i : Fin (D+1)) :
    Height (weightDen D) (rowBits D D) (weight i : ℂ) := by
  have he := (raw_weight_height i).mul (Height.inv_integer (gap_ne_zero i) (gap_dvd i))
  rw [weight, Rat.cast_div, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast,
    Rat.cast_intCast, div_eq_mul_inv _ (gap i : ℂ)]
  exact he

theorem weight_size (i : Fin (D+1)) : FractionBits (weight i) (weightBits D) :=
  (weight_height i).fraction (weight_denom D)

variable {α : Type*}

theorem partial_weight_height (v : α → Fin (D+1)) (s : Finset α) :
    Height (weightDen D ^ s.card) (rowBits D D * s.card)
      ((∏ i ∈ s, weight (v i) : ℚ) : ℂ) := by
  rw [Rat.cast_prod]
  exact Height.prod s (fun i _ => weight_height (v i))

theorem partial_weight_size [Fintype α] (v : α → Fin (D+1)) (s : Finset α) :
    FractionBits (∏ i ∈ s, weight (v i)) (weightBits D * Fintype.card α) := by
  apply ((partial_weight_height v s).fraction ((weight_denom D).pow s.card)).mono
  rw [← add_mul]
  exact Nat.mul_le_mul_left _ s.card_le_univ

theorem tensor_weight_height [Fintype α] (v : α → Fin (D+1)) :
    Height (weightDen D ^ Fintype.card α) (rowBits D D * Fintype.card α)
      (tensorWeight v : ℂ) := by
  simpa only [card_univ, tensorWeight] using partial_weight_height v univ

end ECSolve.Integral
