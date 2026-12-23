import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Ring

/-!
# Rational weights for a degree-bounded cube rule

The nodes lie in the half-open unit interval. To integrate a Lagrange
basis polynomial we append its linear factors one at a time. Each row
stores the moments against powers of X multiplied by the common factorial.
Only the first D + 1 entries of a row are needed. They are computed once
per factor, using integer arithmetic.
-/

namespace ECSolve.Integral

open Finset Polynomial

variable {D : ℕ}

/-- The D + 1 distinct rational evaluation nodes. -/
def node (i : Fin (D+1)) : ℚ := (i.val : ℚ) / ((D+1 : ℕ) : ℚ)

theorem node_injective (D : ℕ) : Function.Injective (node (D := D)) := by
  intro i j h
  have hn : ((D+1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  unfold node at h
  rw [div_eq_div_iff hn hn] at h
  exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ hn h))

/-- Indices used in the product for the i-th basis polynomial. -/
def others (i : Fin (D+1)) := (List.finRange (D+1)).erase i

@[simp] theorem others_length (i : Fin (D+1)) : (others i).length = D := by
  rw [others, List.length_erase_of_mem (List.mem_finRange i), List.length_finRange]
  rfl

theorem others_toFinset (i : Fin (D+1)) : (others i).toFinset = univ.erase i := by
  ext j
  rw [others, List.mem_toFinset, (List.nodup_finRange _).mem_erase_iff,
    mem_erase]
  simp

/-- Rows are dense and have exactly D + 1 entries. -/
def read (a : Array ℤ) (k : ℕ) : ℤ := a[k]?.getD 0

def row (D : ℕ) : List (Fin (D+1)) → Array ℤ
  | [] =>
    let scale := (D+1).factorial
    Array.ofFn fun k : Fin (D+1) => ((scale / (k.val+1) : ℕ) : ℤ)
  | j :: l =>
    let a := row D l
    Array.ofFn fun k : Fin (D+1) =>
      ((D+1 : ℕ) : ℤ) * read a (k.val+1) - (j.val : ℤ) * read a k.val

@[simp] theorem row_size (l : List (Fin (D+1))) : (row D l).size = D+1 := by
  cases l <;> simp [row]

theorem row_nil (k : ℕ) (hk : k ≤ D) :
    read (row D []) k = (((D+1).factorial / (k+1) : ℕ) : ℤ) := by
  simp only [row, read, Array.getElem?_ofFn, dif_pos (Nat.lt_succ_of_le hk), Option.getD_some]

theorem row_cons (j : Fin (D+1)) (l : List (Fin (D+1))) (k : ℕ) (hk : k ≤ D) :
    read (row D (j :: l)) k =
      ((D+1 : ℕ) : ℤ) * read (row D l) (k+1) - (j.val : ℤ) * read (row D l) k := by
  simp only [row, read, Array.getElem?_ofFn, dif_pos (Nat.lt_succ_of_le hk), Option.getD_some]

/-- Integer denominator of the i-th basis polynomial. -/
def gap (i : Fin (D+1)) : ℤ :=
  ∏ j ∈ univ.erase i, ((i.val : ℤ) - (j.val : ℤ))

theorem gap_ne_zero (i : Fin (D+1)) : gap i ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr ?_
  exact fun he => (mem_erase.mp hj).1 (Fin.ext (Int.ofNat_inj.mp he)).symm

/-- A rational quadrature weight, computed without polynomial operations. -/
def weight (i : Fin (D+1)) : ℚ :=
  (read (row D (others i)) 0 : ℚ) / ((D+1).factorial : ℚ) / (gap i : ℚ)

noncomputable section

/-- Integration on the span of the first D + 1 monomials. -/
def moment (D : ℕ) (p : ℚ[X]) : ℚ :=
  ∑ k ∈ range (D+1), p.coeff k / ((k+1 : ℕ) : ℚ)

theorem moment_X_pow (k : ℕ) (hk : k ≤ D) :
    moment D (X^k) = 1 / ((k+1 : ℕ) : ℚ) := by
  simp [moment, coeff_X_pow, ite_div, Nat.lt_succ_of_le hk]

theorem moment_sub (p q : ℚ[X]) : moment D (p-q) = moment D p - moment D q := by
  simp only [moment, coeff_sub, sub_div, sum_sub_distrib]

theorem moment_scale (c : ℚ) (p : ℚ[X]) : moment D (C c * p) = c * moment D p := by
  simp only [moment, coeff_C_mul, mul_div_assoc, mul_sum]

theorem moment_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) :
    moment D (∑ i ∈ s, f i) = ∑ i ∈ s, moment D (f i) := by
  simp only [moment, finsetSum_coeff, div_eq_mul_inv, sum_mul]
  exact sum_comm

def linear (j : Fin (D+1)) : ℚ[X] :=
  C ((D+1 : ℕ) : ℚ) * X - C (j.val : ℚ)

theorem row_correct (l : List (Fin (D+1))) (k : ℕ) (hk : k + l.length ≤ D) :
    (read (row D l) k : ℚ) = ((D+1).factorial : ℚ) *
      moment D (X^k * (l.map linear).prod) := by
  induction l generalizing k with
  | nil =>
    rw [List.length_nil, Nat.add_zero] at hk
    rw [row_nil k hk, Int.cast_natCast, Nat.cast_div_charZero
      (Nat.dvd_factorial (Nat.succ_pos _) (Nat.succ_le_succ hk)), List.map_nil,
      List.prod_nil, mul_one, moment_X_pow k hk, mul_one_div]
  | cons j l ih =>
    rw [List.length_cons] at hk
    rw [row_cons _ _ _ (by omega), Int.cast_sub, Int.cast_mul, Int.cast_mul,
      Int.cast_natCast, Int.cast_natCast, ih (k+1) (by omega), ih k (by omega),
      List.map_cons, List.prod_cons]
    have he : (X : ℚ[X])^k * (linear j * (l.map linear).prod) =
        C ((D+1 : ℕ) : ℚ) * (X^(k+1) * (l.map linear).prod) -
        C (j.val : ℚ) * (X^k * (l.map linear).prod) := by
      rw [linear, pow_succ]
      ring
    rw [he, moment_sub, moment_scale, moment_scale]
    ring

theorem basis_factor (i j : Fin (D+1)) :
    Lagrange.basisDivisor (node i) (node j) =
      C (((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℚ)⁻¹ * linear j := by
  have hn : ((D+1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hl : linear j = C ((D+1 : ℕ) : ℚ) * (X - C (node j)) := by
    rw [linear, mul_sub, ← map_mul, node, mul_div_cancel₀ _ hn]
  rw [hl, ← mul_assoc, ← map_mul, Lagrange.basisDivisor]
  congr 2
  rw [node, node, ← sub_div, inv_div, Int.cast_sub, Int.cast_natCast,
    Int.cast_natCast, div_eq_mul_inv, mul_comm]

theorem basis_eq (i : Fin (D+1)) :
    Lagrange.basis univ node i =
      C (gap i : ℚ)⁻¹ * ((others i).map linear).prod := by
  have hd : (others i).Nodup := (List.nodup_finRange _).erase i
  rw [Lagrange.basis, ← List.prod_toFinset linear hd,
    others_toFinset]
  simp only [basis_factor, prod_mul_distrib, ← map_prod, prod_inv_distrib, gap, Int.cast_prod]

theorem weight_eq (i : Fin (D+1)) :
    weight i = moment D (Lagrange.basis univ node i) := by
  have hn : ((D+1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  rw [weight, row_correct _ _ (by simp), mul_div_cancel_left₀ _ hn,
    basis_eq, moment_scale, div_eq_mul_inv, mul_comm, pow_zero, one_mul]

/-- Exactness on every power up to degree D. -/
theorem integrate_power (D k : ℕ) (hk : k ≤ D) :
    (∑ i : Fin (D+1), weight i * node i ^ k) = 1 / ((k+1 : ℕ) : ℚ) := by
  have hd : (X^k : ℚ[X]).degree < (univ : Finset (Fin (D+1))).card := by
    rw [degree_X_pow, card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le hk
  have he := Lagrange.eq_interpolate (node_injective D).injOn hd
  rw [← moment_X_pow k hk, he, Lagrange.interpolate_apply, moment_sum]
  apply sum_congr rfl
  intro i _
  rw [moment_scale, eval_pow, eval_X, weight_eq, mul_comm]

end

end ECSolve.Integral
