import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local short multipliers, recovery of all coefficients, and signed CRT

For one residue homomorphism it suffices that one factor kills X - C t
modulo the monic polynomial. Neither separability nor invertibility of a
derivative or a short multiplier in the auxiliary algebra is needed.

The second part proves the signed integer carry formula from the individual
residue equations. It includes the rounding error of summing binary floors.
The choice and norm bounds of the lattice vector are separate hypotheses
in the manuscript. No implementation or bit-complexity proof is given here.
-/

namespace ECIdentity.ShortCRT

open Finset

section Polynomials

open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The divided difference at a root, viewed over any commutative ring.
There is no simple-root assumption. -/
theorem local_annihilator {F U : R[X]} {t : R} (ht : F.IsRoot t)
    (hU : F /ₘ (X - C t) ∣ U) :
    F ∣ (X - C t) * U := by
  obtain ⟨B, rfl⟩ := hU
  rw [← mul_assoc, mul_divByMonic_eq_iff_isRoot.mpr ht]
  exact dvd_mul_right F B

/-- A repeated root makes the square of the local divided difference zero
modulo F. We keep the stronger divisibility statement. -/
theorem repeated_root_square {F : R[X]} {t : R} (ht : (X - C t)^2 ∣ F) :
    F ∣ (F /ₘ (X - C t))^2 := by
  obtain ⟨g, rfl⟩ := ht
  rw [pow_two, mul_assoc, mul_divByMonic_cancel_left _ (monic_X_sub_C t)]
  exact ⟨g, by ring⟩

/-- Any scaled local divided difference can be multiplied by arbitrary
additional factors. -/
theorem block_aggregates {ι : Type*} {s : Finset ι} {i : ι} (hi : i ∈ s)
    (U : ι → R[X]) {F : R[X]} {t : R} (ht : F.IsRoot t)
    (hU : F /ₘ (X - C t) ∣ U i) :
    F ∣ (X - C t) * ∏ j ∈ s, U j :=
  local_annihilator ht (hU.trans (dvd_prod_of_mem U hi))

/-- The full block lattice lies in the annihilator. The coefficient ring
map kills the block modulus W, and D is any lift of the divided difference.
The last term C W * B includes all the W-scaled lattice generators. -/
theorem lattice_factor (φ : R →+* S) (F D B : R[X]) (r W a : R)
    (hW : φ W = 0)
    (hD : D.map φ = (F /ₘ (X - C r)).map φ) :
    F.map φ /ₘ (X - C (φ r)) ∣ (C a * D + C W * B).map φ := by
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_C, hW, map_zero, zero_mul, add_zero,
    hD, map_divByMonic φ (monic_X_sub_C r), Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C]
  exact dvd_mul_left _ _

/-- The product of an arbitrary polynomial by a scalar has the expected
remainder. The scalar need not be a unit. -/
theorem scalar_remainder {F : R[X]} (hF : F.Monic) (A : R[X]) (c : R) :
    (A * C c) %ₘ F = (A %ₘ F) * C c := by
  nontriviality R
  have hd : F ∣ A - A %ₘ F := by
    rw [modByMonic_eq_sub_mul_div, sub_sub_cancel]
    exact dvd_mul_right _ _
  have hdeg : ((A %ₘ F) * C c).degree < F.degree := by
    apply (degree_mul_le _ _).trans_lt
    have hle : (C c).degree ≤ 0 := degree_C_le
    exact (add_le_add le_rfl hle).trans_lt (by
      rw [add_zero]
      exact degree_modByMonic_lt _ hF)
  calc
    _ = ((A %ₘ F) * C c) %ₘ F := by
      apply modByMonic_eq_of_dvd_sub hF
      rw [← sub_mul]
      exact dvd_mul_of_dvd_left hd _
    _ = _ := (modByMonic_eq_self_iff hF).mpr hdeg

/-- A single scalar Z(t) recovers the entire polynomial L, where the
input A is the product before reduction. -/
theorem all_remainders {F A : R[X]} {t : R} (hF : F.Monic)
    (hkill : F ∣ (X - C t) * A) (Z : R[X]) :
    ((A %ₘ F) * (Z %ₘ F)) %ₘ F = (A %ₘ F) * C (Z.eval t) := by
  rw [← mul_modByMonic, ← scalar_remainder hF]
  apply modByMonic_eq_of_dvd_sub hF
  rw [← mul_sub]
  obtain ⟨H, hH⟩ := X_sub_C_dvd_sub_C_eval (a := t) (p := Z)
  rw [hH, ← mul_assoc, mul_comm A]
  exact dvd_mul_of_dvd_left hkill _

/-- Formula (allcoeff), including arbitrary j. Multiplication and remainders
are computed over the original ring and mapped afterwards. -/
theorem allcoeff (φ : R →+* S) {F A : R[X]} {t : S} (hF : F.Monic)
    (hkill : F.map φ ∣ (X - C t) * A.map φ) (Z : R[X]) (j : ℕ) :
    φ ((((A %ₘ F) * (Z %ₘ F)) %ₘ F).coeff j) =
      φ ((A %ₘ F).coeff j) * (Z.map φ).eval t := by
  rw [← coeff_map, ← coeff_map, map_modByMonic φ hF, Polynomial.map_mul,
    map_modByMonic φ hF, map_modByMonic φ hF, all_remainders (hF.map φ) hkill,
    coeff_mul_C]

/-- The one-factor condition for a selected block gives (allcoeff)
simultaneously for all j. The other blocks are unconstrained. -/
theorem allcoeff_from_block {ι : Type*} {s : Finset ι} {i : ι} (hi : i ∈ s)
    (φ : R →+* S) (U : ι → R[X]) {F : R[X]} (hF : F.Monic) {t : S}
    (ht : (F.map φ).IsRoot t)
    (hU : F.map φ /ₘ (X - C t) ∣ (U i).map φ) (Z : R[X]) (j : ℕ) :
    φ (((((∏ k ∈ s, U k) %ₘ F) * (Z %ₘ F)) %ₘ F).coeff j) =
    φ (((∏ k ∈ s, U k) %ₘ F).coeff j) * (Z.map φ).eval t := by
  apply allcoeff φ hF _ Z j
  rw [Polynomial.map_prod]
  exact block_aggregates hi (fun k => (U k).map φ) ht hU

/-- Direct application to a lattice combination in the selected block.
The equation for D modulo W uses an arbitrary polynomial lift J, and
the other basis directions scaled by W are collected in B. -/
theorem allcoeff_lattice {ι : Type*} {s : Finset ι} {i : ι} (hi : i ∈ s)
    (φ : R →+* S) (U : ι → R[X]) {F : R[X]} (hF : F.Monic)
    (r W a : R) (hW : φ W = 0) (ht : (F.map φ).IsRoot (φ r))
    (D B J : R[X]) (hD : D = F /ₘ (X - C r) + C W * J)
    (hU : U i = C a * D + C W * B) (Z : R[X]) (j : ℕ) :
    φ (((((∏ k ∈ s, U k) %ₘ F) * (Z %ₘ F)) %ₘ F).coeff j) =
    φ (((∏ k ∈ s, U k) %ₘ F).coeff j) * (Z.map φ).eval (φ r) := by
  apply allcoeff_from_block hi φ U hF ht _ Z j
  rw [hU]
  apply lattice_factor φ F D B r W a hW
  rw [hD, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    hW, map_zero, zero_mul, add_zero]

end Polynomials

section SignedCRT

/-- P is the product of the selected primes. -/
def modulus (s : Finset ℕ) : ℕ := ∏ j ∈ s, j

/-- The product P / ℓ by omission, so it can be reduced during a rescan. -/
def cofactor (s : Finset ℕ) (ℓ : ℕ) : ℕ := ∏ j ∈ s.erase ℓ, j

/-- The unique nonnegative correction digit for an individual prime.
Only the supplied residues are used in forming the digits. -/
def digit (s : Finset ℕ) (res : ∀ ℓ : ℕ, ZMod ℓ) (ℓ : ℕ) : ℕ :=
  (res ℓ * (cofactor s ℓ : ZMod ℓ)⁻¹).val

theorem mul_cofactor {s : Finset ℕ} {ℓ : ℕ} (hℓ : ℓ ∈ s) :
    ℓ * cofactor s ℓ = modulus s :=
  mul_prod_erase s (fun i => i) hℓ

theorem cofactor_coprime {s : Finset ℕ} (hp : ∀ i ∈ s, Nat.Prime i)
    {ℓ : ℕ} (hℓ : ℓ ∈ s) : (cofactor s ℓ).Coprime ℓ := by
  apply Nat.coprime_prod_left_iff.mpr
  intro j hj
  obtain ⟨hne, hj⟩ := mem_erase.mp hj
  exact (Nat.coprime_primes (hp j hj) (hp ℓ hℓ)).mpr hne

theorem digit_spec {s : Finset ℕ} (hp : ∀ i ∈ s, Nat.Prime i)
    (res : ∀ ℓ : ℕ, ZMod ℓ) {ℓ : ℕ} (hℓ : ℓ ∈ s) :
    digit s res ℓ < ℓ ∧ (digit s res ℓ : ZMod ℓ) * (cofactor s ℓ : ZMod ℓ) = res ℓ := by
  haveI : NeZero ℓ := ⟨(hp ℓ hℓ).ne_zero⟩
  unfold digit
  refine ⟨ZMod.val_lt _, ?_⟩
  rw [ZMod.natCast_zmod_val, mul_assoc, mul_comm _ (cofactor s ℓ : ZMod ℓ),
      ZMod.coe_mul_inv_eq_one _ (cofactor_coprime hp hℓ), mul_one]

/-- Construct the carry from the individual congruences. -/
theorem integral_carry {s : Finset ℕ} (hp : ∀ i ∈ s, Nat.Prime i)
    (u : ℕ → ℕ) (c : ℤ)
    (hc : ∀ ℓ ∈ s, (c : ZMod ℓ) = (u ℓ : ZMod ℓ) * (cofactor s ℓ : ZMod ℓ)) :
    ∃ w : ℤ, (∑ i ∈ s, (u i : ℤ) * cofactor s i) = c + w * modulus s := by
  have hd : (modulus s : ℤ) ∣ (∑ i ∈ s, (u i : ℤ) * cofactor s i) - c := by
    unfold modulus
    rw [Nat.cast_prod]
    apply Finset.prod_dvd_of_coprime
    · intro i hi j hj hne
      exact ((Nat.coprime_primes (hp i hi) (hp j hj)).mpr hne).isCoprime
    intro ℓ hℓ
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, hc ℓ hℓ, Int.cast_sum,
      sum_eq_single_of_mem ℓ hℓ]
    · rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
    intro j _ hne
    have hzero : (cofactor s j : ZMod ℓ) = 0 := by
      unfold cofactor
      rw [Nat.cast_prod]
      exact prod_eq_zero (mem_erase.mpr ⟨Ne.symm hne, hℓ⟩) (ZMod.natCast_self ℓ)
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, hzero, mul_zero]
  obtain ⟨w, hw⟩ := hd
  exact ⟨w, by rw [sub_eq_iff_eq_add.mp hw, mul_comm, add_comm]⟩

theorem rational_carry {s : Finset ℕ} (hp : ∀ i ∈ s, Nat.Prime i)
    (u : ℕ → ℕ) (c w : ℤ)
    (hw : (∑ i ∈ s, (u i : ℤ) * cofactor s i) = c + w * modulus s) :
    (∑ i ∈ s, (u i : ℚ) / i) = w + (c : ℚ) / modulus s := by
  have hP : 0 < (modulus s : ℚ) := by
    exact_mod_cast (show 0 < modulus s from Finset.prod_pos (fun i hi => (hp i hi).pos))
  have hq := congrArg (fun z : ℤ => (z : ℚ)) hw
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_add] at hq
  apply mul_right_cancel₀ hP.ne'
  rw [add_mul, div_mul_cancel₀ _ hP.ne', add_comm, ← hq, sum_mul]
  refine sum_congr rfl ?_
  intro i hi
  have hi' : (i : ℚ) ≠ 0 := by exact_mod_cast (hp i hi).ne_zero
  rw [← mul_cofactor hi, Nat.cast_mul, ← mul_assoc, div_mul_cancel₀ _ hi']

/-- We add only the integer numerators of binary floors. Here d is a
common positive denominator, eventually a power of two. -/
def accumulator (s : Finset ℕ) (u : ℕ → ℕ) (d : ℕ) : ℕ :=
  ∑ i ∈ s, (d * u i) / i

/-- In the application the numerator register never needs to exceed
the number of moduli times the scale, independent of the modulus product. -/
theorem accumulator_le (s : Finset ℕ) (u : ℕ → ℕ) {d : ℕ} (hd : 0 < d)
    (hu : ∀ i ∈ s, u i < i) :
    accumulator s u d ≤ s.card * d := by
  calc
    _ ≤ ∑ _i ∈ s, d := by
      refine sum_le_sum ?_
      intro i hi
      exact le_of_lt ((Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt (hu i hi))).mpr
        (Nat.mul_lt_mul_of_pos_left (hu i hi) hd))
    _ = _ := by rw [sum_const, smul_eq_mul]

/-- The scaled error is one-sided. This statement does not require that
the size of c or of any modulus fit in the numerator register. -/
theorem total_floor_error (s : Finset ℕ) (u : ℕ → ℕ) {d : ℕ} (hd : 0 < d) :
    (accumulator s u d : ℚ) / d ≤ (∑ i ∈ s, (u i : ℚ) / i) ∧
    (∑ i ∈ s, (u i : ℚ) / i) ≤ (accumulator s u d : ℚ) / d + (s.card : ℚ) / d := by
  have hq : 0 < (d : ℚ) := by exact_mod_cast hd
  have term (i : ℕ) :
      (((d*u i)/i : ℕ) : ℚ) ≤ ((u i : ℚ) / i) * d ∧
      ((u i : ℚ) / i) * d ≤ (((d*u i)/i : ℕ) : ℚ) + 1 := by
    have hl := Int.floor_le (((d*u i : ℕ) : ℚ) / i)
    have hr := Int.lt_floor_add_one (((d*u i : ℕ) : ℚ) / i)
    rw [Rat.floor_natCast_div_natCast, ← Int.natCast_ediv, Int.cast_natCast] at hl hr
    rw [show ((u i : ℚ) / i) * d = ((d*u i : ℕ) : ℚ) / i by
      rw [Nat.cast_mul]; ring]
    exact ⟨hl, hr.le⟩
  rw [div_le_iff₀ hq, ← add_div, le_div_iff₀ hq, sum_mul]
  unfold accumulator
  rw [Nat.cast_sum]
  refine ⟨sum_le_sum (fun i _ => (term i).1), ?_⟩
  calc
    _ ≤ ∑ i ∈ s, ((((d*u i)/i : ℕ) : ℚ) + 1) := sum_le_sum (fun i _ => (term i).2)
    _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]

/-- Rounding the binary average can itself be implemented with natural
integer arithmetic. Ties are rounded up, though there are none below. -/
theorem round_integer_ratio (a : ℕ) {d : ℕ} (hd : 0 < d) :
    round ((a : ℚ) / d) = (((2*a+d) / (2*d) : ℕ) : ℤ) := by
  have hn : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [round_eq, show (a : ℚ) / d + 1/2 = ((2*a+d : ℕ) : ℚ) / ((2*d : ℕ) : ℚ) by
    push_cast
    field_simp]
  exact Rat.floor_natCast_div_natCast _ _

/-- If 8|c| ≤ P and d ≥ 8r with r = #s, the floor-sum approximation
differs from the true integer carry by at most 1/4. -/
theorem carry_error {s : Finset ℕ} (hp : ∀ i ∈ s, Nat.Prime i)
    (u : ℕ → ℕ) (c w : ℤ)
    (hw : (∑ i ∈ s, (u i : ℤ) * cofactor s i) = c + w * modulus s)
    (hc : 8 * |c| ≤ (modulus s : ℤ)) {d : ℕ} (hd : 0 < d) (hscale : 8 * s.card ≤ d) :
    |(accumulator s u d : ℚ) / d - w| ≤ 1/4 := by
  have hP : 0 < (modulus s : ℚ) := by
    exact_mod_cast (show 0 < modulus s from prod_pos (fun i hi => (hp i hi).pos))
  have hq : 0 < (d : ℚ) := by exact_mod_cast hd
  have hcq : 8 * |(c : ℚ)| ≤ (modulus s : ℚ) := by exact_mod_cast hc
  have hsq : 8 * (s.card : ℚ) ≤ (d : ℚ) := by exact_mod_cast hscale
  have hm : |(c : ℚ) / modulus s| ≤ 1/8 := by
    rw [abs_div, abs_of_pos hP, div_le_iff₀ hP]
    linarith
  have herr : (s.card : ℚ) / d ≤ 1/8 := by
    rw [div_le_iff₀ hq]
    linarith
  obtain ⟨hlo, hhi⟩ := total_floor_error s u hd
  rw [rational_carry hp u c w hw] at hlo hhi
  obtain ⟨hneg, hpos⟩ := abs_le.mp hm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Binary scale 2^ceil(log₂(8r)), with the empty-set convention d = 1. -/
def scale (s : Finset ℕ) : ℕ := 2 ^ Nat.clog 2 (8 * s.card)

/-- The carry in the low-space CRT, using no rational arithmetic. -/
def carry (s : Finset ℕ) (u : ℕ → ℕ) : ℕ :=
  (2 * accumulator s u (scale s) + scale s) / (2 * scale s)

theorem carry_exact {s : Finset ℕ} (hp : ∀ i ∈ s, Nat.Prime i)
    (u : ℕ → ℕ) (c w : ℤ)
    (hw : (∑ i ∈ s, (u i : ℤ) * cofactor s i) = c + w * modulus s)
    (hc : 8 * |c| ≤ (modulus s : ℤ)) :
    (carry s u : ℤ) = w := by
  have hd : 0 < scale s := by unfold scale; positivity
  have hs : 8 * s.card ≤ scale s := Nat.le_pow_clog (by decide : 1 < 2) _
  have hh := carry_error hp u c w hw hc hd hs
  obtain ⟨hlo, hhi⟩ := abs_le.mp hh
  unfold carry
  rw [← round_integer_ratio _ hd]
  exact round_eq_iff.mpr ⟨by linarith, by linarith⟩

/-- Reconstruct a signed integer given its residues, including c < 0.
The output expression is a sum of terms followed by an integer correction. -/
theorem recover_signed {s : Finset ℕ} (hp : ∀ i ∈ s, Nat.Prime i)
    (res : ∀ ℓ : ℕ, ZMod ℓ) (c : ℤ)
    (hr : ∀ i ∈ s, res i = (c : ZMod i)) (hc : 8 * |c| ≤ (modulus s : ℤ)) :
    (∑ i ∈ s, (digit s res i : ℤ) * cofactor s i) -
      (carry s (digit s res) : ℤ) * modulus s = c := by
  have huv (i : ℕ) (hi : i ∈ s) :
      (c : ZMod i) = (digit s res i : ZMod i) * (cofactor s i : ZMod i) :=
    (hr i hi).symm.trans (digit_spec hp res hi).2.symm
  obtain ⟨w, hw⟩ := integral_carry hp (digit s res) c huv
  rw [carry_exact hp _ c w hw hc, hw, add_sub_cancel_right]

/-- All long products outside the carry may be computed directly in any
target ring, in particular in the residue ring of the original prime. -/
theorem recover_in_ring (R : Type*) [CommRing R] {s : Finset ℕ} (hp : ∀ i ∈ s, Nat.Prime i)
    (res : ∀ ℓ : ℕ, ZMod ℓ) (c : ℤ)
    (hr : ∀ i ∈ s, res i = (c : ZMod i)) (hc : 8 * |c| ≤ (modulus s : ℤ)) :
    (∑ i ∈ s, (digit s res i : R) * ∏ j ∈ s.erase i, (j : R)) -
      (carry s (digit s res) : R) * ∏ j ∈ s, (j : R) = (c : R) := by
  have h := congrArg (fun z : ℤ => (z : R)) (recover_signed hp res c hr hc)
  simpa only [Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast, cofactor,
    modulus, Int.cast_prod, Nat.cast_prod] using h

/-- The natural size bound used to keep only a short binary register. -/
theorem scale_bounds (s : Finset ℕ) :
    0 < scale s ∧ 8 * s.card ≤ scale s ∧ scale s ≤ 16 * s.card + 1 := by
  unfold scale
  refine ⟨by positivity, Nat.le_pow_clog (by decide : 1 < 2) _, ?_⟩
  by_cases h : 1 < 8 * s.card
  · have h₁ := Nat.pow_pred_clog_lt_self 2 h
    cases hv : Nat.clog 2 (8 * s.card) with
    | zero => simp
    | succ a =>
      rw [hv, Nat.pred_succ] at h₁
      rw [pow_succ]
      omega
  rw [Nat.clog_of_right_le_one (le_of_not_gt h), pow_zero]
  omega

/-- Both short registers are controlled by the number of primes alone. -/
theorem register_bounds {s : Finset ℕ} (hp : ∀ i ∈ s, Nat.Prime i)
    (res : ∀ ℓ : ℕ, ZMod ℓ) :
    accumulator s (digit s res) (scale s) ≤ s.card * (16 * s.card + 1) ∧
    carry s (digit s res) ≤ s.card := by
  obtain ⟨hd, _, hupper⟩ := scale_bounds s
  have ha := accumulator_le s (digit s res) hd (fun i hi => (digit_spec hp res hi).1)
  refine ⟨ha.trans (Nat.mul_le_mul_left _ hupper), ?_⟩
  unfold carry
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 * scale s)).mpr
  rw [show (s.card + 1) * (2 * scale s) = 2 * (s.card * scale s) + 2 * scale s by ring]
  omega

/-- The omitted product used in each digit can itself be computed
directly modulo the selected prime. -/
theorem digit_rescan (s : Finset ℕ) (res : ∀ ℓ : ℕ, ZMod ℓ) (i : ℕ) :
    digit s res i = (res i * (∏ j ∈ s.erase i, (j : ZMod i))⁻¹).val := by
  rw [digit, cofactor, Nat.cast_prod]

end SignedCRT

open Polynomial in
/-- Combining the two results for a single coordinate j. The polynomial A
is the product before reduction. For each selected prime, 'kill' follows
from one factor in its block by the preceding local lemmas. Only the one
scalar (Z mod ℓ)(t ℓ) is needed to form the residues for every j. -/
theorem recover_coefficient (R : Type*) [CommRing R] {s : Finset ℕ}
    (hp : ∀ i ∈ s, Nat.Prime i) {F A : ℤ[X]} (hF : F.Monic)
    (t : ∀ ℓ : ℕ, ZMod ℓ)
    (kill : ∀ ℓ ∈ s, F.map (Int.castRingHom (ZMod ℓ)) ∣
      (X - C (t ℓ)) * A.map (Int.castRingHom (ZMod ℓ)))
    (Z : ℤ[X]) (j : ℕ)
    (hc : 8 * |(((A %ₘ F) * (Z %ₘ F)) %ₘ F).coeff j| ≤ (modulus s : ℤ)) :
    let res : ∀ ℓ : ℕ, ZMod ℓ := fun ℓ =>
      ((A %ₘ F).coeff j : ZMod ℓ) * (Z.map (Int.castRingHom (ZMod ℓ))).eval (t ℓ)
    (∑ i ∈ s, (digit s res i : R) * ∏ k ∈ s.erase i, (k : R)) -
      (carry s (digit s res) : R) * ∏ k ∈ s, (k : R) =
      ((((A %ₘ F) * (Z %ₘ F)) %ₘ F).coeff j : R) := by
  intro res
  exact recover_in_ring R hp res _ (fun ℓ hℓ =>
    (allcoeff (Int.castRingHom (ZMod ℓ)) hF (kill ℓ hℓ) Z j).symm) hc

open Polynomial in
/-- End-to-end algebraic identity for the local reconstruction. At the
original root α in the target field, divide by the reduction of A.
The input A denotes the product before reduction. Its nonvanishing at
α and the integer coefficient size bound are hypotheses. -/
theorem recover_target (K : Type*) [Field K] {s : Finset ℕ}
    (hp : ∀ i ∈ s, Nat.Prime i) {F A : ℤ[X]} (hF : F.Monic) (hf : F ≠ 1)
    (t : ∀ ℓ : ℕ, ZMod ℓ)
    (kill : ∀ ℓ ∈ s, F.map (Int.castRingHom (ZMod ℓ)) ∣
      (X - C (t ℓ)) * A.map (Int.castRingHom (ZMod ℓ)))
    (Z : ℤ[X]) (α : K) (hα : F.eval₂ (Int.castRingHom K) α = 0)
    (hA : A.eval₂ (Int.castRingHom K) α ≠ 0)
    (hc : ∀ j < F.natDegree,
      8 * |(((A %ₘ F) * (Z %ₘ F)) %ₘ F).coeff j| ≤ (modulus s : ℤ)) :
    let u : ℕ → ℕ → ℕ := fun j => digit s (fun ℓ =>
      ((A %ₘ F).coeff j : ZMod ℓ) * (Z.map (Int.castRingHom (ZMod ℓ))).eval (t ℓ))
    let coord : ℕ → K := fun j =>
      (∑ i ∈ s, (u j i : K) * ∏ k ∈ s.erase i, (k : K)) -
      (carry s (u j) : K) * ∏ k ∈ s, (k : K)
    (∑ j ∈ range F.natDegree, coord j * α ^ j) / A.eval₂ (Int.castRingHom K) α =
      Z.eval₂ (Int.castRingHom K) α := by
  intro u coord
  let L := ((A %ₘ F) * (Z %ₘ F)) %ₘ F
  have hd : L.natDegree < F.natDegree := natDegree_modByMonic_lt _ hF hf
  rw [div_eq_iff hA, mul_comm (Z.eval₂ _ _)]
  calc
    _ = L.eval₂ (Int.castRingHom K) α := by
      rw [eval₂_eq_sum_range' _ hd]
      refine sum_congr rfl ?_
      intro j hj
      apply congrArg (fun z : K => z * α ^ j)
      exact recover_coefficient K hp hF t kill Z j (hc j (mem_range.mp hj))
    _ = _ := by
      unfold L
      rw [eval₂_modByMonic_eq_self_of_root hα, eval₂_mul,
        eval₂_modByMonic_eq_self_of_root hα, eval₂_modByMonic_eq_self_of_root hα]

end ECIdentity.ShortCRT

#print axioms ECIdentity.ShortCRT.local_annihilator
#print axioms ECIdentity.ShortCRT.repeated_root_square
#print axioms ECIdentity.ShortCRT.block_aggregates
#print axioms ECIdentity.ShortCRT.lattice_factor
#print axioms ECIdentity.ShortCRT.scalar_remainder
#print axioms ECIdentity.ShortCRT.all_remainders
#print axioms ECIdentity.ShortCRT.allcoeff
#print axioms ECIdentity.ShortCRT.allcoeff_from_block
#print axioms ECIdentity.ShortCRT.allcoeff_lattice
#print axioms ECIdentity.ShortCRT.mul_cofactor
#print axioms ECIdentity.ShortCRT.cofactor_coprime
#print axioms ECIdentity.ShortCRT.digit_spec
#print axioms ECIdentity.ShortCRT.integral_carry
#print axioms ECIdentity.ShortCRT.rational_carry
#print axioms ECIdentity.ShortCRT.accumulator_le
#print axioms ECIdentity.ShortCRT.total_floor_error
#print axioms ECIdentity.ShortCRT.round_integer_ratio
#print axioms ECIdentity.ShortCRT.carry_error
#print axioms ECIdentity.ShortCRT.carry_exact
#print axioms ECIdentity.ShortCRT.recover_signed
#print axioms ECIdentity.ShortCRT.recover_in_ring
#print axioms ECIdentity.ShortCRT.scale_bounds
#print axioms ECIdentity.ShortCRT.register_bounds
#print axioms ECIdentity.ShortCRT.digit_rescan
#print axioms ECIdentity.ShortCRT.recover_coefficient
#print axioms ECIdentity.ShortCRT.recover_target
