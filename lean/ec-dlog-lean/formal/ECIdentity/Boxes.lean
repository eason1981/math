import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring

/-!
# Finite algebra of the four boxes in the Lambert expansion

All calculations take place in a commutative ring with a nilpotent parameter
`t` and an arbitrary unit `z`. This includes the truncated series rings used
in the proof. In particular we never invert `1 - z`, or a theta value.

The four boxes have a common expression `fourBoxes`. The proof below uses
a finite coefficient calculation for the pole-removed Lambert identity
and finite Gaussian binomial recurrences for the Jacobi triple product.
`normalized_product_iff` identifies the unique regular quotient.
`normalized_at_one` gives its exact value at the removable pole.

This file does not formalize the identification of Tate coordinates on
a given curve or the complexity of computing the sums.
-/

namespace ECIdentity.Boxes

open Finset

variable {R : Type*} [CommRing R]

/-- The triangular power appearing in a pair of theta terms. -/
def tri (j : ℕ) : ℕ := j * (j + 1) / 2

lemma tri_succ (j : ℕ) : tri (j+1) = tri j + (j+1) := by
  unfold tri
  have : (j+1) * (j+1+1) = j * (j+1) + 2 * (j+1) := by ring
  omega

lemma tri_add (j n : ℕ) : tri (j+n) = tri j + tri n + j*n := by
  induction n with
  | zero => simp [tri]
  | succ n ih =>
    rw [← Nat.add_assoc, tri_succ, ih, tri_succ]
    ring

lemma le_tri (j : ℕ) : j ≤ tri j := by
  cases j with
  | zero => exact Nat.zero_le _
  | succ j => rw [tri_succ]; omega

def A (t : R) (j : ℕ) : R := (-1:R)^j * t^tri j

lemma A_zero (t : R) : A t 0 = 1 := by simp [A, tri]

lemma A_succ (t : R) (j : ℕ) : A t (j+1) = -t^(j+1) * A t j := by
  rw [A, tri_succ, pow_add, pow_succ (-1:R), A]
  ring

lemma A_add (t : R) (j n : ℕ) : A t (j+n) = A t j * A t n * t^(j*n) := by
  simp only [A, tri_add, pow_add]
  ring

lemma A_vanish {t : R} {M j : ℕ} (ht : t^(M+1) = 0) (hj : M < j) :
    A t j = 0 := by
  have h := pow_eq_zero_of_le (le_trans hj (le_tri j)) ht
  simp only [A, h, mul_zero]

/-- Laurent monomials are defined at all units, including one. -/
def zp (z : Rˣ) (i : ℤ) : R := ↑(z ^ i)

lemma zp_add (z : Rˣ) (i j : ℤ) : zp z (i+j) = zp z i * zp z j := by
  simp [zp, zpow_add]

@[simp] lemma zp_one (i : ℤ) : zp (1 : Rˣ) i = 1 := by simp [zp]

lemma zp_step (z : Rˣ) (i : ℤ) : zp z (i+1) = zp z i * (z : R) := by
  rw [zp_add]
  simp [zp]

/-- Pair the rectangle coordinates with their common parity bit. -/
theorem rectangle_eq_triangle {S : Type*} [AddCommMonoid S]
    (M : ℕ) (f : ℕ → ℤ → S) (hf : ∀ j u, M < j → f j u = 0) :
    (∑ ε ∈ range 2, ∑ a ∈ range (M+1), ∑ c ∈ range (M+1),
      f (a+c+ε) ((a:ℤ)-c)) =
    ∑ j ∈ range (M+1), ∑ u ∈ Icc (-(j:ℤ)) (j:ℤ), f j u := by
  let rect := range 2 ×ˢ (range (M+1) ×ˢ range (M+1))
  let val (p : ℕ × ℕ × ℕ) := f (p.2.1 + p.2.2 + p.1) ((p.2.1:ℤ)-p.2.2)
  let good := rect.filter (fun p => p.2.1+p.2.2+p.1 ≤ M)
  have htrim : ∑ p ∈ good, val p = ∑ p ∈ rect, val p := by
    apply sum_subset (filter_subset _ _)
    intro p hp hbad
    have : ¬ p.2.1+p.2.2+p.1 ≤ M := fun h => hbad (mem_filter.mpr ⟨hp,h⟩)
    exact hf _ _ (by omega)
  have hrect : ∑ p ∈ rect, val p =
      ∑ ε ∈ range 2, ∑ a ∈ range (M+1), ∑ c ∈ range (M+1),
          f (a+c+ε) ((a:ℤ)-c) := by
    simp only [rect, sum_product, val]
  rw [← hrect, ← htrim]
  let U (j : ℕ) := Icc (-(j:ℤ)) (j:ℤ)
  rw [sum_sigma' (range (M+1)) U f]
  let φ (p : ℕ × ℕ × ℕ) : Σ _ : ℕ, ℤ :=
    ⟨p.2.1 + p.2.2 + p.1, (p.2.1:ℤ)-p.2.2⟩
  let ψ (p : Σ _ : ℕ, ℤ) :=
    (((p.1:ℤ)+p.2).toNat % 2, ((p.1:ℤ)+p.2).toNat / 2, ((p.1:ℤ)-p.2).toNat / 2)
  refine sum_bij' (fun p _ => φ p) (fun p _ => ψ p) ?_ ?_ ?_ ?_ (by intros; rfl)
  · rintro ⟨e,a,c⟩ h
    simp only [good, rect, mem_filter, mem_product, mem_range] at h
    simp only [φ, mem_sigma, U, mem_Icc, mem_range]
    omega
  · rintro ⟨j,u⟩ h
    simp only [mem_sigma, U, mem_Icc, mem_range] at h
    simp only [ψ, good, rect, mem_filter, mem_product, mem_range]
    omega
  · rintro ⟨e,a,c⟩ h
    simp only [good, rect, mem_filter, mem_product, mem_range] at h
    simp only [ψ, φ, Prod.mk.injEq]
    omega
  · rintro ⟨j,u⟩ h
    simp only [mem_sigma, U, mem_Icc, mem_range] at h
    apply Sigma.ext
    · simp only [ψ, φ]
      omega
    · apply heq_of_eq
      simp only [ψ, φ]
      omega

/-- Integer interval translated to a natural range. -/
lemma icc_shift {S : Type*} [AddCommMonoid S] (j : ℕ) (f : ℤ → S) :
    ∑ i ∈ Icc (-(j:ℤ)) (j:ℤ), f i =
      ∑ k ∈ range (2*j+1), f ((k:ℤ)-j) := by
  symm
  refine sum_bij' (fun k _ => (k:ℤ)-j) (fun i _ => (i+j).toNat)
    ?_ ?_ ?_ ?_ (by intros; rfl) <;>
    simp only [mem_Icc, mem_range] <;> intros <;> omega

/-- A Laurent block with no variable denominator, even at `z = 1`. -/
def block (z : Rˣ) (b j : ℕ) : R :=
  ∑ u ∈ Icc (-(j:ℤ)) (j:ℤ), ∑ r ∈ range b, zp z ((b:ℤ)*u+r)

theorem block_cancel (z : Rˣ) (b j : ℕ) :
    (1-(z:R)) * block z b j = zp z ((b:ℤ)*(-j : ℤ)) - zp z ((b:ℤ)*(j+1:ℤ)) := by
  let f (k : ℕ) := zp z ((b:ℤ)*((k:ℤ)-j))
  have hrow (k : ℕ) :
      (1-(z:R)) * (∑ r ∈ range b, zp z ((b:ℤ)*((k:ℤ)-j)+r)) = f k - f (k+1) := by
    let g (r : ℕ) := zp z ((b:ℤ)*((k:ℤ)-j)+r)
    have h0 : g 0 = f k := by simp [g, f]
    have hb : g b = f (k+1) := by
      unfold f g
      push_cast
      congr 1
      ring
    rw [← h0, ← hb, ← sum_range_sub' g b, mul_sum]
    refine sum_congr rfl ?_
    intro r _
    simp only [g, Nat.cast_add, Nat.cast_one, ← add_assoc]
    rw [zp_step]
    ring
  rw [block, icc_shift, mul_sum]
  simp_rw [hrow]
  rw [sum_range_sub' f]
  simp only [f, Nat.cast_zero, zero_sub, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  congr 3
  ring

/-- Coefficient of `Z^l` in theta, written without division of integer exponents. -/
def B (t : R) (l : ℤ) : R :=
  if l ≤ 0 then A t (-l).toNat else -A t (l-1).toNat

@[simp] lemma B_neg (t : R) (j : ℕ) : B t (-(j:ℤ)) = A t j := by
  simp [B]

@[simp] lemma B_pos (t : R) (j : ℕ) : B t (j+1:ℤ) = -A t j := by
  rw [B, if_neg (by omega)]
  simp

/-- In both halves the actual exponents are the same linear and quadratic
integer-valued polynomials. In particular no parity test is needed in a box. -/
lemma B_quadratic (t : R) (l : ℤ) :
    B t l = zp (-1:Rˣ) l * t^((l*(l-1)).toNat / 2) := by
  by_cases h : l ≤ 0
  · obtain ⟨j,rfl⟩ : ∃ j : ℕ, l = -(j:ℤ) := ⟨(-l).toNat,by omega⟩
    have hi : (-1 : Rˣ)⁻¹ = -1 := by
      apply inv_eq_of_mul_eq_one_right
      simp
    rw [B_neg, show -(j:ℤ)*(-j-1) = ((j*(j+1):ℕ):ℤ) by push_cast; ring,
        Int.toNat_natCast, zp, zpow_neg, zpow_natCast, ← inv_pow, hi]
    simp [A, tri]
  · obtain ⟨j,rfl⟩ : ∃ j : ℕ, l = (j:ℤ)+1 := ⟨(l-1).toNat,by omega⟩
    rw [B_pos, show ((j:ℤ)+1)*(j+1-1) = ((j*(j+1):ℕ):ℤ) by push_cast; ring,
        Int.toNat_natCast, zp_step, zp, zpow_natCast]
    simp [A, tri]

lemma B_outside {t : R} {M : ℕ} (ht : t^(M+1) = 0) (l : ℤ)
    (hl : l < -(M:ℤ) ∨ (M+1:ℤ) < l) : B t l = 0 := by
  rw [B]
  split
  · exact A_vanish ht (by omega)
  · rw [A_vanish ht (by omega), neg_zero]

lemma B_reflect (t : R) (l : ℤ) : B t (1-l) = -B t l := by
  by_cases h : l ≤ 0
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, l = -(j:ℤ) := ⟨(-l).toNat, by omega⟩
    rw [show 1 - -(j:ℤ) = (j:ℤ)+1 by omega, B_pos, B_neg]
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, l = (j:ℤ)+1 := ⟨(l-1).toNat, by omega⟩
    rw [show 1 - ((j:ℤ)+1) = -(j:ℤ) by omega, B_pos, B_neg, neg_neg]

lemma B_step_right (t : R) (j : ℕ) :
    B t ((j:ℤ)+1) = -t^j * B t (j:ℤ) := by
  cases j with
  | zero => simp [B, A_zero]
  | succ j =>
    rw [B_pos, A_succ, Nat.cast_succ, B_pos]
    ring

lemma B_step_left (t : R) (j : ℕ) :
    B t (-(j:ℤ)) = -t^j * B t (-(j:ℤ)+1) := by
  rw [show -(j:ℤ)+1 = 1-j by omega, B_reflect,
      show -(j:ℤ) = 1 - ((j:ℤ)+1) by omega, B_reflect, B_step_right]
  ring

def spanIdx (M : ℕ) := Icc (-(M:ℤ)) (M+1:ℤ)

lemma pair_idx {S : Type*} [AddCommMonoid S] (M : ℕ) (f : ℤ → S) :
    ∑ l ∈ spanIdx M, f l =
      ∑ j ∈ range (M+1), (f (-(j:ℤ)) + f (j+1:ℤ)) := by
  let idx (p : ℕ × ℕ) : ℤ := if p.2 = 0 then -(p.1:ℤ) else (p.1:ℤ)+1
  let inv (i : ℤ) : ℕ × ℕ := if i ≤ 0 then ((-i).toNat,0) else ((i-1).toNat,1)
  trans ∑ p ∈ (range (M+1)) ×ˢ (range 2), f (idx p)
  · symm
    refine sum_bij' (fun p _ => idx p) (fun i _ => inv i) ?_ ?_ ?_ ?_ (by intros; rfl)
    · rintro ⟨j,e⟩ h
      simp only [mem_product, mem_range] at h
      simp only [spanIdx, mem_Icc, idx]
      split <;> omega
    · intro i h
      simp only [spanIdx, mem_Icc] at h
      simp only [inv]
      split <;> simp only [mem_product, mem_range] <;> omega
    · rintro ⟨j,e⟩ h
      simp only [mem_product, mem_range] at h
      simp only [idx, inv]
      split_ifs <;> simp only [Prod.mk.injEq] <;> omega
    · intro i h
      simp only [spanIdx, mem_Icc] at h
      simp only [idx, inv]
      split <;> simp only [if_true, Nat.one_ne_zero, if_false] <;> omega
  · rw [sum_product]
    refine sum_congr rfl ?_
    intro j _
    simp [sum_range_succ, idx]

lemma sum_B_zero (t : R) (M : ℕ) : ∑ l ∈ spanIdx M, B t l = 0 := by
  rw [pair_idx]
  simp

def theta (M : ℕ) (t : R) (z : Rˣ) (b : ℕ) : R :=
  ∑ l ∈ spanIdx M, B t l * zp z ((b:ℤ)*l)

def geomTheta (M : ℕ) (t : R) (z : Rˣ) (b : ℕ) : R :=
  ∑ j ∈ range (M+1), A t j * block z b j

lemma geomTheta_cancel (M : ℕ) (t : R) (z : Rˣ) (b : ℕ) :
    (1-(z:R)) * geomTheta M t z b = theta M t z b := by
  rw [theta, pair_idx, geomTheta, mul_sum]
  refine sum_congr rfl ?_
  intro j _
  rw [mul_left_comm, block_cancel, B_neg, B_pos]
  ring

/-- The two parity boxes. The extra terms have triangular power greater than M. -/
def rectSum (M : ℕ) (t : R) (z : Rˣ) (b : ℕ) : R :=
  ∑ ε ∈ range 2, ∑ a ∈ range (M+1), ∑ c ∈ range (M+1), ∑ r ∈ range b,
    A t (a+c+ε) * zp z ((b:ℤ)*((a:ℤ)-c)+r)

theorem rectSum_eq {M : ℕ} {t : R} (ht : t^(M+1) = 0) (z : Rˣ) (b : ℕ) :
    rectSum M t z b = geomTheta M t z b := by
  let f (j : ℕ) (u : ℤ) := ∑ r ∈ range b, A t j * zp z ((b:ℤ)*u+r)
  have hv : ∀ (j : ℕ) (u : ℤ), M < j → f j u = 0 := by
    intro j u h
    simp [f, A_vanish ht h]
  rw [rectSum, rectangle_eq_triangle M f hv, geomTheta]
  simp only [f, block, mul_sum]

/-- The possible power in a positive or reflected Lambert term. -/
def K (t : R) (ν k : ℕ) : R := A t ν * t^(ν*k)

lemma K_outside {M ν k : ℕ} {t : R} (ht : t^(M+1) = 0) (hν : 1 ≤ ν)
    (hout : M < ν ∨ M < k) : K t ν k = 0 := by
  rcases hout with h|h
  · rw [K, A_vanish ht h, zero_mul]
  · have h1 : M+1 ≤ ν*k := by
      have := Nat.mul_le_mul_right k hν
      omega
    rw [K, pow_eq_zero_of_le h1 ht, mul_zero]

lemma K_merge (t : R) (j ν : ℕ) : A t j * K t ν j = A t (j+ν) := by
  rw [A_add, K, Nat.mul_comm ν j, mul_assoc]

/-- Positive and negative geometric tails, in two rectangular boxes. -/
def tailBox (M : ℕ) (t : R) (z : Rˣ) (b : ℕ) (shift : ℕ → ℤ) : R :=
  ∑ l ∈ spanIdx M, ∑ ν ∈ Icc 1 M, ∑ k ∈ range (M+1),
    B t l * K t ν k * zp z ((b:ℤ)*l+shift k)

def tail (M : ℕ) (t : R) (z : Rˣ) : R :=
  ∑ ν ∈ Icc 1 M, ∑ k ∈ range (M+1),
    K t ν k * (zp z k - zp z (-(k:ℤ)-1))

def fourBoxes (M : ℕ) (t : R) (z : Rˣ) (b : ℕ) : R :=
  rectSum M t z b + (tailBox M t z b (fun k => k) -
                     tailBox M t z b (fun k => -(k:ℤ)-1))

theorem fourBoxes_eq {M : ℕ} {t : R} (ht : t^(M+1) = 0) (z : Rˣ) (b : ℕ) :
    fourBoxes M t z b = geomTheta M t z b + theta M t z b * tail M t z := by
  rw [fourBoxes, rectSum_eq ht, theta, tail, sum_mul]
  congr 1
  simp only [tailBox, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl ?_
  intro l _
  refine sum_congr rfl ?_
  intro ν _
  refine sum_congr rfl ?_
  intro k _
  rw [zp_add, zp_add]
  ring

/-! The reciprocal identity. No analytic convergence or division in R is needed. -/

def half (M : ℕ) (t : R) (n : ℕ) : R :=
  ∑ ν ∈ range (M+1), K t ν n

lemma half_eq (M : ℕ) (t : R) (n : ℕ) :
    half M t n = 1 + ∑ ν ∈ Icc 1 M, K t ν n := by
  have h : range (M+1) = insert 0 (Icc 1 M) := by
    ext i
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [half, h, sum_insert (by simp)]
  simp [K, A_zero]

lemma half_trunc {M : ℕ} {t : R} (ht : t^(M+1) = 0) {n : ℕ} (h : M ≤ n) :
    half M t n = 1 := by
  rw [half_eq]
  have hz (ν : ℕ) (hν : ν ∈ Icc 1 M) : K t ν n = 0 := by
    have hν' := (mem_Icc.mp hν).1
    have hk := Nat.mul_le_mul_right n hν'
    have htri := le_tri ν
    rw [K, A, mul_assoc, ← pow_add, pow_eq_zero_of_le (by omega) ht, mul_zero]
  rw [sum_eq_zero hz, add_zero]

lemma K_step (t : R) (ν n : ℕ) :
    K t (ν+1) n = -t^(n+1) * K t ν (n+1) := by
  rw [K, K, A_succ]
  calc
    _ = -A t ν * t^(ν+1+(ν+1)*n) := by rw [pow_add]; ring
    _ = -A t ν * t^(n+1+ν*(n+1)) := by congr 2; ring
    _ = _ := by rw [pow_add]; ring

lemma half_shift {M : ℕ} {t : R} (ht : t^(M+1) = 0) (n : ℕ) :
    half M t n = 1 - t^(n+1) * half M t (n+1) := by
  have h : ∑ ν ∈ range (M+1), K t (ν+1) n = ∑ ν ∈ range M, K t (ν+1) n := by
    rw [sum_range_succ, K_outside ht (by omega : 1 ≤ M+1) (Or.inl (by omega)), add_zero]
  rw [half, sum_range_succ', ← h]
  simp only [K_step, ← mul_sum]
  have h0 : K t 0 n = 1 := by simp [K, A_zero]
  rw [h0, half]
  ring

/-- Laurent coefficients of the Lambert expression, including the geometric pole. -/
def D (M : ℕ) (t : R) (n : ℤ) : R :=
  if 0 ≤ n then half M t n.toNat else 1 - half M t (-n-1).toNat

@[simp] lemma D_pos (M : ℕ) (t : R) (n : ℕ) :
    D M t n = half M t n := by simp [D]

@[simp] lemma D_neg (M : ℕ) (t : R) (n : ℕ) :
    D M t (-(n:ℤ)-1) = 1 - half M t n := by
  rw [D, if_neg (by omega)]
  congr 2
  omega

lemma D_reflect (M : ℕ) (t : R) (n : ℤ) :
    D M t (-n-1) = 1 - D M t n := by
  by_cases h : 0 ≤ n
  · obtain ⟨j,rfl⟩ : ∃ j : ℕ, n = (j:ℤ) := ⟨n.toNat,by omega⟩
    rw [D_neg, D_pos]
  · obtain ⟨j,rfl⟩ : ∃ j : ℕ, n = -(j:ℤ)-1 := ⟨(-n-1).toNat,by omega⟩
    rw [show -(-(j:ℤ)-1)-1 = (j:ℤ) by omega, D_neg, D_pos]
    ring

lemma D_step_right {M : ℕ} {t : R} (ht : t^(M+1) = 0) (n : ℕ) :
    D M t ((n:ℤ)-1) - 1 = -t^n * D M t n := by
  cases n with
  | zero =>
    have h := D_reflect M t 0
    simp only [Nat.cast_zero, pow_zero, neg_zero] at h ⊢
    rw [h]
    ring
  | succ n =>
    rw [Nat.cast_succ, add_sub_cancel_right, D_pos, half_shift ht n,
        ← Nat.cast_succ, D_pos]
    ring

lemma D_step_left {M : ℕ} {t : R} (ht : t^(M+1) = 0) (n : ℕ) :
    D M t (-(n:ℤ)) = -t^n * (D M t (-(n:ℤ)-1) - 1) := by
  have h := D_reflect M t ((n:ℤ)-1)
  rw [show -((n:ℤ)-1)-1 = -(n:ℤ) by omega] at h
  rw [h, D_reflect]
  have h' := D_step_right ht n
  rw [show 1-D M t ((n:ℤ)-1) = -(D M t ((n:ℤ)-1)-1) by ring, h']
  ring

/-- The finite functional equation, arranged with nonnegative powers of t. -/
lemma coefficient_step {M : ℕ} {t : R} (ht : t^(M+1) = 0) (k : ℕ) (l : ℤ) :
    t^k * (B t l * D M t (k-l)) =
      B t (l+1) * (D M t (k-(l+1)) - 1) := by
  by_cases hl : l ≤ 0
  · obtain ⟨j,rfl⟩ : ∃ j : ℕ, l = -(j:ℤ) := ⟨(-l).toNat, by omega⟩
    rw [show (k:ℤ) - -j = ((k+j : ℕ):ℤ) by omega,
        show (k:ℤ) - (-j+1) = ((k+j : ℕ):ℤ) - 1 by omega, D_step_right ht,
        B_step_left, pow_add]
    ring
  obtain ⟨j,rfl⟩ : ∃ j : ℕ, l = (j:ℤ) := ⟨l.toNat,by omega⟩
  by_cases hj : j ≤ k
  · obtain ⟨u,rfl⟩ : ∃ u, k = j+u := ⟨k-j, by omega⟩
    rw [show ((j+u:ℕ):ℤ)-j = (u:ℤ) by omega,
        show ((j+u:ℕ):ℤ)-(j+1) = (u:ℤ)-1 by omega,
        D_step_right ht, B_step_right, pow_add]
    ring
  · obtain ⟨u,rfl⟩ : ∃ u, j = k+u := ⟨j-k, by omega⟩
    rw [show (k:ℤ)-((k+u:ℕ):ℤ) = -(u:ℤ) by omega,
        show (k:ℤ)-(((k+u:ℕ):ℤ)+1) = -(u:ℤ)-1 by omega,
        D_step_left ht, B_step_right, pow_add]
    ring

lemma shift_span {S : Type*} [AddCommGroup S] (M : ℕ) (f : ℤ → S)
    (h₁ : f (-(M:ℤ)) = 0) (h₂ : f (M+2:ℤ) = 0) :
    ∑ l ∈ spanIdx M, f (l+1) = ∑ l ∈ spanIdx M, f l := by
  let g (k : ℕ) := f ((k:ℤ)-M)
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  trans ∑ k ∈ range (2*M+2), (g (k+1)-g k)
  · symm
    refine sum_bij' (fun k _ => (k:ℤ)-M) (fun i _ => (i+M).toNat)
      ?_ ?_ ?_ ?_ ?_
    · simp only [spanIdx, mem_Icc, mem_range]; intros; omega
    · simp only [spanIdx, mem_Icc, mem_range]; intros; omega
    · simp only [mem_range]; intros; omega
    · simp only [spanIdx, mem_Icc]; intros; omega
    · intro k _
      simp only [g, show ((k+1:ℕ):ℤ)-M = (k:ℤ)-M+1 by omega]
  · rw [sum_range_sub, show g (2*M+2) = f (M+2:ℤ) by unfold g; congr 1; omega,
        show g 0 = f (-(M:ℤ)) by simp [g], h₁, h₂, sub_self]

def convolution (M : ℕ) (t : R) (k : ℤ) : R :=
  ∑ l ∈ spanIdx M, B t l * D M t (k-l)

theorem convolution_scale {M : ℕ} {t : R} (ht : t^(M+1) = 0) (k : ℕ) :
    t^k * convolution M t k = convolution M t k := by
  let f (l : ℤ) := B t l * (D M t (k-l) - 1)
  have h₁ : f (-(M:ℤ)) = 0 := by
    unfold f
    rw [show (k:ℤ) - -M = ((k+M:ℕ):ℤ) by omega, D_pos, half_trunc ht (by omega)]
    simp
  have h₂ : f (M+2:ℤ) = 0 := by
    unfold f
    rw [B_outside ht _ (by omega), zero_mul]
  rw [convolution, mul_sum]
  simp_rw [coefficient_step ht k]
  rw [shift_span M f h₁ h₂]
  simp only [f, mul_sub, mul_one, sum_sub_distrib, sum_B_zero, sub_zero]

lemma convolution_symm (M : ℕ) (t : R) (k : ℤ) :
    convolution M t (-k) = convolution M t k := by
  rw [convolution, convolution]
  trans ∑ l ∈ spanIdx M, B t (1-l) * D M t (-k-(1-l))
  · refine sum_bij' (fun l _ => 1-l) (fun l _ => 1-l) ?_ ?_ ?_ ?_ ?_
    · simp only [spanIdx, mem_Icc]; intros; omega
    · simp only [spanIdx, mem_Icc]; intros; omega
    · intro l _; show 1-(1-l) = l; omega
    · intro l _; show 1-(1-l) = l; omega
    · intro l _; simp only [sub_sub_cancel]
  · simp_rw [B_reflect, show ∀ l, -k-(1-l) = -(k-l)-1 by intro; omega, D_reflect]
    simp only [neg_mul, mul_sub, mul_one, sum_sub_distrib, sum_neg_distrib, sum_B_zero,
      neg_zero, zero_sub, neg_neg]

theorem convolution_vanish {M : ℕ} {t : R} (ht : t^(M+1) = 0)
    (k : ℤ) (hk : k ≠ 0) : convolution M t k = 0 := by
  have aux (n : ℕ) (hn : 0 < n) : convolution M t n = 0 := by
    have h (a : ℕ) : (t^n)^a * convolution M t n = convolution M t n := by
      induction a with
      | zero => simp
      | succ a ih =>
        rw [pow_succ, mul_assoc, convolution_scale ht, ih]
    have h' := h (M+1)
    rw [← pow_mul, pow_eq_zero_of_le (by
      have := Nat.mul_le_mul_right (M+1) hn
      omega) ht, zero_mul] at h'
    exact h'.symm
  by_cases h : 0 < k
  · obtain ⟨n,rfl⟩ : ∃ n : ℕ, k = (n:ℤ) := ⟨k.toNat,by omega⟩
    exact aux n (by omega)
  · obtain ⟨n,rfl⟩ : ∃ n : ℕ, k = -(n:ℤ) := ⟨(-k).toNat,by omega⟩
    rw [convolution_symm]
    exact aux n (by omega)

def jacobi (M : ℕ) (t : R) : R :=
  ∑ j ∈ range (M+1), A t j * (2*(j:R)+1)

lemma diagonal_sum {M : ℕ} {t : R} (ht : t^(M+1) = 0) :
    ∑ j ∈ range (M+1), ∑ ν ∈ Icc 1 M, A t (j+ν) =
      ∑ m ∈ range (M+1), (m:R) * A t m := by
  let rect := range (M+1) ×ˢ Icc 1 M
  let good := rect.filter (fun p => p.1+p.2 ≤ M)
  let val (p : ℕ × ℕ) := A t (p.1+p.2)
  have htrim : ∑ p ∈ good, val p = ∑ p ∈ rect, val p := by
    apply sum_subset (filter_subset _ _)
    intro p hp hbad
    have : ¬ p.1+p.2 ≤ M := fun h => hbad (mem_filter.mpr ⟨hp,h⟩)
    exact A_vanish ht (by omega)
  have hrect : ∑ p ∈ rect, val p =
      ∑ j ∈ range (M+1), ∑ ν ∈ Icc 1 M, A t (j+ν) := by
    simp only [rect, sum_product, val]
  rw [← hrect, ← htrim]
  trans ∑ p ∈ (range (M+1)).sigma range, A t p.1
  · let φ (p : ℕ × ℕ) : Σ _ : ℕ, ℕ := ⟨p.1+p.2,p.1⟩
    let ψ (p : Σ _ : ℕ, ℕ) := (p.2,p.1-p.2)
    refine sum_bij' (fun p _ => φ p) (fun p _ => ψ p) ?_ ?_ ?_ ?_ (by intros; rfl)
    · rintro ⟨j,ν⟩ hp
      simp only [good, rect, mem_filter, mem_product, mem_range, mem_Icc] at hp
      simp only [φ, mem_sigma, mem_range]
      omega
    · rintro ⟨m,j⟩ hp
      simp only [mem_sigma, mem_range] at hp
      simp only [ψ, good, rect, mem_filter, mem_product, mem_range, mem_Icc]
      omega
    · rintro ⟨j,ν⟩ hp
      change (j,j+ν-j) = (j,ν)
      simp
    · rintro ⟨m,j⟩ hp
      simp only [mem_sigma, mem_range] at hp
      apply Sigma.ext
      · simp only [ψ, φ]
        omega
      · rfl
  · rw [sum_sigma]
    simp [nsmul_eq_mul]

theorem convolution_zero {M : ℕ} {t : R} (ht : t^(M+1) = 0) :
    convolution M t 0 = jacobi M t := by
  rw [convolution, pair_idx]
  trans ∑ j ∈ range (M+1), (A t j + 2 * ∑ ν ∈ Icc 1 M, A t (j+ν))
  · refine sum_congr rfl ?_
    intro j _
    rw [B_neg, B_pos, zero_sub, neg_neg, zero_sub, show -((j:ℤ)+1) = -(j:ℤ)-1 by omega, D_pos, D_neg, half_eq]
    simp_rw [← K_merge]
    rw [← mul_sum]
    ring
  · rw [sum_add_distrib, ← mul_sum, diagonal_sum ht, mul_sum, ← sum_add_distrib, jacobi]
    refine sum_congr rfl ?_
    intro j _
    ring

/-- Evaluation at one is computed directly, not by cancellation in the target ring. -/
lemma block_one (b j : ℕ) :
    block (1 : Rˣ) b j = (2*(j:R)+1) * (b:R) := by
  have h : #((Icc (-(j:ℤ)) (j:ℤ))) = 2*j+1 := by rw [Int.card_Icc]; omega
  simp [block, h, nsmul_eq_mul]

theorem fourBoxes_one {M : ℕ} {t : R} (ht : t^(M+1) = 0) (b : ℕ) :
    fourBoxes M t (1:Rˣ) b = (b:R) * jacobi M t := by
  rw [fourBoxes_eq ht]
  have hz : tail M t (1:Rˣ) = 0 := by simp [tail]
  rw [hz, mul_zero, add_zero, geomTheta, jacobi, mul_sum]
  refine sum_congr rfl ?_
  intro j _
  rw [block_one]
  ring

def window (M : ℕ) := Icc (-(2*(M:ℤ)+1)) (2*(M:ℤ)+1)

/-- Coefficient of `1/(1-Z)` at index n in the expansion at zero. -/
def step (n : ℤ) : R := if 0 ≤ n then 1 else 0

def residual (M : ℕ) (t : R) (l : ℤ) := D M t (-l) - step (-l)

def headCoeff (M : ℕ) (t : R) (k : ℤ) : R :=
  ∑ l ∈ spanIdx M, B t l * step (k-l)

lemma headCoeff_eq (M : ℕ) (t : R) (k : ℤ) :
    headCoeff M t k =
      ∑ j ∈ range (M+1), if k ∈ Icc (-(j:ℤ)) (j:ℤ) then A t j else 0 := by
  rw [headCoeff, pair_idx]
  refine sum_congr rfl ?_
  intro j _
  simp only [B_neg, B_pos, step, mem_Icc]
  split_ifs <;> first | omega | ring

lemma head_sum (M : ℕ) (t : R) (z : Rˣ) :
    ∑ k ∈ window M, headCoeff M t k * zp z k = geomTheta M t z 1 := by
  simp_rw [headCoeff_eq, sum_mul]
  rw [sum_comm, geomTheta]
  refine sum_congr rfl ?_
  intro j hj
  have h : (window M).filter (fun k => k ∈ Icc (-(j:ℤ)) (j:ℤ)) =
      Icc (-(j:ℤ)) (j:ℤ) := by
    rw [mem_range] at hj
    ext i
    simp only [mem_filter, window, mem_Icc]
    omega
  simp only [ite_mul, zero_mul, ← sum_filter, h]
  simp [block, mul_sum]

lemma residual_outside {M : ℕ} {t : R} (ht : t^(M+1) = 0)
    (l : ℤ) (h : l ∉ spanIdx M) : residual M t l = 0 := by
  simp only [spanIdx, mem_Icc] at h
  unfold residual
  by_cases hl : l ≤ 0
  · obtain ⟨j,rfl⟩ : ∃ j : ℕ, l = -(j:ℤ) := ⟨(-l).toNat,by omega⟩
    rw [neg_neg, D_pos, half_trunc ht (by omega), step, if_pos (by omega), sub_self]
  · obtain ⟨j,rfl⟩ : ∃ j : ℕ, l = (j:ℤ)+1 := ⟨(l-1).toNat,by omega⟩
    rw [show -((j:ℤ)+1) = -(j:ℤ)-1 by omega, D_neg, half_trunc ht (by omega), step, if_neg (by omega)]
    ring

lemma residual_sum (M : ℕ) (t : R) (z : Rˣ) :
    ∑ l ∈ spanIdx M, residual M t l * zp z (-l) = tail M t z := by
  rw [pair_idx, tail, sum_comm]
  refine sum_congr rfl ?_
  intro j _
  simp only [residual, neg_neg, D_pos, show -((j:ℤ)+1) = -(j:ℤ)-1 by omega, D_neg, step,
    if_pos (by omega : 0 ≤ (j:ℤ)), if_neg (by omega : ¬ 0 ≤ -(j:ℤ)-1)]
  rw [half_eq, ← sum_mul]
  ring

lemma shifted_residual_sum {M : ℕ} {t : R} (ht : t^(M+1) = 0)
    (z : Rˣ) (l : ℤ) (hl : l ∈ spanIdx M) :
    ∑ k ∈ window M, residual M t (l-k) * zp z k = zp z l * tail M t z := by
  let good := (window M).filter (fun k => l-k ∈ spanIdx M)
  let val (k : ℤ) := residual M t (l-k) * zp z k
  have htrim : ∑ k ∈ good, val k = ∑ k ∈ window M, val k := by
    apply sum_subset (filter_subset _ _)
    intro k hk hbad
    have h : l-k ∉ spanIdx M := fun h => hbad (mem_filter.mpr ⟨hk,h⟩)
    simp only [val, residual_outside ht _ h, zero_mul]
  rw [← htrim, ← residual_sum, mul_sum]
  refine sum_bij' (fun k _ => l-k) (fun v _ => l-v) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    exact (mem_filter.mp hk).2
  · intro v hv
    simp only [spanIdx, mem_Icc] at hl hv
    simp only [good, window, spanIdx, mem_filter, mem_Icc]
    omega
  · intro k _
    show l-(l-k) = k
    omega
  · intro v _
    show l-(l-v) = v
    omega
  · intro k _
    change val k = zp z l * (residual M t (l-k) * zp z (-(l-k)))
    rw [mul_left_comm, ← zp_add, show l + -(l-k) = k by omega]

lemma convolution_sum {M : ℕ} {t : R} (ht : t^(M+1) = 0) (z : Rˣ) :
    ∑ k ∈ window M, convolution M t k * zp z k =
      geomTheta M t z 1 + theta M t z 1 * tail M t z := by
  have hsplit (k : ℤ) : convolution M t k =
      headCoeff M t k + ∑ l ∈ spanIdx M, B t l * residual M t (l-k) := by
    rw [convolution, headCoeff, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro l _
    rw [residual, show -(l-k) = k-l by omega]
    ring
  simp_rw [hsplit, add_mul]
  rw [sum_add_distrib, head_sum]
  congr 1
  simp_rw [sum_mul]
  rw [sum_comm, theta, sum_mul]
  refine sum_congr rfl ?_
  intro l hl
  simp only [Nat.cast_one, one_mul, mul_assoc, ← mul_sum,
    shifted_residual_sum ht z l hl]

/-- The finite Lambert reciprocal formula with its pole already removed. -/
theorem lambert {M : ℕ} {t : R} (ht : t^(M+1) = 0) (z : Rˣ) :
    geomTheta M t z 1 + theta M t z 1 * tail M t z = jacobi M t := by
  rw [← convolution_sum ht z, sum_eq_single (0 : ℤ)]
  · rw [convolution_zero ht]
    simp [zp]
  · intro k _ hk
    rw [convolution_vanish ht k hk, zero_mul]
  · intro h
    exfalso
    apply h
    simp only [window, mem_Icc]
    omega

/-- The complete four-box quotient identity in a truncated ring. No invertibility
of a theta value is assumed. At the pole use `fourBoxes_one` directly. -/
theorem fourBoxes_mul_theta {M : ℕ} {t : R} (ht : t^(M+1) = 0) (z : Rˣ) (b : ℕ) :
    fourBoxes M t z b * theta M t z 1 = theta M t z b * jacobi M t := by
  rw [fourBoxes_eq ht, ← lambert ht z, ← geomTheta_cancel, ← geomTheta_cancel]
  ring

/-- A stronger identity after removing the common factor `1-Z` on both sides.
The proof does not cancel this factor. -/
theorem fourBoxes_mul_geomTheta {M : ℕ} {t : R} (ht : t^(M+1) = 0)
    (z : Rˣ) (b : ℕ) :
    fourBoxes M t z b * geomTheta M t z 1 = geomTheta M t z b * jacobi M t := by
  rw [fourBoxes_eq ht, ← lambert ht z, ← geomTheta_cancel, ← geomTheta_cancel]
  ring

lemma series_nil {M : ℕ} {t : R} (ht : t^(M+1) = 0)
    (f : ℕ → R) (h₀ : f 0 = 1) :
    (1 - ∑ j ∈ range (M+1), A t j * f j)^(M+1) = 0 := by
  let h (j : ℕ) := (-1:R)^(j+1) * t^(tri (j+1) - 1) * f (j+1)
  have hh (j : ℕ) : A t (j+1) * f (j+1) = t * h j := by
    have hj := le_tri (j+1)
    rw [A, show tri (j+1) = tri (j+1) - 1 + 1 by omega, pow_succ t]
    unfold h
    ring
  rw [sum_range_succ', h₀, A_zero, one_mul]
  simp_rw [hh, ← mul_sum]
  rw [show ∀ u : R, 1 - (u+1) = -u by intro; ring, neg_pow, mul_pow, ht, zero_mul, mul_zero]

lemma series_inv {M : ℕ} {t : R} (ht : t^(M+1) = 0)
    (f : ℕ → R) (h₀ : f 0 = 1) :
    let a := ∑ j ∈ range (M+1), A t j * f j
    a * (∑ j ∈ range (M+1), (1-a)^j) = 1 := by
  let a := ∑ j ∈ range (M+1), A t j * f j
  have h : (1 - a)^(M+1) = 0 := series_nil ht f h₀
  change a * (∑ j ∈ range (M+1), (1-a)^j) = 1
  rw [mul_sum]
  trans ∑ j ∈ range (M+1), ((1-a)^j-(1-a)^(j+1))
  · refine sum_congr rfl ?_
    intro j _
    rw [pow_succ]
    ring
  · rw [sum_range_sub' (fun j => (1-a)^j), pow_zero, h, sub_zero]

lemma series_unit {M : ℕ} {t : R} (ht : t^(M+1) = 0)
    (f : ℕ → R) (h₀ : f 0 = 1) : IsUnit (∑ j ∈ range (M+1), A t j * f j) :=
  isUnit_iff_exists_inv.mpr ⟨_, series_inv ht f h₀⟩

theorem jacobi_unit {M : ℕ} {t : R} (ht : t^(M+1) = 0) : IsUnit (jacobi M t) :=
  series_unit ht (fun j => 2*(j:R)+1) (by simp)

theorem geomTheta_unit {M : ℕ} {t : R} (ht : t^(M+1) = 0) (z : Rˣ) :
    IsUnit (geomTheta M t z 1) := by
  apply series_unit ht (block z 1)
  simp [block, zp]

/-- Four boxes, divided only by the invertible scalar `jacobi M t`. -/
def normalized {M : ℕ} {t : R} (_ht : t^(M+1) = 0) (z : Rˣ) (b : ℕ) : R :=
  fourBoxes M t z b * ∑ j ∈ range (M+1), (1-jacobi M t)^j

theorem normalized_mul_jacobi {M : ℕ} {t : R} (ht : t^(M+1) = 0)
    (z : Rˣ) (b : ℕ) : normalized ht z b * jacobi M t = fourBoxes M t z b := by
  unfold normalized
  rw [mul_assoc]
  have h : jacobi M t * (∑ j ∈ range (M+1), (1-jacobi M t)^j) = 1 :=
    series_inv ht (fun j => 2*(j:R)+1) (by simp)
  rw [mul_comm _ (jacobi M t), h, mul_one]

theorem normalized_at_one {M : ℕ} {t : R} (ht : t^(M+1) = 0) (b : ℕ) :
    normalized ht (1:Rˣ) b = (b:R) := by
  apply (jacobi_unit ht).mul_right_cancel
  rw [normalized_mul_jacobi, fourBoxes_one ht]

/-- This characterizes the regular quotient uniquely even if `1-Z` is a zero divisor. -/
theorem normalized_iff {M : ℕ} {t : R} (ht : t^(M+1) = 0)
    (z : Rˣ) (b : ℕ) (y : R) :
    y = normalized ht z b ↔ y * geomTheta M t z 1 = geomTheta M t z b := by
  have h : normalized ht z b * geomTheta M t z 1 = geomTheta M t z b := by
    apply (jacobi_unit ht).mul_right_cancel
    rw [mul_right_comm, normalized_mul_jacobi, fourBoxes_mul_geomTheta ht]
  constructor
  · rintro rfl
    exact h
  · intro hy
    exact (geomTheta_unit ht z).mul_right_cancel (hy.trans h.symm)

theorem normalized_mul_theta {M : ℕ} {t : R} (ht : t^(M+1) = 0)
    (z : Rˣ) (b : ℕ) :
    normalized ht z b * theta M t z 1 = theta M t z b := by
  apply (jacobi_unit ht).mul_right_cancel
  rw [mul_right_comm, normalized_mul_jacobi, fourBoxes_mul_theta ht]

/-!
## The Jacobi triple product with its linear factor removed

The coefficient at `l` is `B t l` times the finite Gaussian binomial
with parameters `r+s` and `r+l`. Multiplication by a new linear factor
amounts to a one-step shift. Using `cum` as the weight allows the factor
`1-Z` to be removed without cancellation in a ring with zero divisors.
The coefficients stabilize because the parameter is nilpotent.
-/

def euler (t : R) (n : ℕ) : R := ∏ i ∈ range n, (1-t^(i+1))

lemma euler_succ (t : R) (n : ℕ) :
    euler t (n+1) = euler t n * (1-t^(n+1)) := prod_range_succ _ _

lemma geom_unit {M : ℕ} {t : R} (ht : t^(M+1) = 0) (n : ℕ) :
    (1-t^(n+1)) * (∑ j ∈ range (M+1), (t^(n+1))^j) = 1 := by
  rw [mul_sum]
  trans ∑ j ∈ range (M+1), ((t^(n+1))^j-(t^(n+1))^(j+1))
  · refine sum_congr rfl ?_
    intro j _
    rw [pow_succ (t^(n+1))]
    ring
  · have h : M+1 ≤ (n+1)*(M+1) := by
      have := Nat.mul_le_mul_right (M+1) (by omega : 1 ≤ n+1)
      omega
    rw [sum_range_sub' (fun j => (t^(n+1))^j), pow_zero, ← pow_mul,
        pow_eq_zero_of_le h ht, sub_zero]

lemma euler_stable {M : ℕ} {t : R} (ht : t^(M+1) = 0) (n : ℕ) (hn : M ≤ n) :
    euler t n = euler t M := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [euler_succ, pow_eq_zero_of_le (by omega) ht, sub_zero, mul_one, ih]

def invEuler (M : ℕ) (t : R) (j : ℤ) : R :=
  if 0 ≤ j then ∏ i ∈ range j.toNat, (∑ k ∈ range (M+1), (t^(i+1))^k) else 0

lemma invEuler_neg (M : ℕ) (t : R) {j : ℤ} (hj : j < 0) : invEuler M t j = 0 :=
  if_neg (not_le.mpr hj)

lemma invEuler_step {M : ℕ} {t : R} (ht : t^(M+1) = 0) (j : ℤ) :
    (1-t^j.toNat) * invEuler M t j = invEuler M t (j-1) := by
  by_cases h : j ≤ 0
  · rw [Int.toNat_of_nonpos h, pow_zero, sub_self, zero_mul, invEuler_neg M t (by omega)]
  obtain ⟨i,rfl⟩ : ∃ i : ℕ, j = (i:ℤ)+1 := ⟨(j-1).toNat,by omega⟩
  rw [add_sub_cancel_right, invEuler, if_pos (by omega), invEuler, if_pos (by omega),
      ← Nat.cast_succ, Int.toNat_natCast, Int.toNat_natCast, prod_range_succ,
      mul_left_comm, geom_unit ht, mul_one]

lemma invEuler_mul {M : ℕ} {t : R} (ht : t^(M+1) = 0) (n : ℕ) :
    euler t n * invEuler M t n = 1 := by
  induction n with
  | zero => simp [euler, invEuler]
  | succ n ih =>
    have h := invEuler_step ht ((n:ℤ)+1)
    rw [add_sub_cancel_right, ← Nat.cast_succ, Int.toNat_natCast] at h
    rw [euler_succ, mul_assoc, h, ih]

def gauss (M : ℕ) (t : R) (r s : ℕ) (l : ℤ) : R :=
  B t l * euler t (r+s) * invEuler M t (r+l) * invEuler M t (s-l)

lemma balanced_step (t : R) (a b : ℕ) (l : ℤ) (h : (b:ℤ) = (a:ℤ)+l) :
    t^a * B t (l+1) = -t^b * B t l := by
  by_cases hl : l ≤ 0
  · obtain ⟨j,rfl⟩ : ∃ j : ℕ, l = -(j:ℤ) := ⟨(-l).toNat,by omega⟩
    rw [show a = b+j by omega, B_step_left, pow_add]
    ring
  · obtain ⟨j,rfl⟩ : ∃ j : ℕ, l = (j:ℤ) := ⟨l.toNat,by omega⟩
    rw [show b = a+j by omega, B_step_right, pow_add]
    ring

lemma gauss_succ_right {M : ℕ} {t : R} (ht : t^(M+1) = 0)
    (r s : ℕ) (l : ℤ) :
    gauss M t r (s+1) l = gauss M t r s l - t^s * gauss M t r s (l-1) := by
  let a := (s:ℤ)+1-l
  let b := (r:ℤ)+l
  by_cases ha : a < 0
  · unfold a at ha
    simp only [gauss, invEuler_neg M t (by omega : ((s+1:ℕ):ℤ)-l < 0),
      invEuler_neg M t (by omega : (s:ℤ)-l < 0),
      invEuler_neg M t (by omega : (s:ℤ)-(l-1) < 0), mul_zero, sub_zero]
  by_cases hb : b < 0
  · unfold b at hb
    simp only [gauss, invEuler_neg M t (by omega : (r:ℤ)+l < 0),
      invEuler_neg M t (by omega : (r:ℤ)+(l-1) < 0), zero_mul, mul_zero, sub_zero]
  have h : r+s+1 = a.toNat+b.toNat := by unfold a b at *; omega
  have hs : t^s * B t (l-1) = -t^a.toNat * B t l := by
    have hx := balanced_step t a.toNat s (l-1) (by unfold a at *; omega)
    rw [sub_add_cancel] at hx
    rw [neg_mul, eq_neg_iff_add_eq_zero]
    rw [neg_mul] at hx
    rw [hx, add_neg_cancel]
  rw [gauss, gauss, gauss, ← Nat.add_assoc, euler_succ, Nat.cast_succ,
      show (s:ℤ)-l = a-1 by unfold a; omega,
      show (s:ℤ)-(l-1) = a by unfold a; omega,
      show (r:ℤ)+(l-1) = b-1 by unfold b; omega, ← invEuler_step ht a,
      ← invEuler_step ht b, show r+s+1 = a.toNat+b.toNat from h, pow_add]
  rw [show t^s * (B t (l-1) * euler t (r+s) *
        ((1-t^b.toNat)*invEuler M t b) * invEuler M t a) =
      (t^s * B t (l-1)) * euler t (r+s) * ((1-t^b.toNat)*invEuler M t b) *
        invEuler M t a by ring, hs]
  unfold a b
  ring

lemma gauss_succ_left {M : ℕ} {t : R} (ht : t^(M+1) = 0)
    (r s : ℕ) (l : ℤ) :
    gauss M t (r+1) s l = gauss M t r s l - t^(r+1) * gauss M t r s (l+1) := by
  let a := (r:ℤ)+1+l
  let b := (s:ℤ)-l
  by_cases ha : a < 0
  · unfold a at ha
    simp only [gauss, invEuler_neg M t (by omega : ((r+1:ℕ):ℤ)+l < 0),
      invEuler_neg M t (by omega : (r:ℤ)+l < 0),
      invEuler_neg M t (by omega : (r:ℤ)+(l+1) < 0), zero_mul, mul_zero, sub_zero]
  by_cases hb : b < 0
  · unfold b at hb
    simp only [gauss, invEuler_neg M t (by omega : (s:ℤ)-l < 0),
      invEuler_neg M t (by omega : (s:ℤ)-(l+1) < 0), mul_zero, sub_zero]
  have h : r+s+1 = a.toNat+b.toNat := by unfold a b at *; omega
  have hs := balanced_step t (r+1) a.toNat l (by unfold a at *; omega)
  rw [gauss, gauss, gauss, show r+1+s = r+s+1 by omega, euler_succ, Nat.cast_succ,
      show (r:ℤ)+l = a-1 by unfold a; omega,
      show (r:ℤ)+(l+1) = a by unfold a; omega,
      show (s:ℤ)-(l+1) = b-1 by unfold b; omega, ← invEuler_step ht a,
      ← invEuler_step ht b, show r+s+1 = a.toNat+b.toNat from h, pow_add]
  rw [show t^(r+1) * (B t (l+1) * euler t (r+s) * invEuler M t a *
        ((1-t^b.toNat)*invEuler M t b)) =
      (t^(r+1) * B t (l+1)) * euler t (r+s) * invEuler M t a *
        ((1-t^b.toNat)*invEuler M t b) by ring, hs]
  unfold a b
  ring

lemma gauss_zero_zero (M : ℕ) (t : R) (l : ℤ) :
    gauss M t 0 0 l = if l = 0 then 1 else 0 := by
  by_cases h : l = 0
  · subst l
    simp [gauss, B, A_zero, euler, invEuler]
  rw [if_neg h]
  by_cases hl : l < 0
  · rw [gauss, invEuler_neg M t (by omega : ((0:ℕ):ℤ)+l < 0), mul_zero, zero_mul]
  · rw [gauss, invEuler_neg M t (by omega : ((0:ℕ):ℤ)-l < 0), mul_zero]

lemma gauss_outside {M : ℕ} {t : R} (ht : t^(M+1) = 0)
    (r s : ℕ) (l : ℤ) (hl : l < -(M:ℤ) ∨ (M+1:ℤ) < l) :
    gauss M t r s l = 0 := by
  rw [gauss, B_outside ht _ hl, zero_mul, zero_mul, zero_mul]

lemma shift_span_left {S : Type*} [AddCommGroup S] (M : ℕ) (f : ℤ → S)
    (h₁ : f (-(M:ℤ)-1) = 0) (h₂ : f (M+1:ℤ) = 0) :
    ∑ l ∈ spanIdx M, f (l-1) = ∑ l ∈ spanIdx M, f l := by
  have hx := shift_span M (fun l => f (l-1)) h₁
    (by change f ((M:ℤ)+2-1) = 0; rw [show (M:ℤ)+2-1 = M+1 by omega, h₂])
  simpa only [add_sub_cancel_right] using hx.symm

lemma stable_invEuler {M : ℕ} {t : R} (ht : t^(M+1) = 0)
    (k : ℤ) (hk : (M:ℤ) ≤ k) :
    euler t M * invEuler M t k = 1 := by
  have h := invEuler_mul ht k.toNat
  rw [Int.toNat_of_nonneg (by omega), euler_stable ht k.toNat (by omega)] at h
  exact h

lemma stable_gauss {M : ℕ} {t : R} (ht : t^(M+1) = 0)
    (r s : ℕ) (hr : 2*M ≤ r) (hs : 2*M+1 ≤ s) (l : ℤ) :
    gauss M t r s l * euler t M = B t l := by
  by_cases h : l < -(M:ℤ) ∨ (M+1:ℤ) < l
  · rw [gauss_outside ht r s l h, B_outside ht l h, zero_mul]
  have h₁ := stable_invEuler ht ((r:ℤ)+l) (by omega)
  have h₂ := stable_invEuler ht ((s:ℤ)-l) (by omega)
  rw [gauss, euler_stable ht (r+s) (by omega)]
  calc
    _ = B t l * (euler t M * invEuler M t (r+l)) *
          (euler t M * invEuler M t (s-l)) := by ring
    _ = _ := by rw [h₁, h₂, mul_one, mul_one]

/-- Pair the finite Gaussian coefficients with an arbitrary weight. -/
def weighted (M : ℕ) (t : R) (r s : ℕ) (f : ℤ → R) :=
  ∑ l ∈ spanIdx (M+1), gauss M t r s l * f l

lemma move_right {M : ℕ} {t : R} (ht : t^(M+1) = 0) (r s : ℕ) (f : ℤ → R) :
    weighted M t r (s+1) f = weighted M t r s (fun l => f l - t^s * f (l+1)) := by
  have h := shift_span_left (M+1) (fun l => gauss M t r s l * f (l+1))
    (by rw [gauss_outside ht r s _ (by omega), zero_mul])
    (by rw [gauss_outside ht r s _ (by omega), zero_mul])
  simp only [sub_add_cancel] at h
  simp only [weighted, gauss_succ_right ht, sub_mul, sum_sub_distrib, mul_sub]
  congr 1
  calc
    _ = t^s * ∑ l ∈ spanIdx (M+1), gauss M t r s (l-1) * f l := by
      rw [mul_sum]
      exact sum_congr rfl (fun _ _ => mul_assoc _ _ _)
    _ = _ := by
      rw [h, mul_sum]
      exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

lemma move_left {M : ℕ} {t : R} (ht : t^(M+1) = 0) (r s : ℕ) (f : ℤ → R) :
    weighted M t (r+1) s f = weighted M t r s (fun l => f l - t^(r+1) * f (l-1)) := by
  have h := shift_span (M+1) (fun l => gauss M t r s l * f (l-1))
    (by rw [gauss_outside ht r s _ (by omega), zero_mul])
    (by rw [gauss_outside ht r s _ (by omega), zero_mul])
  simp only [add_sub_cancel_right] at h
  simp only [weighted, gauss_succ_left ht, sub_mul, sum_sub_distrib, mul_sub]
  congr 1
  calc
    _ = t^(r+1) * ∑ l ∈ spanIdx (M+1), gauss M t r s (l+1) * f l := by
      rw [mul_sum]
      exact sum_congr rfl (fun _ _ => mul_assoc _ _ _)
    _ = _ := by
      rw [h, mul_sum]
      exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

lemma zero_mass {M : ℕ} {t : R} (ht : t^(M+1) = 0) (r s : ℕ) (a : R) :
    weighted M t r (s+1) (fun _ => a) = 0 := by
  induction s generalizing a with
  | zero => rw [move_right ht]; simp [weighted]
  | succ s ih => rw [move_right ht r (s+1), ih]

def shiftedEuler (t x : R) (r : ℕ) := ∏ i ∈ range r, (1-t^(i+1)*x)

lemma left_product {M : ℕ} {t : R} (ht : t^(M+1) = 0) (r : ℕ) (z : Rˣ) :
    weighted M t r 0 (zp z) = shiftedEuler t (zp z (-1)) r := by
  induction r with
  | zero =>
    have h : (0:ℤ) ∈ spanIdx (M+1) := by simp only [spanIdx, mem_Icc]; omega
    simp [weighted, gauss_zero_zero, h, shiftedEuler, zp]
  | succ r ih =>
    rw [move_left ht, shiftedEuler, prod_range_succ, ← shiftedEuler, ← ih, weighted,
        weighted, sum_mul]
    refine sum_congr rfl ?_
    intro l _
    rw [sub_eq_add_neg l 1, zp_add]
    ring

/-- A finite primitive of the Laurent monomials. Only indices up to M+1 matter. -/
def cum (M : ℕ) (z : Rˣ) (l : ℤ) : R :=
  ∑ u ∈ Icc l (M+1:ℤ), zp z u

lemma cum_step (M : ℕ) (z : Rˣ) (l : ℤ) (h : l ≤ M+1) :
    cum M z l - cum M z (l+1) = zp z l := by
  have hi : Icc l (M+1:ℤ) = insert l (Icc (l+1) (M+1:ℤ)) := by
    ext u
    simp only [mem_Icc, mem_insert]
    omega
  rw [cum, cum, hi, sum_insert (by simp), add_sub_cancel_right]

lemma cum_scale (M : ℕ) (z : Rˣ) (l : ℤ) (h : l ≤ M+1) :
    cum M z (l+1) = (z:R) * cum M z l - zp z (M+2:ℤ) := by
  have hi : Icc (l+1) (M+2:ℤ) = insert (M+2:ℤ) (Icc (l+1) (M+1:ℤ)) := by
    ext u
    simp only [mem_Icc, mem_insert]
    omega
  have heq : (z:R) * cum M z l = ∑ u ∈ Icc (l+1) (M+2:ℤ), zp z u := by
    rw [cum, mul_sum]
    refine sum_bij' (fun u _ => u+1) (fun v _ => v-1) ?_ ?_ ?_ ?_ ?_
    · simp only [mem_Icc]; intros; omega
    · simp only [mem_Icc]; intros; omega
    · intro u _; exact add_sub_cancel_right _ _
    · intro v _; exact sub_add_cancel _ _
    · intro u _
      change (z:R) * zp z u = zp z (u+1)
      rw [zp_step, mul_comm]
  rw [heq, hi, sum_insert (by simp only [mem_Icc]; omega), add_sub_cancel_left]
  rfl

lemma cum_pair (M : ℕ) (z : Rˣ) (j : ℕ) (hj : j ≤ M+1) :
    cum M z (-(j:ℤ)) - cum M z (j+1:ℤ) = block z 1 j := by
  have hi : Icc (-(j:ℤ)) (M+1:ℤ) =
      Icc (-(j:ℤ)) (j:ℤ) ∪ Icc ((j:ℤ)+1) (M+1:ℤ) := by
    ext u
    simp only [mem_Icc, mem_union]
    omega
  have hd : Disjoint (Icc (-(j:ℤ)) (j:ℤ)) (Icc ((j:ℤ)+1) (M+1:ℤ)) := by
    rw [disjoint_left]
    simp only [mem_Icc]
    intros; omega
  rw [cum, cum, hi, sum_union hd, add_sub_cancel_right]
  simp [block]

lemma shiftedEuler_succ (t x : R) (s : ℕ) :
    shiftedEuler t x (s+1) = shiftedEuler t x s * (1-t^(s+1)*x) :=
  prod_range_succ _ _

lemma primitive_product {M : ℕ} {t : R} (ht : t^(M+1) = 0) (r s : ℕ) (z : Rˣ) :
    weighted M t r (s+1) (cum M z) =
      shiftedEuler t (zp z (-1)) r * shiftedEuler t (z:R) s := by
  induction s with
  | zero =>
    rw [move_right ht, ← left_product ht, shiftedEuler, prod_range_zero, mul_one,
        weighted, weighted]
    refine sum_congr rfl ?_
    intro l _
    rw [pow_zero, one_mul]
    by_cases hl : l ≤ M+1
    · rw [cum_step M z l hl]
    · rw [gauss_outside ht r 0 l (by omega), zero_mul, zero_mul]
  | succ s ih =>
    have h := zero_mass ht r s (t^(s+1)*zp z (M+2:ℤ))
    rw [move_right ht r (s+1), shiftedEuler_succ,
        ← mul_assoc, ← ih, ← add_zero (_ * (1 - _)), ← h,
        weighted, weighted, weighted, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro l _
    by_cases hl : l ≤ M+1
    · rw [cum_scale M z l hl]
      ring
    · rw [gauss_outside ht r (s+1) l (by omega)]
      ring

lemma shiftedEuler_stable {M : ℕ} {t : R} (ht : t^(M+1) = 0)
    (x : R) (n : ℕ) (hn : M ≤ n) :
    shiftedEuler t x n = shiftedEuler t x M := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [shiftedEuler, prod_range_succ, ← shiftedEuler,
        pow_eq_zero_of_le (by omega) ht, zero_mul, sub_zero, mul_one, ih]

/-- A Jacobi triple product with the linear factor already removed. This is
valid at every unit, including units congruent to 1 modulo a nilpotent. -/
theorem jacobi_regular {M : ℕ} {t : R} (ht : t^(M+1) = 0) (z : Rˣ) :
    geomTheta M t z 1 =
      shiftedEuler t (zp z (-1)) M * shiftedEuler t (z:R) M * euler t M := by
  have hstab : weighted M t (2*M) (2*M+1) (cum M z) * euler t M =
      ∑ l ∈ spanIdx (M+1), B t l * cum M z l := by
    rw [weighted, sum_mul]
    refine sum_congr rfl ?_
    intro l _
    rw [mul_right_comm, stable_gauss ht _ _ (by omega) (by omega)]
  rw [primitive_product ht, shiftedEuler_stable ht _ (2*M) (by omega),
      shiftedEuler_stable ht _ (2*M) (by omega), pair_idx] at hstab
  rw [sum_range_succ, B_neg, B_pos, A_vanish ht (by omega : M < M+1)] at hstab
  simp only [neg_zero, zero_mul, add_zero] at hstab
  rw [hstab, geomTheta]
  refine sum_congr rfl ?_
  intro j hj
  rw [mem_range] at hj
  rw [B_neg, B_pos, ← cum_pair M z j (by omega)]
  ring

theorem jacobi_theta {M : ℕ} {t : R} (ht : t^(M+1) = 0) (z : Rˣ) :
    theta M t z 1 = (1-(z:R)) *
      (shiftedEuler t (zp z (-1)) M * shiftedEuler t (z:R) M * euler t M) := by
  rw [← geomTheta_cancel, jacobi_regular ht]

/-- Jacobi's derivative identity in the truncated ring. This identifies the
normalizing scalar with the product used at the Tate cusp. -/
theorem jacobi_product {M : ℕ} {t : R} (ht : t^(M+1) = 0) :
    jacobi M t = (∏ n ∈ range M, (1-t^(n+1)))^3 := by
  have h : geomTheta M t (1:Rˣ) 1 = jacobi M t := by
    simp [geomTheta, block_one, jacobi]
  rw [← h, jacobi_regular ht]
  simp only [zp_one, Units.val_one, shiftedEuler, mul_one, euler]
  ring

/-- The normalization in the manuscript, with the finite Jacobi product. -/
theorem fourBoxes_normalization {M : ℕ} {t : R} (ht : t^(M+1) = 0) (z : Rˣ) (b : ℕ) :
    fourBoxes M t z b = normalized ht z b * ∏ n ∈ range M, (1-t^(n+1))^3 := by
  rw [prod_pow, ← jacobi_product ht, normalized_mul_jacobi]

lemma geomTheta_substitute (M : ℕ) (t : R) (z : Rˣ) (b : ℕ) :
    geomTheta M t z b =
      (∑ r ∈ range b, zp z r) * geomTheta M t (z^b) 1 := by
  rw [geomTheta, geomTheta, mul_sum]
  refine sum_congr rfl ?_
  intro j _
  rw [mul_left_comm]
  congr 1
  rw [block, block, mul_sum]
  refine sum_congr rfl ?_
  intro u _
  rw [sum_range_one, sum_mul]
  refine sum_congr rfl ?_
  intro r _
  rw [zp_add, mul_comm]
  simp only [zp, zpow_mul, zpow_natCast, Nat.cast_one, one_mul, Nat.cast_zero, add_zero]

/-- Product of just the two Z-dependent unit factors in Jacobi's formula. -/
def pairedEuler (M : ℕ) (t : R) (z : Rˣ) : R :=
  shiftedEuler t (zp z (-1)) M * shiftedEuler t (z:R) M

/-- Exact identification with the regular product quotient. The only
linear denominator `1-Z` has been replaced with a geometric polynomial.
No complex analysis is used in this identity. -/
theorem normalized_product_iff {M : ℕ} {t : R} (ht : t^(M+1) = 0)
    (z : Rˣ) (b : ℕ) (y : R) :
    y = normalized ht z b ↔
      y * pairedEuler M t z =
        (∑ r ∈ range b, zp z r) * pairedEuler M t (z^b) := by
  have hu : IsUnit (euler t M) := isUnit_iff_exists_inv.mpr ⟨_, invEuler_mul ht M⟩
  rw [normalized_iff, geomTheta_substitute M t z b, jacobi_regular ht,
      jacobi_regular ht, ← mul_assoc _ _ (euler t M), ← mul_assoc _ _ (euler t M),
      hu.mul_left_inj]
  rfl

end ECIdentity.Boxes

#print axioms ECIdentity.Boxes.rectangle_eq_triangle
#print axioms ECIdentity.Boxes.block_cancel
#print axioms ECIdentity.Boxes.B_quadratic
#print axioms ECIdentity.Boxes.B_outside
#print axioms ECIdentity.Boxes.K_outside
#print axioms ECIdentity.Boxes.fourBoxes_eq
#print axioms ECIdentity.Boxes.lambert
#print axioms ECIdentity.Boxes.fourBoxes_mul_theta
#print axioms ECIdentity.Boxes.fourBoxes_one
#print axioms ECIdentity.Boxes.normalized_at_one
#print axioms ECIdentity.Boxes.normalized_iff
#print axioms ECIdentity.Boxes.normalized_mul_theta
#print axioms ECIdentity.Boxes.jacobi_regular
#print axioms ECIdentity.Boxes.jacobi_theta
#print axioms ECIdentity.Boxes.jacobi_product
#print axioms ECIdentity.Boxes.fourBoxes_normalization
#print axioms ECIdentity.Boxes.normalized_product_iff
