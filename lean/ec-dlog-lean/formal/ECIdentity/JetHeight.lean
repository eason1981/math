import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring

/-!
# Integral jets, confluent determinants and their coefficient bounds

The local parameter is the increment of the affine x coordinate.
All series use ordinary coefficients in arbitrary characteristic.
A solution with unit vertical derivative is constructed by recursion.
Given a solution, the denominator-clearing identities need no unit
assumptions and can be specialized from independent integer variables.

The input to the global result is the signed confluent determinant
equation. We do not deduce that equation from an analytic definition.
The entry estimates use the weight of a monomial and the absolute value
of its actual integer coefficient. They hold before and after reducing
ordinate squares modulo the ideal of the long Weierstrass equations.

The chosen order list d can be the ordinary pole list 0,2,3,4,…
under any fixed enumeration. For the quantitative estimates every d
bounded by the number of rows works.
-/

noncomputable section

namespace ECIdentity.JetHeight

open Finset

section Construction

open PowerSeries
variable {R S : Type*} [CommRing R] [CommRing S]

section Local

def L (W : WeierstrassCurve R) (x : R) : R := W.a₁*x + W.a₃

def N (W : WeierstrassCurve R) (x : R) : R := x^3 + W.a₂*x^2 + W.a₄*x + W.a₆

def Z (W : WeierstrassCurve R) (x y : R) : R := 2*y + L W x

def E (W : WeierstrassCurve R) (x : R) : R := (L W x)^2 + 4*N W x

def ordinate (W : WeierstrassCurve R) (x y : R) (pos : Bool) :=
  if pos then y else -y - L W x

theorem root_iff (W : WeierstrassCurve R) (x y : R) :
    W.toAffine.Equation x y ↔ y^2 + L W x * y = N W x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [L, N, add_mul, ← add_assoc]

theorem signed_root {W : WeierstrassCurve R} {x y : R}
    (h : W.toAffine.Equation x y) (pos : Bool) :
    W.toAffine.Equation x (ordinate W x y pos) := by
  rw [root_iff] at h ⊢
  rw [← h]
  cases pos <;> simp [ordinate]
  ring

theorem signed_Z (W : WeierstrassCurve R) (x y : R) (pos : Bool) :
    Z W x (ordinate W x y pos) = if pos then Z W x y else -Z W x y := by
  cases pos <;> simp [ordinate, Z]
  ring

theorem square_Z {W : WeierstrassCurve R} {x y : R}
    (h : W.toAffine.Equation x y) : (Z W x y)^2 = E W x := by
  rw [root_iff] at h
  unfold Z E
  rw [← h]
  ring

/-- The four coefficients of N(x+u), including the constant term. -/
def rhs (W : WeierstrassCurve R) (x : R) : ℕ → R
  | 0 => N W x
  | 1 => 3*x^2 + 2*W.a₂*x + W.a₄
  | 2 => 3*x + W.a₂
  | 3 => 1
  | _+4 => 0

theorem map_rhs (f : R →+* S) (W : WeierstrassCurve R) (x : R) (n : ℕ) :
    f (rhs W x n) = rhs (W.map f) (f x) n := by
  match n with
  | 0 | 1 | 2 | 3 | _+4 => simp [rhs, N, map_ofNat]

theorem map_Z (f : R →+* S) (W : WeierstrassCurve R) (x y : R) :
    f (Z W x y) = Z (W.map f) (f x) (f y) := by
  simp [Z, L, map_ofNat]

theorem map_E (f : R →+* S) (W : WeierstrassCurve R) (x : R) :
    f (E W x) = E (W.map f) (f x) := by
  simp [E, L, N, map_ofNat]

theorem map_ordinate (f : R →+* S) (W : WeierstrassCurve R) (x y : R) (pos : Bool) :
    f (ordinate W x y pos) = ordinate (W.map f) (f x) (f y) pos := by
  cases pos <;> simp [ordinate, L]

theorem rhs_series (W : WeierstrassCurve R) (x : R) :
    N (W.map C) (C x + X) =
      C (rhs W x 0) + C (rhs W x 1) * X + C (rhs W x 2) * X^2 + X^3 := by
  simp [N, rhs, map_ofNat]
  ring

theorem rhs_coeff (W : WeierstrassCurve R) (x : R) (n : ℕ) :
    coeff n (N (W.map C) (C x + X)) = rhs W x n := by
  rw [rhs_series]
  simp only [map_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow]
  match n with
  | 0 | 1 | 2 | 3 | _+4 => simp [rhs]

theorem coeff_square (η : R⟦X⟧) (k : ℕ) :
    coeff (k+1) (η^2) =
      2 * coeff 0 η * coeff (k+1) η +
        ∑ j : Fin k, coeff (j.val+1) η * coeff (k-j.val) η := by
  rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i η * coeff j η), sum_range_succ, sum_range_succ']
  simp only [Nat.sub_self, Nat.sub_zero, Nat.succ_sub_succ_eq_sub, Finset.sum_range]
  ring

theorem coeff_lhs (W : WeierstrassCurve R) (x : R) (η : R⟦X⟧) (k : ℕ) :
    coeff (k+1) (η^2 + L (W.map C) (C x + X) * η) =
      Z W x (coeff 0 η) * coeff (k+1) η + W.a₁ * coeff k η +
        ∑ j : Fin k, coeff (j.val+1) η * coeff (k-j.val) η := by
  have he : L (W.map C) (C x + X) = C (L W x) + X * C W.a₁ := by
    simp [L]
    ring
  rw [map_add, coeff_square, he, add_mul, mul_assoc X, map_add, coeff_C_mul,
    coeff_succ_X_mul, coeff_C_mul, Z]
  ring

/-- Coefficients satisfy precisely the local Weierstrass equation. -/
theorem equation_iff_coeff (W : WeierstrassCurve R) (x : R) (η : R⟦X⟧) :
    (W.map C).toAffine.Equation (C x + X) η ↔
    W.toAffine.Equation x (coeff 0 η) ∧ ∀ k,
      Z W x (coeff 0 η) * coeff (k+1) η =
        rhs W x (k+1) - W.a₁ * coeff k η -
        ∑ j : Fin k, coeff (j.val+1) η * coeff (k-j.val) η := by
  rw [root_iff, root_iff]
  have hz : coeff 0 (η^2 + L (W.map C) (C x + X) * η) =
      (coeff 0 η)^2 + L W x * coeff 0 η := by
    simp [coeff_zero_eq_constantCoeff, L]
  constructor
  · intro h
    constructor
    · rw [← hz, h, rhs_coeff, rhs]
    intro k
    have he := congrArg (coeff (k+1)) h
    rw [coeff_lhs, rhs_coeff] at he
    rw [← he]
    ring
  · rintro ⟨h₀, h⟩
    ext n
    cases n with
    | zero => rw [hz, h₀, rhs_coeff, rhs]
    | succ k => rw [coeff_lhs, h, rhs_coeff]; ring

/-- Recursive construction with a chosen inverse of the vertical tangent
coefficient. The equation below only uses it in the unit case. -/
def b (W : WeierstrassCurve R) (x y zinv : R) : ℕ → R
  | 0 => y
  | k+1 => zinv * (rhs W x (k+1) - W.a₁ * b W x y zinv k -
      ∑ j : Fin k, b W x y zinv (j.val+1) * b W x y zinv (k-j.val))

theorem b_solution {W : WeierstrassCurve R} {x y zinv : R}
    (h : W.toAffine.Equation x y) (hi : Z W x y * zinv = 1) :
    (W.map C).toAffine.Equation (C x + X) (PowerSeries.mk (b W x y zinv)) := by
  rw [equation_iff_coeff]
  simp only [coeff_mk, show b W x y zinv 0 = y by rw [b]]
  refine ⟨h, fun k => ?_⟩
  rw [b, ← mul_assoc, hi, one_mul]

theorem unique_solution {W : WeierstrassCurve R} {x y : R}
    (h : W.toAffine.Equation x y) (hu : IsUnit (Z W x y)) :
    ∃! η : R⟦X⟧, coeff 0 η = y ∧ (W.map C).toAffine.Equation (C x + X) η := by
  obtain ⟨zi, hi⟩ := isUnit_iff_exists_inv.mp hu
  let η := PowerSeries.mk (b W x y zi)
  have h0 : coeff 0 η = y := by rw [show η = _ by rfl, coeff_mk, b]
  have he : (W.map C).toAffine.Equation (C x + X) η := b_solution h hi
  refine ⟨η, ⟨h0, he⟩, ?_⟩
  rintro θ ⟨hθ, hθe⟩
  rw [equation_iff_coeff, h0] at he
  rw [equation_iff_coeff, hθ] at hθe
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [hθ, h0]
    | succ k =>
      apply hu.mul_left_cancel
      rw [hθe.2, he.2, ih k (by omega)]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [ih (j.val+1) (by omega), ih (k-j.val) (by omega)]

end Local

section Integral

/-- An integral recursion. The factor E on the preceding coefficient
is omitted only at h=1, when the preceding coefficient is y itself. -/
def U (W : WeierstrassCurve R) (x y : R) : ℕ → R
  | 0 => y
  | k+1 => Z W x y * ((E W x)^(2*k) * rhs W x (k+1) -
      W.a₁ * (E W x)^(min k 1) * U W x y k -
      ∑ j : Fin k, U W x y (j.val+1) * U W x y (k-j.val))

theorem U_zero (W : WeierstrassCurve R) (x y : R) : U W x y 0 = y := by
  rw [U]

theorem U_one (W : WeierstrassCurve R) (x y : R) :
    U W x y 1 = Z W x y * (rhs W x 1 - W.a₁ * y) := by
  rw [U]
  simp [U_zero]

theorem U_succ (W : WeierstrassCurve R) (x y : R) (k : ℕ) :
    U W x y (k+2) = Z W x y * ((E W x)^(2*(k+1)) * rhs W x (k+2) -
      W.a₁ * E W x * U W x y (k+1) -
      ∑ j : Fin (k+1), U W x y (j.val+1) * U W x y (k+1-j.val)) := by
  rw [U, min_eq_right (by omega : 1 ≤ k+1), pow_one]

/-- No equation for x,y is required until after applying f. In particular
one may start from a polynomial ring over the integers. -/
theorem scaled_U (f : R →+* S) (W : WeierstrassCurve R) (x y : R) (η : S⟦X⟧)
    (h0 : coeff 0 η = f y)
    (he : ((W.map f).map C).toAffine.Equation (C (f x) + X) η) (h : ℕ) :
    f (U W x y h) = (f (E W x))^(2*h-1) * coeff h η := by
  rw [equation_iff_coeff, h0] at he
  have hz : (f (Z W x y))^2 = f (E W x) := by
    rw [map_Z, map_E, square_Z he.1]
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    cases h with
    | zero => simp [U_zero, h0]
    | succ k =>
      have hc := he.2 k
      rw [← map_Z, ← map_rhs] at hc
      change f (Z W x y) * coeff (k+1) η =
        f (rhs W x (k+1)) - f W.a₁ * coeff k η -
        ∑ j : Fin k, coeff (j.val+1) η * coeff (k-j.val) η at hc
      have hp : f W.a₁ * f (E W x)^(min k 1) * f (U W x y k) =
          f (E W x)^(2*k) * (f W.a₁ * coeff k η) := by
        rw [ih k (by omega), ← mul_assoc, mul_assoc (f W.a₁), ← pow_add,
          show min k 1 + (2*k-1) = 2*k by omega]
        ring
      have hs : (∑ j : Fin k, f (U W x y (j.val+1)) * f (U W x y (k-j.val))) =
          f (E W x)^(2*k) * (∑ j : Fin k, coeff (j.val+1) η * coeff (k-j.val) η) := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [ih (j.val+1) (by omega), ih (k-j.val) (by omega),
          mul_mul_mul_comm, ← pow_add, show 2*(j.val+1)-1+(2*(k-j.val)-1) = 2*k by omega]
      rw [U]
      simp only [map_mul, map_pow, map_sub, map_sum]
      rw [hp, hs, ← mul_sub, ← mul_sub, ← hc, show 2*(k+1)-1 = 2*k+1 by omega,
        pow_succ, ← hz]
      ring

/-- A row evaluating P(x+u)+Q(x+u)η(u). Here P and Q are already
expanded in the increment u. -/
def integralRow (W : WeierstrassCurve R) (x y : R) (P Q : R⟦X⟧) (h : ℕ) : R :=
  E W x ^ (2*h) * coeff h P +
    ∑ t ∈ antidiagonal h, coeff t.1 Q * (E W x ^ (2*h-(2*t.2-1)) * U W x y t.2)

theorem scaled_row (f : R →+* S) (W : WeierstrassCurve R) (x y : R) (η : S⟦X⟧)
    (h0 : coeff 0 η = f y)
    (he : ((W.map f).map C).toAffine.Equation (C (f x) + X) η)
    (P Q : R⟦X⟧) (h : ℕ) :
    f (integralRow W x y P Q h) =
    f (E W x)^(2*h) * coeff h (PowerSeries.map f P + PowerSeries.map f Q * η) := by
  simp only [integralRow, map_add, map_mul, map_pow, map_sum, coeff_map, coeff_mul]
  rw [mul_add, mul_sum]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  have ht' := mem_antidiagonal.mp ht
  rw [scaled_U f W x y η h0 he, ← mul_assoc (f (E W x)^_), ← pow_add,
    Nat.sub_add_cancel (show 2*t.2-1 ≤ 2*h by omega)]
  ring

end Integral

section Matrix

/-- A column of even pole order d is x^(d/2). An odd pole order d≥3
means x^((d-3)/2)y. The constant column has d=0. -/
def evenPart (x : R) (d : ℕ) : R⟦X⟧ :=
  if d % 2 = 0 then (C x + X)^(d/2) else 0

def oddPart (x : R) (d : ℕ) : R⟦X⟧ :=
  if d % 2 = 0 then 0 else (C x + X)^((d-3)/2)

def entry (x : R) (η : R⟦X⟧) (d h : ℕ) : R :=
  coeff h (evenPart x d + oddPart x d * η)

def integralEntry (W : WeierstrassCurve R) (x y : R) (d h : ℕ) : R :=
  integralRow W x y (evenPart x d) (oddPart x d) h

theorem scaled_entry (f : R →+* S) (W : WeierstrassCurve R) (x y : R) (η : S⟦X⟧)
    (h0 : coeff 0 η = f y)
    (he : ((W.map f).map C).toAffine.Equation (C (f x) + X) η) (d h : ℕ) :
    f (integralEntry W x y d h) = f (E W x)^(2*h) * entry (f x) η d h := by
  rw [integralEntry, scaled_row f W x y η h0 he, entry]
  by_cases hd : d % 2 = 0 <;> simp [evenPart, oddPart, hd]

theorem total_row_exponent (m : ℕ) :
    ∑ h : Fin m, 2*h.val = m*(m-1) := by
  rw [Fin.sum_univ_eq_sum_range (fun h => 2*h)]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.add_sub_cancel]
    cases m with
    | zero => simp
    | succ m => rw [Nat.add_sub_cancel]; ring

variable {ι : Type*}

abbrev Rows (m : ι → ℕ) := Σ i, Fin (m i)

/-- Order list 0,2,3,4,… under an explicit enumeration of the columns. -/
def poleList {m : ι → ℕ} {K : ℕ} (e : Rows m ≃ Fin K) (j : Rows m) : ℕ :=
  if (e j).val = 0 then 0 else (e j).val+1

theorem poleList_le {m : ι → ℕ} {K : ℕ} (e : Rows m ≃ Fin K) (j : Rows m) :
    poleList e j ≤ K := by
  unfold poleList
  split <;> omega

def actual (m : ι → ℕ) (x : ι → R) (η : ι → R⟦X⟧) (d : Rows m → ℕ) :
    Matrix (Rows m) (Rows m) R :=
  Matrix.of fun r j => entry (x r.1) (η r.1) (d j) r.2.val

def integralMatrix (m : ι → ℕ) (W : WeierstrassCurve R) (x y : ι → R)
    (pos : ι → Bool) (d : Rows m → ℕ) : Matrix (Rows m) (Rows m) R :=
  Matrix.of fun r j =>
    integralEntry W (x r.1) (ordinate W (x r.1) (y r.1) (pos r.1)) (d j) r.2.val

variable [Fintype ι]

def rowDenom (m : ι → ℕ) (e : ι → R) := ∏ i, e i ^ (m i * (m i-1))

theorem row_product (m : ι → ℕ) (e : ι → R) :
    (∏ r : Rows m, e r.1 ^ (2*r.2.val)) = rowDenom m e := by
  rw [Fintype.prod_sigma, rowDenom]
  refine prod_congr rfl fun i _ => ?_
  change (∏ h : Fin (m i), e i ^ (2*h.val)) = _
  rw [prod_pow_eq_pow_sum, total_row_exponent]

variable [DecidableEq ι]

/-- Multiplying row (i,h) by Eᵢ^(2h) multiplies the determinant by
exactly the product of Eᵢ^(mᵢ(mᵢ-1)). The order list d is arbitrary. -/
theorem scaled_det (f : R →+* S) (m : ι → ℕ) (W : WeierstrassCurve R) (x y : ι → R)
    (pos : ι → Bool) (d : Rows m → ℕ) (η : ι → S⟦X⟧)
    (h0 : ∀ i, coeff 0 (η i) = ordinate (W.map f) (f (x i)) (f (y i)) (pos i))
    (he : ∀ i, ((W.map f).map C).toAffine.Equation (C (f (x i)) + X) (η i)) :
    f (integralMatrix m W x y pos d).det =
      f (rowDenom m (fun i => E W (x i))) * (actual m (f ∘ x) η d).det := by
  let a (r : Rows m) := f (E W (x r.1))^(2*r.2.val)
  have hM : f.mapMatrix (integralMatrix m W x y pos d) =
      Matrix.of fun r j => a r * actual m (f ∘ x) η d r j := by
    ext r j
    exact scaled_entry f W _ _ (η r.1) ((h0 _).trans (map_ordinate f _ _ _ _).symm)
      (he r.1) (d j) r.2.val
  have ha : (∏ r, a r) = f (rowDenom m (fun i => E W (x i))) := by
    rw [← row_product, map_prod]
    simp only [a, map_pow]
  rw [f.map_det, hM, Matrix.det_mul_column, ha]

end Matrix

section Clearing

variable {ι : Type*}

def pairExponent (m : ι → ℕ) (pos : ι → Bool) (i j : ι) : ℕ :=
  if pos i = pos j then m i * m j else 0

def sign (pos : Bool) : R := if pos then 1 else -1

def halfPairs (n : ℕ) : ℕ := n*(n-1)/2

variable [Fintype ι] [LinearOrder ι]

def later (i : ι) : Finset ι := univ.filter (fun j => i < j)

/-- Horizontal pair factors, each with its indicated nonnegative exponent. -/
def pairProduct (x : ι → R) (a : ι → ι → ℕ) : R :=
  ∏ i, ∏ j ∈ later i, (x j - x i) ^ (a i j)

def D (W : WeierstrassCurve R) (x : ι → R) : R :=
  (∏ i, E W (x i)) * pairProduct x (fun _ _ => 1)

/-- All signed factors outside the determinant in the confluent formula. -/
def prefactor (m : ι → ℕ) (W : WeierstrassCurve R) (x y : ι → R) (pos : ι → Bool) : R :=
  (-1)^(∑ i, halfPairs (m i)) *
    (∏ i, sign (pos i)^(m i * (∑ j, m j) + ∑ j ∈ later i, m i * m j)) *
    ∏ i, (-sign (pos i) * Z W (x i) (y i))^(halfPairs (m i))

theorem map_prefactor (f : R →+* S) (m : ι → ℕ) (W : WeierstrassCurve R)
    (x y : ι → R) (pos : ι → Bool) :
    f (prefactor m W x y pos) = prefactor m (W.map f) (f ∘ x) (f ∘ y) pos := by
  have hs (b : Bool) : f (sign b) = sign b := by cases b <;> simp [sign]
  simp only [prefactor, map_pow, map_neg, map_one, map_mul, map_prod, hs, map_Z,
    Function.comp_apply]

theorem map_pairProduct (f : R →+* S) (x : ι → R) (a : ι → ι → ℕ) :
    f (pairProduct x a) = pairProduct (f ∘ x) a := by
  simp only [pairProduct, map_prod, map_pow, map_sub, Function.comp_apply]

theorem map_D (f : R →+* S) (W : WeierstrassCurve R) (x : ι → R) :
    f (D W x) = D (W.map f) (f ∘ x) := by
  simp only [D, map_mul, map_prod, map_E, map_pairProduct, Function.comp_apply]

def padding (H : ℕ) (m : ι → ℕ) (W : WeierstrassCurve R)
    (x : ι → R) (pos : ι → Bool) : R :=
  (∏ i, E W (x i) ^ (H^2 - m i*(m i-1))) *
    pairProduct x (fun i j => H^2 - pairExponent m pos i j)

theorem padding_eq (H : ℕ) (m : ι → ℕ) (hH : ∑ i, m i ≤ H)
    (W : WeierstrassCurve R) (x : ι → R) (pos : ι → Bool) :
    padding H m W x pos *
      (rowDenom m (fun i => E W (x i)) * pairProduct x (pairExponent m pos)) =
      (D W x)^(H^2) := by
  have hi (i) : m i ≤ H := le_trans
    (single_le_sum (f := m) (fun j _ => Nat.zero_le _) (mem_univ i)) hH
  have hr (i) : m i * (m i-1) ≤ H^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (hi i) ((Nat.sub_le _ _).trans (hi i))
  have hp (i j) : pairExponent m pos i j ≤ H^2 := by
    rw [pairExponent, pow_two]
    split
    · exact Nat.mul_le_mul (hi i) (hi j)
    · exact Nat.zero_le _
  rw [padding, rowDenom, D, mul_pow, mul_mul_mul_comm]
  congr 1
  · rw [← prod_mul_distrib, ← prod_pow]
    refine prod_congr rfl fun i _ => ?_
    rw [← pow_add, Nat.sub_add_cancel (hr i)]
  · rw [pairProduct, pairProduct, pairProduct, ← prod_mul_distrib, ← prod_pow]
    refine prod_congr rfl fun i _ => ?_
    rw [← prod_mul_distrib, ← prod_pow]
    refine prod_congr rfl fun j _ => ?_
    rw [← pow_add, Nat.sub_add_cancel (hp i j), pow_one]

/-- A formula over the ground ring containing no divisions. -/
def normalized (H : ℕ) (m : ι → ℕ) (W : WeierstrassCurve R) (x y : ι → R)
    (pos : ι → Bool) (d : Rows m → ℕ) : R :=
  padding H m W x pos * prefactor m W x y pos * (integralMatrix m W x y pos d).det

/-- The hypotheses include the signed confluent determinant equation.
No nonzero or cancellation assumption is used for this clearing identity. -/
theorem normalized_spec (f : R →+* S) (H : ℕ) (m : ι → ℕ) (hH : ∑ i, m i ≤ H)
    (W : WeierstrassCurve R) (x y : ι → R) (pos : ι → Bool) (d : Rows m → ℕ)
    (η : ι → S⟦X⟧) (w : S)
    (h0 : ∀ i, coeff 0 (η i) = ordinate (W.map f) (f (x i)) (f (y i)) (pos i))
    (he : ∀ i, ((W.map f).map C).toAffine.Equation (C (f (x i)) + X) (η i))
    (hw : w * pairProduct (f ∘ x) (pairExponent m pos) =
      prefactor m (W.map f) (f ∘ x) (f ∘ y) pos * (actual m (f ∘ x) η d).det) :
    f (normalized H m W x y pos d) = D (W.map f) (f ∘ x)^(H^2) * w := by
  rw [normalized, map_mul, map_mul, scaled_det f m W x y pos d η h0 he,
    ← map_D, ← map_pow, ← padding_eq H m hH W x pos, map_mul, map_mul,
    map_pairProduct, map_prefactor]
  let q := f (padding H m W x pos) * f (rowDenom m (fun i => E W (x i)))
  calc
    _ = q * (prefactor m (W.map f) (f ∘ x) (f ∘ y) pos * (actual m (f ∘ x) η d).det) := by
      unfold q
      ring
    _ = _ := by rw [← hw]; unfold q; ring

end Clearing

section Universal

/-- Five common curve parameters and two variables per affine point. -/
inductive Var (ι : Type*)
  | a₁ | a₂ | a₃ | a₄ | a₆
  | x (i : ι)
  | y (i : ι)

abbrev Ground (ι : Type*) := MvPolynomial (Var ι) ℤ

variable {ι : Type*}

def genericCurve (ι : Type*) : WeierstrassCurve (Ground ι) :=
  ⟨MvPolynomial.X .a₁, MvPolynomial.X .a₂, MvPolynomial.X .a₃,
    MvPolynomial.X .a₄, MvPolynomial.X .a₆⟩

def genericX (i : ι) : Ground ι := MvPolynomial.X (.x i)
def genericY (i : ι) : Ground ι := MvPolynomial.X (.y i)

def assignments (W : WeierstrassCurve R) (x y : ι → R) : Var ι → R
  | .a₁ => W.a₁
  | .a₂ => W.a₂
  | .a₃ => W.a₃
  | .a₄ => W.a₄
  | .a₆ => W.a₆
  | .x i => x i
  | .y i => y i

def eval (W : WeierstrassCurve R) (x y : ι → R) : Ground ι →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) (assignments W x y)

theorem eval_curve (W : WeierstrassCurve R) (x y : ι → R) :
    (genericCurve ι).map (eval W x y) = W := by
  ext <;> simp [genericCurve, eval, assignments]

theorem eval_x (W : WeierstrassCurve R) (x y : ι → R) (i : ι) :
    eval W x y (genericX i) = x i := by
  simp [genericX, eval, assignments]

theorem eval_y (W : WeierstrassCurve R) (x y : ι → R) (i : ι) :
    eval W x y (genericY i) = y i := by
  simp [genericY, eval, assignments]

/-- The h-th scaled coefficient is represented by one integer polynomial,
before imposing even the quadratic relation for the ordinate. -/
theorem universal_U (W : WeierstrassCurve R) (x y : ι → R) (i : ι) (pos : Bool)
    (η : R⟦X⟧) (h0 : coeff 0 η = ordinate W (x i) (y i) pos)
    (he : (W.map C).toAffine.Equation (C (x i) + X) η) (h : ℕ) :
    eval W x y (U (genericCurve ι) (genericX i)
      (ordinate (genericCurve ι) (genericX i) (genericY i) pos) h) =
    E W (x i)^(2*h-1) * coeff h η := by
  have hh := scaled_U (eval W x y) (genericCurve ι) (genericX i)
    (ordinate (genericCurve ι) (genericX i) (genericY i) pos) η
    (by rw [map_ordinate, eval_curve, eval_x, eval_y, h0])
    (by rw [eval_curve, eval_x]; exact he) h
  rwa [map_E, eval_curve, eval_x] at hh

variable [Fintype ι] [LinearOrder ι]

def integralNet (H : ℕ) (m : ι → ℕ) (pos : ι → Bool) (d : Rows m → ℕ) : Ground ι :=
  normalized H m (genericCurve ι) genericX genericY pos d

/-- A single polynomial over ℤ works for every characteristic, including
specializations where D is a zero divisor, if the displayed determinant
equation holds. -/
theorem integralNet_spec (H : ℕ) (m : ι → ℕ) (hH : ∑ i, m i ≤ H)
    (W : WeierstrassCurve R) (x y : ι → R) (pos : ι → Bool) (d : Rows m → ℕ)
    (η : ι → R⟦X⟧) (w : R)
    (h0 : ∀ i, coeff 0 (η i) = ordinate W (x i) (y i) (pos i))
    (he : ∀ i, (W.map C).toAffine.Equation (C (x i) + X) (η i))
    (hw : w * pairProduct x (pairExponent m pos) =
      prefactor m W x y pos * (actual m x η d).det) :
    eval W x y (integralNet H m pos d) = D W x^(H^2) * w := by
  have hX : eval W x y ∘ genericX = x := funext (eval_x W x y)
  have hY : eval W x y ∘ genericY = y := funext (eval_y W x y)
  have hh := normalized_spec (eval W x y) H m hH (genericCurve ι) genericX genericY pos d η w
    (by intro i; rw [eval_curve, eval_x, eval_y]; exact h0 i)
    (by intro i; rw [eval_curve, eval_x]; exact he i)
    (by rw [eval_curve, hX, hY]; exact hw)
  rwa [eval_curve, hX] at hh

/-- With the usual unit assumptions all local series exist, and the
ordinary confluent quotient has the universal normalization above. -/
theorem integralNet_of_units (H : ℕ) (m : ι → ℕ) (hH : ∑ i, m i ≤ H)
    (W : WeierstrassCurve R) (x y : ι → R) (pos : ι → Bool) (d : Rows m → ℕ)
    (hpt : ∀ i, W.toAffine.Equation (x i) (y i))
    (hz : ∀ i, IsUnit (Z W (x i) (y i)))
    (hd : ∀ i j, i < j → IsUnit (x j - x i)) :
    ∃ η : ι → R⟦X⟧,
      (∀ i, coeff 0 (η i) = ordinate W (x i) (y i) (pos i)) ∧
      (∀ i, (W.map C).toAffine.Equation (C (x i) + X) (η i)) ∧
      eval W x y (integralNet H m pos d) = D W x^(H^2) *
        (prefactor m W x y pos * (actual m x η d).det *
          Ring.inverse (pairProduct x (pairExponent m pos))) := by
  have ex (i) := (unique_solution (signed_root (hpt i) (pos i)) (by
    rw [signed_Z]
    split
    · exact hz i
    · exact (hz i).neg)).exists
  choose η hη using ex
  have hu : IsUnit (pairProduct x (pairExponent m pos)) := by
    unfold pairProduct
    exact IsUnit.prod_iff.mpr fun i _ => IsUnit.prod_iff.mpr fun j hj =>
      (hd i j (mem_filter.mp hj).2).pow _
  refine ⟨η, fun i => (hη i).1, fun i => (hη i).2, ?_⟩
  apply integralNet_spec H m hH W x y pos d η _ (fun i => (hη i).1) (fun i => (hη i).2)
  rw [mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]

end Universal

end Construction

variable {ι : Type*}

section Size

def yCount : Var ι → ℕ
  | .y _ => 1
  | _ => 0

def degreeWeight (v : Var ι) := 1 + yCount v

abbrev Exps (ι : Type*) := Var ι →₀ ℕ

def yWeight : Exps ι →+ ℕ := Finsupp.weight yCount
def degWeight : Exps ι →+ ℕ := Finsupp.weight degreeWeight

def termMass (v : Exps ι) (a : ℤ) : ℕ := a.natAbs * 8^(4*yWeight v)

def mass (p : Ground ι) : ℕ := ∑ v ∈ p.support, termMass v (p.coeff v)

structure Bound (p : Ground ι) (d n : ℕ) : Prop where
  deg : ∀ v ∈ p.support, degWeight v ≤ d
  size : mass p ≤ n

theorem mass_superset (p : Ground ι) {s : Finset (Exps ι)} (hs : p.support ⊆ s) :
    mass p = ∑ v ∈ s, termMass v (p.coeff v) := by
  refine sum_subset hs fun v _ hv => ?_
  have hz := not_ne_iff.mp (mt MvPolynomial.mem_support_iff.mpr hv)
  simp [termMass, hz]

theorem mass_add_le (p q : Ground ι) : mass (p+q) ≤ mass p + mass q := by
  classical
  rw [mass_superset (p+q) MvPolynomial.support_add,
      mass_superset p (subset_union_left (s₂ := q.support)),
      mass_superset q (subset_union_right (s₁ := p.support)), ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  rw [MvPolynomial.coeff_add, termMass, termMass, termMass, ← add_mul]
  exact Nat.mul_le_mul_right _ (Int.natAbs_add_le _ _)

theorem mass_neg (p : Ground ι) : mass (-p) = mass p := by
  simp only [mass, MvPolynomial.support_neg, termMass, MvPolynomial.coeff_neg, Int.natAbs_neg]

theorem termMass_mul (v w : Exps ι) (a b : ℤ) :
    termMass (v+w) (a*b) = termMass v a * termMass w b := by
  simp only [termMass, Int.natAbs_mul, map_add, mul_add, pow_add]
  ring

namespace Bound

variable {p q : Ground ι} {d e n l : ℕ}

theorem mono (hp : Bound p d n) (hd : d ≤ e) (hn : n ≤ l) : Bound p e l :=
  ⟨fun v hv => (hp.deg v hv).trans hd, hp.size.trans hn⟩

theorem add (hp : Bound p d n) (hq : Bound q e l) :
    Bound (p+q) (max d e) (n+l) := by
  classical
  refine ⟨fun v hv => ?_, (mass_add_le p q).trans (Nat.add_le_add hp.size hq.size)⟩
  rcases mem_union.mp (MvPolynomial.support_add hv) with hv | hv
  · exact le_max_of_le_left (hp.deg v hv)
  · exact le_max_of_le_right (hq.deg v hv)

theorem neg (hp : Bound p d n) : Bound (-p) d n := by
  refine ⟨?_, by rw [mass_neg]; exact hp.size⟩
  simpa only [MvPolynomial.support_neg] using (show ∀ v ∈ p.support, degWeight v ≤ d from hp.deg)

theorem sub (hp : Bound p d n) (hq : Bound q e l) : Bound (p-q) (max d e) (n+l) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

theorem zero (d n : ℕ) : Bound (0 : Ground ι) d n := by
  constructor <;> simp [mass]

theorem one : Bound (1 : Ground ι) 0 1 := by
  constructor <;> simp [mass, termMass]

theorem natural (m : ℕ) : Bound (m : Ground ι) 0 m := by
  induction m with
  | zero => simpa using (zero (ι := ι) 0 0)
  | succ m ih => simpa using ih.add one

theorem atom (v : Var ι) : Bound (MvPolynomial.X v) (degreeWeight v) (8^(4*yCount v)) := by
  classical
  constructor
  · rw [MvPolynomial.support_X]
    simp [degWeight, Finsupp.weight_single]
  · rw [mass, MvPolynomial.support_X, sum_singleton, MvPolynomial.coeff_X]
    simp [termMass, yWeight, Finsupp.weight_single]

theorem monomial (v : Exps ι) (a : ℤ) :
    Bound (MvPolynomial.monomial v a) (degWeight v) (termMass v a) := by
  classical
  constructor
  · intro w hw
    rw [mem_singleton.mp (MvPolynomial.support_monomial_subset hw)]
  · rw [mass_superset _ MvPolynomial.support_monomial_subset, sum_singleton,
      MvPolynomial.coeff_monomial, if_pos rfl]

theorem sum {α : Type*} (s : Finset α) (p : α → Ground ι) (n : α → ℕ)
    (h : ∀ i ∈ s, Bound (p i) d (n i)) :
    Bound (∑ i ∈ s, p i) d (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero _ _
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    simpa using (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem mul (hp : Bound p d n) (hq : Bound q e l) : Bound (p*q) (d+e) (n*l) := by
  suffices h : Bound (p*q) (d+e) (mass p * mass q) from
    h.mono le_rfl (Nat.mul_le_mul hp.size hq.size)
  conv => arg 1; rw [p.as_sum, q.as_sum]
  unfold mass
  rw [sum_mul, sum_mul]
  apply Bound.sum
  intro v hv
  rw [mul_sum, mul_sum]
  apply Bound.sum
  intro w hw
  rw [MvPolynomial.monomial_mul, ← termMass_mul]
  exact (monomial _ _).mono (by rw [map_add]; exact Nat.add_le_add (hp.deg v hv) (hq.deg w hw))
    le_rfl

theorem pow (hp : Bound p d n) (k : ℕ) : Bound (p^k) (d*k) (n^k) := by
  induction k with
  | zero => simpa using (one (ι := ι))
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ, pow_succ]
    exact ih.mul hp

theorem prod {α : Type*} (s : Finset α) (p : α → Ground ι) (d n : α → ℕ)
    (h : ∀ i ∈ s, Bound (p i) (d i) (n i)) :
    Bound (∏ i ∈ s, p i) (∑ i ∈ s, d i) (∏ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty, sum_empty]; exact one
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

end Bound

end Size

section Coefficients

theorem eight_mono {a b : ℕ} (hab : a ≤ b) : 8^a ≤ (8 : ℕ)^b :=
  Nat.pow_le_pow_right (by decide) hab

theorem cat_step (k : ℕ) : catalan k ≤ catalan (k+1) := by
  rw [catalan_succ]
  have h := single_le_sum (f := fun j : Fin (k+1) => catalan j.val * catalan (k-j.val))
    (fun _ _ => Nat.zero_le _) (mem_univ 0)
  simpa using h

theorem cat_ge_one (k : ℕ) : 1 ≤ catalan k := by
  induction k with
  | zero => simp
  | succ k ih => exact ih.trans (cat_step k)

theorem cat_upper (k : ℕ) : catalan k ≤ 8^k := by
  rw [catalan_eq_centralBinom_div]
  exact (Nat.div_le_self _ _).trans ((Nat.centralBinom_le_four_pow k).trans
    (Nat.pow_le_pow_left (by decide) _))

/-- The inputs needed in the estimates for one row. -/
structure Inputs (W : WeierstrassCurve (Ground ι)) (x y : Ground ι) : Prop where
  a : Bound W.a₁ 1 1
  xBound : Bound x 1 1
  yBound : Bound y 2 (8^5)
  z : Bound (Z W x y) 2 (8^5)
  e : Bound (E W x) 4 (8^5)
  rhsBound : ∀ k, Bound (rhs W x k) 3 8

theorem generic_x_bound (i : ι) : Bound (genericX i) 1 1 := Bound.atom (.x i)

theorem generic_y_bound (i : ι) : Bound (genericY i) 2 (8^4) := Bound.atom (.y i)

theorem generic_L_bound (i : ι) :
    Bound (L (genericCurve ι) (genericX i)) 2 2 :=
  ((Bound.atom .a₁).mul (generic_x_bound i)).add (Bound.atom .a₃)

theorem generic_N_bound (i : ι) :
    Bound (N (genericCurve ι) (genericX i)) 3 4 := by
  have hx := generic_x_bound i
  exact (((hx.pow 3).add ((Bound.atom .a₂).mul (hx.pow 2))).add
    ((Bound.atom .a₄).mul hx)).add (Bound.atom .a₆)

theorem generic_E_bound (i : ι) :
    Bound (E (genericCurve ι) (genericX i)) 4 20 := by
  have four : Bound (4 : Ground ι) 0 4 := by simpa using (Bound.natural (ι := ι) 4)
  exact ((generic_L_bound i).pow 2).add (four.mul (generic_N_bound i))

theorem generic_Z_bound (i : ι) :
    Bound (Z (genericCurve ι) (genericX i) (genericY i)) 2 (8^5) := by
  have two : Bound (2 : Ground ι) 0 2 := by simpa using (Bound.natural (ι := ι) 2)
  exact ((two.mul (generic_y_bound i)).add (generic_L_bound i)).mono (by decide) (by decide)

theorem generic_rhs_bound (i : ι) (k : ℕ) :
    Bound (rhs (genericCurve ι) (genericX i) k) 3 8 := by
  have two : Bound (2 : Ground ι) 0 2 := by simpa using (Bound.natural (ι := ι) 2)
  have three : Bound (3 : Ground ι) 0 3 := by simpa using (Bound.natural (ι := ι) 3)
  have hx := generic_x_bound i
  match k with
  | 0 => exact (generic_N_bound i).mono le_rfl (by decide)
  | 1 => exact (((three.mul (hx.pow 2)).add ((two.mul (Bound.atom .a₂)).mul hx)).add
      (Bound.atom .a₄)).mono (by simp [degreeWeight, yCount]) (by simp [yCount])
  | 2 => exact ((three.mul hx).add (Bound.atom .a₂)).mono (by simp [degreeWeight, yCount]) (by simp [yCount])
  | 3 => exact Bound.one.mono (by decide) (by decide)
  | _+4 => exact Bound.zero _ _

theorem generic_inputs (i : ι) (pos : Bool) :
    Inputs (genericCurve ι) (genericX i)
      (ordinate (genericCurve ι) (genericX i) (genericY i) pos) := by
  refine ⟨Bound.atom .a₁, generic_x_bound i, ?_, ?_,
    (generic_E_bound i).mono le_rfl (by decide), generic_rhs_bound i⟩
  · cases pos with
    | true => exact (generic_y_bound i).mono le_rfl (by decide)
    | false => exact ((generic_y_bound i).neg.sub (generic_L_bound i)).mono le_rfl (by decide)
  · rw [signed_Z]
    split
    · exact generic_Z_bound i
    · exact (generic_Z_bound i).neg

variable {W : WeierstrassCurve (Ground ι)} {x y : Ground ι}

theorem Inputs.first (h : Inputs W x y) :
    Bound (U W x y 1) 10 (8^12) := by
  rw [U_one]
  exact (h.z.mul ((h.rhsBound 1).sub (h.a.mul h.yBound))).mono (by decide) (by decide)

/-- Equal exponents make the quadratic convolution a single Catalan sum. -/
theorem convolution_bound (p : ℕ → Ground ι) (k : ℕ)
    (ih : ∀ j < k+2, 0 < j → Bound (p j) (12*j-2) (catalan (j-1) * 8^(20*j-6))) :
    Bound (∑ j : Fin (k+1), p (j.val+1) * p (k+1-j.val))
      (12*(k+2)-4) (catalan (k+1)*8^(20*(k+2)-12)) := by
  rw [catalan_succ, sum_mul]
  apply Bound.sum
  intro j _
  refine ((ih (j.val+1) (by omega) (by omega)).mul
    (ih (k+1-j.val) (by omega) (by omega))).mono (by omega) ?_
  rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_cancel,
    show k+1-j.val-1 = k-j.val by omega,
    show 20*(j.val+1)-6+(20*(k+1-j.val)-6) = 20*(k+2)-12 by omega]

end Coefficients

section Estimates

variable {W : WeierstrassCurve (Ground ι)} {x y : Ground ι}

theorem Inputs.catalan_bound (h : Inputs W x y) (r : ℕ) (hr : 0 < r) :
    Bound (U W x y r) (12*r-2) (catalan (r-1)*8^(20*r-6)) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    match r with
    | 0 => omega
    | 1 =>
      refine h.first.mono (by decide) ?_
      rw [Nat.sub_self, catalan_zero, one_mul]
      exact eight_mono (by decide)
    | k+2 =>
      let M := catalan (k+1)*8^(20*(k+2)-12)
      have hN : Bound (E W x ^ (2*(k+1)) * rhs W x (k+2)) (12*(k+2)-4) M := by
        refine ((h.e.pow _).mul (h.rhsBound _)).mono (by omega) ?_
        rw [← pow_mul, ← pow_succ]
        exact (eight_mono (by omega : 5*(2*(k+1))+1 ≤ 20*(k+2)-12)).trans
          (Nat.le_mul_of_pos_left _ (cat_ge_one (k+1)))
      have hP : Bound (W.a₁ * E W x * U W x y (k+1)) (12*(k+2)-4) M := by
        refine ((h.a.mul h.e).mul (ih (k+1) (by omega) (by omega))).mono (by omega) ?_
        rw [one_mul, mul_left_comm, ← pow_add, Nat.add_sub_cancel]
        exact Nat.mul_le_mul (cat_step _) (eight_mono (by omega))
      have hC := convolution_bound (U W x y) k ih
      rw [U_succ]
      refine (h.z.mul ((hN.sub hP).sub hC)).mono (by omega) ?_
      change 8^5*(M+M+M) ≤ catalan (k+1)*8^(20*(k+2)-6)
      calc
        _ = M * (8^5*3) := by ring
        _ ≤ M * 8^6 := Nat.mul_le_mul_left _ (by decide)
        _ = _ := by
          unfold M
          rw [mul_assoc, ← pow_add, show 20*(k+2)-12+6 = 20*(k+2)-6 by omega]

theorem Inputs.jet_bound (h : Inputs W x y) (r : ℕ) (hr : 0 < r) :
    Bound (U W x y r) (12*r-2) (8^(21*r)) := by
  refine (h.catalan_bound r hr).mono le_rfl ?_
  refine (Nat.mul_le_mul_right _ (cat_upper (r-1))).trans ?_
  rw [← pow_add]
  exact eight_mono (by omega)

theorem Inputs.all_jets (h : Inputs W x y) (r : ℕ) :
    Bound (U W x y r) (12*r+2) (8^(21*r+5)) := by
  cases r with
  | zero => rw [U_zero]; exact h.yBound
  | succ r => exact (h.jet_bound _ (by omega)).mono (by omega) (eight_mono (by omega))

end Estimates

section RowEstimates

open PowerSeries

variable {W : WeierstrassCurve (Ground ι)} {x y : Ground ι}

theorem power_coeff_bound (hx : Bound x 1 1) (a h : ℕ) :
    Bound (coeff h ((C x + X)^a)) a (2^a) := by
  induction a generalizing h with
  | zero =>
    rw [pow_zero, coeff_one]
    split
    · exact Bound.one
    · exact Bound.zero _ _
  | succ a ih =>
    rw [pow_succ, mul_add, map_add, coeff_mul_C]
    cases h with
    | zero =>
      rw [show coeff 0 ((C x + X)^a * X) = 0 by simp, add_zero]
      exact ((ih 0).mul hx).mono le_rfl (by rw [mul_one, pow_succ]; omega)
    | succ h =>
      rw [coeff_succ_mul_X]
      exact (((ih (h+1)).mul hx).add (ih h)).mono (by omega) (by rw [pow_succ]; omega)

theorem evenPart_bound (hx : Bound x 1 1) {d K : ℕ} (hd : d ≤ K) (h : ℕ) :
    Bound (coeff h (evenPart x d)) K (8^K) := by
  unfold evenPart
  split
  · exact (power_coeff_bound hx _ _).mono (by omega)
      ((Nat.pow_le_pow_left (by decide : 2 ≤ 8) _).trans (eight_mono (by omega)))
  · rw [map_zero]; exact Bound.zero _ _

theorem oddPart_bound (hx : Bound x 1 1) {d K : ℕ} (hd : d ≤ K) (h : ℕ) :
    Bound (coeff h (oddPart x d)) K (8^K) := by
  unfold oddPart
  split
  · rw [map_zero]; exact Bound.zero _ _
  · exact (power_coeff_bound hx _ _).mono (by omega)
      ((Nat.pow_le_pow_left (by decide : 2 ≤ 8) _).trans (eight_mono (by omega)))

theorem succ_le_eight_pow (k : ℕ) : k+1 ≤ 8^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

/-- Each term of the odd-column convolution has weight at most 16K
and mass at most 8^(22K), including the contribution of U₀. -/
theorem Inputs.row_term (b : Inputs W x y) {h K d : ℕ} (hh : h < K) (hd : d ≤ K)
    (t : ℕ × ℕ) (ht : t ∈ antidiagonal h) :
    Bound (coeff t.1 (oddPart x d) * (E W x ^ (2*h-(2*t.2-1)) * U W x y t.2))
      (16*K) (8^(22*K)) := by
  have hsum := mem_antidiagonal.mp ht
  refine ((oddPart_bound b.xBound hd t.1).mul ((b.e.pow _).mul
    (b.all_jets t.2))).mono (by omega) ?_
  rw [← pow_mul, ← pow_add, ← pow_add]
  exact eight_mono (by omega)

theorem Inputs.entry_bound (b : Inputs W x y) {h K d : ℕ} (hh : h < K) (hd : d ≤ K) :
    Bound (integralEntry W x y d h) (16*K) (8^(23*K)) := by
  have hP : Bound (E W x ^ (2*h) * coeff h (evenPart x d)) (16*K) (8^(22*K)) := by
    refine ((b.e.pow _).mul (evenPart_bound b.xBound hd _)).mono (by omega) ?_
    rw [← pow_mul, ← pow_add]
    exact eight_mono (by omega)
  have hS := Bound.sum (antidiagonal h) _ (fun _ => 8^(22*K)) (b.row_term hh hd)
  refine (hP.add hS).mono (max_self _).le ?_
  rw [sum_const, smul_eq_mul, Nat.card_antidiagonal]
  calc
    _ = (h+2) * 8^(22*K) := by ring
    _ ≤ 8^K * 8^(22*K) := Nat.mul_le_mul_right _ ((by omega : h+2 ≤ K+1).trans
      (succ_le_eight_pow K))
    _ = _ := by rw [← pow_add, show K+22*K = 23*K by omega]

end RowEstimates

section Determinants

/-- A mass bound written with an exponent instead of a mantissa. -/
def Budget (p : Ground ι) (d h : ℕ) : Prop := Bound p d (8^h)

namespace Budget
variable {p q : Ground ι} {d e h k : ℕ}

theorem mono (hp : Budget p d h) (hd : d ≤ e) (hh : h ≤ k) : Budget p e k :=
  Bound.mono hp hd (eight_mono hh)

theorem mul (hp : Budget p d h) (hq : Budget q e k) : Budget (p*q) (d+e) (h+k) := by
  rw [Budget, pow_add]
  exact Bound.mul hp hq

theorem pow (hp : Budget p d h) (i : ℕ) : Budget (p^i) (d*i) (h*i) := by
  rw [Budget, pow_mul]
  exact Bound.pow hp i

theorem neg (hp : Budget p d h) : Budget (-p) d h := Bound.neg hp

theorem one : Budget (1 : Ground ι) 0 0 := Bound.one

theorem unit_sign (u : ℤˣ) : Budget ((u : ℤ) : Ground ι) 0 0 := by
  rcases Int.units_eq_one_or u with hu | hu
  · simpa [hu] using (one (ι := ι))
  · simpa [hu] using (one (ι := ι)).neg

theorem sign_bound (a : Bool) : Budget (sign a : Ground ι) 0 0 := by
  cases a
  · exact one.neg
  · exact one

theorem prod {α : Type*} (s : Finset α) (p : α → Ground ι) (d h : α → ℕ)
    (hb : ∀ i ∈ s, Budget (p i) (d i) (h i)) :
    Budget (∏ i ∈ s, p i) (∑ i ∈ s, d i) (∑ i ∈ s, h i) := by
  rw [Budget, ← Finset.prod_pow_eq_pow_sum]
  exact Bound.prod s _ _ _ hb

theorem prod_const {α : Type*} (s : Finset α) (p : α → Ground ι)
    (hb : ∀ i ∈ s, Budget (p i) d h) :
    Budget (∏ i ∈ s, p i) (d*s.card) (h*s.card) := by
  have ht := Budget.prod s p (fun _ => d) (fun _ => h) hb
  simpa only [sum_const, smul_eq_mul, mul_comm] using ht

theorem det {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α (Ground ι))
    (hb : ∀ i j, Budget (M i j) d h) :
    Budget M.det (d*Fintype.card α) (h*Fintype.card α + (Fintype.card α)^2) := by
  let k := Fintype.card α
  have hs (σ : Equiv.Perm α) :
      Bound ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : Ground ι) * ∏ i, M (σ i) i) (d*k) (8^(h*k)) := by
    have hp := Budget.prod_const univ (fun i => M (σ i) i) (fun i _ => hb (σ i) i)
    simpa only [card_univ, zero_add, Budget, k] using (unit_sign (Equiv.Perm.sign σ)).mul hp
  rw [Matrix.det_apply']
  refine (Bound.sum univ _ (fun _ => 8^(h*k)) (fun σ _ => hs σ)).mono le_rfl ?_
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_perm, pow_add, mul_comm]
  apply Nat.mul_le_mul_left
  refine (Nat.factorial_le_pow k).trans ?_
  rw [pow_two, pow_mul]
  exact Nat.pow_le_pow_left ((Nat.le_succ k).trans (succ_le_eight_pow k)) _

end Budget

variable [Fintype ι]

theorem card_rows (m : ι → ℕ) : Fintype.card (Rows m) = ∑ i, m i := by
  simp [Rows, Fintype.card_sigma]

theorem row_lt_sum (m : ι → ℕ) (r : Rows m) : r.2.val < ∑ i, m i :=
  r.2.isLt.trans_le (single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (mem_univ r.1))

theorem generic_det_bound [DecidableEq ι] (m : ι → ℕ) (pos : ι → Bool)
    (d : Rows m → ℕ) (hd : ∀ j, d j ≤ ∑ i, m i) :
    Budget (integralMatrix m (genericCurve ι) genericX genericY pos d).det
      (16*(∑ i, m i)^2) (24*(∑ i, m i)^2) := by
  have h := Budget.det (integralMatrix m (genericCurve ι) genericX genericY pos d)
    (d := 16*(∑ i, m i)) (h := 23*(∑ i, m i))
    (fun r j => (generic_inputs r.1 (pos r.1)).entry_bound (row_lt_sum m r) (hd j))
  rw [card_rows, mul_assoc, mul_assoc, ← pow_two,
    show 23*(∑ i, m i)^2+(∑ i, m i)^2 = 24*(∑ i, m i)^2 by ring] at h
  exact h

end Determinants

section Global

variable [Fintype ι]

theorem halfPairs_sum (m : ι → ℕ) : (∑ i, halfPairs (m i)) ≤ (∑ i, m i)^2 := by
  rw [pow_two, sum_mul]
  apply sum_le_sum
  intro i _
  exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _
    ((Nat.sub_le _ _).trans (single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (mem_univ i))))

variable [LinearOrder ι]

theorem prefactor_budget (m : ι → ℕ) (pos : ι → Bool) :
    Budget (prefactor m (genericCurve ι) genericX genericY pos)
      (2*(∑ i, m i)^2) (5*(∑ i, m i)^2) := by
  have hsign (b : Bool) (n : ℕ) : Budget ((sign b : Ground ι)^n) 0 0 := by
    simpa using (Budget.sign_bound (ι := ι) b).pow n
  have h₁ : Budget ((-1 : Ground ι)^(∑ i, halfPairs (m i))) 0 0 := hsign false _
  have h₂ : Budget (∏ i, (sign (pos i) : Ground ι) ^
      (m i * (∑ j, m j) + ∑ j ∈ later i, m i * m j)) 0 0 := by
    simpa using Budget.prod_const univ _ (fun i _ => hsign (pos i)
      (m i * (∑ j, m j) + ∑ j ∈ later i, m i * m j))
  have hZ (i : ι) : Budget
      ((-sign (pos i) * Z (genericCurve ι) (genericX i) (genericY i))^(halfPairs (m i)))
      (2*halfPairs (m i)) (5*halfPairs (m i)) := by
    have h : Budget (Z (genericCurve ι) (genericX i) (genericY i)) 2 5 := generic_Z_bound i
    simpa only [zero_add] using ((Budget.sign_bound (pos i)).neg.mul h).pow (halfPairs (m i))
  have h₃ := Budget.prod univ _ (fun i => 2*halfPairs (m i)) (fun i => 5*halfPairs (m i))
    (fun i _ => hZ i)
  rw [← mul_sum, ← mul_sum] at h₃
  have h := (h₁.mul h₂).mul h₃
  simp only [zero_add] at h
  exact h.mono (Nat.mul_le_mul_left _ (halfPairs_sum m)) (Nat.mul_le_mul_left _ (halfPairs_sum m))

omit [Fintype ι] [LinearOrder ι] in
theorem horizontal_budget (i j : ι) : Budget (genericX j - genericX i) 1 1 :=
  ((generic_x_bound j).sub (generic_x_bound i)).mono le_rfl (by decide)

theorem padding_budget (H : ℕ) (m : ι → ℕ) (pos : ι → Bool) :
    Budget (padding H m (genericCurve ι) genericX pos)
      (5*(Fintype.card ι)^2*H^2) (5*(Fintype.card ι)^2*H^2) := by
  let s := Fintype.card ι
  have hs : s ≤ s^2 := by
    rw [pow_two]
    cases s with
    | zero => simp
    | succ n => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hE (i : ι) : Budget (E (genericCurve ι) (genericX i)) 4 4 :=
    (generic_E_bound i).mono le_rfl (by decide)
  have h₁ := Budget.prod_const univ _ (d := 4*H^2) (h := 4*H^2) (fun i _ =>
    ((hE i).pow (H^2 - m i*(m i-1))).mono
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  have hP (i) : Budget (∏ j ∈ later i,
      (genericX j - genericX i)^(H^2 - pairExponent m pos i j)) (H^2*s) (H^2*s) := by
    have h := Budget.prod_const (later i) _ (d := H^2) (h := H^2) (fun j _ =>
      ((horizontal_budget i j).pow (H^2 - pairExponent m pos i j)).mono
        (by rw [one_mul]; exact Nat.sub_le _ _) (by rw [one_mul]; exact Nat.sub_le _ _))
    exact h.mono (Nat.mul_le_mul_left _ (card_le_univ _)) (Nat.mul_le_mul_left _ (card_le_univ _))
  have h₂ := Budget.prod_const univ _ (fun i _ => hP i)
  rw [card_univ] at h₁ h₂
  have hle : 4*H^2*s + H^2*s*s ≤ 5*s^2*H^2 := by
    calc
      _ ≤ 4*H^2*s^2 + H^2*s*s :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ hs) _
      _ = _ := by ring
  exact (h₁.mul h₂).mono hle hle

omit [LinearOrder ι] in
theorem size_square (H : ℕ) (m : ι → ℕ) (hH : ∑ i, m i ≤ H) :
    (∑ i, m i)^2 ≤ (Fintype.card ι)^2*H^2 := by
  have h : (∑ i, m i) ≤ ∑ _i : ι, H := by
    refine sum_le_sum fun i hi => ?_
    exact (single_le_sum (f := m) (fun _ _ => Nat.zero_le _) hi).trans hH
  rw [sum_const, card_univ, smul_eq_mul] at h
  rw [← mul_pow]
  exact Nat.pow_le_pow_left h _

/-- A bound on the actual integer polynomial before reducing any ordinate
squares. Zero multiplicities, the empty matrix and H=0 are allowed. -/
theorem integralNet_bound (H : ℕ) (m : ι → ℕ) (hH : ∑ i, m i ≤ H)
    (pos : ι → Bool) (d : Rows m → ℕ) (hd : ∀ j, d j ≤ ∑ i, m i) :
    Budget (integralNet H m pos d) (24*(Fintype.card ι)^2*H^2) (40*(Fintype.card ι)^2*H^2) := by
  have h := ((padding_budget H m pos).mul (prefactor_budget m pos)).mul
    (generic_det_bound m pos d hd)
  have hle := size_square H m hH
  refine h.mono ?_ ?_
  · rw [mul_assoc 5, mul_assoc 24]
    omega
  · rw [mul_assoc 5, mul_assoc 40]
    omega

end Global

section Reduction

open scoped Pointwise

def Reduced (p : Ground ι) : Prop := ∀ v ∈ p.support, ∀ i, v (.y i) ≤ 1

def replacement (i : ι) : Ground ι :=
  N (genericCurve ι) (genericX i) - L (genericCurve ι) (genericX i) * genericY i

def relations (ι : Type*) : Ideal (Ground ι) :=
  Ideal.span (Set.range (fun i : ι => (genericY i)^2 - replacement i))

theorem quotient_square (i : ι) :
    Ideal.Quotient.mk (relations ι) (genericY i ^ 2) =
      Ideal.Quotient.mk (relations ι) (replacement i) :=
  Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨i, rfl⟩)

theorem replacement_bound (i : ι) : Bound (replacement i) 4 (4+2*8^4) :=
  (generic_N_bound i).sub ((generic_L_bound i).mul (generic_y_bound i))

theorem lower_mass {p : Ground ι} {v : Exps ι} (hv : v ∈ p.support) :
    8^(4*yWeight v) ≤ mass p := by
  have hp : 0 < (p.coeff v).natAbs := Int.natAbs_pos.mpr (MvPolynomial.mem_support_iff.mp hv)
  exact (Nat.le_mul_of_pos_left _ hp).trans
    (single_le_sum (f := fun u => termMass u (p.coeff u)) (fun _ _ => Nat.zero_le _) hv)

/-- All monomials in the replacement have ordinate degree at most one.
The strict mass gap alone already forces this. -/
theorem replacement_order (i : ι) {v : Exps ι} (hv : v ∈ (replacement i).support) :
    yWeight v ≤ 1 := by
  by_contra h
  have ha := (eight_mono (by omega : 8 ≤ 4*yWeight v)).trans
    ((lower_mass hv).trans (replacement_bound i).size)
  exact (by decide : ¬ (8 : ℕ)^8 ≤ 4 + 2*8^4) ha

theorem reduced_sum {α : Type*} {s : Finset α} {p : α → Ground ι}
    (h : ∀ i ∈ s, Reduced (p i)) : Reduced (∑ i ∈ s, p i) := by
  classical
  intro v hv
  obtain ⟨i, hi, hm⟩ := mem_biUnion.mp (MvPolynomial.support_sum hv)
  exact h i hi v hm

theorem reduce_from_terms (p : Ground ι) {d n : ℕ} (hp : Bound p d n)
    (hr : ∀ v ∈ p.support, ∃ q : Ground ι, Reduced q ∧
      Bound q (degWeight v) (termMass v (p.coeff v)) ∧
      Ideal.Quotient.mk (relations ι) q =
        Ideal.Quotient.mk (relations ι) (MvPolynomial.monomial v (p.coeff v))) :
    ∃ q : Ground ι, Reduced q ∧ Bound q d n ∧
      Ideal.Quotient.mk (relations ι) q = Ideal.Quotient.mk (relations ι) p := by
  classical
  choose! q hq using hr
  refine ⟨∑ v ∈ p.support, q v, reduced_sum (fun v hv => (hq v hv).1), ?_, ?_⟩
  · exact (Bound.sum p.support q (fun v => termMass v (p.coeff v))
      (fun v hv => (hq v hv).2.1.mono (hp.deg v hv) le_rfl)).mono le_rfl hp.size
  · conv_rhs => rw [p.as_sum]
    rw [map_sum, map_sum]
    exact sum_congr rfl fun v hv => (hq v hv).2.2

theorem weight_single_y (i : ι) :
    yWeight (Finsupp.single (.y i) 2) = 2 ∧ degWeight (Finsupp.single (.y i) 2) = 4 := by
  simp [yWeight, degWeight, Finsupp.weight_single, yCount, degreeWeight]

/-- Replacing one square lowers total ordinate degree strictly and
preserves the two upper bounds, including the coefficient multiplicity. -/
theorem square_step (i : ι) (v : Exps ι) (a : ℤ) :
    let w := v + Finsupp.single (.y i) 2
    let q := MvPolynomial.monomial v a * replacement i
    Bound q (degWeight w) (termMass w a) ∧
    (∀ u ∈ q.support, yWeight u < yWeight w) ∧
    Ideal.Quotient.mk (relations ι) q =
      Ideal.Quotient.mk (relations ι) (MvPolynomial.monomial w a) := by
  classical
  intro w q
  have hy : yWeight w = yWeight v + 2 := by rw [show w = _ by rfl, map_add, (weight_single_y i).1]
  refine ⟨?_, ?_, ?_⟩
  · refine ((Bound.monomial v a).mul (replacement_bound i)).mono ?_ ?_
    · rw [show w = _ by rfl, map_add, (weight_single_y i).2]
    · rw [termMass, termMass, hy, mul_add 4 (yWeight v) 2, pow_add, ← mul_assoc]
      exact Nat.mul_le_mul_left _ (by decide)
  · intro u hu
    obtain ⟨r, hr, t, ht, rfl⟩ := mem_add.mp (MvPolynomial.support_mul _ _ hu)
    have hr' := mem_singleton.mp (MvPolynomial.support_monomial_subset hr)
    have ht' := replacement_order i ht
    rw [hr', map_add, hy]
    omega
  · unfold q w
    rw [MvPolynomial.monomial_add_single, map_mul, map_mul, ← quotient_square]
    rfl

theorem reduce_monomial (v : Exps ι) (a : ℤ) :
    ∃ q : Ground ι, Reduced q ∧ Bound q (degWeight v) (termMass v a) ∧
      Ideal.Quotient.mk (relations ι) q =
        Ideal.Quotient.mk (relations ι) (MvPolynomial.monomial v a) := by
  classical
  generalize hk : yWeight v = k
  induction k using Nat.strong_induction_on generalizing v a with
  | ind k ih =>
    by_cases h : ∀ i, v (.y i) ≤ 1
    · refine ⟨MvPolynomial.monomial v a, ?_, Bound.monomial v a, rfl⟩
      intro u hu
      rw [mem_singleton.mp (MvPolynomial.support_monomial_subset hu)]
      exact h
    push Not at h
    obtain ⟨i, hi⟩ := h
    have hv : Finsupp.single (.y i) 2 ≤ v := Finsupp.single_le_iff.mpr hi
    let r := v - Finsupp.single (.y i) 2
    have hr : r + Finsupp.single (.y i) 2 = v := tsub_add_cancel_of_le hv
    have hs := square_step i r a
    dsimp only at hs
    rw [hr] at hs
    obtain ⟨q, hq, hB, he⟩ := reduce_from_terms _ hs.1
      (fun u hu => ih (yWeight u) (lt_of_lt_of_eq (hs.2.1 u hu) hk) u _ rfl)
    exact ⟨q, hq, hB, he.trans hs.2.2⟩

theorem reduce_polynomial (p : Ground ι) (d n : ℕ) (hp : Bound p d n) :
    ∃ q : Ground ι, Reduced q ∧ Bound q d n ∧ q-p ∈ relations ι := by
  obtain ⟨q, hq, hB, he⟩ := reduce_from_terms p hp (fun v _ => reduce_monomial v _)
  exact ⟨q, hq, hB, Ideal.Quotient.eq.mp he⟩

theorem eval_relations {R : Type*} [CommRing R] (W : WeierstrassCurve R) (x y : ι → R)
    (hpt : ∀ i, W.toAffine.Equation (x i) (y i)) :
    relations ι ≤ RingHom.ker (eval W x y) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, sub_eq_zero, map_pow, eval_y,
    replacement, map_sub, map_mul, eval_y]
  have hN : eval W x y (N (genericCurve ι) (genericX i)) = N W (x i) := by
    have h := map_rhs (eval W x y) (genericCurve ι) (genericX i) 0
    rwa [eval_curve, eval_x, rhs, rhs] at h
  have hL : eval W x y (L (genericCurve ι) (genericX i)) = L W (x i) := by
    simp [L, genericCurve, genericX, eval, assignments]
  rw [hN, hL]
  exact eq_sub_of_add_eq ((root_iff _ _ _).mp (hpt i))

end Reduction

section Final

theorem Bound.totalDegree {p : Ground ι} {d n : ℕ} (h : Bound p d n) :
    p.totalDegree ≤ d := by
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro v hv
  refine le_trans ?_ (h.deg v hv)
  rw [degWeight, Finsupp.weight_apply]
  refine Finsupp.sum_le_sum fun i _ => ?_
  rw [smul_eq_mul]
  exact Nat.le_mul_of_pos_right _ (show 0 < degreeWeight i by unfold degreeWeight; omega)

theorem Bound.unweighted {p : Ground ι} {d n : ℕ} (h : Bound p d n) :
    (∑ v ∈ p.support, (p.coeff v).natAbs) ≤ n := by
  refine le_trans ?_ h.size
  exact sum_le_sum fun _ _ => Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by decide : 0 < 8))

variable [Fintype ι] [LinearOrder ι]

/-- The normalized confluent polynomial has a representative in the
squarefree ordinate monomials with the manuscript's quantitative bounds.
Its difference from the original formula is in the integral relation ideal. -/
theorem reducedIntegralNet (H : ℕ) (m : ι → ℕ) (hH : ∑ i, m i ≤ H)
    (pos : ι → Bool) (d : Rows m → ℕ) (hd : ∀ j, d j ≤ ∑ i, m i) :
    ∃ q : Ground ι, Reduced q ∧
      Budget q (24*(Fintype.card ι)^2*H^2) (40*(Fintype.card ι)^2*H^2) ∧
      q - integralNet H m pos d ∈ relations ι :=
  reduce_polynomial _ _ _ (integralNet_bound H m hH pos d hd)

/-- The polynomial is fixed before specifying the target values.
The hypotheses on w describe the signed determinant equation and the
local Weierstrass branches used in it. -/
theorem height_and_specialization (H : ℕ) (m : ι → ℕ) (hH : ∑ i, m i ≤ H)
    (pos : ι → Bool) (d : Rows m → ℕ) (hd : ∀ j, d j ≤ ∑ i, m i) :
    ∃ q : Ground ι, Reduced q ∧
      q.totalDegree ≤ 24*(Fintype.card ι)^2*H^2 ∧
      (∑ v ∈ q.support, (q.coeff v).natAbs) ≤ 8^(40*(Fintype.card ι)^2*H^2) ∧
      ∀ {R : Type*} [CommRing R] (W : WeierstrassCurve R) (x y : ι → R)
        (η : ι → PowerSeries R) (w : R),
        (∀ i, W.toAffine.Equation (x i) (y i)) →
        (∀ i, PowerSeries.coeff 0 (η i) = ordinate W (x i) (y i) (pos i)) →
        (∀ i, (W.map PowerSeries.C).toAffine.Equation
          (PowerSeries.C (x i) + PowerSeries.X) (η i)) →
        w * pairProduct x (pairExponent m pos) =
          prefactor m W x y pos * (actual m x η d).det →
        eval W x y q = D W x^(H^2) * w := by
  obtain ⟨q, hq, hB, hr⟩ := reducedIntegralNet H m hH pos d hd
  refine ⟨q, hq, Bound.totalDegree hB, Bound.unweighted hB, ?_⟩
  intro R _ W x y η w hpt h0 he hw
  have hker := RingHom.mem_ker.mp (eval_relations W x y hpt hr)
  rwa [map_sub, sub_eq_zero, integralNet_spec H m hH W x y pos d η w h0 he hw] at hker

end Final

end ECIdentity.JetHeight

end

#print axioms ECIdentity.JetHeight.root_iff
#print axioms ECIdentity.JetHeight.signed_root
#print axioms ECIdentity.JetHeight.signed_Z
#print axioms ECIdentity.JetHeight.square_Z
#print axioms ECIdentity.JetHeight.map_rhs
#print axioms ECIdentity.JetHeight.map_Z
#print axioms ECIdentity.JetHeight.map_E
#print axioms ECIdentity.JetHeight.map_ordinate
#print axioms ECIdentity.JetHeight.rhs_series
#print axioms ECIdentity.JetHeight.rhs_coeff
#print axioms ECIdentity.JetHeight.coeff_square
#print axioms ECIdentity.JetHeight.coeff_lhs
#print axioms ECIdentity.JetHeight.equation_iff_coeff
#print axioms ECIdentity.JetHeight.b_solution
#print axioms ECIdentity.JetHeight.unique_solution
#print axioms ECIdentity.JetHeight.U_zero
#print axioms ECIdentity.JetHeight.U_one
#print axioms ECIdentity.JetHeight.U_succ
#print axioms ECIdentity.JetHeight.scaled_U
#print axioms ECIdentity.JetHeight.scaled_row
#print axioms ECIdentity.JetHeight.scaled_entry
#print axioms ECIdentity.JetHeight.total_row_exponent
#print axioms ECIdentity.JetHeight.poleList_le
#print axioms ECIdentity.JetHeight.row_product
#print axioms ECIdentity.JetHeight.scaled_det
#print axioms ECIdentity.JetHeight.map_prefactor
#print axioms ECIdentity.JetHeight.map_pairProduct
#print axioms ECIdentity.JetHeight.map_D
#print axioms ECIdentity.JetHeight.padding_eq
#print axioms ECIdentity.JetHeight.normalized_spec
#print axioms ECIdentity.JetHeight.eval_curve
#print axioms ECIdentity.JetHeight.eval_x
#print axioms ECIdentity.JetHeight.eval_y
#print axioms ECIdentity.JetHeight.universal_U
#print axioms ECIdentity.JetHeight.integralNet_spec
#print axioms ECIdentity.JetHeight.integralNet_of_units
#print axioms ECIdentity.JetHeight.mass_superset
#print axioms ECIdentity.JetHeight.mass_add_le
#print axioms ECIdentity.JetHeight.mass_neg
#print axioms ECIdentity.JetHeight.termMass_mul
#print axioms ECIdentity.JetHeight.Bound.mono
#print axioms ECIdentity.JetHeight.Bound.add
#print axioms ECIdentity.JetHeight.Bound.neg
#print axioms ECIdentity.JetHeight.Bound.sub
#print axioms ECIdentity.JetHeight.Bound.zero
#print axioms ECIdentity.JetHeight.Bound.one
#print axioms ECIdentity.JetHeight.Bound.natural
#print axioms ECIdentity.JetHeight.Bound.atom
#print axioms ECIdentity.JetHeight.Bound.monomial
#print axioms ECIdentity.JetHeight.Bound.sum
#print axioms ECIdentity.JetHeight.Bound.mul
#print axioms ECIdentity.JetHeight.Bound.pow
#print axioms ECIdentity.JetHeight.Bound.prod
#print axioms ECIdentity.JetHeight.eight_mono
#print axioms ECIdentity.JetHeight.cat_step
#print axioms ECIdentity.JetHeight.cat_ge_one
#print axioms ECIdentity.JetHeight.cat_upper
#print axioms ECIdentity.JetHeight.generic_x_bound
#print axioms ECIdentity.JetHeight.generic_y_bound
#print axioms ECIdentity.JetHeight.generic_L_bound
#print axioms ECIdentity.JetHeight.generic_N_bound
#print axioms ECIdentity.JetHeight.generic_E_bound
#print axioms ECIdentity.JetHeight.generic_Z_bound
#print axioms ECIdentity.JetHeight.generic_rhs_bound
#print axioms ECIdentity.JetHeight.generic_inputs
#print axioms ECIdentity.JetHeight.Inputs.first
#print axioms ECIdentity.JetHeight.convolution_bound
#print axioms ECIdentity.JetHeight.Inputs.catalan_bound
#print axioms ECIdentity.JetHeight.Inputs.jet_bound
#print axioms ECIdentity.JetHeight.Inputs.all_jets
#print axioms ECIdentity.JetHeight.power_coeff_bound
#print axioms ECIdentity.JetHeight.evenPart_bound
#print axioms ECIdentity.JetHeight.oddPart_bound
#print axioms ECIdentity.JetHeight.succ_le_eight_pow
#print axioms ECIdentity.JetHeight.Inputs.row_term
#print axioms ECIdentity.JetHeight.Inputs.entry_bound
#print axioms ECIdentity.JetHeight.Budget.mono
#print axioms ECIdentity.JetHeight.Budget.mul
#print axioms ECIdentity.JetHeight.Budget.pow
#print axioms ECIdentity.JetHeight.Budget.neg
#print axioms ECIdentity.JetHeight.Budget.one
#print axioms ECIdentity.JetHeight.Budget.unit_sign
#print axioms ECIdentity.JetHeight.Budget.sign_bound
#print axioms ECIdentity.JetHeight.Budget.prod
#print axioms ECIdentity.JetHeight.Budget.prod_const
#print axioms ECIdentity.JetHeight.Budget.det
#print axioms ECIdentity.JetHeight.card_rows
#print axioms ECIdentity.JetHeight.row_lt_sum
#print axioms ECIdentity.JetHeight.generic_det_bound
#print axioms ECIdentity.JetHeight.halfPairs_sum
#print axioms ECIdentity.JetHeight.prefactor_budget
#print axioms ECIdentity.JetHeight.horizontal_budget
#print axioms ECIdentity.JetHeight.padding_budget
#print axioms ECIdentity.JetHeight.size_square
#print axioms ECIdentity.JetHeight.integralNet_bound
#print axioms ECIdentity.JetHeight.quotient_square
#print axioms ECIdentity.JetHeight.replacement_bound
#print axioms ECIdentity.JetHeight.lower_mass
#print axioms ECIdentity.JetHeight.replacement_order
#print axioms ECIdentity.JetHeight.reduced_sum
#print axioms ECIdentity.JetHeight.reduce_from_terms
#print axioms ECIdentity.JetHeight.weight_single_y
#print axioms ECIdentity.JetHeight.square_step
#print axioms ECIdentity.JetHeight.reduce_monomial
#print axioms ECIdentity.JetHeight.reduce_polynomial
#print axioms ECIdentity.JetHeight.eval_relations
#print axioms ECIdentity.JetHeight.Bound.totalDegree
#print axioms ECIdentity.JetHeight.Bound.unweighted
#print axioms ECIdentity.JetHeight.reducedIntegralNet
#print axioms ECIdentity.JetHeight.height_and_specialization
