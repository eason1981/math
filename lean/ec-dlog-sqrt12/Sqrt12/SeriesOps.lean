import Sqrt12.PadicLift
import ECIdentity.TateChange
import ECIdentity.TateParameter
import ECIdentity.TateAddition
import RateSqrtTwelve
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Explicit Power-Series, Implicit Tate Recursion, Horner Evaluation, and Lagrange Interpolation

This module formalizes Section 5.2 (`tate.tex`, lines 60–79) and Lemma 10.1 (`cost.tex`)
over an arbitrary commutative ring `R`, representing truncated power series modulo `X^(K+1)`
concretely as coefficient vectors `TruncSeries R K := Fin (K + 1) → R`.

## Contents

1. **Costed ring-operation and space model (`Costed`)**:
   Every explicit algorithm returns a `Costed α` recording its value `val : α`, its exact
   count `ops : ℕ` of ring operations (`+`, `-`, `*`), and its peak simultaneously stored
   `R`-records `space : ℕ`.
2. **Truncated power-series arithmetic (`seriesAdd`, `seriesSub`, `seriesMul`, `seriesInv`,
   `seriesPow`, `seriesComp`)**:
   - Exact agreement with `PowerSeries R` modulo `X^(K+1)` (and `Polynomial R` modulo `X^(K+1)`).
   - Exact ring-operation counts:
     - `seriesAdd`: `K + 1` ops, `O(K)` space.
     - `seriesMul`: `(K + 1)^2` ops, `O(K)` space.
     - `seriesInv`: `≤ (K + 1)^2` ops, `O(K)` space.
     - `seriesPow` (iterative binary squaring): `≤ 2 * (Nat.clog 2 (e + 1) + 1) * (K + 1)^2` ops,
       `O(K)` space.
     - `seriesComp` (Horner composition for zero constant term): `≤ (K + 1)^3` ops, `O(K)` space.
3. **Tate unimodular Jacobian and degree-by-degree recursion (`tate.tex` lines 60–79)**:
   - Explicit family `a₁(S), ..., a₆(S)` from (5.1) and the 5 Tate equations in `(γ, w, r, z, t)`.
   - The `5 × 5` upper-triangular Jacobian matrix `tateJacobianMatrix` with diagonal
     `(-1, -1, 1, -1, 1)` and determinant `-1`.
   - Concrete degree-by-degree recursion `tateRecurseCosted` constructing the unique solution
     modulo `S^(K+1)` with `(γ₀, w₀, r₀, z₀, t₀) = (1, 0, 0, 0, 0)` and `t₁ = -1` in
     `≤ 68 * (K + 1)^4` ring operations and `≤ 39 * (K + 1)` stored coefficients.
   - Scalar point-branch recursion `pointBranchRecurseCosted` solving `x_j(S) = γ^2 X(U_j, t) + r`
     with unit initial derivative `(1 + u_j) / (1 - u_j)^3`, agreeing with
     `ECIdentity.TateParameter.exists_unique_parameter` modulo `S^(K+1)`, in
     `≤ 26 * (K + 1)^4` ring operations and `≤ 24 * (K + 1)` stored coefficients.
4. **Horner evaluation and explicit Lagrange interpolation**:
   - `hornerEvalCosted`: agrees with polynomial evaluation, costing exactly `2 * K` ring ops
     (`K` multiplications + `K` additions), and `N * (2 * K) ≤ N * (2 * K + 1)` across `N` nodes.
   - `lagrangePolyCosted`: forms each basis polynomial afresh by linear-factor multiplication,
     agrees with `Sqrt12.PadicLift.lagrangeInterpolate` (and recovers `H` via
     `Sqrt12.PadicLift.lagrangeInterpolate_recover`), costing `≤ 6 * N^3` ring ops and
     `≤ 5 * N + 3` stored coefficients.
5. **Lemma 10.1 total outer operation and space bounds**:
   - For `1 ≤ D`, `1 ≤ Y`, `K ≤ D * Y^2`, `N ≤ D * Y^2`:
     `K^4 + N * K + N^3 + K + N ≤ 5 * D^4 * Y^8` and `C * (K + N) ≤ 2 * C * D * Y^2`.
   - Concrete combined outer stage bound and bridge to `SqrtTwelveRate`.
-/

open scoped BigOperators Polynomial Matrix
open PowerSeries

namespace Sqrt12.SeriesOps

/-!
## 1. Costed Computations and Concrete Truncated Series
-/

/-- Result of an explicit ring algorithm tracking its computed value, exact count of
ring operations (`+`, `-`, `*`), and peak simultaneously stored `R`-records. -/
structure Costed (α : Type*) where
  val : α
  ops : ℕ
  space : ℕ

/-- Concrete representation of a truncated power series modulo `X^(K+1)`. -/
abbrev TruncSeries (R : Type*) (K : ℕ) := Fin (K + 1) → R

section BasicSeries

variable {R : Type*} [CommRing R]

/-- Safe total indexing into `TruncSeries R K`, returning `0` beyond degree `K`. -/
def coeffOrZero {K : ℕ} (f : TruncSeries R K) (j : ℕ) : R :=
  if h : j < K + 1 then f ⟨j, h⟩ else 0

@[simp]
lemma coeffOrZero_of_lt {K : ℕ} (f : TruncSeries R K) {j : ℕ} (hj : j < K + 1) :
    coeffOrZero f j = f ⟨j, hj⟩ :=
  dif_pos hj

@[simp]
lemma coeffOrZero_fin {K : ℕ} (f : TruncSeries R K) (j : Fin (K + 1)) :
    coeffOrZero f j.val = f j :=
  dif_pos j.isLt

/-- Truncate a formal power series to its first `K + 1` coefficients. -/
noncomputable def truncSeries (K : ℕ) (F : R⟦X⟧) : TruncSeries R K :=
  fun k => PowerSeries.coeff k.val F

/-- Embed a length-`N` coefficient vector `Fin N → R` as a polynomial of degree `< N`. -/
noncomputable def toPolyN {N : ℕ} (f : Fin N → R) : R[X] :=
  ∑ k : Fin N, Polynomial.monomial k.val (f k)

/-- Embed a truncated series `Fin (K + 1) → R` as a polynomial of degree `≤ K`. -/
noncomputable def toPoly {K : ℕ} (f : TruncSeries R K) : R[X] :=
  toPolyN f

/-- Embed a truncated series `Fin (K + 1) → R` into `R⟦X⟧` as a polynomial of degree `≤ K`. -/
noncomputable def toPowerSeries {K : ℕ} (f : TruncSeries R K) : R⟦X⟧ :=
  (toPoly f : R⟦X⟧)

/-- Truncate a polynomial `P : R[X]` to `TruncSeries R K`. -/
def polyToTrunc (K : ℕ) (P : R[X]) : TruncSeries R K :=
  fun k => P.coeff k.val

lemma truncSeries_coe_poly {K : ℕ} (P : R[X]) :
    truncSeries K (P : R⟦X⟧) = polyToTrunc K P := by
  funext k
  simp [truncSeries, polyToTrunc, Polynomial.coeff_coe]

lemma coeff_toPolyN {N : ℕ} (f : Fin N → R) (n : ℕ) :
    (toPolyN f).coeff n = if h : n < N then f ⟨n, h⟩ else 0 := by
  unfold toPolyN
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  by_cases hn : n < N
  · rw [dif_pos hn, Finset.sum_eq_single ⟨n, hn⟩]
    · simp
    · intro k _ hk
      have hne : k.val ≠ n := fun h => hk (Fin.ext h)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [dif_neg hn]
    apply Finset.sum_eq_zero
    intro k _
    have hne : k.val ≠ n := by omega
    simp [hne]

lemma coeff_toPoly {K : ℕ} (f : TruncSeries R K) (n : ℕ) :
    (toPoly f).coeff n = if h : n < K + 1 then f ⟨n, h⟩ else 0 :=
  coeff_toPolyN f n

lemma coeff_toPowerSeries {K : ℕ} (f : TruncSeries R K) (n : ℕ) :
    PowerSeries.coeff n (toPowerSeries f) = if h : n < K + 1 then f ⟨n, h⟩ else 0 := by
  rw [toPowerSeries, Polynomial.coeff_coe, coeff_toPoly]

lemma truncSeries_toPowerSeries {K : ℕ} (f : TruncSeries R K) :
    truncSeries K (toPowerSeries f) = f := by
  funext k
  simp [truncSeries, coeff_toPowerSeries, k.isLt]

lemma toPowerSeries_truncSeries_dvd {K : ℕ} (F : R⟦X⟧) :
    PowerSeries.X ^ (K + 1) ∣ toPowerSeries (truncSeries K F) - F := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro n hn
  rw [map_sub, coeff_toPowerSeries, dif_pos hn, truncSeries, sub_self]

lemma truncSeries_eq_iff_dvd {K : ℕ} (F G : R⟦X⟧) :
    truncSeries K F = truncSeries K G ↔ PowerSeries.X ^ (K + 1) ∣ F - G := by
  rw [PowerSeries.X_pow_dvd_iff]
  constructor
  · intro h n hn
    rw [map_sub, sub_eq_zero]
    exact congrFun h ⟨n, hn⟩
  · intro h
    funext ⟨n, hn⟩
    have h0 := h n hn
    rwa [map_sub, sub_eq_zero] at h0

lemma truncSeries_eq_iff_cut {K : ℕ} (F G : R⟦X⟧) :
    truncSeries K F = truncSeries K G ↔
      ECIdentity.Uniqueness.cut R K F = ECIdentity.Uniqueness.cut R K G := by
  rw [ECIdentity.TateAddition.cut_eq_iff]
  constructor
  · intro h i hi
    exact congrFun h ⟨i, hi⟩
  · intro h
    funext ⟨i, hi⟩
    exact h i hi

lemma cut_toPowerSeries_truncSeries {K : ℕ} (F : R⟦X⟧) :
    ECIdentity.Uniqueness.cut R K (toPowerSeries (truncSeries K F)) =
      ECIdentity.Uniqueness.cut R K F := by
  rw [← truncSeries_eq_iff_cut, truncSeries_toPowerSeries]

lemma toPolyN_degree_lt {N : ℕ} (f : Fin N → R) :
    (toPolyN f).degree < (N : WithBot ℕ) := by
  unfold toPolyN
  refine lt_of_le_of_lt (Polynomial.degree_sum_le Finset.univ _) ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe N)).mpr ?_
  intro k _
  exact lt_of_le_of_lt (Polynomial.degree_monomial_le k.val (f k)) (WithBot.coe_lt_coe.mpr k.isLt)

lemma toPoly_natDegree_le {K : ℕ} (f : TruncSeries R K) :
    (toPoly f).natDegree ≤ K := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_
  intro n hn
  rw [coeff_toPoly, dif_neg (by omega)]

lemma toPoly_polyToTrunc_eq {K : ℕ} {P : R[X]} (hP : P.natDegree ≤ K) :
    toPoly (polyToTrunc K P) = P := by
  ext n
  rw [coeff_toPoly]
  split_ifs with h
  · rfl
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- Constant truncated series `c`. -/
def seriesConst {K : ℕ} (c : R) : TruncSeries R K :=
  fun k => if k.val = 0 then c else 0

/-- The zero truncated series. -/
def seriesZero {K : ℕ} : TruncSeries R K :=
  fun _ => 0

/-- The unit constant truncated series `1`. -/
def seriesOne {K : ℕ} : TruncSeries R K :=
  seriesConst 1

lemma truncSeries_C {K : ℕ} (c : R) :
    truncSeries K (PowerSeries.C c) = seriesConst c := by
  funext ⟨k, hk⟩
  cases k with
  | zero => simp [truncSeries, seriesConst]
  | succ k => simp [truncSeries, seriesConst]

lemma truncSeries_zero (K : ℕ) :
    truncSeries K (0 : R⟦X⟧) = seriesZero := by
  funext k
  simp [truncSeries, seriesZero]

lemma truncSeries_one (K : ℕ) :
    truncSeries K (1 : R⟦X⟧) = seriesOne := by
  simpa [seriesOne] using truncSeries_C (K := K) (1 : R)

/-- Update the `m`-th coefficient of a truncated series by adding `d`. -/
def seriesUpdateAdd {K : ℕ} (f : TruncSeries R K) (m : ℕ) (d : R) : TruncSeries R K :=
  fun k => if k.val = m then f k + d else f k

lemma toPowerSeries_seriesUpdateAdd {K : ℕ} (f : TruncSeries R K) {m : ℕ} (hm : m ≤ K) (d : R) :
    toPowerSeries (seriesUpdateAdd f m d) =
      toPowerSeries f + PowerSeries.X ^ m * PowerSeries.C d := by
  apply PowerSeries.ext
  intro n
  rw [map_add, coeff_toPowerSeries, coeff_toPowerSeries, PowerSeries.coeff_X_pow_mul']
  by_cases h : n < K + 1
  · rw [dif_pos h, dif_pos h, seriesUpdateAdd]
    by_cases hnm : n = m
    · subst hnm
      simp
    · rw [if_neg hnm]
      split_ifs with hle
      · have hne : n - m ≠ 0 := by omega
        simp [PowerSeries.coeff_C, hne]
      · simp
  · rw [dif_neg h, dif_neg h, zero_add]
    split_ifs with hle
    · have hne : n - m ≠ 0 := by omega
      simp [PowerSeries.coeff_C, hne]
    · rfl

/-!
## 2. Truncated Power-Series Operations with Exact Cost Bounds
-/

/-! ### 2.1 Addition, Subtraction, Constant Shift, and Scaling -/

/-- Addition of truncated series modulo `X^(K+1)`. -/
def seriesAdd {K : ℕ} (f g : TruncSeries R K) : TruncSeries R K :=
  fun k => f k + g k

/-- Costed addition: exactly `K + 1` ring additions and `3 * (K + 1)` stored elements. -/
def seriesAddCosted {K : ℕ} (f g : TruncSeries R K) : Costed (TruncSeries R K) :=
  ⟨seriesAdd f g, K + 1, 3 * (K + 1)⟩

/-- Subtraction of truncated series modulo `X^(K+1)`. -/
def seriesSub {K : ℕ} (f g : TruncSeries R K) : TruncSeries R K :=
  fun k => f k - g k

/-- Costed subtraction: exactly `K + 1` ring subtractions and `3 * (K + 1)` stored elements. -/
def seriesSubCosted {K : ℕ} (f g : TruncSeries R K) : Costed (TruncSeries R K) :=
  ⟨seriesSub f g, K + 1, 3 * (K + 1)⟩

/-- Scalar multiplication of a truncated series. -/
def seriesScale {K : ℕ} (c : R) (f : TruncSeries R K) : TruncSeries R K :=
  fun k => c * f k

/-- Costed scalar multiplication: `K + 1` multiplications and `2 * (K + 1) + 1` stored elements. -/
def seriesScaleCosted {K : ℕ} (c : R) (f : TruncSeries R K) : Costed (TruncSeries R K) :=
  ⟨seriesScale c f, K + 1, 2 * (K + 1) + 1⟩

/-- Adding a constant `c` to the degree-0 coefficient of a truncated series. -/
def seriesAddConst {K : ℕ} (f : TruncSeries R K) (c : R) : TruncSeries R K :=
  fun k => if k.val = 0 then f k + c else f k

/-- Costed constant shift: `1` ring addition and `K + 2` stored elements. -/
def seriesAddConstCosted {K : ℕ} (f : TruncSeries R K) (c : R) : Costed (TruncSeries R K) :=
  ⟨seriesAddConst f c, 1, K + 2⟩

theorem seriesAdd_agrees {K : ℕ} (F G : R⟦X⟧) :
    seriesAdd (truncSeries K F) (truncSeries K G) = truncSeries K (F + G) := by
  funext k
  simp [seriesAdd, truncSeries, map_add]

theorem seriesAdd_agrees_poly {K : ℕ} (P Q : R[X]) :
    seriesAdd (polyToTrunc K P) (polyToTrunc K Q) = polyToTrunc K (P + Q) := by
  funext k
  simp [seriesAdd, polyToTrunc]

theorem seriesSub_agrees {K : ℕ} (F G : R⟦X⟧) :
    seriesSub (truncSeries K F) (truncSeries K G) = truncSeries K (F - G) := by
  funext k
  simp [seriesSub, truncSeries, map_sub]

theorem seriesScale_agrees {K : ℕ} (c : R) (F : R⟦X⟧) :
    seriesScale c (truncSeries K F) = truncSeries K (PowerSeries.C c * F) := by
  funext k
  simp [seriesScale, truncSeries, PowerSeries.coeff_C_mul]

theorem seriesAddConst_agrees {K : ℕ} (F : R⟦X⟧) (c : R) :
    seriesAddConst (truncSeries K F) c = truncSeries K (F + PowerSeries.C c) := by
  funext ⟨k, hk⟩
  cases k with
  | zero => simp [seriesAddConst, truncSeries]
  | succ k => simp [seriesAddConst, truncSeries]

theorem seriesAddCosted_ops {K : ℕ} (f g : TruncSeries R K) :
    (seriesAddCosted f g).ops = K + 1 := rfl

theorem seriesAddCosted_space {K : ℕ} (f g : TruncSeries R K) :
    (seriesAddCosted f g).space = 3 * (K + 1) := rfl

/-! ### 2.2 Truncated Series Multiplication (Cauchy Convolution) -/

/-- Explicit counted inner convolution `∑_{j=0}^m f_j * g_{k - j}`:
uses `m + 1` multiplications and `m` additions, totaling `2 * m + 1` ring ops. -/
def convStepCosted {K : ℕ} (f g : TruncSeries R K) (k : ℕ) (hk : k ≤ K) :
    ∀ (m : ℕ), m ≤ k → Costed R
  | 0, _ =>
    ⟨f 0 * g ⟨k, Nat.lt_succ_of_le hk⟩, 1, 1⟩
  | m + 1, hm =>
    let prev := convStepCosted f g k hk m (Nat.le_of_succ_le hm)
    let term := f ⟨m + 1, by omega⟩ * g ⟨k - (m + 1), by omega⟩
    ⟨prev.val + term, prev.ops + 2, 2⟩

lemma convStepCosted_val {K : ℕ} (f g : TruncSeries R K) (k : ℕ) (hk : k ≤ K)
    (m : ℕ) (hm : m ≤ k) :
    (convStepCosted f g k hk m hm).val =
      ∑ j ∈ Finset.range (m + 1), coeffOrZero f j * coeffOrZero g (k - j) := by
  induction m with
  | zero =>
    simp only [convStepCosted, zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
      coeffOrZero_of_lt _ (Nat.zero_lt_succ K), coeffOrZero_of_lt _ (Nat.lt_succ_of_le hk)]
    rfl
  | succ m ih =>
    simp only [convStepCosted, ih (Nat.le_of_succ_le hm), Finset.sum_range_succ,
      coeffOrZero_of_lt _ (show m + 1 < K + 1 by omega),
      coeffOrZero_of_lt _ (show k - (m + 1) < K + 1 by omega)]

lemma convStepCosted_ops {K : ℕ} (f g : TruncSeries R K) (k : ℕ) (hk : k ≤ K)
    (m : ℕ) (hm : m ≤ k) :
    (convStepCosted f g k hk m hm).ops = 2 * m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [convStepCosted, ih (Nat.le_of_succ_le hm)]
    omega

/-- Truncated Cauchy product of two series modulo `X^(K+1)`. -/
def seriesMul {K : ℕ} (f g : TruncSeries R K) : TruncSeries R K :=
  fun k => ∑ j ∈ Finset.range (k.val + 1), coeffOrZero f j * coeffOrZero g (k.val - j)

/-- Sum of first `n` odd numbers: `∑_{k=0}^{n-1} (2*k + 1) = n^2`. -/
lemma sum_range_two_mul_add_one (n : ℕ) :
    ∑ k ∈ Finset.range n, (2 * k + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Costed truncated series multiplication: computes every coefficient via `convStepCosted`,
using exactly `(K + 1)^2` ring operations and `3 * (K + 1) + 2` stored elements. -/
def seriesMulCosted {K : ℕ} (f g : TruncSeries R K) : Costed (TruncSeries R K) :=
  ⟨fun k => (convStepCosted f g k.val (Nat.le_of_lt_succ k.isLt) k.val le_rfl).val,
   ∑ k : Fin (K + 1), (convStepCosted f g k.val (Nat.le_of_lt_succ k.isLt) k.val le_rfl).ops,
   3 * (K + 1) + 2⟩

theorem seriesMulCosted_val {K : ℕ} (f g : TruncSeries R K) :
    (seriesMulCosted f g).val = seriesMul f g := by
  funext k
  exact convStepCosted_val f g k.val (Nat.le_of_lt_succ k.isLt) k.val le_rfl

theorem seriesMulCosted_ops {K : ℕ} (f g : TruncSeries R K) :
    (seriesMulCosted f g).ops = (K + 1) ^ 2 := by
  unfold seriesMulCosted
  dsimp only
  simp_rw [convStepCosted_ops]
  rw [Fin.sum_univ_eq_sum_range (fun k => 2 * k + 1) (K + 1)]
  exact sum_range_two_mul_add_one (K + 1)

theorem seriesMulCosted_space {K : ℕ} (f g : TruncSeries R K) :
    (seriesMulCosted f g).space = 3 * (K + 1) + 2 := rfl

theorem seriesMul_agrees {K : ℕ} (F G : R⟦X⟧) :
    seriesMul (truncSeries K F) (truncSeries K G) = truncSeries K (F * G) := by
  funext ⟨k, hk⟩
  simp only [seriesMul, truncSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [Finset.mem_range] at hj
  rw [coeffOrZero_of_lt _ (by omega), coeffOrZero_of_lt _ (by omega)]
  rfl

theorem seriesMul_agrees_poly {K : ℕ} (P Q : R[X]) :
    seriesMul (polyToTrunc K P) (polyToTrunc K Q) = polyToTrunc K (P * Q) := by
  rw [← truncSeries_coe_poly, ← truncSeries_coe_poly, seriesMul_agrees,
    ← Polynomial.coe_mul, truncSeries_coe_poly]

lemma cut_toPowerSeries_seriesMul {K : ℕ} (f g : TruncSeries R K) :
    ECIdentity.Uniqueness.cut R K (toPowerSeries (seriesMul f g)) =
      ECIdentity.Uniqueness.cut R K (toPowerSeries f * toPowerSeries g) := by
  rw [← truncSeries_eq_iff_cut, truncSeries_toPowerSeries, ← seriesMul_agrees,
    truncSeries_toPowerSeries, truncSeries_toPowerSeries]

/-! ### 2.3 Truncated Series Inversion (Unit Constant Term) -/

/-- Recursive coefficient formula for the inverse of `f` given `inv0` with `f 0 * inv0 = 1`. -/
def seriesInvCoeff {K : ℕ} (f : TruncSeries R K) (inv0 : R) : ℕ → R
  | 0 => inv0
  | k + 1 =>
    if _hk : k + 1 ≤ K then
      inv0 * -(∑ j ∈ Finset.range (k + 1),
        coeffOrZero f (j + 1) * seriesInvCoeff f inv0 (k - j))
    else 0

/-- Truncated series inverse modulo `X^(K+1)` for a series with unit constant term. -/
def seriesInv {K : ℕ} (f : TruncSeries R K) (inv0 : R) : TruncSeries R K :=
  fun k => seriesInvCoeff f inv0 k.val

/-- Exact per-step ring-operation count for computing coefficient `m` of `seriesInv`:
- `m = 0`: `0` ops (`inv0` is given).
- `m ≥ 1`: `m` multiplications + `(m - 1)` additions + `1` negation + `1` multiplication by `inv0`
  `= 2 * m + 1` ring ops. -/
def seriesInvStepOps : ℕ → ℕ
  | 0 => 0
  | m + 1 => 2 * (m + 1) + 1

/-- Costed truncated series inversion: uses `(K + 1)^2 - 1 ≤ (K + 1)^2` ring ops and
`2 * (K + 1) + 2` stored ring elements. -/
def seriesInvCosted {K : ℕ} (f : TruncSeries R K) (inv0 : R) : Costed (TruncSeries R K) :=
  ⟨seriesInv f inv0, ∑ m ∈ Finset.range (K + 1), seriesInvStepOps m, 2 * (K + 1) + 2⟩

theorem seriesInvCosted_val {K : ℕ} (f : TruncSeries R K) (inv0 : R) :
    (seriesInvCosted f inv0).val = seriesInv f inv0 := rfl

theorem seriesInvCosted_ops_eq {K : ℕ} (f : TruncSeries R K) (inv0 : R) :
    (seriesInvCosted f inv0).ops = (K + 1) ^ 2 - 1 := by
  unfold seriesInvCosted
  dsimp only
  have hsum : ∀ n : ℕ, ∑ m ∈ Finset.range (n + 1), seriesInvStepOps m = (n + 1) ^ 2 - 1 := by
    intro n
    induction n with
    | zero => simp [seriesInvStepOps]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, seriesInvStepOps]
      have h1 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)
      have hsq : (n + 1 + 1) ^ 2 = (n + 1) ^ 2 + 2 * (n + 1) + 1 := by ring
      omega
  exact hsum K

theorem seriesInvCosted_ops_le {K : ℕ} (f : TruncSeries R K) (inv0 : R) :
    (seriesInvCosted f inv0).ops ≤ (K + 1) ^ 2 := by
  rw [seriesInvCosted_ops_eq]
  exact Nat.sub_le _ _

theorem seriesInvCosted_space {K : ℕ} (f : TruncSeries R K) (inv0 : R) :
    (seriesInvCosted f inv0).space = 2 * (K + 1) + 2 := rfl

theorem seriesMul_seriesInv {K : ℕ} (f : TruncSeries R K) (inv0 : R)
    (h0 : f 0 * inv0 = 1) :
    seriesMul f (seriesInv f inv0) = seriesOne := by
  funext ⟨k, hk⟩
  cases k with
  | zero =>
    simp [seriesMul, seriesInv, seriesInvCoeff, seriesOne, seriesConst, coeffOrZero]
    exact h0
  | succ k =>
    simp only [seriesMul, seriesOne, seriesConst, Nat.succ_ne_zero, ↓reduceIte]
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, coeffOrZero_of_lt _ (Nat.zero_lt_succ K),
      coeffOrZero_of_lt _ hk, seriesInv]
    have hcoeff : seriesInvCoeff f inv0 (k + 1) =
        inv0 * -(∑ j ∈ Finset.range (k + 1),
          coeffOrZero f (j + 1) * seriesInvCoeff f inv0 (k - j)) := by
      rw [seriesInvCoeff, dif_pos (Nat.le_of_lt_succ hk)]
    rw [hcoeff]
    have hsum : ∑ j ∈ Finset.range (k + 1),
        coeffOrZero f (j + 1) * coeffOrZero (seriesInv f inv0) (k + 1 - (j + 1)) =
        ∑ j ∈ Finset.range (k + 1),
          coeffOrZero f (j + 1) * seriesInvCoeff f inv0 (k - j) := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [Finset.mem_range] at hj
      rw [Nat.succ_sub_succ, coeffOrZero_of_lt (seriesInv f inv0) (by omega)]
      rfl
    rw [hsum, ← mul_assoc]
    have hf0 : f ⟨0, Nat.zero_lt_succ K⟩ = f 0 := rfl
    rw [hf0, h0, one_mul, add_neg_cancel]

theorem seriesInv_agrees {K : ℕ} (F : R⟦X⟧) (inv0 : R)
    (h0 : PowerSeries.constantCoeff F * inv0 = 1) :
    let hu : IsUnit F := PowerSeries.isUnit_iff_constantCoeff.mpr (IsUnit.of_mul_eq_one inv0 h0)
    seriesInv (truncSeries K F) inv0 = truncSeries K ((hu.unit⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) := by
  intro hu
  have h0' : (truncSeries K F) 0 * inv0 = 1 := by
    simpa [truncSeries, PowerSeries.coeff_zero_eq_constantCoeff] using h0
  have hmul : seriesMul (truncSeries K F) (seriesInv (truncSeries K F) inv0) = seriesOne :=
    seriesMul_seriesInv (truncSeries K F) inv0 h0'
  have hcut : ECIdentity.Uniqueness.cut R K
      (F * toPowerSeries (seriesInv (truncSeries K F) inv0)) =
      ECIdentity.Uniqueness.cut R K 1 := by
    rw [← truncSeries_eq_iff_cut, ← seriesMul_agrees, truncSeries_toPowerSeries,
      hmul, truncSeries_one]
  have hmul_inv := congrArg (fun x =>
    ECIdentity.Uniqueness.cut R K ((hu.unit⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) * x) hcut
  simp only [← map_mul, mul_one, ← mul_assoc] at hmul_inv
  have hspec : ((hu.unit⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) * F = 1 := hu.val_inv_mul
  rw [hspec, one_mul] at hmul_inv
  rw [← truncSeries_toPowerSeries (seriesInv (truncSeries K F) inv0)]
  exact (truncSeries_eq_iff_cut _ _).mpr hmul_inv

/-! ### 2.4 Truncated Series Power via Iterative Binary Squaring -/

/-- Exact binary-squaring loop depth: equals `Nat.clog 2 (e + 1)`. -/
def binSteps : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + binSteps ((n + 1) / 2)
termination_by n => n
decreasing_by omega

lemma binSteps_eq_clog (e : ℕ) : binSteps e = Nat.clog 2 (e + 1) := by
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    cases e with
    | zero => simp [binSteps]
    | succ n =>
      rw [binSteps]
      have hdiv : (n + 1) / 2 < n + 1 := by omega
      rw [ih _ hdiv]
      have hclog : Nat.clog 2 (n + 1 + 1) = Nat.clog 2 ((n + 1 + 1 + 2 - 1) / 2) + 1 :=
        Nat.clog_of_one_lt (by norm_num) (by omega)
      have harg : (n + 1 + 1 + 2 - 1) / 2 = (n + 1) / 2 + 1 := by omega
      rw [hclog, harg, add_comm]

/-- Iterative binary-squaring loop for `acc * base ^ e mod X^(K+1)`. -/
def seriesPowLoop {K : ℕ} : ℕ → TruncSeries R K → TruncSeries R K → Costed (TruncSeries R K)
  | 0, acc, _ => ⟨acc, 0, 3 * (K + 1) + 2⟩
  | n + 1, acc, base =>
    let m := n + 1
    let step1 : Costed (TruncSeries R K) :=
      if m % 2 = 1 then seriesMulCosted acc base else ⟨acc, 0, 3 * (K + 1) + 2⟩
    let step2 := seriesMulCosted base base
    let rest := seriesPowLoop (m / 2) step1.val step2.val
    ⟨rest.val, step1.ops + step2.ops + rest.ops, max (max step1.space step2.space) rest.space⟩
termination_by n => n
decreasing_by omega

/-- Costed truncated series power `f ^ e mod X^(K+1)` via iterative binary squaring. -/
def seriesPowCosted {K : ℕ} (f : TruncSeries R K) (e : ℕ) : Costed (TruncSeries R K) :=
  seriesPowLoop e seriesOne f

/-- Truncated series power `f ^ e mod X^(K+1)`. -/
def seriesPow {K : ℕ} (f : TruncSeries R K) (e : ℕ) : TruncSeries R K :=
  (seriesPowCosted f e).val

lemma seriesPowLoop_val {K : ℕ} (n : ℕ) (acc base : TruncSeries R K) :
    (seriesPowLoop n acc base).val =
      truncSeries K (toPowerSeries acc * (toPowerSeries base) ^ n) := by
  induction n using Nat.strong_induction_on generalizing acc base with
  | ind n ih =>
    cases n with
    | zero =>
      simp [seriesPowLoop, truncSeries_toPowerSeries]
    | succ m =>
      unfold seriesPowLoop
      dsimp only
      have hdiv : (m + 1) / 2 < m + 1 := by omega
      rw [ih _ hdiv]
      set q := (m + 1) / 2
      have hmul_base :
          ECIdentity.Uniqueness.cut R K (toPowerSeries (seriesMulCosted base base).val) =
            ECIdentity.Uniqueness.cut R K (toPowerSeries base * toPowerSeries base) := by
        rw [seriesMulCosted_val]
        exact cut_toPowerSeries_seriesMul base base
      rw [truncSeries_eq_iff_cut, map_mul, map_pow, hmul_base, ← map_pow, ← map_mul]
      split_ifs with hodd
      · have hmul_acc :
            ECIdentity.Uniqueness.cut R K (toPowerSeries (seriesMulCosted acc base).val) =
              ECIdentity.Uniqueness.cut R K (toPowerSeries acc * toPowerSeries base) := by
          rw [seriesMulCosted_val]
          exact cut_toPowerSeries_seriesMul acc base
        rw [map_mul, hmul_acc, ← map_mul]
        congr 1
        have hdecomp : m + 1 = 2 * q + 1 := by omega
        calc
          toPowerSeries acc * toPowerSeries base * (toPowerSeries base * toPowerSeries base) ^ q
              = toPowerSeries acc * (toPowerSeries base ^ (2 * q) * toPowerSeries base) := by
                rw [← sq, ← pow_mul]; ring
          _ = toPowerSeries acc * toPowerSeries base ^ (2 * q + 1) := by rw [pow_succ]
          _ = toPowerSeries acc * toPowerSeries base ^ (m + 1) := by rw [← hdecomp]
      · congr 1
        have hdecomp : m + 1 = 2 * q := by omega
        calc
          toPowerSeries acc * (toPowerSeries base * toPowerSeries base) ^ q
              = toPowerSeries acc * toPowerSeries base ^ (2 * q) := by
                rw [← sq, ← pow_mul]
          _ = toPowerSeries acc * toPowerSeries base ^ (m + 1) := by rw [← hdecomp]

theorem seriesPow_agrees {K : ℕ} (F : R⟦X⟧) (e : ℕ) :
    seriesPow (truncSeries K F) e = truncSeries K (F ^ e) := by
  unfold seriesPow seriesPowCosted
  rw [seriesPowLoop_val, truncSeries_eq_iff_cut, map_mul, map_pow]
  have h1 : ECIdentity.Uniqueness.cut R K (toPowerSeries (seriesOne (K := K) (R := R))) = 1 := by
    rw [← truncSeries_one K, cut_toPowerSeries_truncSeries, map_one]
  rw [h1, one_mul, cut_toPowerSeries_truncSeries, map_pow]

theorem seriesPow_agrees_poly {K : ℕ} (P : R[X]) (e : ℕ) :
    seriesPow (polyToTrunc K P) e = polyToTrunc K (P ^ e) := by
  rw [← truncSeries_coe_poly, seriesPow_agrees, ← Polynomial.coe_pow, truncSeries_coe_poly]

lemma seriesPowLoop_ops_le {K : ℕ} (n : ℕ) (acc base : TruncSeries R K) :
    (seriesPowLoop n acc base).ops ≤ 2 * binSteps n * (K + 1) ^ 2 := by
  induction n using Nat.strong_induction_on generalizing acc base with
  | ind n ih =>
    cases n with
    | zero => simp [seriesPowLoop, binSteps]
    | succ m =>
      unfold seriesPowLoop
      dsimp only
      have hdiv : (m + 1) / 2 < m + 1 := by omega
      have hstep2 : (seriesMulCosted base base).ops = (K + 1) ^ 2 := seriesMulCosted_ops base base
      rw [binSteps]
      by_cases hodd : (m + 1) % 2 = 1
      · simp only [if_pos hodd, seriesMulCosted_ops]
        have hrest := ih _ hdiv (seriesMulCosted acc base).val (seriesMulCosted base base).val
        calc
          (K + 1) ^ 2 + (K + 1) ^ 2 +
              (seriesPowLoop ((m + 1) / 2) (seriesMulCosted acc base).val
                (seriesMulCosted base base).val).ops
              ≤ (K + 1) ^ 2 + (K + 1) ^ 2 + 2 * binSteps ((m + 1) / 2) * (K + 1) ^ 2 := by
                omega
          _ = 2 * (1 + binSteps ((m + 1) / 2)) * (K + 1) ^ 2 := by ring
      · simp only [if_neg hodd, seriesMulCosted_ops]
        have hrest := ih _ hdiv acc (seriesMulCosted base base).val
        calc
          0 + (K + 1) ^ 2 +
              (seriesPowLoop ((m + 1) / 2) acc (seriesMulCosted base base).val).ops
              ≤ (K + 1) ^ 2 + (K + 1) ^ 2 + 2 * binSteps ((m + 1) / 2) * (K + 1) ^ 2 := by
                omega
          _ = 2 * (1 + binSteps ((m + 1) / 2)) * (K + 1) ^ 2 := by ring

theorem seriesPowCosted_ops_le_tight {K : ℕ} (f : TruncSeries R K) (e : ℕ) :
    (seriesPowCosted f e).ops ≤ 2 * Nat.clog 2 (e + 1) * (K + 1) ^ 2 := by
  rw [← binSteps_eq_clog]
  exact seriesPowLoop_ops_le e seriesOne f

theorem seriesPowCosted_ops_le {K : ℕ} (f : TruncSeries R K) (e : ℕ) :
    (seriesPowCosted f e).ops ≤ 2 * (Nat.clog 2 (e + 1) + 1) * (K + 1) ^ 2 := by
  refine (seriesPowCosted_ops_le_tight f e).trans ?_
  have h1 : Nat.clog 2 (e + 1) ≤ Nat.clog 2 (e + 1) + 1 := Nat.le_succ _
  nlinarith

lemma seriesPowLoop_space {K : ℕ} (n : ℕ) (acc base : TruncSeries R K) :
    (seriesPowLoop n acc base).space = 3 * (K + 1) + 2 := by
  induction n using Nat.strong_induction_on generalizing acc base with
  | ind n ih =>
    cases n with
    | zero => simp [seriesPowLoop]
    | succ m =>
      unfold seriesPowLoop
      dsimp only
      have hdiv : (m + 1) / 2 < m + 1 := by omega
      rw [ih _ hdiv]
      split_ifs <;> simp [seriesMulCosted_space]

theorem seriesPowCosted_space {K : ℕ} (f : TruncSeries R K) (e : ℕ) :
    (seriesPowCosted f e).space = 3 * (K + 1) + 2 :=
  seriesPowLoop_space e seriesOne f

/-! ### 2.5 Truncated Series Composition via Horner's Rule (Zero Constant Term) -/

/-- Horner loop for composing `f(g)` modulo `X^(K+1)`. -/
def seriesCompLoop {K : ℕ} (f g : TruncSeries R K) :
    ∀ (rem : ℕ), rem ≤ K → TruncSeries R K → Costed (TruncSeries R K)
  | 0, _, acc => ⟨acc, 0, 4 * (K + 1) + 2⟩
  | rem + 1, h, acc =>
    let prod := seriesMulCosted acc g
    let next := seriesAddConstCosted prod.val (f ⟨rem, Nat.lt_succ_of_le (Nat.le_of_succ_le h)⟩)
    let rest := seriesCompLoop f g rem (Nat.le_of_succ_le h) next.val
    ⟨rest.val, prod.ops + next.ops + rest.ops,
      max (max (4 * (K + 1) + 2) prod.space) rest.space⟩

/-- Costed Horner composition `f(g) mod X^(K+1)` for `g 0 = 0`. -/
def seriesCompCosted {K : ℕ} (f g : TruncSeries R K) : Costed (TruncSeries R K) :=
  seriesCompLoop f g K le_rfl (seriesConst (f ⟨K, Nat.lt_succ_self K⟩))

/-- Truncated series composition `f(g) mod X^(K+1)` via Horner's rule. -/
def seriesComp {K : ℕ} (f g : TruncSeries R K) : TruncSeries R K :=
  (seriesCompCosted f g).val

lemma seriesCompLoop_ops {K : ℕ} (f g : TruncSeries R K) (rem : ℕ) (h : rem ≤ K)
    (acc : TruncSeries R K) :
    (seriesCompLoop f g rem h acc).ops = rem * ((K + 1) ^ 2 + 1) := by
  induction rem generalizing acc with
  | zero => simp [seriesCompLoop]
  | succ rem ih =>
    simp only [seriesCompLoop, seriesMulCosted_ops, seriesAddConstCosted, ih (Nat.le_of_succ_le h)]
    ring

theorem seriesCompCosted_ops_eq {K : ℕ} (f g : TruncSeries R K) :
    (seriesCompCosted f g).ops = K * ((K + 1) ^ 2 + 1) :=
  seriesCompLoop_ops f g K le_rfl _

theorem seriesCompCosted_ops_le {K : ℕ} (f g : TruncSeries R K) :
    (seriesCompCosted f g).ops ≤ (K + 1) ^ 3 := by
  rw [seriesCompCosted_ops_eq]
  nlinarith

lemma seriesCompLoop_space {K : ℕ} (f g : TruncSeries R K) (rem : ℕ) (h : rem ≤ K)
    (acc : TruncSeries R K) :
    (seriesCompLoop f g rem h acc).space = 4 * (K + 1) + 2 := by
  induction rem generalizing acc with
  | zero => rfl
  | succ rem ih =>
    simp only [seriesCompLoop, seriesMulCosted_space, ih (Nat.le_of_succ_le h)]
    omega

theorem seriesCompCosted_space {K : ℕ} (f g : TruncSeries R K) :
    (seriesCompCosted f g).space = 4 * (K + 1) + 2 :=
  seriesCompLoop_space f g K le_rfl _

lemma seriesCompLoop_cut {K : ℕ} (f g : TruncSeries R K) (rem : ℕ) (h : rem ≤ K)
    (acc : TruncSeries R K) :
    ECIdentity.Uniqueness.cut R K (toPowerSeries (seriesCompLoop f g rem h acc).val) =
      ECIdentity.Uniqueness.cut R K
        (toPowerSeries acc * (toPowerSeries g) ^ rem +
          ∑ j ∈ Finset.range rem,
            PowerSeries.C (coeffOrZero f j) * (toPowerSeries g) ^ j) := by
  induction rem generalizing acc with
  | zero =>
    simp [seriesCompLoop]
  | succ rem ih =>
    unfold seriesCompLoop
    dsimp only
    rw [ih (Nat.le_of_succ_le h)]
    have hnext :
        ECIdentity.Uniqueness.cut R K
          (toPowerSeries (seriesAddConst (seriesMulCosted acc g).val
            (f ⟨rem, Nat.lt_succ_of_le (Nat.le_of_succ_le h)⟩))) =
        ECIdentity.Uniqueness.cut R K
          (toPowerSeries acc * toPowerSeries g +
            PowerSeries.C (f ⟨rem, Nat.lt_succ_of_le (Nat.le_of_succ_le h)⟩)) := by
      rw [seriesMulCosted_val]
      have hm : seriesMul acc g = truncSeries K (toPowerSeries acc * toPowerSeries g) := by
        rw [← seriesMul_agrees, truncSeries_toPowerSeries, truncSeries_toPowerSeries]
      rw [hm, seriesAddConst_agrees, cut_toPowerSeries_truncSeries]
    simp only [seriesAddConstCosted, map_add, map_mul, map_pow]
    rw [hnext, map_add, map_mul, add_mul, Finset.sum_range_succ, map_add, map_mul, map_pow,
      coeffOrZero_of_lt _ (Nat.lt_succ_of_le (Nat.le_of_succ_le h)),
      pow_succ' (ECIdentity.Uniqueness.cut R K (toPowerSeries g)) rem]
    ring

lemma coeff_pow_eq_zero_of_constantCoeff_zero {G : R⟦X⟧} (hG : PowerSeries.constantCoeff G = 0)
    {n j : ℕ} (hnj : n < j) : PowerSeries.coeff n (G ^ j) = 0 := by
  have hdvd : PowerSeries.X ^ j ∣ G ^ j := pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hG) j
  exact (PowerSeries.X_pow_dvd_iff.mp hdvd) n hnj

theorem seriesComp_agrees {K : ℕ} (F G : R⟦X⟧) (hG : PowerSeries.constantCoeff G = 0) :
    seriesComp (truncSeries K F) (truncSeries K G) = truncSeries K (F.subst G) := by
  rw [← truncSeries_toPowerSeries (seriesComp (truncSeries K F) (truncSeries K G)),
    truncSeries_eq_iff_cut]
  unfold seriesComp seriesCompCosted
  rw [seriesCompLoop_cut]
  have hC : ECIdentity.Uniqueness.cut R K
      (toPowerSeries (seriesConst (K := K) (truncSeries K F ⟨K, Nat.lt_succ_self K⟩))) =
      ECIdentity.Uniqueness.cut R K (PowerSeries.C (PowerSeries.coeff K F)) := by
    rw [← truncSeries_C (K := K), cut_toPowerSeries_truncSeries]
    rfl
  have hGcut : ECIdentity.Uniqueness.cut R K (toPowerSeries (truncSeries K G)) =
      ECIdentity.Uniqueness.cut R K G := cut_toPowerSeries_truncSeries G
  have hsum :
      ECIdentity.Uniqueness.cut R K
        (toPowerSeries (seriesConst (K := K) (truncSeries K F ⟨K, Nat.lt_succ_self K⟩)) *
            (toPowerSeries (truncSeries K G)) ^ K +
          ∑ j ∈ Finset.range K,
            PowerSeries.C (coeffOrZero (truncSeries K F) j) *
              (toPowerSeries (truncSeries K G)) ^ j) =
      ECIdentity.Uniqueness.cut R K
        (∑ j ∈ Finset.range (K + 1), PowerSeries.C (PowerSeries.coeff j F) * G ^ j) := by
    rw [map_add, map_mul, map_pow, hC, hGcut, map_sum, Finset.sum_range_succ, map_add, map_sum,
      map_mul, map_pow,
      add_comm (ECIdentity.Uniqueness.cut R K (PowerSeries.C (PowerSeries.coeff K F)) *
        ECIdentity.Uniqueness.cut R K G ^ K)]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [Finset.mem_range] at hj
    rw [coeffOrZero_of_lt _ (Nat.lt_succ_of_lt hj), map_mul, map_pow, hGcut, ← map_pow, ← map_mul]
    rfl
  rw [hsum, ECIdentity.TateAddition.cut_eq_iff]
  intro i hi
  have hsub : PowerSeries.HasSubst G := PowerSeries.HasSubst.of_constantCoeff_zero' hG
  rw [PowerSeries.coeff_subst' hsub, map_sum]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (K + 1))]
  · refine Finset.sum_congr rfl ?_
    intro j _
    rw [PowerSeries.coeff_C_mul, smul_eq_mul]
  · intro j hj
    rw [Function.mem_support] at hj
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    have hlt : i < j := by omega
    rw [coeff_pow_eq_zero_of_constantCoeff_zero hG hlt, smul_zero] at hj
    exact hj rfl

theorem seriesComp_agrees_poly {K : ℕ} (P Q : R[X]) (hQ : Q.coeff 0 = 0) :
    seriesComp (polyToTrunc K P) (polyToTrunc K Q) = polyToTrunc K (P.comp Q) := by
  have hQ0 : PowerSeries.constantCoeff (Q : R⟦X⟧) = 0 := by
    rw [Polynomial.constantCoeff_coe, hQ]
  have hsub : PowerSeries.HasSubst (Q : R⟦X⟧) := PowerSeries.HasSubst.of_constantCoeff_zero' hQ0
  have hpoly : ∀ p : R[X], ((p : R⟦X⟧).subst (Q : R⟦X⟧)) = ((p.comp Q : R[X]) : R⟦X⟧) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      rw [Polynomial.add_comp, Polynomial.coe_add, Polynomial.coe_add,
        PowerSeries.subst_add hsub, ih₁, ih₂]
    | monomial n a =>
      rw [Polynomial.monomial_comp, ← Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X,
        PowerSeries.subst_mul hsub, PowerSeries.subst_C,
        PowerSeries.subst_pow hsub, PowerSeries.subst_X hsub,
        Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow]
      rfl
  rw [← truncSeries_coe_poly, ← truncSeries_coe_poly,
    seriesComp_agrees (P : R⟦X⟧) (Q : R⟦X⟧) hQ0, hpoly P, truncSeries_coe_poly]

end BasicSeries

/-!
## 3. Tate Unimodular Jacobian and Degree-by-Degree Coefficient Recursion (`tate.tex` 60–79)
-/

section TateRecursion

variable {R : Type*} [CommRing R]

/-! ### 3.1 The 5×5 Unimodular Upper-Triangular Jacobian Matrix `J` -/

/-- The `5 × 5` upper-triangular Jacobian matrix of the five Tate equations in `(γ, w, r, z, t)`
at `(1, 0, 0, 0, 0)` and `S = 0` (`tate.tex` lines 74–77). -/
def tateJacobianMatrix (R : Type*) [CommRing R] : Matrix (Fin 5) (Fin 5) R :=
  !![-1,  2, 0,  0, 0;
      0, -1, 3,  0, 0;
      0,  0, 1,  2, 0;
      0,  0, 0, -1, 5;
      0,  0, 0,  0, 1]

theorem tateJacobianMatrix_upperTriangular :
    ∀ i j : Fin 5, j < i → tateJacobianMatrix R i j = 0 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [tateJacobianMatrix]

theorem tateJacobianMatrix_diag :
    Matrix.diag (tateJacobianMatrix R) = ![-1, -1, 1, -1, 1] := by
  ext i
  fin_cases i <;> simp [tateJacobianMatrix]

/-- `det J = (-1)(-1)(1)(-1)(1) = -1` over every commutative ring `R`. -/
theorem tateJacobianMatrix_det :
    (tateJacobianMatrix R).det = -1 := by
  have htri : (tateJacobianMatrix R).BlockTriangular id :=
    fun i j hij => tateJacobianMatrix_upperTriangular i j hij
  rw [Matrix.det_of_upperTriangular htri]
  simp [Fin.prod_univ_five, tateJacobianMatrix]

theorem tateJacobianMatrix_isUnit_det :
    IsUnit (tateJacobianMatrix R).det := by
  rw [tateJacobianMatrix_det]
  exact isUnit_one.neg

/-- Back-substitution solver `J⁻¹ b` for `(dγ, dw, dr, dz, dt)` in `8` ring operations. -/
def tateJacobianSolve (b : Fin 5 → R) : Fin 5 → R :=
  let dt := b 4
  let dz := 5 * dt - b 3
  let dr := b 2 - 2 * dz
  let dw := 3 * dr - b 1
  let dγ := 2 * dw - b 0
  ![dγ, dw, dr, dz, dt]

/-- Costed back-substitution solver: `8` ring operations (`4` muls + `4` subs) and `10` stored records. -/
def tateJacobianSolveCosted (b : Fin 5 → R) : Costed (Fin 5 → R) :=
  ⟨tateJacobianSolve b, 8, 10⟩

theorem tateJacobianMatrix_mulVec_solve (b : Fin 5 → R) :
    tateJacobianMatrix R *ᵥ tateJacobianSolve b = b := by
  ext i
  fin_cases i <;>
    (simp [tateJacobianMatrix, tateJacobianSolve, Matrix.mulVec, dotProduct, Fin.sum_univ_five];
     try ring)

theorem tateJacobianSolve_mulVec (v : Fin 5 → R) :
    tateJacobianSolve (tateJacobianMatrix R *ᵥ v) = v := by
  ext i
  fin_cases i <;>
    (simp [tateJacobianMatrix, tateJacobianSolve, Matrix.mulVec, dotProduct, Fin.sum_univ_five];
     try ring)

/-- Canonical bijection between `Fin 5` ordered as `(γ, w, r, z, t)` and `ECIdentity.TateChange.Slot`. -/
def fin5ToSlot : Fin 5 → ECIdentity.TateChange.Slot
  | ⟨0, _⟩ => .u
  | ⟨1, _⟩ => .s
  | ⟨2, _⟩ => .r
  | ⟨3, _⟩ => .w
  | ⟨4, _⟩ => .t

def slotToFin5 : ECIdentity.TateChange.Slot → Fin 5
  | .u => 0
  | .s => 1
  | .r => 2
  | .w => 3
  | .t => 4

lemma fin5_jac_eq (v : Fin 5 → R) (i : Fin 5) :
    (tateJacobianMatrix R *ᵥ v) i =
      ECIdentity.TateChange.jac (fun sl => v (slotToFin5 sl)) (fin5ToSlot i) := by
  fin_cases i <;>
    (simp [tateJacobianMatrix, ECIdentity.TateChange.jac, fin5ToSlot, slotToFin5,
      Matrix.mulVec, dotProduct, Fin.sum_univ_five];
     try ring)

lemma fin5_solve_eq (b : Fin 5 → R) (i : Fin 5) :
    tateJacobianSolve b i =
      ECIdentity.TateChange.solve (fun sl => b (slotToFin5 sl)) (fin5ToSlot i) := by
  fin_cases i <;>
    simp [tateJacobianSolve, ECIdentity.TateChange.solve, fin5ToSlot, slotToFin5]

/-! ### 3.2 Family (5.1) and Concrete Truncated Tate Equations -/

/-- Formal power-series family (5.1) from `tate.tex` lines 15–16:
`a₁(S) = 1 + (a₁ - 1) S`, `aᵢ(S) = aᵢ S` (`i = 2, 3, 4`), `a₆(S) = S + (a₆ - 1) S²`. -/
noncomputable def family51 (a₁ a₂ a₃ a₄ a₆ : R) : ECIdentity.TateChange.Family R where
  a1 := 1 + PowerSeries.X * PowerSeries.C (a₁ - 1)
  a2 := PowerSeries.X * PowerSeries.C a₂
  a3 := PowerSeries.X * PowerSeries.C a₃
  a4 := PowerSeries.X * PowerSeries.C a₄
  a6 := PowerSeries.X + PowerSeries.X ^ 2 * PowerSeries.C (a₆ - 1)
  h1 := by simp
  h2 := by simp
  h3 := by simp
  h4 := by simp
  h6 := by simp

theorem family51_a6_coeff_one (a₁ a₂ a₃ a₄ a₆ : R) :
    PowerSeries.coeff 1 (family51 a₁ a₂ a₃ a₄ a₆).a6 = 1 := by
  simp [family51, PowerSeries.coeff_X_pow_mul']

/-- Concrete truncated coefficients of the Weierstrass family `a₁, a₂, a₃, a₄, a₆` mod `S^(K+1)`. -/
structure TruncFamily (R : Type*) (K : ℕ) where
  a1 : TruncSeries R K
  a2 : TruncSeries R K
  a3 : TruncSeries R K
  a4 : TruncSeries R K
  a6 : TruncSeries R K

/-- Truncate an `ECIdentity.TateChange.Family R` to `TruncFamily R K`. -/
noncomputable def truncFamily (K : ℕ) (a : ECIdentity.TateChange.Family R) : TruncFamily R K where
  a1 := truncSeries K a.a1
  a2 := truncSeries K a.a2
  a3 := truncSeries K a.a3
  a4 := truncSeries K a.a4
  a6 := truncSeries K a.a6

/-- Explicit truncated coefficients of family (5.1) modulo `S^(K+1)`. -/
def family51Trunc (K : ℕ) (a₁ a₂ a₃ a₄ a₆ : R) : TruncFamily R K where
  a1 := fun k => if k.val = 0 then 1 else if k.val = 1 then a₁ - 1 else 0
  a2 := fun k => if k.val = 1 then a₂ else 0
  a3 := fun k => if k.val = 1 then a₃ else 0
  a4 := fun k => if k.val = 1 then a₄ else 0
  a6 := fun k => if k.val = 1 then 1 else if k.val = 2 then a₆ - 1 else 0

theorem truncFamily_family51 (K : ℕ) (a₁ a₂ a₃ a₄ a₆ : R) :
    truncFamily K (family51 a₁ a₂ a₃ a₄ a₆) = family51Trunc K a₁ a₂ a₃ a₄ a₆ := by
  unfold truncFamily family51Trunc family51
  congr 1
  · funext ⟨k, hk⟩
    rcases k with _ | _ | k <;> simp [truncSeries]
  · funext ⟨k, hk⟩
    rcases k with _ | _ | k <;> simp [truncSeries, PowerSeries.coeff_X]
  · funext ⟨k, hk⟩
    rcases k with _ | _ | k <;> simp [truncSeries, PowerSeries.coeff_X]
  · funext ⟨k, hk⟩
    rcases k with _ | _ | k <;> simp [truncSeries, PowerSeries.coeff_X]
  · funext ⟨k, hk⟩
    rcases k with _ | _ | _ | k <;> simp [truncSeries, PowerSeries.coeff_X, PowerSeries.coeff_X_pow_mul']

/-- The 5 truncated series `(γ, w, r, z, t)` modulo `S^(K+1)`. -/
structure TateState (R : Type*) (K : ℕ) where
  γ : TruncSeries R K
  w : TruncSeries R K
  r : TruncSeries R K
  z : TruncSeries R K
  t : TruncSeries R K

/-- Convert `TateState R K` to `ECIdentity.TateChange.Five R⟦X⟧`. -/
noncomputable def TateState.toFive {K : ℕ} (st : TateState R K) :
    ECIdentity.TateChange.Five R⟦X⟧
  | .u => toPowerSeries st.γ
  | .s => toPowerSeries st.w
  | .r => toPowerSeries st.r
  | .w => toPowerSeries st.z
  | .t => toPowerSeries st.t

/-- Truncate `ECIdentity.TateChange.Five R⟦X⟧` to `TateState R K`. -/
noncomputable def truncFive (K : ℕ) (p : ECIdentity.TateChange.Five R⟦X⟧) : TateState R K where
  γ := truncSeries K (p .u)
  w := truncSeries K (p .s)
  r := truncSeries K (p .r)
  z := truncSeries K (p .w)
  t := truncSeries K (p .t)

lemma truncFive_toFive {K : ℕ} (st : TateState R K) :
    truncFive K st.toFive = st := by
  cases st
  simp [truncFive, TateState.toFive, truncSeries_toPowerSeries]

/-- Initial state `(γ₀, w₀, r₀, z₀, t₀) = (1, 0, 0, 0, 0)` modulo `S^(K+1)`. -/
def tateInitState (K : ℕ) : TateState R K where
  γ := seriesOne
  w := seriesZero
  r := seriesZero
  z := seriesZero
  t := seriesZero

/-- Truncated universal Tate invariant series `A₄(t) = -5 ∑_{j≥1} σ₃(j) t^j` mod `t^(K+1)`. -/
def tateA4Trunc (K : ℕ) : TruncSeries R K :=
  fun j => -(5 : R) * (ECIdentity.TateChange.sigma 3 j.val : R)

/-- Truncated universal Tate invariant series `A₆(t) = -∑_{j≥1} sixth(j) t^j` mod `t^(K+1)`. -/
def tateA6Trunc (K : ℕ) : TruncSeries R K :=
  fun j => -(ECIdentity.TateChange.sixth j.val : R)

lemma truncSeries_A4 (K : ℕ) :
    truncSeries K (ECIdentity.TateChange.A4 : R⟦X⟧) = tateA4Trunc K := by
  funext j
  simp [truncSeries, ECIdentity.TateChange.A4, tateA4Trunc]

lemma truncSeries_A6 (K : ℕ) :
    truncSeries K (ECIdentity.TateChange.A6 : R⟦X⟧) = tateA6Trunc K := by
  funext j
  simp [truncSeries, ECIdentity.TateChange.A6, tateA6Trunc]

/-- Pure truncated 5-equation Tate residual (`tate.tex` lines 65–71). -/
def tateResidual {K : ℕ} (fam : TruncFamily R K) (st : TateState R K) : TateState R K :=
  let twoW := seriesScale 2 st.w
  let b1 := seriesSub (seriesAdd fam.a1 twoW) st.γ
  let b2 := seriesSub (seriesAdd (seriesSub fam.a2 (seriesMul st.w fam.a1)) (seriesScale 3 st.r))
    (seriesMul st.w st.w)
  let b3 := seriesAdd (seriesAdd fam.a3 (seriesMul st.r fam.a1)) (seriesScale 2 st.z)
  let r2 := seriesMul st.r st.r
  let γ2 := seriesMul st.γ st.γ
  let γ4 := seriesMul γ2 γ2
  let b4_1 := seriesSub fam.a4 (seriesMul st.w fam.a3)
  let b4_2 := seriesAdd b4_1 (seriesMul (seriesScale 2 st.r) fam.a2)
  let b4_3 := seriesSub b4_2 (seriesMul (seriesAdd st.z (seriesMul st.r st.w)) fam.a1)
  let b4_4 := seriesAdd b4_3 (seriesScale 3 r2)
  let b4_5 := seriesSub b4_4 (seriesMul twoW st.z)
  let b4 := seriesSub b4_5 (seriesMul γ4 (seriesComp (tateA4Trunc K) st.t))
  let b6_1 := seriesAdd fam.a6 (seriesMul st.r fam.a4)
  let b6_2 := seriesAdd b6_1 (seriesMul r2 fam.a2)
  let b6_3 := seriesAdd b6_2 (seriesMul r2 st.r)
  let b6_4 := seriesSub b6_3 (seriesMul st.z fam.a3)
  let b6_5 := seriesSub b6_4 (seriesMul (seriesMul st.r st.z) fam.a1)
  let b6_6 := seriesSub b6_5 (seriesMul st.z st.z)
  let b6 := seriesSub b6_6 (seriesMul (seriesMul γ4 γ2) (seriesComp (tateA6Trunc K) st.t))
  ⟨b1, b2, b3, b4, b6⟩

/-- Costed evaluation of the 5 Tate equations (`tate.tex` lines 65–71) on `(γ, w, r, z, t)`
modulo `S^(K+1)`. Uses `2` Horner compositions + `19` series multiplications + `25` linear ops. -/
def tateResidualCosted {K : ℕ} (fam : TruncFamily R K) (st : TateState R K) :
    Costed (TateState R K) :=
  let twoW := seriesScaleCosted 2 st.w
  let b1_1 := seriesAddCosted fam.a1 twoW.val
  let b1 := seriesSubCosted b1_1.val st.γ
  let wA1 := seriesMulCosted st.w fam.a1
  let b2_1 := seriesSubCosted fam.a2 wA1.val
  let threeR := seriesScaleCosted 3 st.r
  let b2_2 := seriesAddCosted b2_1.val threeR.val
  let w2 := seriesMulCosted st.w st.w
  let b2 := seriesSubCosted b2_2.val w2.val
  let rA1 := seriesMulCosted st.r fam.a1
  let b3_1 := seriesAddCosted fam.a3 rA1.val
  let twoZ := seriesScaleCosted 2 st.z
  let b3 := seriesAddCosted b3_1.val twoZ.val
  let r2 := seriesMulCosted st.r st.r
  let γ2 := seriesMulCosted st.γ st.γ
  let γ4 := seriesMulCosted γ2.val γ2.val
  let wA3 := seriesMulCosted st.w fam.a3
  let b4_1 := seriesSubCosted fam.a4 wA3.val
  let twoR := seriesScaleCosted 2 st.r
  let twoRA2 := seriesMulCosted twoR.val fam.a2
  let b4_2 := seriesAddCosted b4_1.val twoRA2.val
  let rw := seriesMulCosted st.r st.w
  let zPlusRW := seriesAddCosted st.z rw.val
  let zrwA1 := seriesMulCosted zPlusRW.val fam.a1
  let b4_3 := seriesSubCosted b4_2.val zrwA1.val
  let threeR2 := seriesScaleCosted 3 r2.val
  let b4_4 := seriesAddCosted b4_3.val threeR2.val
  let twoWZ := seriesMulCosted twoW.val st.z
  let b4_5 := seriesSubCosted b4_4.val twoWZ.val
  let a4t := seriesCompCosted (tateA4Trunc K) st.t
  let γ4A4 := seriesMulCosted γ4.val a4t.val
  let b4 := seriesSubCosted b4_5.val γ4A4.val
  let rA4 := seriesMulCosted st.r fam.a4
  let b6_1 := seriesAddCosted fam.a6 rA4.val
  let r2A2 := seriesMulCosted r2.val fam.a2
  let b6_2 := seriesAddCosted b6_1.val r2A2.val
  let r3 := seriesMulCosted r2.val st.r
  let b6_3 := seriesAddCosted b6_2.val r3.val
  let zA3 := seriesMulCosted st.z fam.a3
  let b6_4 := seriesSubCosted b6_3.val zA3.val
  let rz := seriesMulCosted st.r st.z
  let rzA1 := seriesMulCosted rz.val fam.a1
  let b6_5 := seriesSubCosted b6_4.val rzA1.val
  let z2 := seriesMulCosted st.z st.z
  let b6_6 := seriesSubCosted b6_5.val z2.val
  let γ6 := seriesMulCosted γ4.val γ2.val
  let a6t := seriesCompCosted (tateA6Trunc K) st.t
  let γ6A6 := seriesMulCosted γ6.val a6t.val
  let b6 := seriesSubCosted b6_6.val γ6A6.val
  let totalOps :=
    twoW.ops + b1_1.ops + b1.ops +
    wA1.ops + b2_1.ops + threeR.ops + b2_2.ops + w2.ops + b2.ops +
    rA1.ops + b3_1.ops + twoZ.ops + b3.ops +
    r2.ops + γ2.ops + γ4.ops +
    wA3.ops + b4_1.ops + twoR.ops + twoRA2.ops + b4_2.ops + rw.ops + zPlusRW.ops + zrwA1.ops +
    b4_3.ops + threeR2.ops + b4_4.ops + twoWZ.ops + b4_5.ops + a4t.ops + γ4A4.ops + b4.ops +
    rA4.ops + b6_1.ops + r2A2.ops + b6_2.ops + r3.ops + b6_3.ops + zA3.ops + b6_4.ops +
    rz.ops + rzA1.ops + b6_5.ops + z2.ops + b6_6.ops + γ6.ops + a6t.ops + γ6A6.ops + b6.ops
  ⟨⟨b1.val, b2.val, b3.val, b4.val, b6.val⟩, totalOps, 25 * (K + 1) + 4⟩

theorem tateResidualCosted_val {K : ℕ} (fam : TruncFamily R K) (st : TateState R K) :
    (tateResidualCosted fam st).val = tateResidual fam st := by
  unfold tateResidualCosted tateResidual
  simp only [seriesScaleCosted, seriesAddCosted, seriesSubCosted, seriesMulCosted_val, seriesComp]

theorem tateResidualCosted_ops_le {K : ℕ} (fam : TruncFamily R K) (st : TateState R K) :
    (tateResidualCosted fam st).ops ≤ 50 * (K + 1) ^ 3 := by
  unfold tateResidualCosted
  dsimp only
  simp only [seriesScaleCosted, seriesAddCosted, seriesSubCosted,
    seriesMulCosted_ops, seriesCompCosted_ops_eq]
  nlinarith

theorem tateResidualCosted_space {K : ℕ} (fam : TruncFamily R K) (st : TateState R K) :
    (tateResidualCosted fam st).space = 25 * (K + 1) + 4 := rfl

/-- Exact agreement between concrete `tateResidual` and `ECIdentity.TateChange.residual`
modulo `S^(K+1)` whenever `t` has zero constant term. -/
theorem tateResidual_agrees {K : ℕ} (a : ECIdentity.TateChange.Family R)
    (p : ECIdentity.TateChange.Five R⟦X⟧) (ht : PowerSeries.constantCoeff (p .t) = 0) :
    tateResidual (truncFamily K a) (truncFive K p) =
      truncFive K (ECIdentity.TateChange.residual a p) := by
  have hA4 : seriesComp (tateA4Trunc K) (truncSeries K (p .t)) =
      truncSeries K ((ECIdentity.TateChange.A4 : R⟦X⟧).subst (p .t)) := by
    rw [← truncSeries_A4 K]
    exact seriesComp_agrees ECIdentity.TateChange.A4 (p .t) ht
  have hA6 : seriesComp (tateA6Trunc K) (truncSeries K (p .t)) =
      truncSeries K ((ECIdentity.TateChange.A6 : R⟦X⟧).subst (p .t)) := by
    rw [← truncSeries_A6 K]
    exact seriesComp_agrees ECIdentity.TateChange.A6 (p .t) ht
  have hC2 : PowerSeries.C (2 : R) = (2 : R⟦X⟧) := map_ofNat PowerSeries.C 2
  have hC3 : PowerSeries.C (3 : R) = (3 : R⟦X⟧) := map_ofNat PowerSeries.C 3
  unfold tateResidual truncFamily truncFive
  dsimp only
  congr 1
  · simp only [seriesScale_agrees, seriesAdd_agrees, seriesSub_agrees, hC2,
      ECIdentity.TateChange.residual, ECIdentity.TateChange.B1]
  · simp only [seriesScale_agrees, seriesAdd_agrees, seriesSub_agrees, seriesMul_agrees, hC3,
      ECIdentity.TateChange.residual, ECIdentity.TateChange.B2]
    congr 1; ring
  · simp only [seriesScale_agrees, seriesAdd_agrees, seriesMul_agrees, hC2,
      ECIdentity.TateChange.residual, ECIdentity.TateChange.B3]
  · rw [hA4]
    simp only [seriesScale_agrees, seriesAdd_agrees, seriesSub_agrees, seriesMul_agrees, hC2, hC3,
      ECIdentity.TateChange.residual, ECIdentity.TateChange.B4]
    congr 1; ring
  · rw [hA6]
    simp only [seriesAdd_agrees, seriesSub_agrees, seriesMul_agrees,
      ECIdentity.TateChange.residual, ECIdentity.TateChange.B6]
    congr 1; ring

/-! ### 3.3 Concrete Degree-by-Degree Tate Recursion -/

/-- One step of the concrete Tate recursion at degree `m` (`1 ≤ m ≤ K`). -/
def tateStepCosted {K : ℕ} (fam : TruncFamily R K) (st : TateState R K)
    (m : ℕ) (hm : m ≤ K) : Costed (TateState R K) :=
  let res := tateResidualCosted fam st
  let idx : Fin (K + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
  let negRes : Fin 5 → R :=
    ![-res.val.γ idx, -res.val.w idx, -res.val.r idx, -res.val.z idx, -res.val.t idx]
  let corr := tateJacobianSolveCosted negRes
  let st' : TateState R K :=
    { γ := seriesUpdateAdd st.γ m (corr.val 0)
      w := seriesUpdateAdd st.w m (corr.val 1)
      r := seriesUpdateAdd st.r m (corr.val 2)
      z := seriesUpdateAdd st.z m (corr.val 3)
      t := seriesUpdateAdd st.t m (corr.val 4) }
  ⟨st', res.ops + 5 + corr.ops + 5, max res.space (25 * (K + 1) + 14)⟩

/-- Iterate the degree-by-degree recursion from degree `1` through `n` (`n ≤ K`). -/
def tateRecurseAux {K : ℕ} (fam : TruncFamily R K) :
    ∀ (n : ℕ), n ≤ K → Costed (TateState R K)
  | 0, _ => ⟨tateInitState K, 0, 25 * (K + 1) + 14⟩
  | n + 1, hn =>
    let prev := tateRecurseAux fam n (Nat.le_of_succ_le hn)
    let step := tateStepCosted fam prev.val (n + 1) hn
    ⟨step.val, prev.ops + step.ops, max prev.space step.space⟩

/-- Full costed Tate recursion computing `(γ, w, r, z, t)` modulo `S^(K+1)`. -/
def tateRecurseCosted {K : ℕ} (fam : TruncFamily R K) : Costed (TateState R K) :=
  tateRecurseAux fam K le_rfl

/-- Concrete truncated solution `(γ, w, r, z, t)` modulo `S^(K+1)`. -/
def tateRecurse {K : ℕ} (fam : TruncFamily R K) : TateState R K :=
  (tateRecurseCosted fam).val

lemma tateRecurseAux_ops_le {K : ℕ} (fam : TruncFamily R K) (n : ℕ) (hn : n ≤ K) :
    (tateRecurseAux fam n hn).ops ≤ 68 * n * (K + 1) ^ 3 := by
  induction n with
  | zero => simp [tateRecurseAux]
  | succ n ih =>
    unfold tateRecurseAux
    dsimp only
    have hprev := ih (Nat.le_of_succ_le hn)
    have hres := tateResidualCosted_ops_le fam (tateRecurseAux fam n (Nat.le_of_succ_le hn)).val
    have hstep : (tateStepCosted fam (tateRecurseAux fam n (Nat.le_of_succ_le hn)).val (n + 1) hn).ops ≤
        68 * (K + 1) ^ 3 := by
      unfold tateStepCosted tateJacobianSolveCosted
      dsimp only
      have h1 : 1 ≤ (K + 1) ^ 3 := Nat.one_le_pow 3 (K + 1) (Nat.succ_pos K)
      omega
    calc
      (tateRecurseAux fam n (Nat.le_of_succ_le hn)).ops +
          (tateStepCosted fam (tateRecurseAux fam n (Nat.le_of_succ_le hn)).val (n + 1) hn).ops
          ≤ 68 * n * (K + 1) ^ 3 + 68 * (K + 1) ^ 3 := Nat.add_le_add hprev hstep
      _ = 68 * (n + 1) * (K + 1) ^ 3 := by ring

theorem tateRecurseCosted_ops_le {K : ℕ} (fam : TruncFamily R K) :
    (tateRecurseCosted fam).ops ≤ 68 * (K + 1) ^ 4 := by
  refine (tateRecurseAux_ops_le fam K le_rfl).trans ?_
  calc
    68 * K * (K + 1) ^ 3
        ≤ 68 * (K + 1) * (K + 1) ^ 3 :=
          Nat.mul_le_mul_right ((K + 1) ^ 3) (Nat.mul_le_mul_left 68 (Nat.le_succ K))
    _ = 68 * (K + 1) ^ 4 := by ring

lemma tateRecurseAux_space {K : ℕ} (fam : TruncFamily R K) (n : ℕ) (hn : n ≤ K) :
    (tateRecurseAux fam n hn).space = 25 * (K + 1) + 14 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold tateRecurseAux tateStepCosted
    dsimp only
    rw [ih (Nat.le_of_succ_le hn), tateResidualCosted_space]
    omega

theorem tateRecurseCosted_space_le {K : ℕ} (fam : TruncFamily R K) :
    (tateRecurseCosted fam).space ≤ 39 * (K + 1) := by
  rw [tateRecurseCosted, tateRecurseAux_space]
  omega

/-- Inductive agreement: after `n ≤ K` concrete steps, `(tateRecurseAux (truncFamily K a) n hn).val`
equals `truncFive K (ECIdentity.TateChange.approx a n)`. -/
lemma tateRecurseAux_eq_approx {K : ℕ} (a : ECIdentity.TateChange.Family R)
    (n : ℕ) (hn : n ≤ K) :
    (tateRecurseAux (truncFamily K a) n hn).val =
      truncFive K (ECIdentity.TateChange.approx a n) := by
  induction n with
  | zero =>
    unfold tateRecurseAux tateInitState truncFive ECIdentity.TateChange.approx
      ECIdentity.TateChange.initial ECIdentity.TateChange.base
    simp [truncSeries_one, truncSeries_zero]
  | succ n ih =>
    unfold tateRecurseAux
    dsimp only
    rw [ih (Nat.le_of_succ_le hn)]
    set p := ECIdentity.TateChange.approx a n
    have hp_base : ECIdentity.TateChange.row 0 p = ECIdentity.TateChange.base :=
      (ECIdentity.TateChange.approx_good a n).1
    have ht0 : PowerSeries.constantCoeff (p .t) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact congrFun hp_base .t
    have hres := tateResidual_agrees (K := K) a p ht0
    unfold tateStepCosted tateJacobianSolveCosted
    dsimp only
    rw [tateResidualCosted_val, hres]
    set idx : Fin (K + 1) := ⟨n + 1, Nat.lt_succ_of_le hn⟩
    let negRes : Fin 5 → R :=
      ![-(truncFive K (ECIdentity.TateChange.residual a p)).γ idx,
        -(truncFive K (ECIdentity.TateChange.residual a p)).w idx,
        -(truncFive K (ECIdentity.TateChange.residual a p)).r idx,
        -(truncFive K (ECIdentity.TateChange.residual a p)).z idx,
        -(truncFive K (ECIdentity.TateChange.residual a p)).t idx]
    have hcorr (i : Fin 5) :
        tateJacobianSolve negRes i =
          ECIdentity.TateChange.correction a (n + 1) p (fin5ToSlot i) := by
      rw [fin5_solve_eq]
      unfold ECIdentity.TateChange.correction
      congr 1
      funext sl
      cases sl <;> rfl
    have hupd (sl : ECIdentity.TateChange.Slot) (d : R) :
        seriesUpdateAdd (truncSeries K (p sl)) (n + 1) d =
          truncSeries K (p sl + PowerSeries.X ^ (n + 1) * PowerSeries.C d) := by
      rw [← truncSeries_toPowerSeries (seriesUpdateAdd _ _ _),
        toPowerSeries_seriesUpdateAdd _ hn, truncSeries_eq_iff_cut, map_add, map_add,
        cut_toPowerSeries_truncSeries]
    unfold truncFive ECIdentity.TateChange.approx ECIdentity.TateChange.perturb
    dsimp only
    congr 1
    · exact (congrArg (seriesUpdateAdd _ (n + 1)) (hcorr 0)).trans (hupd .u _)
    · exact (congrArg (seriesUpdateAdd _ (n + 1)) (hcorr 1)).trans (hupd .s _)
    · exact (congrArg (seriesUpdateAdd _ (n + 1)) (hcorr 2)).trans (hupd .r _)
    · exact (congrArg (seriesUpdateAdd _ (n + 1)) (hcorr 3)).trans (hupd .w _)
    · exact (congrArg (seriesUpdateAdd _ (n + 1)) (hcorr 4)).trans (hupd .t _)

/-- **Agreement with the unique formal power-series Tate solution**:
`tateRecurse (truncFamily K a)` coincides identically with `ECIdentity.TateChange.parameters a`
modulo `S^(K+1)`. -/
theorem tateRecurse_agrees_with_parameters {K : ℕ} (a : ECIdentity.TateChange.Family R) :
    tateRecurse (truncFamily K a) = truncFive K (ECIdentity.TateChange.parameters a) := by
  unfold tateRecurse tateRecurseCosted
  rw [tateRecurseAux_eq_approx a K le_rfl]
  have hclose := ECIdentity.TateChange.parameters_close a K
  unfold truncFive
  congr 1 <;> (funext ⟨k, hk⟩; exact (congrFun (hclose k hk) _).symm)

/-- Constant terms of `tateRecurse (truncFamily K a)` are `(1, 0, 0, 0, 0)`. -/
theorem tateRecurse_constant_terms {K : ℕ} (a : ECIdentity.TateChange.Family R) :
    let st := tateRecurse (truncFamily K a)
    st.γ 0 = 1 ∧ st.w 0 = 0 ∧ st.r 0 = 0 ∧ st.z 0 = 0 ∧ st.t 0 = 0 := by
  dsimp only
  rw [tateRecurse_agrees_with_parameters]
  have hbase := ECIdentity.TateChange.parameters_base a
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact congrFun hbase .u
  · exact congrFun hbase .s
  · exact congrFun hbase .r
  · exact congrFun hbase .w
  · exact congrFun hbase .t

/-- The concrete truncated solution satisfies all 5 Tate equations modulo `S^(K+1)`. -/
theorem tateRecurse_solves_mod {K : ℕ} (a : ECIdentity.TateChange.Family R) :
    tateResidual (truncFamily K a) (tateRecurse (truncFamily K a)) =
      ⟨seriesZero, seriesZero, seriesZero, seriesZero, seriesZero⟩ := by
  rw [tateRecurse_agrees_with_parameters]
  have ht0 : PowerSeries.constantCoeff (ECIdentity.TateChange.parameters a .t) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact congrFun (ECIdentity.TateChange.parameters_base a) .t
  rw [tateResidual_agrees a _ ht0, ECIdentity.TateChange.parameters_solve a]
  unfold truncFive
  simp [truncSeries_zero]

/-- **Uniqueness modulo `S^(K+1)`**: any truncated 5-tuple with constant terms `(1, 0, 0, 0, 0)`
satisfying all 5 truncated Tate equations equals `tateRecurse (truncFamily K a)`. -/
theorem tateRecurse_unique_mod {K : ℕ} (a : ECIdentity.TateChange.Family R)
    (st : TateState R K)
    (h0 : st.γ 0 = 1 ∧ st.w 0 = 0 ∧ st.r 0 = 0 ∧ st.z 0 = 0 ∧ st.t 0 = 0)
    (hsol : tateResidual (truncFamily K a) st =
      ⟨seriesZero, seriesZero, seriesZero, seriesZero, seriesZero⟩) :
    st = tateRecurse (truncFamily K a) := by
  have ht0 : PowerSeries.constantCoeff (st.toFive .t) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, TateState.toFive, coeff_toPowerSeries,
      dif_pos (Nat.zero_lt_succ K)]
    exact h0.2.2.2.2
  have hres : truncFive K (ECIdentity.TateChange.residual a st.toFive) =
      ⟨seriesZero, seriesZero, seriesZero, seriesZero, seriesZero⟩ := by
    rw [← tateResidual_agrees a st.toFive ht0, truncFive_toFive, hsol]
  have hgood_st : ECIdentity.TateChange.Good a K st.toFive := by
    refine ⟨?_, ?_⟩
    · funext sl
      cases sl
      · simp only [ECIdentity.TateChange.row, ECIdentity.TateChange.base, TateState.toFive,
          coeff_toPowerSeries, Nat.zero_lt_succ, ↓reduceDIte]
        exact h0.2.2.2.2
      · simp only [ECIdentity.TateChange.row, ECIdentity.TateChange.base, TateState.toFive,
          coeff_toPowerSeries, Nat.zero_lt_succ, ↓reduceDIte]
        exact h0.2.2.2.1
      · simp only [ECIdentity.TateChange.row, ECIdentity.TateChange.base, TateState.toFive,
          coeff_toPowerSeries, Nat.zero_lt_succ, ↓reduceDIte]
        exact h0.2.2.1
      · simp only [ECIdentity.TateChange.row, ECIdentity.TateChange.base, TateState.toFive,
          coeff_toPowerSeries, Nat.zero_lt_succ, ↓reduceDIte]
        exact h0.2.1
      · simp only [ECIdentity.TateChange.row, ECIdentity.TateChange.base, TateState.toFive,
          coeff_toPowerSeries, Nat.zero_lt_succ, ↓reduceDIte]
        exact h0.1
    · intro k hk
      funext sl
      have hk' : k < K + 1 := Nat.lt_succ_of_le hk
      cases sl
      · exact congrFun (congrArg TateState.t hres) ⟨k, hk'⟩
      · exact congrFun (congrArg TateState.z hres) ⟨k, hk'⟩
      · exact congrFun (congrArg TateState.r hres) ⟨k, hk'⟩
      · exact congrFun (congrArg TateState.w hres) ⟨k, hk'⟩
      · exact congrFun (congrArg TateState.γ hres) ⟨k, hk'⟩
  have hgood_par : ECIdentity.TateChange.Good a K (ECIdentity.TateChange.parameters a) := by
    refine ⟨ECIdentity.TateChange.parameters_base a, fun k _ => ?_⟩
    rw [ECIdentity.TateChange.parameters_solve a]
    funext sl
    exact map_zero _
  have hclose := ECIdentity.TateChange.same_coefficients hgood_st hgood_par
  rw [tateRecurse_agrees_with_parameters, ← truncFive_toFive st]
  unfold truncFive
  congr 1 <;> (funext ⟨k, hk⟩; exact congrFun (hclose k hk) _)

/-- For family (5.1) from `tate.tex`, the linear coefficient of `t(S)` is `t₁ = -1`. -/
theorem tateRecurse_family51_t1 {K : ℕ} (hK : 1 ≤ K) (a₁ a₂ a₃ a₄ a₆ : R) :
    (tateRecurse (family51Trunc K a₁ a₂ a₃ a₄ a₆)).t ⟨1, Nat.lt_succ_of_le hK⟩ = -1 := by
  rw [← truncFamily_family51, tateRecurse_agrees_with_parameters]
  dsimp only [truncFive, truncSeries]
  rw [ECIdentity.TateChange.t_linear, family51_a6_coeff_one]

/-! ### 3.4 Scalar Point-Branch Recursion (`x_j(S) = γ^2 X(U_j, t) + r`) -/

/-- Nodal abscissa `ξ = u / (1 - u)^2` given `oneSubUInv` with `(1 - u) * oneSubUInv = 1`. -/
def nodalAbscissa (u oneSubUInv : R) : R := u * oneSubUInv ^ 2

/-- Initial derivative `(1 + u) / (1 - u)^3` of `U / (1 - U)^2` at `U = u`. -/
def nodalDerivativeValue (u oneSubUInv : R) : R := (1 + u) * oneSubUInv ^ 3

lemma nodalAbscissa_spec {u oneSubUInv : R} (h1sub : (1 - u) * oneSubUInv = 1) :
    (1 - u) ^ 2 * nodalAbscissa u oneSubUInv = u := by
  unfold nodalAbscissa
  calc
    (1 - u) ^ 2 * (u * oneSubUInv ^ 2) = u * ((1 - u) * oneSubUInv) ^ 2 := by ring
    _ = u := by rw [h1sub, one_pow, mul_one]

/-- The initial derivative `(1 + u) / (1 - u)^3` is a unit whenever `1 - u` and `1 + u` are units. -/
theorem nodalDerivativeValue_isUnit {u oneSubUInv oneAddUInv : R}
    (h1sub : (1 - u) * oneSubUInv = 1) (h1add : (1 + u) * oneAddUInv = 1) :
    IsUnit (nodalDerivativeValue u oneSubUInv) := by
  refine IsUnit.of_mul_eq_one (oneAddUInv * (1 - u) ^ 3) ?_
  unfold nodalDerivativeValue
  calc
    (1 + u) * oneSubUInv ^ 3 * (oneAddUInv * (1 - u) ^ 3)
        = ((1 + u) * oneAddUInv) * ((1 - u) * oneSubUInv) ^ 3 := by ring
    _ = 1 := by rw [h1add, h1sub, one_pow, mul_one]

/-- Relation between the uncleared derivative `(1 + u) / (1 - u)^3` and the cleared nodal Jacobian
`1 + 2 (1 - u) ξ = (1 + u) / (1 - u)`. -/
theorem cleared_nodal_jacobian_inv {u oneSubUInv oneAddUInv : R}
    (h1sub : (1 - u) * oneSubUInv = 1) (h1add : (1 + u) * oneAddUInv = 1) :
    (1 + 2 * (1 - u) * nodalAbscissa u oneSubUInv) * ((1 - u) * oneAddUInv) = 1 ∧
    (1 - u) ^ 2 * nodalDerivativeValue u oneSubUInv =
      1 + 2 * (1 - u) * nodalAbscissa u oneSubUInv := by
  have hx := nodalAbscissa_spec h1sub
  have hjac : (1 - u) * (1 + 2 * (1 - u) * nodalAbscissa u oneSubUInv) = 1 + u :=
    ECIdentity.TateChange.nodal_jac hx
  constructor
  · calc
      (1 + 2 * (1 - u) * nodalAbscissa u oneSubUInv) * ((1 - u) * oneAddUInv)
          = ((1 - u) * (1 + 2 * (1 - u) * nodalAbscissa u oneSubUInv)) * oneAddUInv := by ring
      _ = (1 + u) * oneAddUInv := by rw [hjac]
      _ = 1 := h1add
  · unfold nodalDerivativeValue
    calc
      (1 - u) ^ 2 * ((1 + u) * oneSubUInv ^ 3)
          = ((1 - u) * oneSubUInv) ^ 2 * ((1 + u) * oneSubUInv) := by ring
      _ = (1 + u) * oneSubUInv := by rw [h1sub, one_pow, one_mul]
      _ = ((1 - u) * (1 + 2 * (1 - u) * nodalAbscissa u oneSubUInv)) * oneSubUInv := by rw [← hjac]
      _ = ((1 - u) * oneSubUInv) * (1 + 2 * (1 - u) * nodalAbscissa u oneSubUInv) := by ring
      _ = 1 + 2 * (1 - u) * nodalAbscissa u oneSubUInv := by rw [h1sub, one_mul]

/-- Costed truncated Tate tail loop computing
`∑_{k=1}^K k * (t^k * (1 - t^k)⁻¹) * (U^k + U⁻ᵏ - 2) mod S^(K+1)`
in `O(K^3)` ring operations and `O(K)` space (maintaining running powers `t^k, U^k, Uinv^k`). -/
def tateTailLoop {K : ℕ} (t U Uinv : TruncSeries R K) :
    ℕ → TruncSeries R K → TruncSeries R K → TruncSeries R K → TruncSeries R K →
      Costed (TruncSeries R K)
  | 0, _, _, _, acc => ⟨acc, 0, 10 * (K + 1) + 4⟩
  | m + 1, tkPrev, UkPrev, UinvkPrev, acc =>
    let tk := seriesMulCosted tkPrev t
    let Uk := seriesMulCosted UkPrev U
    let Uinvk := seriesMulCosted UinvkPrev Uinv
    let oneSubTk := seriesSubCosted seriesOne tk.val
    let invOneSubTk := seriesInvCosted oneSubTk.val 1
    let tGeom := seriesMulCosted tk.val invOneSubTk.val
    let uSum := seriesAddCosted Uk.val Uinvk.val
    let uTerm := seriesSubCosted uSum.val (seriesConst 2)
    let kVal : ℕ := K - m
    let kUTerm := seriesScaleCosted (kVal : R) uTerm.val
    let prod := seriesMulCosted tGeom.val kUTerm.val
    let nextAcc := seriesAddCosted acc prod.val
    let stepOps :=
      tk.ops + Uk.ops + Uinvk.ops + oneSubTk.ops + invOneSubTk.ops +
      tGeom.ops + uSum.ops + uTerm.ops + kUTerm.ops + prod.ops + nextAcc.ops
    let rest := tateTailLoop t U Uinv m tk.val Uk.val Uinvk.val nextAcc.val
    ⟨rest.val, stepOps + rest.ops, max (10 * (K + 1) + 4) rest.space⟩

/-- Costed truncated Tate abscissa tail `X_tail(U, t) mod S^(K+1)`. -/
def tateTailTruncCosted {K : ℕ} (t U Uinv : TruncSeries R K) : Costed (TruncSeries R K) :=
  tateTailLoop t U Uinv K seriesOne seriesOne seriesOne seriesZero

/-- Pure truncated Tate abscissa tail `X_tail(U, t) mod S^(K+1)`. -/
def tateTailTrunc {K : ℕ} (t U Uinv : TruncSeries R K) : TruncSeries R K :=
  (tateTailTruncCosted t U Uinv).val

lemma tateTailLoop_ops_le {K : ℕ} (t U Uinv : TruncSeries R K)
    (m : ℕ) (tk Uk Uinvk acc : TruncSeries R K) :
    (tateTailLoop t U Uinv m tk Uk Uinvk acc).ops ≤ 11 * m * (K + 1) ^ 2 := by
  induction m generalizing tk Uk Uinvk acc with
  | zero => simp [tateTailLoop]
  | succ m ih =>
    unfold tateTailLoop
    dsimp only
    set tk1 := (seriesMulCosted tk t).val
    set Uk1 := (seriesMulCosted Uk U).val
    set Uinvk1 := (seriesMulCosted Uinvk Uinv).val
    set oneSubTk := seriesSubCosted seriesOne tk1
    set invOneSubTk := seriesInvCosted oneSubTk.val 1
    set tGeom := seriesMulCosted tk1 invOneSubTk.val
    set uSum := seriesAddCosted Uk1 Uinvk1
    set uTerm := seriesSubCosted uSum.val (seriesConst 2)
    set kUTerm := seriesScaleCosted ((K - m : ℕ) : R) uTerm.val
    set prod := seriesMulCosted tGeom.val kUTerm.val
    set nextAcc := seriesAddCosted acc prod.val
    have hrest := ih tk1 Uk1 Uinvk1 nextAcc.val
    have hinv : invOneSubTk.ops ≤ (K + 1) ^ 2 := seriesInvCosted_ops_le oneSubTk.val 1
    have htGeom : tGeom.ops = (K + 1) ^ 2 := seriesMulCosted_ops tk1 invOneSubTk.val
    have hprod : prod.ops = (K + 1) ^ 2 := seriesMulCosted_ops tGeom.val kUTerm.val
    have hK1 : K + 1 ≤ (K + 1) ^ 2 := Nat.le_self_pow (by norm_num) (K + 1)
    simp only [seriesMulCosted_ops, oneSubTk, uSum, uTerm, kUTerm, nextAcc,
      seriesSubCosted, seriesAddCosted, seriesScaleCosted] at hrest ⊢
    rw [htGeom, hprod]
    calc
      (K + 1) ^ 2 + (K + 1) ^ 2 + (K + 1) ^ 2 + (K + 1) +
          invOneSubTk.ops + (K + 1) ^ 2 + (K + 1) + (K + 1) + (K + 1) +
          (K + 1) ^ 2 + (K + 1) +
          (tateTailLoop t U Uinv m tk1 Uk1 Uinvk1 (seriesAdd acc prod.val)).ops
          ≤ 6 * (K + 1) ^ 2 + 5 * (K + 1) ^ 2 + 11 * m * (K + 1) ^ 2 := by omega
      _ = 11 * (m + 1) * (K + 1) ^ 2 := by ring

theorem tateTailTruncCosted_ops_le {K : ℕ} (t U Uinv : TruncSeries R K) :
    (tateTailTruncCosted t U Uinv).ops ≤ 11 * (K + 1) ^ 3 := by
  refine (tateTailLoop_ops_le t U Uinv K seriesOne seriesOne seriesOne seriesZero).trans ?_
  calc
    11 * K * (K + 1) ^ 2
        ≤ 11 * (K + 1) * (K + 1) ^ 2 :=
          Nat.mul_le_mul_right ((K + 1) ^ 2) (Nat.mul_le_mul_left 11 (Nat.le_succ K))
    _ = 11 * (K + 1) ^ 3 := by ring

lemma tateTailLoop_space {K : ℕ} (t U Uinv : TruncSeries R K)
    (m : ℕ) (tk Uk Uinvk acc : TruncSeries R K) :
    (tateTailLoop t U Uinv m tk Uk Uinvk acc).space = 10 * (K + 1) + 4 := by
  induction m generalizing tk Uk Uinvk acc with
  | zero => rfl
  | succ m ih =>
    unfold tateTailLoop
    dsimp only
    rw [ih]
    exact max_self _

theorem tateTailTruncCosted_space {K : ℕ} (t U Uinv : TruncSeries R K) :
    (tateTailTruncCosted t U Uinv).space = 10 * (K + 1) + 4 :=
  tateTailLoop_space t U Uinv K seriesOne seriesOne seriesOne seriesZero

/-- Key algebraic lemma: in `R⟦X⟧ / (X^(K+1))` when `t.constantCoeff = 0` and `k ≥ 1`,
`t^k * (1 - t^k)⁻¹ = ∑_{a=0}^{K-1} t^((a+1)*k)`. -/
private lemma cut_t_geom_eq_sum {K : ℕ} {t : R⟦X⟧} (ht : PowerSeries.constantCoeff t = 0)
    {k : ℕ} (hk : 1 ≤ k) :
    let tk := truncSeries K (t ^ k)
    let oneSubTk := seriesSub seriesOne tk
    ECIdentity.Uniqueness.cut R K
      (toPowerSeries (seriesMul tk (seriesInv oneSubTk 1))) =
      ∑ a ∈ Finset.range K, (ECIdentity.Uniqueness.cut R K t) ^ ((a + 1) * k) := by
  intro tk oneSubTk
  have htk0 : tk 0 = 0 := by
    simp only [tk, truncSeries, Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ht,
      zero_pow (by omega : k ≠ 0)]
  have h10 : oneSubTk 0 * 1 = 1 := by
    simp [oneSubTk, seriesSub, seriesOne, seriesConst, htk0]
  have hinv := seriesMul_seriesInv oneSubTk 1 h10
  have hcut_inv :
      ECIdentity.Uniqueness.cut R K (toPowerSeries oneSubTk) *
        ECIdentity.Uniqueness.cut R K (toPowerSeries (seriesInv oneSubTk 1)) = 1 := by
    rw [← map_mul, ← cut_toPowerSeries_seriesMul, hinv, ← truncSeries_one K,
      cut_toPowerSeries_truncSeries, map_one]
  have hcut_oneSub :
      ECIdentity.Uniqueness.cut R K (toPowerSeries oneSubTk) =
        1 - (ECIdentity.Uniqueness.cut R K t) ^ k := by
    dsimp only [oneSubTk, tk]
    rw [← truncSeries_one K, seriesSub_agrees, cut_toPowerSeries_truncSeries,
      map_sub, map_one, map_pow]
  have hcut_tk :
      ECIdentity.Uniqueness.cut R K (toPowerSeries tk) =
        (ECIdentity.Uniqueness.cut R K t) ^ k := by
    dsimp only [tk]
    rw [cut_toPowerSeries_truncSeries, map_pow]
  have hnil : (ECIdentity.Uniqueness.cut R K t) ^ (K + 1) = 0 :=
    ECIdentity.Uniqueness.cut_nilpotent t ht K
  have hpow0 :
      ((ECIdentity.Uniqueness.cut R K t) ^ k) ^ K * (ECIdentity.Uniqueness.cut R K t) ^ k = 0 := by
    have hge : K + 1 ≤ k * (K + 1) := Nat.le_mul_of_pos_left (K + 1) (by omega)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
    calc
      ((ECIdentity.Uniqueness.cut R K t) ^ k) ^ K * (ECIdentity.Uniqueness.cut R K t) ^ k
          = (ECIdentity.Uniqueness.cut R K t) ^ (k * (K + 1)) := by
            rw [← pow_succ, ← pow_mul]
      _ = (ECIdentity.Uniqueness.cut R K t) ^ (K + 1) * (ECIdentity.Uniqueness.cut R K t) ^ d := by
            rw [hd, pow_add (ECIdentity.Uniqueness.cut R K t) (K + 1) d]
      _ = 0 := by rw [hnil, zero_mul]
  have hgeom :
      (1 - (ECIdentity.Uniqueness.cut R K t) ^ k) *
        (∑ a ∈ Finset.range K, (ECIdentity.Uniqueness.cut R K t) ^ ((a + 1) * k)) =
      (ECIdentity.Uniqueness.cut R K t) ^ k := by
    have hfact : ∑ a ∈ Finset.range K, (ECIdentity.Uniqueness.cut R K t) ^ ((a + 1) * k) =
        (∑ a ∈ Finset.range K, ((ECIdentity.Uniqueness.cut R K t) ^ k) ^ a) *
          (ECIdentity.Uniqueness.cut R K t) ^ k := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro a _
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    rw [hfact, ← mul_assoc, mul_comm (1 - _), geom_sum_mul_neg, sub_mul, one_mul, hpow0, sub_zero]
  rw [cut_toPowerSeries_seriesMul, map_mul, hcut_tk]
  calc
    (ECIdentity.Uniqueness.cut R K t) ^ k *
        ECIdentity.Uniqueness.cut R K (toPowerSeries (seriesInv oneSubTk 1))
        = ((1 - (ECIdentity.Uniqueness.cut R K t) ^ k) *
            ∑ a ∈ Finset.range K, (ECIdentity.Uniqueness.cut R K t) ^ ((a + 1) * k)) *
            ECIdentity.Uniqueness.cut R K (toPowerSeries (seriesInv oneSubTk 1)) := by
          rw [hgeom]
    _ = (ECIdentity.Uniqueness.cut R K (toPowerSeries oneSubTk) *
            ECIdentity.Uniqueness.cut R K (toPowerSeries (seriesInv oneSubTk 1))) *
            ∑ a ∈ Finset.range K, (ECIdentity.Uniqueness.cut R K t) ^ ((a + 1) * k) := by
          rw [hcut_oneSub]; ring
    _ = ∑ a ∈ Finset.range K, (ECIdentity.Uniqueness.cut R K t) ^ ((a + 1) * k) := by
          rw [hcut_inv, one_mul]

/-- Agreement of the loop with the partial sum of the Tate tail modulo `S^(K+1)`. -/
private lemma tateTailLoop_cut {K : ℕ} {t : R⟦X⟧} (ht : PowerSeries.constantCoeff t = 0)
    (U : (R⟦X⟧)ˣ) (m : ℕ) (hm : m ≤ K) (acc : TruncSeries R K) :
    ECIdentity.Uniqueness.cut R K
      (toPowerSeries
        (tateTailLoop (truncSeries K t) (truncSeries K U.val) (truncSeries K U⁻¹.val) m
          (truncSeries K (t ^ (K - m)))
          (truncSeries K (U.val ^ (K - m)))
          (truncSeries K (U⁻¹.val ^ (K - m))) acc).val) =
    ECIdentity.Uniqueness.cut R K (toPowerSeries acc) +
      ∑ k ∈ Finset.Icc (K - m + 1) K,
        (k : R⟦X⟧ ⧸ Ideal.span {PowerSeries.X ^ (K + 1)}) *
          (∑ a ∈ Finset.range K, (ECIdentity.Uniqueness.cut R K t) ^ ((a + 1) * k)) *
          ((ECIdentity.Uniqueness.cut R K U.val) ^ k +
            (ECIdentity.Uniqueness.cut R K U⁻¹.val) ^ k - 2) := by
  induction m generalizing acc with
  | zero =>
    simp [tateTailLoop]
  | succ m ih =>
    unfold tateTailLoop
    dsimp only
    simp only [seriesMulCosted_val, seriesAddCosted, seriesSubCosted, seriesScaleCosted,
      seriesInvCosted_val]
    have hsucc : K - m = (K - (m + 1)) + 1 := by omega
    have htk : seriesMul (truncSeries K (t ^ (K - (m + 1)))) (truncSeries K t) =
        truncSeries K (t ^ (K - m)) := by
      rw [seriesMul_agrees, ← pow_succ, ← hsucc]
    have hUk : seriesMul (truncSeries K (U.val ^ (K - (m + 1)))) (truncSeries K U.val) =
        truncSeries K (U.val ^ (K - m)) := by
      rw [seriesMul_agrees, ← pow_succ, ← hsucc]
    have hUinvk : seriesMul (truncSeries K (U⁻¹.val ^ (K - (m + 1)))) (truncSeries K U⁻¹.val) =
        truncSeries K (U⁻¹.val ^ (K - m)) := by
      rw [seriesMul_agrees, ← pow_succ, ← hsucc]
    rw [htk, hUk, hUinvk, ih (Nat.le_of_succ_le hm)]
    have hk_pos : 1 ≤ K - m := by omega
    have hterm_geom := cut_t_geom_eq_sum (K := K) ht hk_pos
    dsimp only at hterm_geom
    have hacc_step :
        ECIdentity.Uniqueness.cut R K
          (toPowerSeries (seriesAdd acc
            (seriesMul (seriesMul (truncSeries K (t ^ (K - m)))
              (seriesInv (seriesSub seriesOne (truncSeries K (t ^ (K - m)))) 1))
              (seriesScale ((K - m : ℕ) : R)
                (seriesSub (seriesAdd (truncSeries K (U.val ^ (K - m)))
                  (truncSeries K (U⁻¹.val ^ (K - m)))) (seriesConst 2)))))) =
        ECIdentity.Uniqueness.cut R K (toPowerSeries acc) +
          ((K - m : ℕ) : R⟦X⟧ ⧸ Ideal.span {PowerSeries.X ^ (K + 1)}) *
            (∑ a ∈ Finset.range K, (ECIdentity.Uniqueness.cut R K t) ^ ((a + 1) * (K - m))) *
            ((ECIdentity.Uniqueness.cut R K U.val) ^ (K - m) +
              (ECIdentity.Uniqueness.cut R K U⁻¹.val) ^ (K - m) - 2) := by
      have hcut_add : ∀ a b : TruncSeries R K,
          ECIdentity.Uniqueness.cut R K (toPowerSeries (seriesAdd a b)) =
            ECIdentity.Uniqueness.cut R K (toPowerSeries a) +
            ECIdentity.Uniqueness.cut R K (toPowerSeries b) := by
        intro a b
        rw [← truncSeries_toPowerSeries a, ← truncSeries_toPowerSeries b, seriesAdd_agrees,
          cut_toPowerSeries_truncSeries, map_add, cut_toPowerSeries_truncSeries,
          cut_toPowerSeries_truncSeries]
      rw [hcut_add, cut_toPowerSeries_seriesMul, map_mul, hterm_geom]
      congr 1
      have hUpart :
          ECIdentity.Uniqueness.cut R K
            (toPowerSeries (seriesScale ((K - m : ℕ) : R)
              (seriesSub (seriesAdd (truncSeries K (U.val ^ (K - m)))
                (truncSeries K (U⁻¹.val ^ (K - m)))) (seriesConst 2)))) =
          ((K - m : ℕ) : R⟦X⟧ ⧸ Ideal.span {PowerSeries.X ^ (K + 1)}) *
            ((ECIdentity.Uniqueness.cut R K U.val) ^ (K - m) +
              (ECIdentity.Uniqueness.cut R K U⁻¹.val) ^ (K - m) - 2) := by
        rw [seriesAdd_agrees, ← truncSeries_C (K := K) (2 : R), seriesSub_agrees,
          seriesScale_agrees, cut_toPowerSeries_truncSeries, map_mul, map_sub, map_add, map_pow,
          map_pow]
        have hC2 : PowerSeries.C (2 : R) = (2 : R⟦X⟧) := map_ofNat PowerSeries.C 2
        have hCk : PowerSeries.C ((K - m : ℕ) : R) = ((K - m : ℕ) : R⟦X⟧) :=
          map_natCast PowerSeries.C _
        rw [hC2, hCk, map_ofNat, map_natCast]
      rw [hUpart]
      ring
    rw [hacc_step, add_assoc]
    congr 1
    have hIcc : Finset.Icc (K - (m + 1) + 1) K = insert (K - m) (Finset.Icc (K - m + 1) K) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : K - m ∉ Finset.Icc (K - m + 1) K := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnotmem]

/-- **Exact agreement of `tateTailTrunc` with `ECIdentity.TateAddition.tailSeries` mod `S^(K+1)`**. -/
theorem tateTailTrunc_agrees {K : ℕ} {t : R⟦X⟧} (ht : PowerSeries.constantCoeff t = 0)
    (U : (R⟦X⟧)ˣ) :
    tateTailTrunc (K := K) (truncSeries K t) (truncSeries K U.val) (truncSeries K U⁻¹.val) =
      truncSeries K (ECIdentity.TateAddition.tailSeries t U) := by
  rw [← truncSeries_toPowerSeries (tateTailTrunc (K := K) _ _ _), truncSeries_eq_iff_cut]
  unfold tateTailTrunc tateTailTruncCosted
  rw [ECIdentity.TateAddition.cut_tail ht U K]
  have hloop := tateTailLoop_cut (K := K) ht U K le_rfl seriesZero
  simp only [Nat.sub_self, pow_zero, truncSeries_one] at hloop
  rw [hloop]
  have hz : ECIdentity.Uniqueness.cut R K (toPowerSeries (seriesZero (K := K) (R := R))) = 0 := by
    rw [← truncSeries_zero K, cut_toPowerSeries_truncSeries, map_zero]
  rw [hz, zero_add]
  unfold ECIdentity.TateAddition.tateTail
  rw [Finset.sum_comm]
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
  change ∑ k ∈ Finset.Icc 1 K, _ = _
  rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  have hsub : Order.succ K - 1 = K := by simp [Order.succ_eq_add_one]
  rw [hsub]
  refine Finset.sum_congr rfl ?_
  intro k _
  have h1k : 1 + k = k + 1 := by omega
  rw [h1k, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro a _
  simp only [← map_inv, ECIdentity.TateAddition.unitMap_val]

/-- Costed point-branch target abscissa `X_target = γ⁻² * (x - r) mod S^(K+1)`. -/
def targetAbscissaCosted {K : ℕ} (γ r x : TruncSeries R K) : Costed (TruncSeries R K) :=
  let γInv := seriesInvCosted γ 1
  let γInv2 := seriesMulCosted γInv.val γInv.val
  let xSubR := seriesSubCosted x r
  let xTgt := seriesMulCosted γInv2.val xSubR.val
  ⟨xTgt.val, γInv.ops + γInv2.ops + xSubR.ops + xTgt.ops, 6 * (K + 1) + 4⟩

/-- One step of the scalar point-branch recursion at degree `m` (`1 ≤ m ≤ K`). -/
def pointBranchStepCosted {K : ℕ} (t X_target : TruncSeries R K)
    (uInv j0Inv : R) (U : TruncSeries R K) (m : ℕ) (hm : m ≤ K) :
    Costed (TruncSeries R K) :=
  let Uinv := seriesInvCosted U uInv
  let tail := tateTailTruncCosted t U Uinv.val
  let oneSubU := seriesSubCosted seriesOne U
  let oneSubU2 := seriesMulCosted oneSubU.val oneSubU.val
  let diff := seriesSubCosted X_target tail.val
  let prod := seriesMulCosted oneSubU2.val diff.val
  let res := seriesSubCosted U prod.val
  let d := j0Inv * -(res.val ⟨m, Nat.lt_succ_of_le hm⟩)
  let U' := seriesUpdateAdd U m d
  ⟨U', Uinv.ops + tail.ops + oneSubU.ops + oneSubU2.ops + diff.ops + prod.ops + res.ops + 3,
    18 * (K + 1) + 6⟩

/-- Degree-by-degree scalar point-branch loop from degree `1` through `n` (`n ≤ K`). -/
def pointBranchAux {K : ℕ} (t X_target : TruncSeries R K) (u uInv j0Inv : R) :
    ∀ (n : ℕ), n ≤ K → Costed (TruncSeries R K)
  | 0, _ => ⟨seriesConst u, 0, 18 * (K + 1) + 6⟩
  | n + 1, hn =>
    let prev := pointBranchAux t X_target u uInv j0Inv n (Nat.le_of_succ_le hn)
    let step := pointBranchStepCosted t X_target uInv j0Inv prev.val (n + 1) hn
    ⟨step.val, prev.ops + step.ops, max prev.space step.space⟩

/-- Full costed scalar point-branch recursion solving `x(S) = γ^2 X(U, t) + r mod S^(K+1)`
with `U(0) = u` and unit initial derivative `(1 + u) / (1 - u)^3`. -/
def pointBranchRecurseCosted {K : ℕ} (t γ r x : TruncSeries R K)
    (u uInv oneAddUInv : R) : Costed (TruncSeries R K) :=
  let tgt := targetAbscissaCosted γ r x
  let j0Inv := (1 - u) * oneAddUInv
  let loop := pointBranchAux t tgt.val u uInv j0Inv K le_rfl
  ⟨loop.val, tgt.ops + 2 + loop.ops, max tgt.space loop.space⟩

/-- Pure output of the scalar point-branch recursion modulo `S^(K+1)`. -/
def pointBranchRecurse {K : ℕ} (t γ r x : TruncSeries R K)
    (u uInv oneAddUInv : R) : TruncSeries R K :=
  (pointBranchRecurseCosted t γ r x u uInv oneAddUInv).val

lemma pointBranchAux_ops_le {K : ℕ} (t X_target : TruncSeries R K) (u uInv j0Inv : R)
    (n : ℕ) (hn : n ≤ K) :
    (pointBranchAux t X_target u uInv j0Inv n hn).ops ≤ 20 * n * (K + 1) ^ 3 := by
  induction n with
  | zero => simp [pointBranchAux]
  | succ n ih =>
    unfold pointBranchAux
    dsimp only
    set Uprev := (pointBranchAux t X_target u uInv j0Inv n (Nat.le_of_succ_le hn)).val
    have hprev := ih (Nat.le_of_succ_le hn)
    have hstep : (pointBranchStepCosted t X_target uInv j0Inv Uprev (n + 1) hn).ops ≤
        20 * (K + 1) ^ 3 := by
      unfold pointBranchStepCosted
      dsimp only
      have h1 := seriesInvCosted_ops_le Uprev uInv
      have h2 := tateTailTruncCosted_ops_le t Uprev (seriesInvCosted Uprev uInv).val
      simp only [seriesSubCosted, seriesMulCosted_ops]
      have hK1 : 1 ≤ K + 1 := Nat.succ_pos K
      have hK2 : K + 1 ≤ (K + 1) ^ 2 := Nat.le_self_pow (by norm_num) (K + 1)
      have hK3 : (K + 1) ^ 2 ≤ (K + 1) ^ 3 :=
        Nat.pow_le_pow_right hK1 (by decide : 2 ≤ 3)
      omega
    calc
      (pointBranchAux t X_target u uInv j0Inv n (Nat.le_of_succ_le hn)).ops +
          (pointBranchStepCosted t X_target uInv j0Inv Uprev (n + 1) hn).ops
          ≤ 20 * n * (K + 1) ^ 3 + 20 * (K + 1) ^ 3 := Nat.add_le_add hprev hstep
      _ = 20 * (n + 1) * (K + 1) ^ 3 := by ring

theorem pointBranchRecurseCosted_ops_le {K : ℕ} (t γ r x : TruncSeries R K)
    (u uInv oneAddUInv : R) :
    (pointBranchRecurseCosted t γ r x u uInv oneAddUInv).ops ≤ 26 * (K + 1) ^ 4 := by
  unfold pointBranchRecurseCosted
  dsimp only
  set tgt := targetAbscissaCosted γ r x
  have hloop := pointBranchAux_ops_le t tgt.val u uInv ((1 - u) * oneAddUInv) K le_rfl
  have htgt : tgt.ops ≤ 4 * (K + 1) ^ 2 := by
    unfold tgt targetAbscissaCosted
    dsimp only
    have hinv := seriesInvCosted_ops_le γ 1
    simp only [seriesMulCosted_ops, seriesSubCosted]
    have hK2 : K + 1 ≤ (K + 1) ^ 2 := Nat.le_self_pow (by norm_num) (K + 1)
    omega
  have hK1 : 1 ≤ K + 1 := Nat.succ_pos K
  have hK24 : (K + 1) ^ 2 ≤ (K + 1) ^ 4 := Nat.pow_le_pow_right hK1 (by decide : 2 ≤ 4)
  have hK14 : 1 ≤ (K + 1) ^ 4 := Nat.one_le_pow 4 (K + 1) hK1
  have hK34 : K * (K + 1) ^ 3 ≤ (K + 1) ^ 4 := by
    calc
      K * (K + 1) ^ 3 ≤ (K + 1) * (K + 1) ^ 3 := Nat.mul_le_mul_right _ (Nat.le_succ K)
      _ = (K + 1) ^ 4 := by ring
  have hloop2 : (pointBranchAux t tgt.val u uInv ((1 - u) * oneAddUInv) K le_rfl).ops ≤
      20 * (K + 1) ^ 4 := by
    refine hloop.trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_left 20 hK34
  omega

lemma pointBranchAux_space {K : ℕ} (t X_target : TruncSeries R K) (u uInv j0Inv : R)
    (n : ℕ) (hn : n ≤ K) :
    (pointBranchAux t X_target u uInv j0Inv n hn).space = 18 * (K + 1) + 6 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold pointBranchAux pointBranchStepCosted
    dsimp only
    rw [ih (Nat.le_of_succ_le hn)]
    exact max_self _

theorem pointBranchRecurseCosted_space_le {K : ℕ} (t γ r x : TruncSeries R K)
    (u uInv oneAddUInv : R) :
    (pointBranchRecurseCosted t γ r x u uInv oneAddUInv).space ≤ 24 * (K + 1) := by
  unfold pointBranchRecurseCosted targetAbscissaCosted
  dsimp only
  rw [pointBranchAux_space]
  omega

/-- Inductive correctness of `pointBranchAux`: after `n ≤ K` steps, its lifted power series is a
unit satisfying `ECIdentity.TateParameter.Good t X_tgt u n`. -/
private lemma pointBranchAux_good {K : ℕ} {t X_tgt : R⟦X⟧}
    (ht : PowerSeries.constantCoeff t = 0)
    (u : Rˣ) {oneSubUInv oneAddUInv : R}
    (h1sub : (1 - u.val) * oneSubUInv = 1)
    (h1add : (1 + u.val) * oneAddUInv = 1)
    (hX0 : PowerSeries.constantCoeff X_tgt = nodalAbscissa u.val oneSubUInv)
    (n : ℕ) (hn : n ≤ K) :
    ∃ U_ps : (R⟦X⟧)ˣ,
      truncSeries K U_ps.val =
        (pointBranchAux (truncSeries K t) (truncSeries K X_tgt)
          u.val u⁻¹.val ((1 - u.val) * oneAddUInv) n hn).val ∧
      ECIdentity.TateParameter.Good t X_tgt u n U_ps := by
  have hx : (1 - u.val) ^ 2 * PowerSeries.constantCoeff X_tgt = u.val := by
    rw [hX0]
    exact nodalAbscissa_spec h1sub
  have hjac_inv :
      (1 + 2 * (1 - u.val) * PowerSeries.constantCoeff X_tgt) * ((1 - u.val) * oneAddUInv) = 1 := by
    rw [hX0]
    exact (cleared_nodal_jacobian_inv h1sub h1add).1
  induction n with
  | zero =>
    have hCu : IsUnit (PowerSeries.C u.val : R⟦X⟧) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [u.isUnit])
    refine ⟨hCu.unit, ?_, ?_⟩
    · rw [hCu.unit_spec]
      exact truncSeries_C u.val
    · refine ⟨by rw [hCu.unit_spec, PowerSeries.constantCoeff_C], fun i hi => ?_⟩
      rw [Nat.eq_zero_of_le_zero hi]
      exact ECIdentity.TateParameter.err_zero hx
        (by rw [hCu.unit_spec, PowerSeries.constantCoeff_C]) t
  | succ n ih =>
    obtain ⟨U_prev, hU_trunc, hU_good⟩ := ih (Nat.le_of_succ_le hn)
    unfold pointBranchAux
    dsimp only
    rw [← hU_trunc]
    unfold pointBranchStepCosted
    dsimp only [seriesSubCosted]
    rw [seriesInvCosted_val, seriesMulCosted_val, seriesMulCosted_val]
    have hU0 : PowerSeries.constantCoeff U_prev.val * u⁻¹.val = 1 := by
      rw [hU_good.origin, Units.mul_inv]
    have hUinv_eq : seriesInv (truncSeries K U_prev.val) u⁻¹.val = truncSeries K U_prev⁻¹.val := by
      have h := seriesInv_agrees (K := K) U_prev.val u⁻¹.val hU0
      dsimp only at h
      rw [h]
      congr 1
      have hunit_eq :
          (PowerSeries.isUnit_iff_constantCoeff.mpr (IsUnit.of_mul_eq_one u⁻¹.val hU0)).unit =
            U_prev := by
        apply Units.ext
        exact (PowerSeries.isUnit_iff_constantCoeff.mpr (IsUnit.of_mul_eq_one u⁻¹.val hU0)).unit_spec
      rw [hunit_eq]
    rw [hUinv_eq]
    have htail_eq :
        (tateTailTruncCosted (truncSeries K t) (truncSeries K U_prev.val)
          (truncSeries K U_prev⁻¹.val)).val =
          truncSeries K (ECIdentity.TateAddition.tailSeries t U_prev) :=
      tateTailTrunc_agrees ht U_prev
    rw [htail_eq]
    have hres_eq :
        seriesSub (truncSeries K U_prev.val)
          (seriesMul (seriesMul (seriesSub seriesOne (truncSeries K U_prev.val))
            (seriesSub seriesOne (truncSeries K U_prev.val)))
            (seriesSub (truncSeries K X_tgt)
              (truncSeries K (ECIdentity.TateAddition.tailSeries t U_prev)))) =
        truncSeries K (ECIdentity.TateParameter.err t X_tgt U_prev) := by
      rw [← truncSeries_one K, seriesSub_agrees, seriesMul_agrees, seriesSub_agrees,
        seriesMul_agrees, seriesSub_agrees]
      unfold ECIdentity.TateParameter.err ECIdentity.TateChange.nodalResidual
      congr 1
      ring
    rw [hres_eq]
    set d : R := ((1 - u.val) * oneAddUInv) *
      -(PowerSeries.coeff (n + 1) (ECIdentity.TateParameter.err t X_tgt U_prev))
    have hd : (1 + 2 * (1 - u.val) * PowerSeries.constantCoeff X_tgt) * d =
        -(PowerSeries.coeff (n + 1) (ECIdentity.TateParameter.err t X_tgt U_prev)) := by
      dsimp only [d]
      rw [← mul_assoc, hjac_inv, one_mul]
    have hF0 : PowerSeries.constantCoeff
        (U_prev.val + PowerSeries.X ^ (n + 1) * PowerSeries.C d) = u.val := by
      simp [hU_good.origin]
    have hFu : IsUnit (U_prev.val + PowerSeries.X ^ (n + 1) * PowerSeries.C d) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hF0]; exact u.isUnit)
    let V : (R⟦X⟧)ˣ := hFu.unit
    have hV : V.val = U_prev.val + PowerSeries.X ^ (n + 1) * PowerSeries.C d := hFu.unit_spec
    have hV_trunc : truncSeries K V.val =
        seriesUpdateAdd (truncSeries K U_prev.val) (n + 1) d := by
      rw [hV, ← truncSeries_toPowerSeries (seriesUpdateAdd _ _ _),
        toPowerSeries_seriesUpdateAdd _ hn, truncSeries_eq_iff_cut, map_add, map_add,
        cut_toPowerSeries_truncSeries]
    have hj : ECIdentity.TateChange.Jet (n + 1) V.val U_prev.val u.val d :=
      ⟨hV ▸ hF0, hU_good.origin, PowerSeries.C d, by rw [hV, add_sub_cancel_left],
        PowerSeries.constantCoeff_C _⟩
    have he := ECIdentity.TateParameter.err_jet ht hx hj
    refine ⟨V, hV_trunc, hj.left, ?_⟩
    intro i hi
    rcases lt_or_eq_of_le hi with hlt | rfl
    · exact (he.lower i hlt).trans (hU_good.vanish i (by omega))
    · have htop := he.top
      rw [hd, sub_eq_iff_eq_add, neg_add_cancel] at htop
      exact htop

/-- **Correctness and uniqueness of the scalar point-branch recursion `pointBranchRecurse`**:
given `t, γ, r, x : R⟦X⟧` with `t₀ = 0`, `γ₀ = 1`, `r₀ = 0`, and `x₀ = u / (1 - u)²` where
`u, 1 - u, 1 + u` are units, `pointBranchRecurse` produces the exact truncation modulo `S^(K+1)`
of the unique formal power-series branch `U` solving `x(S) = γ^2 X(U, t) + r` with `U(0) = u`. -/
theorem pointBranchRecurse_agrees_and_unique {K : ℕ}
    {t γ r x : R⟦X⟧}
    (ht : PowerSeries.constantCoeff t = 0)
    (hγ : PowerSeries.constantCoeff γ = 1)
    (hr : PowerSeries.constantCoeff r = 0)
    (u : Rˣ) {oneSubUInv oneAddUInv : R}
    (h1sub : (1 - u.val) * oneSubUInv = 1)
    (h1add : (1 + u.val) * oneAddUInv = 1)
    (hx0 : PowerSeries.constantCoeff x = nodalAbscissa u.val oneSubUInv) :
    let hγu : IsUnit γ := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hγ]; exact isUnit_one)
    let X_tgt : R⟦X⟧ := ((hγu.unit⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) ^ 2 * (x - r)
    ∃! U_ps : (R⟦X⟧)ˣ,
      PowerSeries.constantCoeff U_ps.val = u.val ∧
      ECIdentity.TateAddition.IsSeriesX t U_ps X_tgt ∧
      x = γ ^ 2 * X_tgt + r ∧
      pointBranchRecurse (truncSeries K t) (truncSeries K γ) (truncSeries K r) (truncSeries K x)
        u.val u⁻¹.val oneAddUInv = truncSeries K U_ps.val := by
  intro hγu X_tgt
  have hγ_inv_mul : ((hγu.unit⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) * γ = 1 := hγu.val_inv_mul
  have hx_eq : x = γ ^ 2 * X_tgt + r := by
    dsimp only [X_tgt]
    calc
      x = 1 * (x - r) + r := by ring
      _ = (((hγu.unit⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) * γ) ^ 2 * (x - r) + r := by
        rw [hγ_inv_mul, one_pow]
      _ = γ ^ 2 * (((hγu.unit⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) ^ 2 * (x - r)) + r := by ring
  have hγinv0 : PowerSeries.constantCoeff ((hγu.unit⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) = 1 := by
    have h1 := congrArg PowerSeries.constantCoeff hγ_inv_mul
    rw [map_mul, map_one, hγ, mul_one] at h1
    exact h1
  have hX0 : PowerSeries.constantCoeff X_tgt = nodalAbscissa u.val oneSubUInv := by
    dsimp only [X_tgt]
    rw [map_mul, map_pow, map_sub, hγinv0, one_pow, one_mul, hr, sub_zero, hx0]
  have hx : (1 - u.val) ^ 2 * PowerSeries.constantCoeff X_tgt = u.val := by
    rw [hX0]
    exact nodalAbscissa_spec h1sub
  have hc : IsUnit (1 + u.val) := IsUnit.of_mul_eq_one oneAddUInv h1add
  obtain ⟨U_star, ⟨hU_star_0, hU_star_X⟩, hU_star_uniq⟩ :=
    ECIdentity.TateParameter.exists_unique_parameter ht X_tgt u hx hc
  have htgt_eq :
      (targetAbscissaCosted (truncSeries K γ) (truncSeries K r) (truncSeries K x)).val =
        truncSeries K X_tgt := by
    unfold targetAbscissaCosted
    dsimp only [seriesSubCosted]
    rw [seriesInvCosted_val, seriesMulCosted_val, seriesMulCosted_val]
    have hinv := seriesInv_agrees (K := K) γ 1 (by rw [hγ, mul_one])
    dsimp only at hinv
    have hunit_eq :
        (PowerSeries.isUnit_iff_constantCoeff.mpr (IsUnit.of_mul_eq_one 1 (by rw [hγ, mul_one]))).unit =
          hγu.unit := by
      apply Units.ext
      simp only [IsUnit.unit_spec]
    rw [hunit_eq] at hinv
    rw [hinv, seriesMul_agrees, seriesSub_agrees, seriesMul_agrees, ← sq]
  obtain ⟨U_fin, hU_fin_trunc, hU_fin_good⟩ :=
    pointBranchAux_good (K := K) ht u h1sub h1add hX0 K le_rfl
  have hagree : pointBranchRecurse (truncSeries K t) (truncSeries K γ)
      (truncSeries K r) (truncSeries K x) u.val u⁻¹.val oneAddUInv =
      truncSeries K U_star.val := by
    unfold pointBranchRecurse pointBranchRecurseCosted
    dsimp only
    rw [htgt_eq, ← hU_fin_trunc]
    funext ⟨k, hk⟩
    exact ECIdentity.TateParameter.finite_unique ht hx hc hU_fin_good
      (ECIdentity.TateParameter.good_of_solution hU_star_0 hU_star_X K) k
      (Nat.le_of_lt_succ hk) (Nat.le_of_lt_succ hk)
  refine ⟨U_star, ⟨hU_star_0, hU_star_X, hx_eq, hagree⟩, ?_⟩
  rintro V ⟨hV0, hVX, _, _⟩
  exact hU_star_uniq V ⟨hV0, hVX⟩

end TateRecursion

/-!
## 4. Horner Evaluation and Explicit Lagrange Interpolation
-/

section HornerAndLagrange

variable {R : Type*} [CommRing R]

/-! ### 4.1 Horner Evaluation at Single and Multiple Nodes -/

/-- Explicit counted Horner loop processing coefficients from degree `rem - 1` down to `0`.
Each step performs 1 multiplication and 1 addition (`2` ring ops). -/
def hornerLoopCosted {K : ℕ} (p : TruncSeries R K) (lam : R) :
    ∀ (rem : ℕ), rem ≤ K → R → Costed R
  | 0, _, acc => ⟨acc, 0, K + 3⟩
  | rem + 1, h, acc =>
    let nextAcc := acc * lam + p ⟨rem, Nat.lt_succ_of_le (Nat.le_of_succ_le h)⟩
    let rest := hornerLoopCosted p lam rem (Nat.le_of_succ_le h) nextAcc
    ⟨rest.val, 2 + rest.ops, max (K + 3) rest.space⟩

/-- Costed Horner evaluation of `p : Fin (K + 1) → R` at `lam : R`. -/
def hornerEvalCosted {K : ℕ} (p : TruncSeries R K) (lam : R) : Costed R :=
  hornerLoopCosted p lam K le_rfl (p ⟨K, Nat.lt_succ_self K⟩)

/-- Horner evaluation of `p : Fin (K + 1) → R` at `lam : R`. -/
def hornerEval {K : ℕ} (p : TruncSeries R K) (lam : R) : R :=
  (hornerEvalCosted p lam).val

lemma hornerLoopCosted_ops {K : ℕ} (p : TruncSeries R K) (lam : R) (rem : ℕ) (h : rem ≤ K)
    (acc : R) :
    (hornerLoopCosted p lam rem h acc).ops = 2 * rem := by
  induction rem generalizing acc with
  | zero => simp [hornerLoopCosted]
  | succ rem ih =>
    simp only [hornerLoopCosted, ih (Nat.le_of_succ_le h)]
    omega

theorem hornerEvalCosted_ops {K : ℕ} (p : TruncSeries R K) (lam : R) :
    (hornerEvalCosted p lam).ops = 2 * K :=
  hornerLoopCosted_ops p lam K le_rfl _

lemma hornerLoopCosted_space {K : ℕ} (p : TruncSeries R K) (lam : R) (rem : ℕ) (h : rem ≤ K)
    (acc : R) :
    (hornerLoopCosted p lam rem h acc).space = K + 3 := by
  induction rem generalizing acc with
  | zero => rfl
  | succ rem ih =>
    simp only [hornerLoopCosted, ih (Nat.le_of_succ_le h), max_self]

theorem hornerEvalCosted_space {K : ℕ} (p : TruncSeries R K) (lam : R) :
    (hornerEvalCosted p lam).space = K + 3 :=
  hornerLoopCosted_space p lam K le_rfl _

lemma hornerLoopCosted_val {K : ℕ} (p : TruncSeries R K) (lam : R) (rem : ℕ) (h : rem ≤ K)
    (acc : R) :
    (hornerLoopCosted p lam rem h acc).val =
      acc * lam ^ rem +
        ∑ j ∈ Finset.range rem, coeffOrZero p j * lam ^ j := by
  induction rem generalizing acc with
  | zero => simp [hornerLoopCosted]
  | succ rem ih =>
    unfold hornerLoopCosted
    dsimp only
    rw [ih (Nat.le_of_succ_le h), Finset.sum_range_succ,
      coeffOrZero_of_lt _ (Nat.lt_succ_of_le (Nat.le_of_succ_le h)), pow_succ']
    ring

/-- Horner evaluation agrees identically with polynomial evaluation `(toPoly p).eval lam`. -/
theorem hornerEval_eq_poly_eval {K : ℕ} (p : TruncSeries R K) (lam : R) :
    hornerEval p lam = (toPoly p).eval lam := by
  unfold hornerEval hornerEvalCosted
  rw [hornerLoopCosted_val]
  unfold toPoly toPolyN
  rw [Polynomial.eval_finsetSum]
  simp_rw [Polynomial.eval_monomial]
  have hsum : (∑ x : Fin (K + 1), p x * lam ^ x.val) =
      ∑ x : Fin (K + 1), coeffOrZero p x.val * lam ^ x.val :=
    Finset.sum_congr rfl (fun x _ => by simp)
  rw [hsum, Fin.sum_univ_eq_sum_range (fun j => coeffOrZero p j * lam ^ j)]
  rw [Finset.sum_range_succ, coeffOrZero_of_lt _ (Nat.lt_succ_self K), add_comm]

/-- Costed Horner evaluation of `p : Fin (K + 1) → R` across `N` nodes `nodes : Fin N → R`. -/
def hornerEvalNodesCosted {K N : ℕ} (p : TruncSeries R K) (nodes : Fin N → R) :
    Costed (Fin N → R) :=
  ⟨fun i => (hornerEvalCosted p (nodes i)).val,
   ∑ i : Fin N, (hornerEvalCosted p (nodes i)).ops,
   K + 1 + 2 * N + 2⟩

theorem hornerEvalNodesCosted_val {K N : ℕ} (p : TruncSeries R K) (nodes : Fin N → R) (i : Fin N) :
    (hornerEvalNodesCosted p nodes).val i = (toPoly p).eval (nodes i) :=
  hornerEval_eq_poly_eval p (nodes i)

theorem hornerEvalNodesCosted_ops {K N : ℕ} (p : TruncSeries R K) (nodes : Fin N → R) :
    (hornerEvalNodesCosted p nodes).ops = N * (2 * K) := by
  unfold hornerEvalNodesCosted
  dsimp only
  simp_rw [hornerEvalCosted_ops]
  simp

theorem hornerEvalNodesCosted_ops_le {K N : ℕ} (p : TruncSeries R K) (nodes : Fin N → R) :
    (hornerEvalNodesCosted p nodes).ops ≤ N * (2 * K + 1) := by
  rw [hornerEvalNodesCosted_ops]
  nlinarith

theorem hornerEvalNodesCosted_space {K N : ℕ} (p : TruncSeries R K) (nodes : Fin N → R) :
    (hornerEvalNodesCosted p nodes).space = K + 1 + 2 * N + 2 := rfl

/-! ### 4.2 Explicit Lagrange Interpolation by Linear-Factor Multiplication -/

/-- Multiply a degree `< N` coefficient vector by the linear factor `X - C a` (truncated to `< N`).
Uses `2 * N` ring operations (`N` multiplications and `N` negations/subtractions). -/
def mulXSubC {N : ℕ} (c : Fin N → R) (a : R) : Fin N → R :=
  fun k =>
    if h : k.val = 0 then -(a * c k)
    else c ⟨k.val - 1, by omega⟩ - a * c k

/-- Costed linear-factor multiplication by `X - C a`. -/
def mulXSubCCosted {N : ℕ} (c : Fin N → R) (a : R) : Costed (Fin N → R) :=
  ⟨mulXSubC c a, 2 * N, 2 * N + 1⟩

lemma toPolyN_mulXSubC {N : ℕ} (c : Fin N → R) (a : R)
    (htop : ∀ h : 0 < N, c ⟨N - 1, Nat.sub_lt h Nat.one_pos⟩ = 0) :
    toPolyN (mulXSubC c a) = (Polynomial.X - Polynomial.C a) * toPolyN c := by
  ext n
  rw [coeff_toPolyN, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  cases n with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero, coeff_toPolyN, zero_sub]
    by_cases h0 : 0 < N
    · simp [h0, mulXSubC]
    · simp [h0]
  | succ m =>
    rw [Polynomial.coeff_X_mul, coeff_toPolyN, coeff_toPolyN]
    by_cases hm1 : m + 1 < N
    · have hm : m < N := by omega
      simp [hm1, hm, mulXSubC]
    · rw [dif_neg hm1, dif_neg hm1, mul_zero, sub_zero]
      by_cases hm : m < N
      · have heq : m = N - 1 := by omega
        have hpos : 0 < N := by omega
        rw [dif_pos hm]
        have hfin : (⟨m, hm⟩ : Fin N) = ⟨N - 1, Nat.sub_lt hpos Nat.one_pos⟩ := Fin.ext heq
        rw [hfin, htop hpos]
      · rw [dif_neg hm]

/-- Basis-polynomial loop over `j = 0 .. m - 1` (`m ≤ N`), skipping index `i`, accumulating both
the monic product `∏_{j < m, j ≠ i} (X - C (lam j))` and the inverse-difference scale
`∏_{j < m, j ≠ i} invDiff i j`. -/
def lagrangeBasisLoop {N : ℕ} (lam : Fin N → R) (invDiff : Fin N → Fin N → R) (i : Fin N) :
    ∀ (m : ℕ), m ≤ N → (Fin N → R) → R → Costed ((Fin N → R) × R)
  | 0, _, poly, scale => ⟨(poly, scale), 0, 3 * N + 2⟩
  | m + 1, hm, poly, scale =>
    let j : Fin N := ⟨m, hm⟩
    let prev := lagrangeBasisLoop lam invDiff i m (Nat.le_of_succ_le hm) poly scale
    if j = i then
      prev
    else
      let mulStep := mulXSubCCosted prev.val.1 (lam j)
      let newScale := prev.val.2 * invDiff i j
      ⟨(mulStep.val, newScale), prev.ops + mulStep.ops + 1, max prev.space (3 * N + 2)⟩

/-- Costed `i`-th Lagrange basis polynomial `lagrangeBasisVec lam invDiff i : Fin N → R`. -/
def lagrangeBasisCosted {N : ℕ} (lam : Fin N → R) (invDiff : Fin N → Fin N → R) (i : Fin N) :
    Costed (Fin N → R) :=
  let initPoly : Fin N → R := fun k => if k.val = 0 then 1 else 0
  let res := lagrangeBasisLoop lam invDiff i N le_rfl initPoly 1
  let scaled : Fin N → R := fun k => res.val.2 * res.val.1 k
  ⟨scaled, res.ops + N, max res.space (3 * N + 2)⟩

/-- Loop over `i = 0 .. m - 1` (`m ≤ N`), forming each Lagrange basis polynomial afresh and
accumulating `vals i • basis_i` into `acc : Fin N → R`. -/
def lagrangePolyLoop {N : ℕ} (lam : Fin N → R) (invDiff : Fin N → Fin N → R) (vals : Fin N → R) :
    ∀ (m : ℕ), m ≤ N → (Fin N → R) → Costed (Fin N → R)
  | 0, _, acc => ⟨acc, 0, 5 * N + 3⟩
  | m + 1, hm, acc =>
    let i : Fin N := ⟨m, hm⟩
    let prev := lagrangePolyLoop lam invDiff vals m (Nat.le_of_succ_le hm) acc
    let basis := lagrangeBasisCosted lam invDiff i
    let nextAcc : Fin N → R := fun k => prev.val k + vals i * basis.val k
    ⟨nextAcc, prev.ops + basis.ops + 2 * N, max prev.space (5 * N + 3)⟩

/-- Explicit costed Lagrange interpolation over `N` nodes, forming each basis polynomial afresh
by linear-factor multiplication in `≤ 6 * N^3` ring operations and `≤ 5 * N + 3` records. -/
def lagrangePolyCosted {N : ℕ} (lam : Fin N → R) (invDiff : Fin N → Fin N → R)
    (vals : Fin N → R) : Costed (Fin N → R) :=
  lagrangePolyLoop lam invDiff vals N le_rfl (fun _ => 0)

/-- Pure coefficient vector produced by explicit Lagrange interpolation. -/
def lagrangePoly {N : ℕ} (lam : Fin N → R) (invDiff : Fin N → Fin N → R)
    (vals : Fin N → R) : Fin N → R :=
  (lagrangePolyCosted lam invDiff vals).val

lemma lagrangeBasisLoop_ops_le {N : ℕ} (lam : Fin N → R) (invDiff : Fin N → Fin N → R)
    (i : Fin N) (m : ℕ) (hm : m ≤ N) (poly : Fin N → R) (scale : R) :
    (lagrangeBasisLoop lam invDiff i m hm poly scale).ops ≤ m * (2 * N + 1) := by
  induction m with
  | zero => simp [lagrangeBasisLoop]
  | succ m ih =>
    unfold lagrangeBasisLoop
    dsimp only
    have hprev := ih (Nat.le_of_succ_le hm)
    split_ifs
    · exact hprev.trans (Nat.mul_le_mul_right _ (Nat.le_succ m))
    · simp only [mulXSubCCosted]
      calc
        (lagrangeBasisLoop lam invDiff i m (Nat.le_of_succ_le hm) poly scale).ops + 2 * N + 1
            ≤ m * (2 * N + 1) + (2 * N + 1) := by omega
        _ = (m + 1) * (2 * N + 1) := by ring

lemma lagrangeBasisCosted_ops_le {N : ℕ} (lam : Fin N → R) (invDiff : Fin N → Fin N → R)
    (i : Fin N) :
    (lagrangeBasisCosted lam invDiff i).ops ≤ N * (2 * N + 1) + N := by
  unfold lagrangeBasisCosted
  dsimp only
  have h := lagrangeBasisLoop_ops_le lam invDiff i N le_rfl
    (fun k : Fin N => if k.val = 0 then (1 : R) else 0) 1
  omega

lemma lagrangePolyLoop_ops_le {N : ℕ} (lam : Fin N → R) (invDiff : Fin N → Fin N → R)
    (vals : Fin N → R) (m : ℕ) (hm : m ≤ N) (acc : Fin N → R) :
    (lagrangePolyLoop lam invDiff vals m hm acc).ops ≤ m * (2 * N ^ 2 + 4 * N) := by
  induction m with
  | zero => simp [lagrangePolyLoop]
  | succ m ih =>
    unfold lagrangePolyLoop
    dsimp only
    have hprev := ih (Nat.le_of_succ_le hm)
    have hbas := lagrangeBasisCosted_ops_le lam invDiff ⟨m, hm⟩
    calc
      (lagrangePolyLoop lam invDiff vals m (Nat.le_of_succ_le hm) acc).ops +
          (lagrangeBasisCosted lam invDiff ⟨m, hm⟩).ops + 2 * N
          ≤ m * (2 * N ^ 2 + 4 * N) + (N * (2 * N + 1) + N) + 2 * N := by omega
      _ = (m + 1) * (2 * N ^ 2 + 4 * N) := by ring

theorem lagrangePolyCosted_ops_le {N : ℕ} (lam : Fin N → R) (invDiff : Fin N → Fin N → R)
    (vals : Fin N → R) :
    (lagrangePolyCosted lam invDiff vals).ops ≤ 6 * N ^ 3 := by
  refine (lagrangePolyLoop_ops_le lam invDiff vals N le_rfl (fun _ => 0)).trans ?_
  have hN : N ^ 2 ≤ N ^ 3 := by
    cases N with
    | zero => simp
    | succ n => exact Nat.pow_le_pow_right (Nat.succ_pos n) (by decide : 2 ≤ 3)
  calc
    N * (2 * N ^ 2 + 4 * N) = 2 * N ^ 3 + 4 * N ^ 2 := by ring
    _ ≤ 2 * N ^ 3 + 4 * N ^ 3 := Nat.add_le_add_left (Nat.mul_le_mul_left 4 hN) _
    _ = 6 * N ^ 3 := by ring

lemma lagrangePolyLoop_space {N : ℕ} (lam : Fin N → R) (invDiff : Fin N → Fin N → R)
    (vals : Fin N → R) (m : ℕ) (hm : m ≤ N) (acc : Fin N → R) :
    (lagrangePolyLoop lam invDiff vals m hm acc).space = 5 * N + 3 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold lagrangePolyLoop
    dsimp only
    rw [ih (Nat.le_of_succ_le hm), max_self]

theorem lagrangePolyCosted_space {N : ℕ} (lam : Fin N → R) (invDiff : Fin N → Fin N → R)
    (vals : Fin N → R) :
    (lagrangePolyCosted lam invDiff vals).space = 5 * N + 3 :=
  lagrangePolyLoop_space lam invDiff vals N le_rfl (fun _ => 0)

/-- Degree and algebraic invariant of `lagrangeBasisLoop`. -/
private lemma lagrangeBasisLoop_spec {N : ℕ} (lam : Fin N → R) (invDiff : Fin N → Fin N → R)
    (i : Fin N) (m : ℕ) (hm : m ≤ N) :
    let initPoly : Fin N → R := fun k => if k.val = 0 then 1 else 0
    let res := (lagrangeBasisLoop lam invDiff i m hm initPoly 1).val
    let S : Finset (Fin N) := (Finset.univ.filter (fun j : Fin N => j.val < m)).erase i
    toPolyN res.1 = ∏ j ∈ S, (Polynomial.X - Polynomial.C (lam j)) ∧
    res.2 = ∏ j ∈ S, invDiff i j ∧
    ∀ k : Fin N, S.card < k.val → res.1 k = 0 := by
  induction m with
  | zero =>
    intro initPoly res S
    have hS : S = ∅ := by
      ext j
      simp [S]
    refine ⟨?_, ?_, ?_⟩
    · rw [hS, Finset.prod_empty]
      ext n
      rw [coeff_toPolyN, Polynomial.coeff_one]
      cases n with
      | zero =>
        have hpos : 0 < N := Fin.pos i
        simp [res, lagrangeBasisLoop, initPoly, hpos]
      | succ n =>
        simp [res, lagrangeBasisLoop, initPoly]
    · rw [hS, Finset.prod_empty]
      rfl
    · intro k hk
      simp only [res, lagrangeBasisLoop, initPoly]
      have hne : k.val ≠ 0 := by omega
      simp [hne]
  | succ m ih =>
    intro initPoly res S
    obtain ⟨hpoly_prev, hscale_prev, hdeg_prev⟩ := ih (Nat.le_of_succ_le hm)
    set S_prev : Finset (Fin N) := (Finset.univ.filter (fun j : Fin N => j.val < m)).erase i
    set j : Fin N := ⟨m, hm⟩
    have hj_not_prev : j ∉ S_prev := by
      simp [S_prev, j]
    dsimp only [res]
    rw [lagrangeBasisLoop]
    dsimp only
    by_cases hji : j = i
    · have hS_eq : S = S_prev := by
        ext x
        simp only [S, S_prev, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hxi, hxm⟩
          refine ⟨hxi, ?_⟩
          have hne : x.val ≠ m := fun h => hxi (by rw [← hji]; exact Fin.ext h)
          omega
        · rintro ⟨hxi, hxm⟩
          exact ⟨hxi, Nat.lt_succ_of_lt hxm⟩
      rw [if_pos hji, hS_eq]
      exact ⟨hpoly_prev, hscale_prev, hdeg_prev⟩
    · have hS_eq : S = insert j S_prev := by
        ext x
        simp only [S, S_prev, Finset.mem_insert, Finset.mem_erase, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hxi, hxm⟩
          by_cases hxm' : x.val = m
          · left; exact Fin.ext hxm'
          · right; exact ⟨hxi, by omega⟩
        · rintro (rfl | ⟨hxi, hxm⟩)
          · exact ⟨hji, Nat.lt_succ_self m⟩
          · exact ⟨hxi, Nat.lt_succ_of_lt hxm⟩
      rw [if_neg hji]
      dsimp only [mulXSubCCosted]
      have hcard_lt : S_prev.card < N - 1 := by
        have hsub : S_prev ⊆ (Finset.univ.erase i).erase j := by
          intro x hx
          simp only [S_prev, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨hx.1, Finset.mem_univ x⟩⟩
          intro hxj
          rw [hxj] at hx
          exact Nat.lt_irrefl m hx.2
        have hcard1 : ((Finset.univ.erase i).erase j).card = N - 2 := by
          have hj_mem : j ∈ (Finset.univ : Finset (Fin N)).erase i :=
            Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
          rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin]
          omega
        have hN2 : 2 ≤ N := by
          have hcard_pos : 2 ≤ (Finset.univ : Finset (Fin N)).card := by
            have hsub2 : ({i, j} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
            have h2 : ({i, j} : Finset (Fin N)).card = 2 := Finset.card_pair (Ne.symm hji)
            linarith [Finset.card_le_card hsub2]
          simpa using hcard_pos
        have hle := Finset.card_le_card hsub
        omega
      have htop : ∀ h : 0 < N,
          (lagrangeBasisLoop lam invDiff i m (Nat.le_of_succ_le hm) initPoly 1).val.1
            ⟨N - 1, Nat.sub_lt h Nat.one_pos⟩ = 0 := by
        intro h
        exact hdeg_prev ⟨N - 1, Nat.sub_lt h Nat.one_pos⟩ hcard_lt
      refine ⟨?_, ?_, ?_⟩
      · rw [hS_eq, Finset.prod_insert hj_not_prev, toPolyN_mulXSubC _ _ htop, hpoly_prev]
      · rw [hS_eq, Finset.prod_insert hj_not_prev, hscale_prev, mul_comm]
      · intro k hk
        rw [hS_eq, Finset.card_insert_of_notMem hj_not_prev] at hk
        unfold mulXSubC
        split_ifs with hk0
        · omega
        · have h1 : S_prev.card < k.val - 1 := by omega
          have h2 : S_prev.card < k.val := by omega
          rw [hdeg_prev ⟨k.val - 1, by omega⟩ h1, hdeg_prev k h2, mul_zero, sub_zero]

theorem toPolyN_lagrangeBasisCosted {N : ℕ} (lam : Fin N → R) (i : Fin N) :
    toPolyN (lagrangeBasisCosted lam (fun a b => Ring.inverse (lam a - lam b)) i).val =
      Sqrt12.PadicLift.lagrangeBasis lam i := by
  unfold lagrangeBasisCosted Sqrt12.PadicLift.lagrangeBasis
  dsimp only
  have hspec := lagrangeBasisLoop_spec lam (fun a b => Ring.inverse (lam a - lam b)) i N le_rfl
  dsimp only at hspec
  have hS : (Finset.univ.filter (fun j : Fin N => j.val < N)).erase i = Finset.univ.erase i := by
    ext j
    simp
  rw [hS] at hspec
  have hscale : toPolyN (fun k : Fin N =>
      (lagrangeBasisLoop lam (fun a b => Ring.inverse (lam a - lam b)) i N le_rfl
        (fun k => if k.val = 0 then 1 else 0) 1).val.2 *
      (lagrangeBasisLoop lam (fun a b => Ring.inverse (lam a - lam b)) i N le_rfl
        (fun k => if k.val = 0 then 1 else 0) 1).val.1 k) =
      Polynomial.C
        (lagrangeBasisLoop lam (fun a b => Ring.inverse (lam a - lam b)) i N le_rfl
          (fun k => if k.val = 0 then 1 else 0) 1).val.2 *
      toPolyN
        (lagrangeBasisLoop lam (fun a b => Ring.inverse (lam a - lam b)) i N le_rfl
          (fun k => if k.val = 0 then 1 else 0) 1).val.1 := by
    ext n
    rw [coeff_toPolyN, Polynomial.coeff_C_mul, coeff_toPolyN]
    split_ifs <;> simp
  rw [hscale, hspec.1, hspec.2.1, map_prod, ← Finset.prod_mul_distrib]

/-- **Agreement of explicit `lagrangePoly` with `Sqrt12.PadicLift.lagrangeInterpolate`**. -/
theorem toPolyN_lagrangePoly_eq_padicLift {N : ℕ} (lam : Fin N → R) (vals : Fin N → R) :
    toPolyN (lagrangePoly lam (fun i j => Ring.inverse (lam i - lam j)) vals) =
      Sqrt12.PadicLift.lagrangeInterpolate lam vals := by
  unfold lagrangePoly lagrangePolyCosted Sqrt12.PadicLift.lagrangeInterpolate
  have hloop : ∀ (m : ℕ) (hm : m ≤ N),
      toPolyN (lagrangePolyLoop lam (fun i j => Ring.inverse (lam i - lam j)) vals m hm
        (fun _ => 0)).val =
        ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < m),
          Polynomial.C (vals i) * Sqrt12.PadicLift.lagrangeBasis lam i := by
    intro m hm
    induction m with
    | zero =>
      simp [lagrangePolyLoop, toPolyN]
    | succ m ih =>
      unfold lagrangePolyLoop
      dsimp only
      have hadd :
          toPolyN (fun k : Fin N =>
            (lagrangePolyLoop lam (fun i j => Ring.inverse (lam i - lam j)) vals m
              (Nat.le_of_succ_le hm) (fun _ => 0)).val k +
            vals ⟨m, hm⟩ *
              (lagrangeBasisCosted lam (fun i j => Ring.inverse (lam i - lam j)) ⟨m, hm⟩).val k) =
          toPolyN (lagrangePolyLoop lam (fun i j => Ring.inverse (lam i - lam j)) vals m
            (Nat.le_of_succ_le hm) (fun _ => 0)).val +
          Polynomial.C (vals ⟨m, hm⟩) *
            toPolyN (lagrangeBasisCosted lam (fun i j => Ring.inverse (lam i - lam j)) ⟨m, hm⟩).val := by
        ext n
        rw [coeff_toPolyN, Polynomial.coeff_add, coeff_toPolyN, Polynomial.coeff_C_mul,
          coeff_toPolyN]
        split_ifs <;> simp
      rw [hadd, ih (Nat.le_of_succ_le hm), toPolyN_lagrangeBasisCosted]
      have hfilt :
          Finset.univ.filter (fun i : Fin N => i.val < m + 1) =
            insert ⟨m, hm⟩ (Finset.univ.filter (fun i : Fin N => i.val < m)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hx
          by_cases hxm : x.val = m
          · left; exact Fin.ext hxm
          · right; omega
        · rintro (rfl | hx)
          · exact Nat.lt_succ_self m
          · exact Nat.lt_succ_of_lt hx
      have hnotmem : (⟨m, hm⟩ : Fin N) ∉ Finset.univ.filter (fun i : Fin N => i.val < m) := by
        simp
      rw [hfilt, Finset.sum_insert hnotmem, add_comm]
  rw [hloop N le_rfl]
  have huniv : Finset.univ.filter (fun i : Fin N => i.val < N) = Finset.univ := by
    ext i
    simp
  rw [huniv]

/-- **End-to-end Horner + Lagrange recovery**:
evaluating any polynomial `H` (`H.natDegree < N`, `H.natDegree ≤ K`) at `N` nodes with pairwise
unit differences via `hornerEval` and interpolating via `lagrangePoly` recovers `H` identically. -/
theorem lagrangePoly_recover_horner {K N : ℕ} {lam : Fin N → R}
    (hunit : ∀ i j : Fin N, i ≠ j → IsUnit (lam i - lam j))
    {H : R[X]} (hdegN : H.natDegree < N) (hdegK : H.natDegree ≤ K) :
    toPolyN (lagrangePoly lam (fun i j => Ring.inverse (lam i - lam j))
      (hornerEvalNodesCosted (polyToTrunc K H) lam).val) = H := by
  rw [toPolyN_lagrangePoly_eq_padicLift]
  have heval : (hornerEvalNodesCosted (polyToTrunc K H) lam).val = fun i => H.eval (lam i) := by
    funext i
    rw [hornerEvalNodesCosted_val, toPoly_polyToTrunc_eq hdegK]
  rw [heval]
  exact Sqrt12.PadicLift.lagrangeInterpolate_recover hunit hdegN

end HornerAndLagrange

/-!
## 5. Lemma 10.1 Total Outer Operation and Space Bounds (`cost.tex`)
-/

section Lemma101

/-- **Lemma 10.1 outer operation count bound** (`cost.tex` displayed inequality):
whenever `1 ≤ D`, `1 ≤ Y`, `K ≤ D * Y^2`, and `N ≤ D * Y^2`,
`K^4 + N * K + N^3 + K + N ≤ 5 * D^4 * Y^8`. -/
theorem lemma_10_1_outer_ops_bound {K N D Y : ℕ}
    (hD : 1 ≤ D) (hY : 1 ≤ Y) (hK : K ≤ D * Y ^ 2) (hN : N ≤ D * Y ^ 2) :
    K ^ 4 + N * K + N ^ 3 + K + N ≤ 5 * D ^ 4 * Y ^ 8 := by
  set M := D * Y ^ 2
  have hM : 1 ≤ M := by
    dsimp only [M]
    have hY2 : 1 ≤ Y ^ 2 := Nat.one_le_pow 2 Y hY
    exact Nat.mul_pos hD hY2
  have hM4 : M ^ 4 = D ^ 4 * Y ^ 8 := by
    dsimp only [M]
    ring
  have h1 : K ^ 4 ≤ M ^ 4 := Nat.pow_le_pow_left hK 4
  have h2 : N * K ≤ M ^ 4 := by
    calc
      N * K ≤ M * M := Nat.mul_le_mul hN hK
      _ = M ^ 2 := (sq M).symm
      _ ≤ M ^ 4 := Nat.pow_le_pow_right hM (by decide : 2 ≤ 4)
  have h3 : N ^ 3 ≤ M ^ 4 := by
    calc
      N ^ 3 ≤ M ^ 3 := Nat.pow_le_pow_left hN 3
      _ ≤ M ^ 4 := Nat.pow_le_pow_right hM (by decide : 3 ≤ 4)
  have h4 : K ≤ M ^ 4 := hK.trans (Nat.le_self_pow (by decide : 4 ≠ 0) M)
  have h5 : N ≤ M ^ 4 := hN.trans (Nat.le_self_pow (by decide : 4 ≠ 0) M)
  have h5M4 : 5 * M ^ 4 = 5 * D ^ 4 * Y ^ 8 := by
    rw [hM4]; ring
  rw [← h5M4]
  omega

/-- **Lemma 10.1 live array storage bound** (`cost.tex`):
whenever `K ≤ D * Y^2` and `N ≤ D * Y^2`, `C * (K + N) ≤ 2 * C * D * Y^2`. -/
theorem lemma_10_1_space_bound {K N C D Y : ℕ}
    (hK : K ≤ D * Y ^ 2) (hN : N ≤ D * Y ^ 2) :
    C * (K + N) ≤ 2 * C * D * Y ^ 2 := by
  calc
    C * (K + N) ≤ C * (D * Y ^ 2 + D * Y ^ 2) := Nat.mul_le_mul_left C (Nat.add_le_add hK hN)
    _ = 2 * C * D * Y ^ 2 := by ring

/-- Concrete combined outer-stage ring operation count from Sections 3–4:
Tate 5-equation recursion + scalar point-branch recursion + Horner evaluation at `N` nodes
+ Lagrange interpolation + `K` low-coefficient divisions + `N` node-copy/store operations. -/
def outerStageOps {R : Type*} [CommRing R] {K N : ℕ}
    (fam : TruncFamily R K) (t γ r x p : TruncSeries R K)
    (u uInv oneAddUInv : R) (lam : Fin N → R) (invDiff : Fin N → Fin N → R)
    (vals : Fin N → R) : ℕ :=
  (tateRecurseCosted fam).ops +
  (pointBranchRecurseCosted t γ r x u uInv oneAddUInv).ops +
  (hornerEvalNodesCosted p lam).ops +
  (lagrangePolyCosted lam invDiff vals).ops +
  K + N

/-- Concrete combined outer-stage peak live storage (in `R`-records). -/
def outerStageSpace {R : Type*} [CommRing R] {K N : ℕ}
    (fam : TruncFamily R K) (t γ r x p : TruncSeries R K)
    (u uInv oneAddUInv : R) (lam : Fin N → R) (invDiff : Fin N → Fin N → R)
    (vals : Fin N → R) : ℕ :=
  max (max (tateRecurseCosted fam).space (pointBranchRecurseCosted t γ r x u uInv oneAddUInv).space)
      (max (hornerEvalNodesCosted p lam).space (lagrangePolyCosted lam invDiff vals).space)

/-- **Combined concrete outer-stage Lemma 10.1 bound** for `1 ≤ K`, `1 ≤ N`, `1 ≤ D`, `1 ≤ Y`,
`K ≤ D * Y^2`, `N ≤ D * Y^2`:
- Total ring operations `≤ 1504 * (K^4 + N * K + N^3 + K + N) ≤ 7520 * D^4 * Y^8`.
- Peak live array storage `≤ 78 * (K + N) ≤ 156 * D * Y^2`. -/
theorem outerStage_lemma_10_1_bounds {R : Type*} [CommRing R] {K N D Y : ℕ}
    (hK1 : 1 ≤ K) (hN1 : 1 ≤ N) (hD : 1 ≤ D) (hY : 1 ≤ Y)
    (hK : K ≤ D * Y ^ 2) (hN : N ≤ D * Y ^ 2)
    (fam : TruncFamily R K) (t γ r x p : TruncSeries R K)
    (u uInv oneAddUInv : R) (lam : Fin N → R) (invDiff : Fin N → Fin N → R)
    (vals : Fin N → R) :
    outerStageOps fam t γ r x p u uInv oneAddUInv lam invDiff vals ≤
      1504 * (K ^ 4 + N * K + N ^ 3 + K + N) ∧
    outerStageOps fam t γ r x p u uInv oneAddUInv lam invDiff vals ≤
      7520 * D ^ 4 * Y ^ 8 ∧
    outerStageSpace fam t γ r x p u uInv oneAddUInv lam invDiff vals ≤
      78 * (K + N) ∧
    outerStageSpace fam t γ r x p u uInv oneAddUInv lam invDiff vals ≤
      156 * D * Y ^ 2 := by
  have htate := tateRecurseCosted_ops_le fam
  have hpt := pointBranchRecurseCosted_ops_le t γ r x u uInv oneAddUInv
  have hhorn := hornerEvalNodesCosted_ops p lam
  have hlag := lagrangePolyCosted_ops_le lam invDiff vals
  have hKpow : (K + 1) ^ 4 ≤ 16 * K ^ 4 := by
    have h2 : K + 1 ≤ 2 * K := by omega
    calc
      (K + 1) ^ 4 ≤ (2 * K) ^ 4 := Nat.pow_le_pow_left h2 4
      _ = 16 * K ^ 4 := by ring
  have hops1 :
      outerStageOps fam t γ r x p u uInv oneAddUInv lam invDiff vals ≤
        1504 * (K ^ 4 + N * K + N ^ 3 + K + N) := by
    unfold outerStageOps
    have h1 : (tateRecurseCosted fam).ops ≤ 1088 * K ^ 4 := by
      calc
        (tateRecurseCosted fam).ops ≤ 68 * (K + 1) ^ 4 := htate
        _ ≤ 68 * (16 * K ^ 4) := Nat.mul_le_mul_left 68 hKpow
        _ = 1088 * K ^ 4 := by ring
    have h2 : (pointBranchRecurseCosted t γ r x u uInv oneAddUInv).ops ≤ 416 * K ^ 4 := by
      calc
        (pointBranchRecurseCosted t γ r x u uInv oneAddUInv).ops ≤ 26 * (K + 1) ^ 4 := hpt
        _ ≤ 26 * (16 * K ^ 4) := Nat.mul_le_mul_left 26 hKpow
        _ = 416 * K ^ 4 := by ring
    have h3 : (hornerEvalNodesCosted p lam).ops = 2 * (N * K) := by rw [hhorn]; ring
    omega
  have hops2 :
      outerStageOps fam t γ r x p u uInv oneAddUInv lam invDiff vals ≤
        7520 * D ^ 4 * Y ^ 8 := by
    have hlem := lemma_10_1_outer_ops_bound hD hY hK hN
    calc
      outerStageOps fam t γ r x p u uInv oneAddUInv lam invDiff vals
          ≤ 1504 * (K ^ 4 + N * K + N ^ 3 + K + N) := hops1
      _ ≤ 1504 * (5 * D ^ 4 * Y ^ 8) := Nat.mul_le_mul_left 1504 hlem
      _ = 7520 * D ^ 4 * Y ^ 8 := by ring
  have hspace1 :
      outerStageSpace fam t γ r x p u uInv oneAddUInv lam invDiff vals ≤
        78 * (K + N) := by
    unfold outerStageSpace
    have hs1 := tateRecurseCosted_space_le fam
    have hs2 := pointBranchRecurseCosted_space_le t γ r x u uInv oneAddUInv
    have hs3 := hornerEvalNodesCosted_space p lam
    have hs4 := lagrangePolyCosted_space lam invDiff vals
    rw [hs3, hs4]
    omega
  have hspace2 :
      outerStageSpace fam t γ r x p u uInv oneAddUInv lam invDiff vals ≤
        156 * D * Y ^ 2 := by
    exact hspace1.trans (lemma_10_1_space_bound (C := 78) hK hN)
  exact ⟨hops1, hops2, hspace1, hspace2⟩

/-- **Bridge to `RateSqrtTwelve`**: connects Lemma 10.1's `K^4 + N * K + N^3 + K + N` and
`C * (K + N)` directly to `SqrtTwelveRate.outerOps`, `SqrtTwelveRate.scan`, and
`SqrtTwelveRate.nodes`. -/
theorem lemma_10_1_rate_bridge (n K N D C : ℕ)
    (hD : 1 ≤ D)
    (hK : K ≤ D * (SqrtTwelveRate.Y n) ^ 2)
    (hN : N ≤ D * (SqrtTwelveRate.Y n) ^ 2) :
    ((K ^ 4 + N * K + N ^ 3 + K + N : ℕ) : ℝ) ≤
      5 * (D : ℝ) ^ 4 * SqrtTwelveRate.outerOps n ∧
    ((C * (K + N) : ℕ) : ℝ) ≤
      2 * (C : ℝ) * (D : ℝ) * SqrtTwelveRate.scan n ∧
    ((N : ℕ) : ℝ) ≤ (D : ℝ) * SqrtTwelveRate.nodes n := by
  have hY : 1 ≤ SqrtTwelveRate.Y n :=
    Nat.one_le_pow _ _ (by unfold SqrtTwelveRate.B; omega)
  have h1 := lemma_10_1_outer_ops_bound hD hY hK hN
  have h2 := lemma_10_1_space_bound (C := C) hK hN
  refine ⟨?_, ?_, ?_⟩
  · unfold SqrtTwelveRate.outerOps
    exact_mod_cast h1
  · unfold SqrtTwelveRate.scan
    exact_mod_cast h2
  · unfold SqrtTwelveRate.nodes
    exact_mod_cast hN

end Lemma101

end Sqrt12.SeriesOps

#print axioms Sqrt12.SeriesOps.seriesAdd_agrees
#print axioms Sqrt12.SeriesOps.seriesMul_agrees
#print axioms Sqrt12.SeriesOps.seriesMulCosted_ops
#print axioms Sqrt12.SeriesOps.seriesInv_agrees
#print axioms Sqrt12.SeriesOps.seriesInvCosted_ops_le
#print axioms Sqrt12.SeriesOps.seriesPow_agrees
#print axioms Sqrt12.SeriesOps.seriesPowCosted_ops_le
#print axioms Sqrt12.SeriesOps.seriesComp_agrees
#print axioms Sqrt12.SeriesOps.seriesCompCosted_ops_le
#print axioms Sqrt12.SeriesOps.tateJacobianMatrix_det
#print axioms Sqrt12.SeriesOps.tateRecurse_agrees_with_parameters
#print axioms Sqrt12.SeriesOps.tateRecurse_solves_mod
#print axioms Sqrt12.SeriesOps.tateRecurse_unique_mod
#print axioms Sqrt12.SeriesOps.tateRecurse_family51_t1
#print axioms Sqrt12.SeriesOps.tateRecurseCosted_ops_le
#print axioms Sqrt12.SeriesOps.nodalDerivativeValue_isUnit
#print axioms Sqrt12.SeriesOps.tateTailTrunc_agrees
#print axioms Sqrt12.SeriesOps.pointBranchRecurse_agrees_and_unique
#print axioms Sqrt12.SeriesOps.pointBranchRecurseCosted_ops_le
#print axioms Sqrt12.SeriesOps.hornerEval_eq_poly_eval
#print axioms Sqrt12.SeriesOps.hornerEvalNodesCosted_ops_le
#print axioms Sqrt12.SeriesOps.toPolyN_lagrangePoly_eq_padicLift
#print axioms Sqrt12.SeriesOps.lagrangePoly_recover_horner
#print axioms Sqrt12.SeriesOps.lagrangePolyCosted_ops_le
#print axioms Sqrt12.SeriesOps.lemma_10_1_outer_ops_bound
#print axioms Sqrt12.SeriesOps.lemma_10_1_space_bound
#print axioms Sqrt12.SeriesOps.outerStage_lemma_10_1_bounds
#print axioms Sqrt12.SeriesOps.lemma_10_1_rate_bridge
