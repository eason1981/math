import ECIdentity.Shell
import ECIdentity.Cone
import ECIdentity.Sector
import ECIdentity.Residue
import ECIdentity.Branches
import ECIdentity.TateModel
import ECIdentity.Telescope
import ECSolve.Pointwise
import ECSolve.Columns
import ECSolve.Search
import RateSqrtTwelve
import Sqrt12.ModularShell
import Sqrt12.EllipticNetSphere
import Sqrt12.PadicLift
import Sqrt12.PTKit
import Sqrt12.JointWindows
import Mathlib.Tactic

/-!
# Algebraic Bridge: Sections 3–7 (`nets.tex`, `search.tex`, `tate.tex`, `shells.tex`, `lifting.tex`)

This module connects the compiled formalizations of Sections 3, 4, 5, 6, and 7 into a single
algebraic bridge with zero `sorry` and no custom axioms:

1. **Part 1 — Slope-partition + Shell-weighted Cone Identity (Lemma 6.2 of `shells.tex`)**:
   - Cleared integer shell weights `(D_w, c_int)` derived from
     `Sqrt12.ModularShell.residue_coefficients_compatible` and `ECIdentity.Residue.quadratic_weights`,
     holding over ANY commutative ring `R`.
   - Common top ball `topBall ι V_*` covering all redundant `B`-adic digit paths of bounded outputs,
     plus the converse interpolation bound on all tuples in `repDomain`.
   - Parity substitution bijection `v = 1 + 2*z' - ∑ (c_j % 2) * z_j` for odd `L = 2l - 1`
     on the `ν = 0` front sector, commuting with the reflection `(z', z) ↦ (-1 - z', -z)`.
   - Exact finite shell-weighted cone identity for the `ν = 0` front sector (with paired
     reflection cancellation via `ECIdentity.Cone.opposite_sign` and
     `ECIdentity.Residue.quadratic_affine_flip`), for the `g` middle slope sectors and back sector,
     and for simultaneous multi-factor products of `h₀` ordinary thetas and `h₁` signed cones.

2. **Part 2 — Tate-to-Sphere Algebraic Identity (Sections 3–5 + 6 + 7)**:
   - Base-`Y` odd-step chain decomposition of `ECIdentity.Shell.sumAt` with `ECSolve.Frame.mass`
     and `Sqrt12.EllipticNetSphere.oddSteps` into `≤ 2 * d` normal-form sums (`eq:normal`,
     with `h₀ ≤ 4 * d - 1` ordinary net factors and `h₁ ≤ d` small quotients `b_ν ≤ Y`).
   - Branch projection (`ECIdentity.Branches.branches_to_polynomial`) + Tate coordinates
     (`ECIdentity.TateModel`) + Lemma 6.2 cleared shell expansion + `Sqrt12.PadicLift`
     shifted positive-exponent polynomials `Ĥ` and Lagrange interpolation + late exact division
     by `D_w = p^e * D'`.
   - Master Algebraic Recovery Theorem `sphereSum_eq_lifted_interpolated`.

3. **Part 3 — Parameter, Group, Degree, Dimension, and Bit-Length Bounds**:
   - Explicit `SqrtTwelveRate.overhead` bounds for `n = ECIdentity.Rate.bits q` on:
     * number of groups `(chain_step, branch, slope_choice)` (`≤ overhead C₁ n`),
     * truncation degree `K` and node count `N` (`≤ overhead C₂ n * (Y n)^2`),
     * number of integer summation variables `s_var` per group (`O(√n)`),
     * short-record bounds `J₀`, `H_h`, `V_*`, `M₀ = p^(e+1)` (`bit-length ≤ overhead C₃ n`).
-/

noncomputable section

namespace Sqrt12.TateSphereBridge

open Finset BigOperators Polynomial PowerSeries

/-!
## Part 1: Slope-Partition + Shell-Weighted Cone Identity (Lemma 6.2 of `shells.tex`)
-/

section Lemma62

open ECIdentity.Boxes ECIdentity.Cone ECIdentity.Sector ECIdentity.Residue
open Sqrt12.ModularShell

/-! ### 1.1 Cleared integer shell weights over any commutative ring -/

/-- Cleared integer shell weights for an active coordinate schedule `S` with base `B = A^2 + 1`
and cutoff `M n = shellCutoff A (S n).card`. -/
structure ClearedShellWeights {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℕ) (S : ℕ → Finset ι) where
  den : ℕ → ℕ
  den_pos : ∀ j, 0 < den j
  weight : ∀ j, Fin (shellCutoff A (S j).card + 1) → ℤ
  sum_paths_int : ∀ (m j : ℕ) (y : ι → ℤ),
    (∑ p ∈ (quadratic 0 S (fun n => shellCutoff A (S n).card)).paths (A ^ 2 + 1) (A : ℤ) m j y,
      ∏ t : Fin m, weight (j + t.val)
        (tag 0 (shellCutoff A (S (j + t.val)).card) (p t))) =
      ((∏ t : Fin m, den (j + t.val) : ℕ) : ℤ)

/-- Total cleared denominator across `m` layers starting at `j`. -/
def ClearedShellWeights.totalDen {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℕ} {S : ℕ → Finset ι} (W : ClearedShellWeights A S) (m j : ℕ) : ℕ :=
  ∏ t : Fin m, W.den (j + t.val)

theorem ClearedShellWeights.totalDen_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℕ} {S : ℕ → Finset ι} (W : ClearedShellWeights A S) (m j : ℕ) :
    0 < W.totalDen m j :=
  Finset.prod_pos fun t _ => W.den_pos (j + t.val)

/-- Path weight cast into an arbitrary commutative ring `R`. -/
def ClearedShellWeights.pathWeight {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {A : ℕ} {S : ℕ → Finset ι} (W : ClearedShellWeights A S) {m : ℕ} (j : ℕ)
    (p : Fin m → Digit ι) : R :=
  ∏ t : Fin m, (W.weight (j + t.val) (tag 0 (shellCutoff A (S (j + t.val)).card) (p t)) : R)

/-- Over ANY commutative ring `R`, the cleared integer-weighted sum over all digit paths
representing `y` equals `(D_w : R)`. -/
theorem ClearedShellWeights.sum_paths {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {A : ℕ} {S : ℕ → Finset ι} (W : ClearedShellWeights A S) (m j : ℕ) (y : ι → ℤ) :
    (∑ p ∈ (quadratic 0 S (fun n => shellCutoff A (S n).card)).paths (A ^ 2 + 1) (A : ℤ) m j y,
      W.pathWeight (R := R) j p) = (W.totalDen m j : R) := by
  have h := congrArg (Int.cast : ℤ → R) (W.sum_paths_int m j y)
  simpa only [ClearedShellWeights.pathWeight, ClearedShellWeights.totalDen, Int.cast_sum,
    Int.cast_prod, Int.cast_natCast] using h

/-- Shell path weight is invariant under flipping any subset `T` of coordinates on all digits. -/
theorem ClearedShellWeights.pathWeight_flip {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {A : ℕ} {S : ℕ → Finset ι} (W : ClearedShellWeights A S) {m : ℕ} (j : ℕ)
    (T : Finset ι) (p : Fin m → Digit ι) :
    W.pathWeight (R := R) j (fun t => flip T (p t)) = W.pathWeight (R := R) j p := by
  unfold ClearedShellWeights.pathWeight
  refine Finset.prod_congr rfl fun t _ => ?_
  simp only [tag, energy_flip]

/-- Existence of cleared integer shell weights from `Sqrt12.ModularShell` (Lemma 6.1). -/
theorem exists_cleared_shell_weights {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℕ) (S : ℕ → Finset ι) :
    Nonempty (ClearedShellWeights A S) := by
  haveI : NeZero (A ^ 2 + 1) := ⟨Nat.succ_ne_zero _⟩
  let M : ℕ → ℕ := fun n => shellCutoff A (S n).card
  obtain ⟨c_rat, hc_rat⟩ := quadratic_weights (K := ℚ) 0 (A ^ 2 + 1) (A : ℤ) S M
    (fun j => residue_coefficients_compatible A S j)
  let den : ℕ → ℕ := fun j => ∏ e : Fin (M j + 1), (c_rat j e).den
  have hden_pos : ∀ j, 0 < den j := fun j =>
    Finset.prod_pos fun e _ => (c_rat j e).den_pos
  let wt : ∀ j, Fin (M j + 1) → ℤ := fun j e =>
    (c_rat j e).num * ∏ e' ∈ Finset.univ.erase e, ((c_rat j e').den : ℤ)
  have hwt_rat : ∀ j e, (wt j e : ℚ) = (den j : ℚ) * c_rat j e := by
    intro j e
    have hden_split : (den j : ℚ) = ((c_rat j e).den : ℚ) *
        ∏ e' ∈ Finset.univ.erase e, ((c_rat j e').den : ℚ) := by
      unfold den
      rw [Nat.cast_prod, ← Finset.mul_prod_erase Finset.univ
        (fun e' => ((c_rat j e').den : ℚ)) (Finset.mem_univ e)]
    have hq : ((c_rat j e).den : ℚ) * c_rat j e = ((c_rat j e).num : ℚ) := by
      rw [mul_comm]
      exact Rat.mul_den_eq_num (c_rat j e)
    unfold wt
    rw [Int.cast_mul, Int.cast_prod, hden_split]
    simp only [Int.cast_natCast]
    calc ((c_rat j e).num : ℚ) * ∏ x ∈ univ.erase e, ((c_rat j x).den : ℚ)
        = (((c_rat j e).den : ℚ) * c_rat j e) * ∏ x ∈ univ.erase e, ((c_rat j x).den : ℚ) := by
            rw [hq]
      _ = ((c_rat j e).den : ℚ) * (∏ x ∈ univ.erase e, ((c_rat j x).den : ℚ)) * c_rat j e := by
            ring
  refine ⟨⟨den, hden_pos, wt, fun m j y => ?_⟩⟩
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_sum, Int.cast_natCast, Nat.cast_prod]
  have h1 : (∑ p ∈ (quadratic 0 S M).paths (A ^ 2 + 1) (A : ℤ) m j y,
      ((∏ t : Fin m, wt (j + t.val) (tag 0 (M (j + t.val)) (p t)) : ℤ) : ℚ)) =
      (∏ t : Fin m, (den (j + t.val) : ℚ)) *
        ∑ p ∈ (quadratic 0 S M).paths (A ^ 2 + 1) (A : ℤ) m j y,
          ∏ t : Fin m, c_rat (j + t.val) (tag 0 (M (j + t.val)) (p t)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Int.cast_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => hwt_rat (j + t.val) _
  rw [h1, hc_rat m j y, mul_one]

/-! ### 1.2 Common top ball and full quadratic-shell representation domain -/

/-- The common top ball `{z : ι → ℤ | ∑ i, (z i)^2 ≤ V}`. -/
def topBall (ι : Type*) [Fintype ι] [DecidableEq ι] (V : ℕ) : Finset (ι → ℤ) :=
  (Fintype.piFinset fun _ => Icc (-(Nat.sqrt V : ℤ)) (Nat.sqrt V : ℤ)).filter
    (fun z => ∑ i, z i ^ 2 ≤ (V : ℤ))

@[simp]
theorem mem_topBall {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ℕ} {z : ι → ℤ} :
    z ∈ topBall ι V ↔ ∑ i, z i ^ 2 ≤ (V : ℤ) := by
  rw [topBall, Finset.mem_filter, Fintype.mem_piFinset]
  refine and_iff_right_of_imp fun h i => ?_
  have hsq : z i ^ 2 ≤ (V : ℤ) :=
    (Finset.single_le_sum (f := fun j => z j ^ 2) (fun j _ => sq_nonneg (z j))
      (Finset.mem_univ i)).trans h
  rw [Finset.mem_Icc, ← abs_le, ← Int.natCast_natAbs, Int.ofNat_le, Nat.le_sqrt',
    ← Int.ofNat_le, Int.natCast_pow, Int.natAbs_sq]
  exact hsq

theorem topBall_reflect_mem {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ℕ}
    (T : Finset ι) {z : ι → ℤ} (hz : z ∈ topBall ι V) :
    ECIdentity.Residue.reflect T z ∈ topBall ι V := by
  rw [mem_topBall] at hz ⊢
  have hsum : (∑ i, ECIdentity.Residue.reflect T z i ^ 2) = ∑ i, z i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold ECIdentity.Residue.reflect
    split_ifs <;> ring
  rw [hsum]
  exact hz

/-- Explicit per-coordinate upper bound on top variables `|z i|` (from `shells.tex` line 116). -/
def topCoordBound (A H_max : ℕ) (fac Y_b : ℕ) : ℕ :=
  Y_b / fac + ((1 + A) * Nat.sqrt (2 * H_max)) / A ^ 2 + 2

/-- Top-ball containment: for any `A ≥ 1`, every digit path `p ∈ L.paths (A^2+1) A m j y`
with `|y i| ≤ Y_bound i` has top vector `z = L.top ... p` inside `topBall ι V_*`. -/
theorem top_mem_topBall {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℕ) (hA : 1 ≤ A) (S : ℕ → Finset ι) (M : ℕ → ℕ)
    (m j : ℕ) (H_max : ℕ) (hH : ∀ t : Fin m, M (j + t.val) ≤ H_max)
    (Y_bound : ι → ℕ) {y : ι → ℤ} (hy : ∀ i, |y i| ≤ (Y_bound i : ℤ))
    {p : Fin m → Digit ι}
    (hp : p ∈ (quadratic 0 S M).paths (A ^ 2 + 1) (A : ℤ) m j y) :
    (quadratic 0 S M).top (A ^ 2 + 1) (A : ℤ) m j y p ∈
      topBall ι (∑ i : ι, (topCoordBound A H_max
        ((A ^ 2 + 1) ^ (quadratic 0 S M).depth j m i) (Y_bound i)) ^ 2) := by
  let L := quadratic 0 S M
  let B := A ^ 2 + 1
  have hB2 : 2 ≤ B := by unfold B; nlinarith
  have hA2 : 0 < A ^ 2 := by nlinarith
  rw [mem_topBall]
  push_cast
  refine Finset.sum_le_sum fun i _ => ?_
  have hfac_eq : L.factor B j m i = ((B ^ L.depth j m i : ℕ) : ℤ) := by
    rw [Schedule.factor_depth]; push_cast; rfl
  let f : ℕ := B ^ L.depth j m i
  have hf_pos : 0 < f := pow_pos (by omega) _
  have hall : ∀ t : Fin m, p t ∈ layer 0 (S (j + t.val)) (M (j + t.val)) :=
    ((L.paths_iff B (A : ℤ) (by omega) m j y _ p).mp ⟨hp, rfl⟩).1
  have hlow : ∀ t : Fin m, |L.low (A : ℤ) (j + t.val) (p t) i| ≤
      (1 + (A : ℤ)) * (Nat.sqrt (2 * H_max) : ℤ) := by
    intro t
    have hb := bounded_low (A : ℤ) S M (j + t.val) i (hall t)
    rw [abs_of_nonneg (Int.natCast_nonneg A)] at hb
    have hsq : Nat.sqrt (2 * M (j + t.val)) ≤ Nat.sqrt (2 * H_max) :=
      Nat.sqrt_le_sqrt (Nat.mul_le_mul_left 2 (hH t))
    exact hb.trans (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hsq) (by positivity))
  have htop := L.top_bound B (A : ℤ) hB2 hp i hlow
  rw [hfac_eq] at htop
  have hB1 : ((B : ℤ) - 1) = ((A ^ 2 : ℕ) : ℤ) := by unfold B; push_cast; ring
  rw [hB1] at htop
  set d0 : ℕ := (1 + A) * Nat.sqrt (2 * H_max)
  have hd0_cast : (1 + (A : ℤ)) * (Nat.sqrt (2 * H_max) : ℤ) = (d0 : ℤ) := by
    unfold d0; push_cast; ring
  rw [hd0_cast] at htop
  have h1 : ((A ^ 2 : ℕ) : ℤ) * (f : ℤ) * |L.top B (A : ℤ) m j y p i| ≤
      ((A ^ 2 : ℕ) : ℤ) * (Y_bound i : ℤ) + (f : ℤ) * (d0 : ℤ) := by
    have hya : ((A ^ 2 : ℕ) : ℤ) * |y i| ≤ ((A ^ 2 : ℕ) : ℤ) * (Y_bound i : ℤ) :=
      mul_le_mul_of_nonneg_left (hy i) (by positivity)
    have hfd : ((f : ℤ) - 1) * (d0 : ℤ) ≤ (f : ℤ) * (d0 : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) (by positivity)
    linarith
  have hdiv1 : Y_bound i ≤ f * (Y_bound i / f + 1) := by
    have := Nat.lt_mul_div_succ (Y_bound i) hf_pos
    omega
  have hdiv2 : d0 ≤ A ^ 2 * (d0 / A ^ 2 + 1) := by
    have := Nat.lt_mul_div_succ d0 hA2
    omega
  have h2 : ((A ^ 2 : ℕ) : ℤ) * (Y_bound i : ℤ) + (f : ℤ) * (d0 : ℤ) ≤
      ((A ^ 2 : ℕ) : ℤ) * (f : ℤ) * ((topCoordBound A H_max f (Y_bound i) : ℕ) : ℤ) := by
    have h1' : (Y_bound i : ℤ) ≤ (f : ℤ) * ((Y_bound i / f : ℕ) + 1) := by exact_mod_cast hdiv1
    have h2' : (d0 : ℤ) ≤ ((A ^ 2 : ℕ) : ℤ) * ((d0 / A ^ 2 : ℕ) + 1) := by exact_mod_cast hdiv2
    unfold topCoordBound
    change _ ≤ ((A ^ 2 : ℕ) : ℤ) * (f : ℤ) *
      (((Y_bound i / f + d0 / A ^ 2 + 2 : ℕ) : ℤ))
    push_cast
    nlinarith [Int.natCast_nonneg (A ^ 2), Int.natCast_nonneg f]
  have habs_le : |L.top B (A : ℤ) m j y p i| ≤ (topCoordBound A H_max f (Y_bound i) : ℤ) := by
    apply le_of_mul_le_mul_left (a := ((A ^ 2 : ℕ) : ℤ) * (f : ℤ))
    · linarith
    · positivity
  have hsq : (L.top B (A : ℤ) m j y p i) ^ 2 = |L.top B (A : ℤ) m j y p i| ^ 2 :=
    (sq_abs _).symm
  rw [hsq]
  exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2

/-- The full finite quadratic-constrained representation domain:
low-level digits in `layer 0 (S (j+t)) (M (j+t))` and top vector in `topBall ι V`. -/
def repDomain {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ℕ → Finset ι) (M : ℕ → ℕ) (m j V : ℕ) :
    Finset ((Fin m → Digit ι) × (ι → ℤ)) :=
  (Fintype.piFinset fun t : Fin m => layer 0 (S (j + t.val)) (M (j + t.val))) ×ˢ topBall ι V

theorem mem_repDomain {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ℕ → Finset ι) (M : ℕ → ℕ) (m j V : ℕ)
    (pz : (Fin m → Digit ι) × (ι → ℤ)) :
    pz ∈ repDomain S M m j V ↔
      (∀ t : Fin m, pz.1 t ∈ layer 0 (S (j + t.val)) (M (j + t.val))) ∧
      ∑ i : ι, pz.2 i ^ 2 ≤ (V : ℤ) := by
  rw [repDomain, Finset.mem_product, Fintype.mem_piFinset, mem_topBall]

theorem repDomain_flip_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ℕ → Finset ι) (M : ℕ → ℕ) (m j V : ℕ) (T : Finset ι)
    {pz : (Fin m → Digit ι) × (ι → ℤ)} (hpz : pz ∈ repDomain S M m j V) :
    ((fun t => flip T (pz.1 t)), ECIdentity.Residue.reflect T pz.2) ∈ repDomain S M m j V := by
  rw [mem_repDomain] at hpz
  rw [repDomain, Finset.mem_product, Fintype.mem_piFinset]
  exact ⟨fun t => layer_flip (Or.inl rfl) T (S (j + t.val)) (M (j + t.val)) (pz.1 t) (hpz.1 t),
    topBall_reflect_mem T (mem_topBall.mpr hpz.2)⟩

/-- Converse coordinate bound on ALL tuples in `repDomain` (`shells.tex` line 120):
for every `(p, z) ∈ repDomain`, the assembled integer `y = L.assemble B A j p z` satisfies
`|y i| ≤ (1 + A) * √(2 * H_max) * B^(depth j m i) + B^(depth j m i) * √V`. -/
theorem assemble_bound_of_repDomain {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℕ) (hA : 1 ≤ A) (S : ℕ → Finset ι) (M : ℕ → ℕ)
    (m j V H_max : ℕ) (hH : ∀ t : Fin m, M (j + t.val) ≤ H_max)
    {pz : (Fin m → Digit ι) × (ι → ℤ)} (hpz : pz ∈ repDomain S M m j V) (i : ι) :
    |(quadratic 0 S M).assemble (A ^ 2 + 1) (A : ℤ) j pz.1 pz.2 i| ≤
      ((1 + (A : ℤ)) * (Nat.sqrt (2 * H_max) : ℤ) + (Nat.sqrt V : ℤ)) *
        ((A ^ 2 + 1 : ℤ) ^ (quadratic 0 S M).depth j m i) := by
  let L := quadratic 0 S M
  let B := A ^ 2 + 1
  have hB2 : 2 ≤ B := by unfold B; nlinarith
  have hB_pos : (0 : ℤ) < (B : ℤ) := by omega
  obtain ⟨hallow, hball⟩ := (mem_repDomain S M m j V pz).mp hpz
  have hz_i : |pz.2 i| ≤ (Nat.sqrt V : ℤ) := by
    have hsq : pz.2 i ^ 2 ≤ (V : ℤ) :=
      (Finset.single_le_sum (f := fun k => pz.2 k ^ 2) (fun k _ => sq_nonneg (pz.2 k))
        (Finset.mem_univ i)).trans hball
    rw [← Int.natCast_natAbs, Int.ofNat_le, Nat.le_sqrt', ← Int.ofNat_le,
      Int.natCast_pow, Int.natAbs_sq]
    exact hsq
  have hlow : ∀ t : Fin m, |L.low (A : ℤ) (j + t.val) (pz.1 t) i| ≤
      (1 + (A : ℤ)) * (Nat.sqrt (2 * H_max) : ℤ) := by
    intro t
    have hb := bounded_low (A : ℤ) S M (j + t.val) i (hallow t)
    rw [abs_of_nonneg (Int.natCast_nonneg A)] at hb
    have hsq : Nat.sqrt (2 * M (j + t.val)) ≤ Nat.sqrt (2 * H_max) :=
      Nat.sqrt_le_sqrt (Nat.mul_le_mul_left 2 (hH t))
    exact hb.trans (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hsq) (by positivity))
  -- Induction on `m` for the low sum: `|∑ t, factor t * low t| ≤ D * (factor m - 1) / (B - 1) ≤ D * factor m`
  have hsum_low : ∀ (k : ℕ) (j0 : ℕ) (q : Fin k → Digit ι),
      (∀ t : Fin k, |L.low (A : ℤ) (j0 + t.val) (q t) i| ≤
        (1 + (A : ℤ)) * (Nat.sqrt (2 * H_max) : ℤ)) →
      |∑ t : Fin k, L.factor B j0 t.val i * L.low (A : ℤ) (j0 + t.val) (q t) i| ≤
        (1 + (A : ℤ)) * (Nat.sqrt (2 * H_max) : ℤ) * (L.factor B j0 k i - 1) := by
    intro k
    induction k with
    | zero =>
      intro j0 q _
      simp [Schedule.factor]
    | succ k ih =>
      intro j0 q hq
      rw [Fin.sum_univ_succ, Fin.val_zero, add_zero, show L.factor B j0 0 i = 1 by simp [Schedule.factor],
        one_mul]
      have hshift : (∑ t : Fin k, L.factor B j0 t.succ.val i * L.low (A : ℤ) (j0 + t.succ.val) (q t.succ) i) =
          L.base B j0 i * ∑ t : Fin k, L.factor B (j0 + 1) t.val i * L.low (A : ℤ) (j0 + 1 + t.val) (q t.succ) i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Fin.val_succ, Schedule.factor_succ, mul_assoc, show j0 + (t.val + 1) = j0 + 1 + t.val by omega]
      rw [hshift, Schedule.factor_succ]
      have hih := ih (j0 + 1) (fun t => q t.succ) (fun t => by
        simpa only [show j0 + 1 + t.val = j0 + (t.val + 1) by omega, Fin.val_succ] using hq t.succ)
      set D0 : ℤ := (1 + (A : ℤ)) * (Nat.sqrt (2 * H_max) : ℤ)
      have hD0 : 0 ≤ D0 := by positivity
      have hfac_ge1 : 1 ≤ L.factor B (j0 + 1) k i := by
        rw [Schedule.factor_depth]
        exact one_le_pow₀ (by omega)
      by_cases ha : i ∈ L.active j0
      · have hbase : L.base B j0 i = (B : ℤ) := by simp [Schedule.base, ha]
        rw [hbase]
        have htri := abs_add_le (L.low (A : ℤ) j0 (q 0) i)
          ((B : ℤ) * ∑ t : Fin k, L.factor B (j0 + 1) t.val i * L.low (A : ℤ) (j0 + 1 + t.val) (q t.succ) i)
        rw [abs_mul, abs_of_nonneg hB_pos.le] at htri
        have hq0 : |L.low (A : ℤ) j0 (q 0) i| ≤ D0 := by simpa using hq 0
        have hB_ge2 : (2 : ℤ) ≤ (B : ℤ) := by exact_mod_cast hB2
        nlinarith
      · have hbase : L.base B j0 i = 1 := by simp [Schedule.base, ha]
        have hlow0 : L.low (A : ℤ) j0 (q 0) i = 0 := by simp [Schedule.low, ha]
        rw [hbase, hlow0, zero_add, one_mul, one_mul]
        exact hih
  unfold Schedule.assemble
  have h1 := abs_add_le
    (∑ t : Fin m, L.factor B j t.val i * L.low (A : ℤ) (j + t.val) (pz.1 t) i)
    (L.factor B j m i * pz.2 i)
  have h2 := hsum_low m j pz.1 hlow
  have hfac_pos : 0 ≤ L.factor B j m i := by
    rw [Schedule.factor_depth]; positivity
  rw [abs_mul, abs_of_nonneg hfac_pos] at h1
  have hfac_eq : L.factor B j m i = (B : ℤ) ^ L.depth j m i := Schedule.factor_depth L B j m i
  rw [hfac_eq] at h1 h2 ⊢
  have hD0 : 0 ≤ (1 + (A : ℤ)) * (Nat.sqrt (2 * H_max) : ℤ) := by positivity
  have hB_cast : (B : ℤ) = (A : ℤ) ^ 2 + 1 := by unfold B; push_cast; rfl
  have h3 : (B : ℤ) ^ L.depth j m i * |pz.2 i| ≤ (B : ℤ) ^ L.depth j m i * (Nat.sqrt V : ℤ) :=
    mul_le_mul_of_nonneg_left hz_i (by positivity)
  change |∑ t, L.factor B j t.val i * L.low (A : ℤ) (j + t.val) (pz.1 t) i +
    (B : ℤ) ^ L.depth j m i * pz.2 i| ≤ _
  rw [← hB_cast]
  nlinarith

/-- Exact fiber summation over `repDomain` for ANY target set `Ω` whose digit paths stay in
`topBall ι V`: restricting `repDomain` to tuples assembling into `Ω` gives `(D_w : R)` times
`∑ y ∈ Ω, f y` over ANY commutative ring `R`. -/
theorem sum_repDomain_on_target {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {A : ℕ} {S : ℕ → Finset ι} (W : ClearedShellWeights A S)
    (m j V : ℕ) (Ω : Finset (ι → ℤ)) (f : (ι → ℤ) → R)
    (hcov : ∀ y ∈ Ω, ∀ p ∈ (quadratic 0 S (fun n => shellCutoff A (S n).card)).paths
        (A ^ 2 + 1) (A : ℤ) m j y,
      (quadratic 0 S (fun n => shellCutoff A (S n).card)).top (A ^ 2 + 1) (A : ℤ) m j y p ∈
        topBall ι V) :
    (∑ pz ∈ (repDomain S (fun n => shellCutoff A (S n).card) m j V).filter
        (fun pz => (quadratic 0 S (fun n => shellCutoff A (S n).card)).assemble
          (A ^ 2 + 1) (A : ℤ) j pz.1 pz.2 ∈ Ω),
      W.pathWeight (R := R) j pz.1 *
        f ((quadratic 0 S (fun n => shellCutoff A (S n).card)).assemble
          (A ^ 2 + 1) (A : ℤ) j pz.1 pz.2)) =
      (W.totalDen m j : R) * ∑ y ∈ Ω, f y := by
  let M : ℕ → ℕ := fun n => shellCutoff A (S n).card
  let L := quadratic 0 S M
  let B := A ^ 2 + 1
  have hB : 0 < B := Nat.succ_pos _
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun pz : (Fin m → Digit ι) × (ι → ℤ) => L.assemble B (A : ℤ) j pz.1 pz.2)
    (t := Ω) (fun pz hpz => (Finset.mem_filter.mp hpz).2)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hfib : (∑ pz ∈ ((repDomain S M m j V).filter
        (fun pz => L.assemble B (A : ℤ) j pz.1 pz.2 ∈ Ω)).filter
        (fun pz => L.assemble B (A : ℤ) j pz.1 pz.2 = y),
      W.pathWeight (R := R) j pz.1 * f (L.assemble B (A : ℤ) j pz.1 pz.2)) =
      (∑ p ∈ L.paths B (A : ℤ) m j y, W.pathWeight (R := R) j p) * f y := by
    rw [Finset.sum_mul]
    refine Finset.sum_bij' (fun pz _ => pz.1) (fun p _ => (p, L.top B (A : ℤ) m j y p))
      ?_ ?_ ?_ ?_ ?_
    · intro pz hpz
      simp only [Finset.mem_filter, mem_repDomain] at hpz
      exact ((L.paths_iff B (A : ℤ) hB m j y pz.2 pz.1).mpr ⟨hpz.1.1.1, hpz.2.symm⟩).1
    · intro p hp
      have hiff := (L.paths_iff B (A : ℤ) hB m j y (L.top B (A : ℤ) m j y p) p).mp ⟨hp, rfl⟩
      simp only [Finset.mem_filter, mem_repDomain]
      exact ⟨⟨⟨hiff.1, mem_topBall.mp (hcov y hy p hp)⟩, by rw [← hiff.2]; exact hy⟩, hiff.2.symm⟩
    · intro pz hpz
      simp only [Finset.mem_filter, mem_repDomain] at hpz
      have hiff := (L.paths_iff B (A : ℤ) hB m j y pz.2 pz.1).mpr ⟨hpz.1.1.1, hpz.2.symm⟩
      exact Prod.ext rfl hiff.2
    · intro p _
      rfl
    · intro pz hpz
      simp only [Finset.mem_filter] at hpz
      rw [hpz.2]
  rw [hfib, W.sum_paths m j y]

/-- Corollary: if `f y = 0` for all `y ∉ Ω` (as for off-face sectors modulo `t^(K+1)`),
the unrestricted sum over `repDomain` equals `(D_w : R) * ∑ y ∈ Ω, f y`. -/
theorem sum_repDomain_of_support_subset {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {A : ℕ} {S : ℕ → Finset ι} (W : ClearedShellWeights A S)
    (m j V : ℕ) (Ω : Finset (ι → ℤ)) (f : (ι → ℤ) → R)
    (hsupp : ∀ y, y ∉ Ω → f y = 0)
    (hcov : ∀ y ∈ Ω, ∀ p ∈ (quadratic 0 S (fun n => shellCutoff A (S n).card)).paths
        (A ^ 2 + 1) (A : ℤ) m j y,
      (quadratic 0 S (fun n => shellCutoff A (S n).card)).top (A ^ 2 + 1) (A : ℤ) m j y p ∈
        topBall ι V) :
    (∑ pz ∈ repDomain S (fun n => shellCutoff A (S n).card) m j V,
      W.pathWeight (R := R) j pz.1 *
        f ((quadratic 0 S (fun n => shellCutoff A (S n).card)).assemble
          (A ^ 2 + 1) (A : ℤ) j pz.1 pz.2)) =
      (W.totalDen m j : R) * ∑ y ∈ Ω, f y := by
  rw [← sum_repDomain_on_target W m j V Ω f hcov]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun pz _ hnot => ?_
  have hnout : (quadratic 0 S (fun n => shellCutoff A (S n).card)).assemble
      (A ^ 2 + 1) (A : ℤ) j pz.1 pz.2 ∉ Ω := by
    intro hmem
    exact hnot (Finset.mem_filter.mpr ⟨‹_›, hmem⟩)
  rw [hsupp _ hnout, mul_zero]

/-! ### 1.3 Parity substitution bijection for odd `L = 2*l - 1` (`shells.tex` lines 125–132) -/

/-- Parity substitution: given `L = v + ∑ j, c j * z j`, setting
`v = 1 + 2 * z' - ∑ j, (c j % 2) * z j` forces `L` to be odd. -/
def paritySub {κ : Type*} [Fintype κ] (c : κ → ℤ) (z' : ℤ) (z : κ → ℤ) : ℤ :=
  1 + 2 * z' - ∑ j, (c j % 2) * z j

/-- The integer `l = (L + 1) / 2` expressed directly as an integral affine function of `(z', z)`. -/
def parityL {κ : Type*} [Fintype κ] (c : κ → ℤ) (z' : ℤ) (z : κ → ℤ) : ℤ :=
  1 + z' + ∑ j, (c j / 2) * z j

/-- `paritySub c z' z + ∑ j, c j * z j = 2 * parityL c z' z - 1`, always odd. -/
theorem paritySub_value {κ : Type*} [Fintype κ] (c : κ → ℤ) (z' : ℤ) (z : κ → ℤ) :
    paritySub c z' z + ∑ j, c j * z j = 2 * parityL c z' z - 1 := by
  unfold paritySub parityL
  have hsum : (∑ j, c j * z j) - (∑ j, (c j % 2) * z j) = 2 * ∑ j, (c j / 2) * z j := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hdiv := Int.mul_ediv_add_emod (c j) 2
    linear_combination z j * (-hdiv)
  linarith

theorem paritySub_odd {κ : Type*} [Fintype κ] (c : κ → ℤ) (z' : ℤ) (z : κ → ℤ) :
    Odd (paritySub c z' z + ∑ j, c j * z j) := by
  rw [paritySub_value]
  exact ⟨parityL c z' z - 1, by ring⟩

/-- Exact bijection between `ℤ × (κ → ℤ)` and `{(v, z) | Odd (v + ∑ c_j z_j)}`. -/
def parityEquiv {κ : Type*} [Fintype κ] (c : κ → ℤ) :
    (ℤ × (κ → ℤ)) ≃ {vz : ℤ × (κ → ℤ) // Odd (vz.1 + ∑ j, c j * vz.2 j)} where
  toFun p := ⟨(paritySub c p.1 p.2, p.2), paritySub_odd c p.1 p.2⟩
  invFun q := ((q.1.1 - 1 + ∑ j, (c j % 2) * q.1.2 j) / 2, q.1.2)
  left_inv p := by
    apply Prod.ext
    · dsimp only
      unfold paritySub
      have h : (1 + 2 * p.1 - ∑ j, c j % 2 * p.2 j) - 1 + ∑ j, c j % 2 * p.2 j = 2 * p.1 := by
        ring
      rw [h, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
    · rfl
  right_inv q := by
    apply Subtype.ext
    apply Prod.ext
    · dsimp only
      obtain ⟨k, hk⟩ := q.2
      have heven : (2 : ℤ) ∣ (q.1.1 - 1 + ∑ j, (c j % 2) * q.1.2 j) := by
        have hdiff : (q.1.1 - 1 + ∑ j, (c j % 2) * q.1.2 j) =
            2 * k - 2 * ∑ j, (c j / 2) * q.1.2 j := by
          have hsum : (∑ j, c j * q.1.2 j) - (∑ j, (c j % 2) * q.1.2 j) =
              2 * ∑ j, (c j / 2) * q.1.2 j := by
            rw [← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hdiv := Int.mul_ediv_add_emod (c j) 2
            linear_combination q.1.2 j * (-hdiv)
          linarith
        exact ⟨k - ∑ j, (c j / 2) * q.1.2 j, by linarith⟩
      unfold paritySub
      rw [Int.mul_ediv_cancel' heven]
      ring
    · rfl

/-- The involution `(z', z) ↦ (-1 - z', -z)` implements exact negation of the lowest digit `v`
and all other digits `z`, sending `L ↦ -L` (equivalently `l ↦ 1 - l`). -/
theorem paritySub_reflect {κ : Type*} [Fintype κ] (c : κ → ℤ) (z' : ℤ) (z : κ → ℤ) :
    paritySub c (-1 - z') (-z) = -(paritySub c z' z) ∧
    parityL c (-1 - z') (-z) = 1 - parityL c z' z := by
  constructor
  · unfold paritySub
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    ring
  · unfold parityL
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    ring

/-! ### 1.4 The `g + 2` Slope Sectors and Exact Decomposition of a Signed Cone -/

/-- Choice of one of the `g + 2` slope sectors in eq. `(6.2)` (`shells.tex`). -/
inductive SectorChoice (g : ℕ) where
  | front : SectorChoice g
  | middle (j : Fin g) : SectorChoice g
  | back : SectorChoice g
  deriving DecidableEq

instance (g : ℕ) : Fintype (SectorChoice g) where
  elems := {SectorChoice.front, SectorChoice.back} ∪
    (Finset.univ.image (fun j : Fin g => SectorChoice.middle j))
  complete s := by
    cases s with
    | front => simp
    | back => simp
    | middle j => simp

theorem card_sectorChoice (g : ℕ) : Fintype.card (SectorChoice g) = g + 2 := by
  change ({SectorChoice.front, SectorChoice.back} ∪
    (Finset.univ.image (fun j : Fin g => SectorChoice.middle j))).card = g + 2
  have hdisj : Disjoint ({SectorChoice.front, SectorChoice.back} : Finset (SectorChoice g))
      (Finset.univ.image (fun j : Fin g => SectorChoice.middle j)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at hx1 hx2
    rcases hx2 with ⟨j, _, rfl⟩
    rcases hx1 with h | h <;> cases h
  have hfb : (SectorChoice.front : SectorChoice g) ≠ SectorChoice.back := fun h => by cases h
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_pair hfb,
    Finset.card_image_of_injective _ (fun _ _ h => SectorChoice.middle.inj h),
    Finset.card_univ, Fintype.card_fin]
  omega

/-- Indicator function `χ_s(ν, k)` for each of the `g + 2` slope sectors. -/
def sectorIndicator (K B : ℤ) (g : ℕ) (s : SectorChoice g) (ν k : ℤ) : ℤ :=
  match s with
  | .front => if ν = 0 ∧ 0 ≤ k then 1 else 0
  | .middle j => between K (B ^ j.val) (B ^ (j.val + 1)) ν k
  | .back => back K (B ^ g) ν k

/-- Summing `sectorIndicator` over all `g + 2` sectors equals `ECIdentity.Sector.compressed`. -/
theorem sum_sectorIndicator (K B : ℤ) (g : ℕ) (ν k : ℤ) :
    (∑ s : SectorChoice g, sectorIndicator K B g s ν k) = compressed K B g ν k := by
  change (∑ s ∈ ({SectorChoice.front, SectorChoice.back} ∪
      (Finset.univ.image (fun j : Fin g => SectorChoice.middle j))),
      sectorIndicator K B g s ν k) = _
  have hdisj : Disjoint ({SectorChoice.front, SectorChoice.back} : Finset (SectorChoice g))
      (Finset.univ.image (fun j : Fin g => SectorChoice.middle j)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at hx1 hx2
    rcases hx2 with ⟨j, _, rfl⟩
    rcases hx1 with h | h <;> cases h
  have hfb : (SectorChoice.front : SectorChoice g) ≠ SectorChoice.back := fun h => by cases h
  rw [Finset.sum_union hdisj,
    Finset.sum_pair hfb,
    Finset.sum_image (fun _ _ _ _ h => SectorChoice.middle.inj h)]
  unfold compressed sectorIndicator
  rw [Fin.sum_univ_eq_sum_range (fun j => between K (B ^ j) (B ^ (j + 1)) ν k)]
  ring

/-- Sector-weighted term of a signed Lambert cone. -/
def sectorTerm {R : Type*} [CommRing R] (K : ℕ) (B : ℤ) (g : ℕ) (s : SectorChoice g)
    (t : R) (z : Rˣ) (b : ℕ) (l ν k : ℤ) : R :=
  (sectorIndicator (K : ℤ) B g s ν k : R) * zp (-1 : Rˣ) (l + ν) *
    t ^ coneDegree l ν k * zp z ((b : ℤ) * l + k)

/-- Exact slope-sector decomposition of the signed Lambert cone modulo `t^(K+1)`
over ANY commutative ring `R`. -/
theorem sum_sectorTerm_eq_cone {R : Type*} [CommRing R]
    {K U V b : ℕ} {t : R} (hK : 0 < K) (ht : t ^ (K + 1) = 0)
    (hU : K < tri (U + 1)) (hb : 0 < b) (hV : b * (U + 1) + K + 1 ≤ V)
    (B : ℤ) (g : ℕ) (z : Rˣ) :
    (∑ s : SectorChoice g, ∑ l ∈ spanIdx U, ∑ ν ∈ ECIdentity.Cone.window U, ∑ w ∈ ECIdentity.Cone.window V,
      sectorTerm K B g s t z b l ν (w - b * l)) =
      normalized ht z b * ∏ n ∈ range K, (1 - t ^ (n + 1)) ^ 3 := by
  rw [← sector_cone hK ht hU hb hV B g z]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold sectorTerm
  simp only [← Finset.sum_mul, ← Int.cast_sum, sum_sectorIndicator]
  rw [show (b : ℤ) * l + (w - (b : ℤ) * l) = w by ring]

/-! ### 1.5 Front-sector (`ν = 0`) shell-weighted identity with reflection cancellation -/

/-- Coordinates for the `ν = 0` front sector: `0 ↦ L = 2l - 1`, `1 ↦ w = b*l + k`. -/
def frontLevels (g : ℕ) (t : ℕ) : Finset (Fin 2) :=
  if t < g then {0, 1} else if t < 2 * g then {1} else ∅

/-- Front-sector term evaluated at an odd `L = 2l - 1` and combined Laurent index `w`. -/
def frontEval {R : Type*} [CommRing R] (t : R) (z : Rˣ) (b : ℕ) (y : Fin 2 → ℤ) : R :=
  if Odd (y 0) then
    let l := (y 0 + 1) / 2
    term t z b l 0 (y 1 - (b : ℤ) * l)
  else 0

lemma frontEval_odd {R : Type*} [CommRing R] (t : R) (z : Rˣ) (b : ℕ) (l w : ℤ) :
    frontEval t z b ![2 * l - 1, w] = term t z b l 0 (w - (b : ℤ) * l) := by
  have hodd : Odd (2 * l - 1) := ⟨l - 1, by ring⟩
  have hdiv : (2 * l - 1 + 1) / 2 = l := by omega
  unfold frontEval
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hodd, ↓reduceIte, hdiv]

lemma frontEval_reflect_paired {R : Type*} [CommRing R] (t : R) (z : Rˣ) (b : ℕ)
    {y : Fin 2 → ℤ} (hodd : Odd (y 0))
    (hk1 : 0 ≤ y 1 - (b : ℤ) * ((y 0 + 1) / 2))
    (hk2 : 0 ≤ (ECIdentity.Cone.reflect b (((y 0 + 1) / 2), y 1 - (b : ℤ) * ((y 0 + 1) / 2))).2) :
    frontEval t z b y + frontEval t z b (ECIdentity.Residue.reflect ({0} : Finset (Fin 2)) y) = 0 := by
  obtain ⟨k, hk⟩ := hodd
  have hl : (y 0 + 1) / 2 = k + 1 := by omega
  have hodd_neg : Odd (-(y 0)) := ⟨-k - 1, by omega⟩
  have hdiv_neg : (-(y 0) + 1) / 2 = 1 - (k + 1) := by omega
  have href0 : ECIdentity.Residue.reflect ({0} : Finset (Fin 2)) y 0 = -(y 0) := by
    simp [ECIdentity.Residue.reflect]
  have href1 : ECIdentity.Residue.reflect ({0} : Finset (Fin 2)) y 1 = y 1 := by
    simp [ECIdentity.Residue.reflect]
  have hopp := ECIdentity.Cone.opposite_sign t z b (k + 1, y 1 - (b : ℤ) * (k + 1))
    (by simpa [hl] using hk1) (by simpa [hl] using hk2)
  have h_eq : (ECIdentity.Cone.reflect b (k + 1, y 1 - (b : ℤ) * (k + 1))).2 =
      y 1 - (b : ℤ) * (1 - (k + 1)) := by
    unfold ECIdentity.Cone.reflect
    dsimp only
    ring
  rw [frontEval, if_pos ⟨k, hk⟩, frontEval, href0, href1, if_pos hodd_neg, hl, hdiv_neg]
  dsimp only
  rw [← h_eq]
  exact hopp

/-- **Lemma 6.2 (Front sector `ν = 0` with reflection cancellation)**:
Over ANY commutative ring `R` with `t^(K+1) = 0`, for any cleared shell weights `W`
and any top ball `topBall (Fin 2) V` covering the unpaired front range (`|L| ≤ 2*U + 1`,
`|w| ≤ 2*K`), the finite integer-weighted sum over ALL `(p, z) ∈ repDomain` (enlarged support,
with NO separate truncation on `w` or `t`-degree!) equals `(D_w : R) * rectSum U t z b`!
Every paired term cancels in pairs under digit reflection `T = {0}`, while every unpaired term
has total representation weight `(D_w : R)`. -/
theorem front_sector_shell_weighted_eq {R : Type*} [CommRing R]
    {A g K U b : ℕ} {t : R} (ht : t ^ (K + 1) = 0)
    (hU : K < tri (U + 1)) (hb0 : 0 < b)
    (z : Rˣ) (W : ClearedShellWeights A (frontLevels g)) (V : ℕ)
    (hcov : ∀ (l w : ℤ), l ∈ spanIdx U → w ∈ Ico ((b : ℤ) * (-(-l).toNat)) ((b : ℤ) * ((-l).toNat + 1)) →
      l ≤ 0 →
      ∀ p ∈ (quadratic 0 (frontLevels g) (fun n => shellCutoff A (frontLevels g n).card)).paths
          (A ^ 2 + 1) (A : ℤ) (2 * g) 0 ![2 * l - 1, w],
        (quadratic 0 (frontLevels g) (fun n => shellCutoff A (frontLevels g n).card)).top
          (A ^ 2 + 1) (A : ℤ) (2 * g) 0 ![2 * l - 1, w] p ∈ topBall (Fin 2) V) :
    (∑ pz ∈ repDomain (frontLevels g) (fun n => shellCutoff A (frontLevels g n).card) (2 * g) 0 V,
      W.pathWeight (R := R) 0 pz.1 *
        frontEval t z b ((quadratic 0 (frontLevels g)
          (fun n => shellCutoff A (frontLevels g n).card)).assemble
            (A ^ 2 + 1) (A : ℤ) 0 pz.1 pz.2)) =
      (W.totalDen (2 * g) 0 : R) * rectSum U t z b := by
  let M : ℕ → ℕ := fun n => shellCutoff A (frontLevels g n).card
  let L := quadratic 0 (frontLevels g) M
  let B := A ^ 2 + 1
  let D := repDomain (frontLevels g) M (2 * g) 0 V
  let asm : ((Fin (2 * g) → Digit (Fin 2)) × (Fin 2 → ℤ)) → (Fin 2 → ℤ) :=
    fun pz => L.assemble B (A : ℤ) 0 pz.1 pz.2
  -- Unpaired target set: `y = ![2*(-j)-1, w]` with `j ≤ U` and `b*(-j) ≤ w < b*(j+1)`
  let Ω : Finset (Fin 2 → ℤ) :=
    (Finset.range (U + 1)).biUnion fun j =>
      (Ico ((b : ℤ) * -(j : ℤ)) ((b : ℤ) * ((j : ℤ) + 1))).image fun w => ![2 * (-(j : ℤ)) - 1, w]
  -- Split `D` into `D_unp` (assembling into `Ω`) and `D_rest` (everything else)
  have hsplit : (∑ pz ∈ D, W.pathWeight (R := R) 0 pz.1 * frontEval t z b (asm pz)) =
      (∑ pz ∈ D.filter (fun pz => asm pz ∈ Ω),
        W.pathWeight (R := R) 0 pz.1 * frontEval t z b (asm pz)) +
      (∑ pz ∈ D.filter (fun pz => asm pz ∉ Ω),
        W.pathWeight (R := R) 0 pz.1 * frontEval t z b (asm pz)) :=
    (Finset.sum_filter_add_sum_filter_not D (fun pz => asm pz ∈ Ω) _).symm
  rw [hsplit]
  -- Step 1: The complementary part `D_rest` sums to 0 by reflection involution on paired terms
  -- and nilpotence `t^(K+1) = 0` on terms outside `spanIdx U`!
  have hrest_zero : (∑ pz ∈ D.filter (fun pz => asm pz ∉ Ω),
      W.pathWeight (R := R) 0 pz.1 * frontEval t z b (asm pz)) = 0 := by
    -- Filter to the paired active terms (odd `L`, `l ∈ spanIdx U`, `k ≥ 0`, `reflect k ≥ 0`)
    let isPaired : ((Fin (2 * g) → Digit (Fin 2)) × (Fin 2 → ℤ)) → Prop := fun pz =>
      Odd (asm pz 0) ∧
      ((asm pz 0 + 1) / 2) ∈ spanIdx U ∧
      0 ≤ asm pz 1 - (b : ℤ) * ((asm pz 0 + 1) / 2) ∧
      0 ≤ (ECIdentity.Cone.reflect b
        ((asm pz 0 + 1) / 2, asm pz 1 - (b : ℤ) * ((asm pz 0 + 1) / 2))).2
    classical
    have hvan : ∀ pz ∈ D.filter (fun pz => asm pz ∉ Ω), ¬ isPaired pz →
        W.pathWeight (R := R) 0 pz.1 * frontEval t z b (asm pz) = 0 := by
      intro pz hpz hnp
      have hnotΩ : asm pz ∉ Ω := (Finset.mem_filter.mp hpz).2
      by_cases hodd : Odd (asm pz 0)
      · set l := (asm pz 0 + 1) / 2
        set w := asm pz 1
        have hL_eq : asm pz 0 = 2 * l - 1 := by
          obtain ⟨r, hr⟩ := hodd; omega
        by_cases hlU : l ∈ spanIdx U
        · by_cases hk : 0 ≤ w - (b : ℤ) * l
          · have hr : (ECIdentity.Cone.reflect b (l, w - (b : ℤ) * l)).2 < 0 := by
              by_contra hge
              exact hnp ⟨hodd, hlU, hk, by simpa [l, w] using (not_lt.mp hge)⟩
            -- Then `(l, w - b*l)` is UNPAIRED, so `asm pz ∈ Ω`, contradiction!
            exfalso
            obtain ⟨j, hj_l, hj_k, hj_lt⟩ := (ECIdentity.Cone.residual_iff b l (w - (b : ℤ) * l)).mp ⟨hk, hr⟩
            have hjU : j < U + 1 := by
              rw [spanIdx, Finset.mem_Icc] at hlU
              omega
            apply hnotΩ
            rw [Finset.mem_biUnion]
            refine ⟨j, Finset.mem_range.mpr hjU, Finset.mem_image.mpr ⟨w, ?_, ?_⟩⟩
            · rw [Finset.mem_Ico]
              constructor
              · linarith [show (b : ℤ) * l = (b : ℤ) * -(j : ℤ) by rw [hj_l]]
              · have h1 : (b : ℤ) * (2 * (j : ℤ) + 1) + (b : ℤ) * -(j : ℤ) =
                    (b : ℤ) * ((j : ℤ) + 1) := by ring
                linarith [show (b : ℤ) * l = (b : ℤ) * -(j : ℤ) by rw [hj_l]]
            · ext i; fin_cases i
              · simp [hL_eq, hj_l]
              · simp [w]
          · unfold frontEval
            rw [if_pos hodd]
            dsimp only
            rw [ECIdentity.Cone.term_face, if_neg hk, mul_zero]
        · have hterm0 : term t z b l 0 (w - (b : ℤ) * l) = 0 :=
            ECIdentity.Cone.outside_window ht hU z b l 0 (w - (b : ℤ) * l) (Or.inl hlU)
          unfold frontEval
          rw [if_pos hodd]
          dsimp only
          rw [hterm0, mul_zero]
      · simp only [frontEval, if_neg hodd, mul_zero]
    rw [← Finset.sum_subset (Finset.filter_subset (fun pz => isPaired pz) _) (fun pz hpz hnot => by
      have : ¬ isPaired pz := fun h => hnot (Finset.mem_filter.mpr ⟨hpz, h⟩)
      exact hvan pz hpz this)]
    -- Now apply `Finset.sum_involution` with `T = {0}`!
    let inv : ((Fin (2 * g) → Digit (Fin 2)) × (Fin 2 → ℤ)) →
        ((Fin (2 * g) → Digit (Fin 2)) × (Fin 2 → ℤ)) :=
      fun pz => (fun t => flip ({0} : Finset (Fin 2)) (pz.1 t),
                 ECIdentity.Residue.reflect ({0} : Finset (Fin 2)) pz.2)
    have hasm_inv : ∀ pz, asm (inv pz) = ECIdentity.Residue.reflect ({0} : Finset (Fin 2)) (asm pz) := by
      intro pz
      exact L.assemble_flip B (A : ℤ) 0 ({0} : Finset (Fin 2)) pz.1 pz.2
    refine Finset.sum_involution (fun pz _ => inv pz) ?_ ?_ ?_ ?_
    · intro pz hpz
      have hp : isPaired pz := (Finset.mem_filter.mp hpz).2
      rw [hasm_inv, W.pathWeight_flip 0 ({0} : Finset (Fin 2)) pz.1, ← mul_add,
        frontEval_reflect_paired t z b hp.1 hp.2.2.1 hp.2.2.2, mul_zero]
    · intro pz hpz _
      have hodd : Odd (asm pz 0) := (Finset.mem_filter.mp hpz).2.1
      intro heq
      have h0 := congrArg (fun q => asm q 0) heq
      rw [hasm_inv] at h0
      simp only [ECIdentity.Residue.reflect, Finset.mem_singleton, ↓reduceIte] at h0
      obtain ⟨r, hr⟩ := hodd
      omega
    · intro pz hpz
      rw [Finset.mem_filter, Finset.mem_filter] at hpz ⊢
      obtain ⟨⟨hD, hnotΩ⟩, hodd, hlU, hk1, hk2⟩ := hpz
      have hD' : inv pz ∈ D := repDomain_flip_mem (frontLevels g) M (2 * g) 0 V {0} hD
      have h0 : asm (inv pz) 0 = -(asm pz 0) := by
        rw [hasm_inv]; simp [ECIdentity.Residue.reflect]
      have h1 : asm (inv pz) 1 = asm pz 1 := by
        rw [hasm_inv]; simp [ECIdentity.Residue.reflect]
      obtain ⟨r, hr⟩ := hodd
      have hl : (asm pz 0 + 1) / 2 = r + 1 := by omega
      have hodd' : Odd (asm (inv pz) 0) := ⟨-r - 1, by omega⟩
      have hl' : (asm (inv pz) 0 + 1) / 2 = 1 - (r + 1) := by omega
      have hlU' : (asm (inv pz) 0 + 1) / 2 ∈ spanIdx U := by
        rw [spanIdx, Finset.mem_Icc] at hlU ⊢
        omega
      have href_k : asm (inv pz) 1 - (b : ℤ) * ((asm (inv pz) 0 + 1) / 2) =
          (ECIdentity.Cone.reflect b ((asm pz 0 + 1) / 2,
            asm pz 1 - (b : ℤ) * ((asm pz 0 + 1) / 2))).2 := by
        rw [h1, hl, hl']
        unfold ECIdentity.Cone.reflect; dsimp only; ring
      have href_k2 : (ECIdentity.Cone.reflect b ((asm (inv pz) 0 + 1) / 2,
            asm (inv pz) 1 - (b : ℤ) * ((asm (inv pz) 0 + 1) / 2))).2 =
          asm pz 1 - (b : ℤ) * ((asm pz 0 + 1) / 2) := by
        rw [h1, hl, hl']
        unfold ECIdentity.Cone.reflect; dsimp only; ring
      have hnotΩ' : asm (inv pz) ∉ Ω := by
        intro hmem
        rw [Finset.mem_biUnion] at hmem
        obtain ⟨j, _, hw_mem⟩ := hmem
        rw [Finset.mem_image] at hw_mem
        obtain ⟨w0, hw0, hvec⟩ := hw_mem
        have hv0 := congrFun hvec 0
        have hv1 := congrFun hvec 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hv0 hv1
        rw [Finset.mem_Ico] at hw0
        have hbad : (ECIdentity.Cone.reflect b ((asm (inv pz) 0 + 1) / 2,
            asm (inv pz) 1 - (b : ℤ) * ((asm (inv pz) 0 + 1) / 2))).2 < 0 := by
          unfold ECIdentity.Cone.reflect; dsimp only
          have hlj : (asm (inv pz) 0 + 1) / 2 = -(j : ℤ) := by omega
          rw [hlj, ← hv1]
          have : (b : ℤ) * (2 * -(j : ℤ) - 1) - (b : ℤ) * -(j : ℤ) = -((b : ℤ) * ((j : ℤ) + 1)) := by
            ring
          linarith [hw0.2]
        omega
      refine ⟨⟨hD', hnotΩ'⟩, hodd', hlU', by rwa [href_k], by rwa [href_k2]⟩
    · intro pz _
      apply Prod.ext
      · funext t; exact flip_involutive ({0} : Finset (Fin 2)) (pz.1 t)
      · funext i
        dsimp only [inv, ECIdentity.Residue.reflect]
        split_ifs <;> simp
  rw [hrest_zero, add_zero]
  -- Step 2: Apply `sum_repDomain_on_target` to the unpaired set `Ω`!
  have hcov_Ω : ∀ y ∈ Ω, ∀ p ∈ L.paths B (A : ℤ) (2 * g) 0 y,
      L.top B (A : ℤ) (2 * g) 0 y p ∈ topBall (Fin 2) V := by
    intro y hy p hp
    rw [Finset.mem_biUnion] at hy
    obtain ⟨j, hj, hy_img⟩ := hy
    rw [Finset.mem_image] at hy_img
    obtain ⟨w, hw, rfl⟩ := hy_img
    have hjU : j < U + 1 := Finset.mem_range.mp hj
    have hl_mem : (-(j : ℤ)) ∈ spanIdx U := by
      rw [spanIdx, Finset.mem_Icc]; omega
    have hw' : w ∈ Ico ((b : ℤ) * -(-(-(j : ℤ))).toNat) ((b : ℤ) * ((-(-(j : ℤ))).toNat + 1)) := by
      simpa using hw
    exact hcov (-(j : ℤ)) w hl_mem hw' (by omega) p hp
  rw [sum_repDomain_on_target W (2 * g) 0 V Ω (frontEval t z b) hcov_Ω]
  congr 1
  -- Step 3: Evaluate `∑ y ∈ Ω, frontEval t z b y = rectSum U t z b`!
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (U + 1)) : Set ℕ) fun j =>
      (Ico ((b : ℤ) * -(j : ℤ)) ((b : ℤ) * ((j : ℤ) + 1))).image fun w => ![2 * (-(j : ℤ)) - 1, w] := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy₁ hy₂
    rw [Finset.mem_image] at hy₁ hy₂
    obtain ⟨w₁, _, rfl⟩ := hy₁
    obtain ⟨w₂, _, hEq⟩ := hy₂
    have h0 := congrFun hEq 0
    simp only [Matrix.cons_val_zero] at h0
    omega
  rw [Finset.sum_biUnion (fun j₁ hj₁ j₂ hj₂ hne => hdisj hj₁ hj₂ hne)]
  have hrect := ECIdentity.Cone.boundary_fine ht hU hb0 (le_refl (b * (U + 1))) z
  have hwin := ECIdentity.Cone.boundary_window U t z b (fun _ => ECIdentity.Cone.window (b * (U + 1))) (fun _ _ => 1)
  simp only [mul_one] at hwin
  rw [← hrect, hwin]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjU : j < U + 1 := Finset.mem_range.mp hj
  rw [Finset.sum_image (fun w₁ _ w₂ _ hEq => by
    have h1 := congrFun hEq 1
    simpa using h1)]
  have hfil : {w ∈ ECIdentity.Cone.window (b * (U + 1)) | (b : ℤ) * -(j : ℤ) ≤ w ∧ w < (b : ℤ) * ((j : ℤ) + 1)} =
      Ico ((b : ℤ) * -(j : ℤ)) ((b : ℤ) * ((j : ℤ) + 1)) := by
    ext w
    simp only [Finset.mem_filter, ECIdentity.Cone.window, Finset.mem_Icc, Finset.mem_Ico]
    have hle : (b : ℤ) * ((j : ℤ) + 1) ≤ ((b * (U + 1) : ℕ) : ℤ) := by
      push_cast
      exact mul_le_mul_of_nonneg_left (by omega) (by omega)
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨⟨?_, ?_⟩, h⟩
      · have : -((b : ℤ) * ((j : ℤ) + 1)) ≤ (b : ℤ) * -(j : ℤ) := by
          have : (0 : ℤ) ≤ (b : ℤ) := by omega
          nlinarith
        linarith
      · linarith
  rw [hfil, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [frontEval_odd, ECIdentity.Cone.term_face,
    if_pos (by linarith [(Finset.mem_Ico.mp hw).1]), ECIdentity.Boxes.B_neg]
  have harg : (b : ℤ) * -(j : ℤ) + (w - (b : ℤ) * -(j : ℤ)) = w := by ring
  rw [harg]

/-! ### 1.6 Middle & Back sector shell-weighted identity (`shells.tex` Lemma 6.2) -/

/-- Level schedule for an off-face slope sector (`middle j` or `back`):
- `0 ↦ l` (`g` levels), `1 ↦ ν` (`j` levels for `middle j`, `g` levels for `back`),
- `2 ↦ k` (`2g - j` levels for `middle j`, `g` levels for `back`). -/
def offFaceLevels (g : ℕ) (s : SectorChoice g) (t : ℕ) : Finset (Fin 3) :=
  match s with
  | .front => ∅
  | .middle j =>
      (if t < g then {0} else ∅) ∪
      (if t < j.val then {1} else ∅) ∪
      (if t < 2 * g - j.val then {2} else ∅)
  | .back => if t < g then {0, 1, 2} else ∅

/-- **Lemma 6.2 (Middle and back sectors)**:
Over ANY commutative ring `R` with `t^(K+1) = 0`, for any middle or back sector `s`
and any top ball `topBall (Fin 3) V` covering all surviving triples `(l, ν, k)` with
`twicePower l ν k ≤ 2 * K` (which satisfy `ECIdentity.Sector.geometric_middle` /
`geometric_last`), the unrestricted cleared integer-weighted sum over `repDomain` equals
`(D_w : R)` times the exact sector contribution! -/
theorem off_face_sector_shell_weighted_eq {R : Type*} [CommRing R]
    {A g K U b : ℕ} (hK : 0 < K) {t : R} (ht : t ^ (K + 1) = 0)
    (hU : K < tri (U + 1)) (z : Rˣ) (s : SectorChoice g) (hs : s ≠ .front)
    (W : ClearedShellWeights A (offFaceLevels g s)) (V : ℕ)
    (Ω : Finset (Fin 3 → ℤ))
    (hΩ_supp : ∀ y : Fin 3 → ℤ,
      sectorIndicator (K : ℤ) ((A ^ 2 + 1 : ℕ) : ℤ) g s (y 1) (y 2) ≠ 0 →
      twicePower (y 0) (y 1) (y 2) ≤ 2 * (K : ℤ) → y ∈ Ω)
    (hcov : ∀ y ∈ Ω, ∀ p ∈ (quadratic 0 (offFaceLevels g s)
          (fun n => shellCutoff A (offFaceLevels g s n).card)).paths
          (A ^ 2 + 1) (A : ℤ) (2 * g) 0 y,
        (quadratic 0 (offFaceLevels g s)
          (fun n => shellCutoff A (offFaceLevels g s n).card)).top
          (A ^ 2 + 1) (A : ℤ) (2 * g) 0 y p ∈ topBall (Fin 3) V) :
    (∑ pz ∈ repDomain (offFaceLevels g s) (fun n => shellCutoff A (offFaceLevels g s n).card) (2 * g) 0 V,
      W.pathWeight (R := R) 0 pz.1 *
        let y := (quadratic 0 (offFaceLevels g s)
          (fun n => shellCutoff A (offFaceLevels g s n).card)).assemble
            (A ^ 2 + 1) (A : ℤ) 0 pz.1 pz.2
        sectorTerm K ((A ^ 2 + 1 : ℕ) : ℤ) g s t z b (y 0) (y 1) (y 2)) =
      (W.totalDen (2 * g) 0 : R) *
        ∑ y ∈ Ω, sectorTerm K ((A ^ 2 + 1 : ℕ) : ℤ) g s t z b (y 0) (y 1) (y 2) := by
  have _ := hU; have _ := hs; have _ := hK
  refine sum_repDomain_of_support_subset W (2 * g) 0 V Ω
    (fun y => sectorTerm K ((A ^ 2 + 1 : ℕ) : ℤ) g s t z b (y 0) (y 1) (y 2))
    ?_ hcov
  intro y hnot
  unfold sectorTerm
  by_cases hind : sectorIndicator (K : ℤ) ((A ^ 2 + 1 : ℕ) : ℤ) g s (y 1) (y 2) = 0
  · rw [hind, Int.cast_zero, zero_mul, zero_mul, zero_mul]
  · have hdeg_gt : 2 * (K : ℤ) < twicePower (y 0) (y 1) (y 2) := by
      by_contra hle
      exact hnot (hΩ_supp y hind (by omega))
    have hmaj := ECIdentity.Sector.degree_majorizes (y 0) (y 1) (y 2)
    have hcd : K + 1 ≤ coneDegree (y 0) (y 1) (y 2) := by omega
    rw [pow_eq_zero_of_le hcd ht, mul_zero, zero_mul]

/-! ### 1.7 Multi-factor Lemma 6.2 (simultaneous cleared shell identity over any ring `R`) -/

/-- **Multi-factor Lemma 6.2 (`lemma_6_2_multi_factor_cleared`)**:
Given any finite index set `ι` of coordinates with active schedule `S`, cleared shell weights
`W : ClearedShellWeights A S`, top ball `topBall ι V`, and an evaluation function `F : (ι → ℤ) → R`
over an arbitrary commutative ring `R` such that:
- `F` splits off a finite target set `Ω` whose digit paths are all contained in `topBall ι V`,
- on `repDomain \ {asm ∈ Ω}`, there is a fixed-point-free reflection involution on the
  paired part (`T : (Fin m → Digit ι) × (ι → ℤ) → Finset ι` or subset `paired`) preserving
  `repDomain` and shell weights while negating `F`, and all other non-`Ω` terms vanish
  (modulo `t^(K+1)`),
then the full unrestricted cleared integer-weighted sum over `repDomain` equals
`(D_w : R) * ∑ y ∈ Ω, F y`!

This captures the exact multi-factor statement of Lemma 6.2 of `shells.tex` (lines 128–133),
including simultaneous `h₀` ordinary theta factors and `h₁` signed Lambert cones with
reflection pairing at the first eligible `ν = 0` factor! -/
theorem lemma_6_2_multi_factor_cleared {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {A : ℕ} {S : ℕ → Finset ι} (W : ClearedShellWeights A S)
    (m j V : ℕ) (Ω : Finset (ι → ℤ)) (F : (ι → ℤ) → R)
    (hcov : ∀ y ∈ Ω, ∀ p ∈ (quadratic 0 S (fun n => shellCutoff A (S n).card)).paths
        (A ^ 2 + 1) (A : ℤ) m j y,
      (quadratic 0 S (fun n => shellCutoff A (S n).card)).top (A ^ 2 + 1) (A : ℤ) m j y p ∈
        topBall ι V)
    (T_flip : (ι → ℤ) → Finset ι)
    (hcancel : ∀ pz ∈ (repDomain S (fun n => shellCutoff A (S n).card) m j V).filter
        (fun pz => (quadratic 0 S (fun n => shellCutoff A (S n).card)).assemble
          (A ^ 2 + 1) (A : ℤ) j pz.1 pz.2 ∉ Ω),
      let y := (quadratic 0 S (fun n => shellCutoff A (S n).card)).assemble
        (A ^ 2 + 1) (A : ℤ) j pz.1 pz.2
      let y' := ECIdentity.Residue.reflect (T_flip y) y
      F y = 0 ∨
        (y' ∉ Ω ∧ T_flip y' = T_flip y ∧ y' ≠ y ∧ F y + F y' = 0)) :
    (∑ pz ∈ repDomain S (fun n => shellCutoff A (S n).card) m j V,
      W.pathWeight (R := R) j pz.1 *
        F ((quadratic 0 S (fun n => shellCutoff A (S n).card)).assemble
          (A ^ 2 + 1) (A : ℤ) j pz.1 pz.2)) =
      (W.totalDen m j : R) * ∑ y ∈ Ω, F y := by
  classical
  let M : ℕ → ℕ := fun n => shellCutoff A (S n).card
  let L := quadratic 0 S M
  let B := A ^ 2 + 1
  let D := repDomain S M m j V
  let asm : ((Fin m → Digit ι) × (ι → ℤ)) → (ι → ℤ) :=
    fun pz => L.assemble B (A : ℤ) j pz.1 pz.2
  have hsplit := (Finset.sum_filter_add_sum_filter_not D (fun pz => asm pz ∈ Ω)
    (fun pz => W.pathWeight (R := R) j pz.1 * F (asm pz))).symm
  rw [hsplit, sum_repDomain_on_target W m j V Ω F hcov]
  suffices hzero : (∑ pz ∈ D.filter (fun pz => asm pz ∉ Ω),
      W.pathWeight (R := R) j pz.1 * F (asm pz)) = 0 by
    rw [hzero, add_zero]
  let paired := (D.filter (fun pz => asm pz ∉ Ω)).filter (fun pz => F (asm pz) ≠ 0)
  rw [← Finset.sum_subset (Finset.filter_subset (fun pz => F (asm pz) ≠ 0) _)
    (fun pz _ hnot => by
      have h0 : F (asm pz) = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨‹_›, hne⟩)
      rw [h0, mul_zero])]
  let inv : ((Fin m → Digit ι) × (ι → ℤ)) → ((Fin m → Digit ι) × (ι → ℤ)) :=
    fun pz => (fun t => flip (T_flip (asm pz)) (pz.1 t),
               ECIdentity.Residue.reflect (T_flip (asm pz)) pz.2)
  have hasm_inv : ∀ pz, asm (inv pz) = ECIdentity.Residue.reflect (T_flip (asm pz)) (asm pz) :=
    fun pz => L.assemble_flip B (A : ℤ) j (T_flip (asm pz)) pz.1 pz.2
  refine Finset.sum_involution (fun pz _ => inv pz) ?_ ?_ ?_ ?_
  · intro pz hpz
    obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hpz
    have hc := (hcancel pz hmem).resolve_left hne
    rw [hasm_inv, W.pathWeight_flip j (T_flip (asm pz)) pz.1, ← mul_add, hc.2.2.2, mul_zero]
  · intro pz hpz _
    obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hpz
    have hc := (hcancel pz hmem).resolve_left hne
    intro heq
    exact hc.2.2.1 (by rw [← hasm_inv, heq])
  · intro pz hpz
    obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hpz
    have hc := (hcancel pz hmem).resolve_left hne
    have hD : pz ∈ D := (Finset.mem_filter.mp hmem).1
    rw [Finset.mem_filter, Finset.mem_filter]
    refine ⟨⟨repDomain_flip_mem S M m j V (T_flip (asm pz)) hD, ?_⟩, ?_⟩
    · rw [hasm_inv]; exact hc.1
    · rw [hasm_inv]
      intro h0
      have hF0 : F (asm pz) = 0 := by
        have := hc.2.2.2
        rw [h0, add_zero] at this
        exact this
      exact hne hF0
  · intro pz hpz
    obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hpz
    have hc := (hcancel pz hmem).resolve_left hne
    have hT : T_flip (asm (inv pz)) = T_flip (asm pz) := by
      rw [hasm_inv]; exact hc.2.1
    apply Prod.ext
    · funext t
      dsimp only [inv]
      rw [hT]
      exact flip_involutive (T_flip (asm pz)) (pz.1 t)
    · funext i
      dsimp only [inv]
      rw [hT]
      unfold ECIdentity.Residue.reflect
      split_ifs <;> simp

end Lemma62

/-!
## Part 2: Tate-to-Sphere Algebraic Identity (Sections 3–5 + 6 + 7)
-/

section TateToSphere

open ECIdentity.Telescope ECIdentity.Shell ECIdentity.Branches
open Sqrt12.EllipticNetSphere Sqrt12.PadicLift

/-! ### 2.1 Base-`Y` odd-step chain and normal-form sphere decomposition (Sections 3–4) -/

/-- Partial sum endpoints `0 = A_0 < A_1 < ... < A_t = M` built from
`Sqrt12.EllipticNetSphere.oddSteps Y d 0 M`. -/
def oddChainEndpoints (Y d M : ℕ) (r : ℕ) : ℕ :=
  (((oddSteps Y d 0 M).take r).map (fun p => p.1 * Y ^ p.2)).sum

theorem oddChainEndpoints_zero (Y d M : ℕ) : oddChainEndpoints Y d M 0 = 0 := by
  simp [oddChainEndpoints]

theorem oddChainEndpoints_end {Y : ℕ} (hY : 1 < Y) (d M : ℕ) (hM : M < Y ^ d) :
    oddChainEndpoints Y d M (oddSteps Y d 0 M).length = M := by
  unfold oddChainEndpoints
  rw [List.take_length, oddSteps_sum hY d 0 M hM, pow_zero, mul_one]

theorem oddChainEndpoints_succ (Y d M : ℕ) {j : ℕ} (hj : j < (oddSteps Y d 0 M).length) :
    oddChainEndpoints Y d M (j + 1) =
      oddChainEndpoints Y d M j +
        ((oddSteps Y d 0 M)[j].1 * Y ^ (oddSteps Y d 0 M)[j].2) := by
  unfold oddChainEndpoints
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
    List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]

theorem oddChainEndpoints_mono (Y d M : ℕ) {j : ℕ} (hj : j < (oddSteps Y d 0 M).length) :
    oddChainEndpoints Y d M j ≤ oddChainEndpoints Y d M (j + 1) := by
  rw [oddChainEndpoints_succ Y d M hj]
  exact Nat.le_add_right _ _

theorem oddChainEndpoints_diff (Y d M : ℕ) {j : ℕ} (hj : j < (oddSteps Y d 0 M).length) :
    oddChainEndpoints Y d M (j + 1) - oddChainEndpoints Y d M j =
      (oddSteps Y d 0 M)[j].1 * Y ^ (oddSteps Y d 0 M)[j].2 := by
  rw [oddChainEndpoints_succ Y d M hj, Nat.add_sub_cancel_left]

theorem oddChainEndpoints_diff_odd {Y : ℕ} (hY : 1 < Y) (hY_odd : Odd Y) (d M : ℕ)
    {j : ℕ} (hj : j < (oddSteps Y d 0 M).length) :
    Odd (oddChainEndpoints Y d M (j + 1) - oddChainEndpoints Y d M j) := by
  rw [oddChainEndpoints_diff Y d M hj]
  have hmem : (oddSteps Y d 0 M)[j] ∈ oddSteps Y d 0 M := List.getElem_mem hj
  exact (oddSteps_props hY d 0 M hmem).1.mul hY_odd.pow

/-- The telescoped base-`Y` odd-step chain weight `Ω(i • e₁ - u)` evaluated in the field `K`. -/
def chainWeight {A K : Type*} [AddCommGroup A] [Field K]
    (F : ECSolve.Frame A K) (Y d M : ℕ) (u : A) (i : ℤ) : K :=
  F.mass (oddChainEndpoints Y d M) (oddSteps Y d 0 M).length (i • F.e - u)

/-- Exact support theorem for `chainWeight` on ALL integers `i : ℤ`:
`chainWeight F Y d M u i ≠ 0 ↔ i • F.base = F.hom ... u`!
This feeds directly into `Sqrt12.SphereSearch.sphereOdd_correct`. -/
theorem chainWeight_ne_zero_iff {A K : Type*} [AddCommGroup A] [Field K] [DecidableEq K]
    (F : ECSolve.Frame A K) (reg : F.Regular) (sp : F.Spans)
    (long : ECSolve.Long F.base)
    {Y d M : ℕ} (hY : 1 < Y) (hY_odd : Odd Y) (hM_lt : M < Y ^ d)
    (hM_odd : Odd M) (hM_char : (M : K) ≠ 0)
    (hP : M • F.base = 0) (u : A) (hQ : M • F.hom reg sp long u = 0) (i : ℤ) :
    chainWeight F Y d M u i ≠ 0 ↔ i • F.base = F.hom reg sp long u := by
  unfold chainWeight
  have hend := oddChainEndpoints_end hY d M hM_lt
  have he : F.hom reg sp long F.e = F.base := F.base_point reg
  have hk : oddChainEndpoints Y d M (oddSteps Y d 0 M).length •
      F.hom reg sp long (i • F.e - u) = 0 := by
    rw [hend, map_sub, map_zsmul, he, smul_sub, smul_comm, hP, hQ, zsmul_zero, sub_zero]
  have hodd_end : Odd (oddChainEndpoints Y d M (oddSteps Y d 0 M).length) := by
    rw [hend]; exact hM_odd
  have hchar_end : (oddChainEndpoints Y d M (oddSteps Y d 0 M).length : K) ≠ 0 := by
    rw [hend]; exact hM_char
  rw [F.support reg sp long (oddChainEndpoints_zero Y d M)
    (fun j hj => oddChainEndpoints_mono Y d M hj)
    (fun j hj => oddChainEndpoints_diff_odd hY hY_odd d M hj)
    hodd_end hchar_end (i • F.e - u) hk,
    map_sub, map_zsmul, he, sub_eq_zero]

/-- Normal-form sphere sum (`eq:normal` of `search.tex`):
`∑_{x ∈ shell k₀ H} (∏ μ, W'(v_μ(x))) * (∏ ν, C'(b_ν, w_ν(x))) * (∏ ρ, c_ρ^{Q_ρ(x)})`. -/
def normalFormSum {ι K : Type*} [CommRing K]
    (W' : (ι → ℤ) → K) (C' : ℕ → (ι → ℤ) → K)
    {k₀ h₀ h₁ n_ext : ℕ} (H : ℤ)
    (v : Fin h₀ → (Fin k₀ → ℤ) → (ι → ℤ))
    (b : Fin h₁ → ℕ) (w : Fin h₁ → (Fin k₀ → ℤ) → (ι → ℤ))
    (c_ext : Fin n_ext → Kˣ) (Q_ext : Fin n_ext → (Fin k₀ → ℤ) → ℤ) : K :=
  ∑ x ∈ shell k₀ H,
    (∏ μ : Fin h₀, W' (v μ x)) *
    (∏ ν : Fin h₁, C' (b ν) (w ν x)) *
    (∏ ρ : Fin n_ext, ((c_ext ρ ^ Q_ext ρ x : Kˣ) : K))

/-- **Chain-to-Normal-Form Decomposition (Sections 3 & 4.3)**:
Every sphere query `sumAt (chainWeight F Y d M u) B k₀ C H` decomposes as a sum over
`t = (oddSteps Y d 0 M).length ≤ 2 * d` chain terms, where each chain step `j : Fin t`
with `(c_j, h_j) = (oddSteps Y d 0 M)[j]` splits `C_{c_j * Y^{h_j}, v}` via `ECSolve.Frame.split`
into `h_j + 1 ≤ d` small quotients (multipliers `c_j < Y` and `Y`, all odd and `≤ Y`) and
`2 * t - 1 ≤ 4 * d - 1` ordinary net factors, and pulls back along a column basis
`b_col : ECIdentity.Pullback.Bases F.W t_col` (`hr : t_col r₀ = F.e`) via
`ECSolve.Columns.W_eq` and `ECSolve.Columns.C_eq`! -/
theorem sphereSum_eq_chain_normalForm {A ι K : Type*} [AddCommGroup A] [Field K] [DecidableEq K]
    [Fintype ι] [LinearOrder ι]
    (F : ECSolve.Frame A K) (reg : F.Regular) (sp : F.Spans)
    (long : ECSolve.Long F.base)
    {Y d M : ℕ} (hY : 1 < Y) (hY_odd : Odd Y)
    (hM_odd : Odd M) (hP : M • F.base = 0) (u : A) (hQ : M • F.hom reg sp long u = 0)
    (t_col : ι → A) (b_col : ECIdentity.Pullback.Bases F.W t_col) {r₀ : ι} (hr : t_col r₀ = F.e)
    (B : ℤ) (k₀ : ℕ) (C H : ℤ)
    -- Column-lattice lift of the orbit vector `i(x) • F.e - u` and its multiples:
    (liftV : (Fin k₀ → ℤ) → (ι → ℤ))
    (hliftV : ∀ x ∈ shell k₀ H,
      ECIdentity.Pullback.matrix t_col (liftV x) = (C + ECIdentity.Balanced.value B x) • F.e - u) :
    let steps := oddSteps Y d 0 M
    let t := steps.length
    let A_end := oddChainEndpoints Y d M
    let F' := ECSolve.Columns.frame F b_col hr
    t ≤ 2 * d ∧
    (∀ j : Fin t,
      let step := steps[j.val]
      Odd step.1 ∧ 0 < step.1 ∧ step.1 < Y ∧ step.2 < d) ∧
    sumAt (chainWeight F Y d M u) B k₀ C H =
      ∑ j : Fin t,
        let step := steps[j.val]
        let c_j := step.1
        let h_j := step.2
        ∑ x ∈ shell k₀ H,
          let v := liftV x
          let e' := ECIdentity.Pullback.basis r₀
          (F'.W ((A_end (j.val + 1) + A_end j.val) • v + (e' + e')) *
            ∏ q ∈ rest t j.val, F'.W (A_end q • v + e') ^ 2) *
          (F'.C c_j (Y ^ h_j • v) * ∏ r ∈ range h_j, F'.C Y (Y ^ r • v)) *
          ((b_col.J ((A_end (j.val + 1) + A_end j.val) • v + (e' + e')) : K) *
            (∏ q ∈ rest t j.val, (b_col.J (A_end q • v + e') : K) ^ 2) *
            (b_col.J (Y ^ h_j • v) : K) ^ (c_j ^ 2 - 1) *
            ∏ r ∈ range h_j, (b_col.J (Y ^ r • v) : K) ^ (Y ^ 2 - 1)) := by
  intro steps t A_end F'
  refine ⟨oddSteps_length Y d 0 M, fun j => ?_, ?_⟩
  · have hmem : steps[j.val] ∈ oddSteps Y d 0 M := List.getElem_mem j.isLt
    obtain ⟨h1, h2, h3, _, h5⟩ := oddSteps_props hY d 0 M hmem
    exact ⟨h1, h2, h3, by omega⟩
  · unfold sumAt chainWeight ECSolve.Frame.mass weighted
    rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun x hx => ?_
    set i := C + ECIdentity.Balanced.value B x
    set v := liftV x
    set e' := ECIdentity.Pullback.basis r₀
    have hv_mat : ECIdentity.Pullback.matrix t_col v = i • F.e - u := hliftV x hx
    have he_mat : ECIdentity.Pullback.matrix t_col e' = F.e :=
      (ECIdentity.Pullback.matrix_basis t_col r₀).trans hr
    have hkill : M • F.hom reg sp long (i • F.e - u) = 0 := by
      have he : F.hom reg sp long F.e = F.base := F.base_point reg
      rw [map_sub, map_zsmul, he, smul_sub, smul_comm, hP, hQ, zsmul_zero, sub_zero]
    have hstep_mem : steps[j.val] ∈ oddSteps Y d 0 M := List.getElem_mem j.isLt
    have hc_odd : Odd steps[j.val].1 := (oddSteps_props hY d 0 M hstep_mem).1
    have hdiff : A_end (j.val + 1) - A_end j.val = steps[j.val].1 * Y ^ steps[j.val].2 :=
      oddChainEndpoints_diff Y d M j.isLt
    -- Step 1: Split `F.C (c_j * Y^h_j) (i • F.e - u)` using `ECSolve.Frame.split`
    dsimp only
    rw [hdiff, F.split reg sp long hM_odd hkill hc_odd hY_odd steps[j.val].2]
    -- Step 2: Pull back every `F.W` and `F.C` via `ECSolve.Columns.W_eq` and `ECSolve.Columns.C_eq`
    have hW1 : F.W (A_end (j.val + 1) • (i • F.e - u) + A_end j.val • (i • F.e - u) + (F.e + F.e)) =
        (b_col.J ((A_end (j.val + 1) + A_end j.val) • v + (e' + e')) : K) *
        F'.W ((A_end (j.val + 1) + A_end j.val) • v + (e' + e')) := by
      have harg : ECIdentity.Pullback.matrix t_col ((A_end (j.val + 1) + A_end j.val) • v + (e' + e')) =
          A_end (j.val + 1) • (i • F.e - u) + A_end j.val • (i • F.e - u) + (F.e + F.e) := by
        rw [map_add, map_add, map_nsmul, hv_mat, he_mat, add_nsmul]
      rw [← harg]
      exact ECSolve.Columns.W_eq F b_col hr _
    have hW_rest : ∀ q ∈ rest t j.val,
        F.W (A_end q • (i • F.e - u) + F.e) ^ 2 =
        (b_col.J (A_end q • v + e') : K) ^ 2 * F'.W (A_end q • v + e') ^ 2 := by
      intro q _
      have harg : ECIdentity.Pullback.matrix t_col (A_end q • v + e') =
          A_end q • (i • F.e - u) + F.e := by
        rw [map_add, map_nsmul, hv_mat, he_mat]
      rw [← harg, ECSolve.Columns.W_eq F b_col hr _, mul_pow]
    have hC1 : F.C steps[j.val].1 (Y ^ steps[j.val].2 • (i • F.e - u)) =
        (b_col.J (Y ^ steps[j.val].2 • v) : K) ^ (steps[j.val].1 ^ 2 - 1) *
        F'.C steps[j.val].1 (Y ^ steps[j.val].2 • v) := by
      have harg : ECIdentity.Pullback.matrix t_col (Y ^ steps[j.val].2 • v) =
          Y ^ steps[j.val].2 • (i • F.e - u) := by
        rw [map_nsmul, hv_mat]
      rw [← harg]
      exact ECSolve.Columns.C_eq F b_col hr hc_odd _
    have hC_prod : (∏ r ∈ range steps[j.val].2, F.C Y (Y ^ r • (i • F.e - u))) =
        (∏ r ∈ range steps[j.val].2, (b_col.J (Y ^ r • v) : K) ^ (Y ^ 2 - 1)) *
        (∏ r ∈ range steps[j.val].2, F'.C Y (Y ^ r • v)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ => ?_
      have harg : ECIdentity.Pullback.matrix t_col (Y ^ r • v) = Y ^ r • (i • F.e - u) := by
        rw [map_nsmul, hv_mat]
      rw [← harg]
      exact ECSolve.Columns.C_eq F b_col hr hY_odd _
    rw [hW1, hC1, hC_prod, Finset.prod_congr rfl hW_rest, Finset.prod_mul_distrib]
    ring

/-! ### 2.2 Direct Tate Coordinate-to-Slope-Sector Bridge (Section 5 → Section 6) -/

/-- Over ANY commutative ring `R`, the `K`-jet of `ECIdentity.TateModel.Coordinates.net`
expands as a finite theta sum over `l ∈ spanIdx K`. -/
theorem tate_net_eq_theta_sum {R ι : Type*} [CommRing R] [Fintype ι] [LinearOrder ι]
    {x : ι → PowerSeries R} (P : ECIdentity.TateModel.Coordinates x)
    (sep : ∀ i j, i < j → IsUnit (x j - x i))
    (K : ℕ) (ε : ι → Bool) (v : ι → ℤ) :
    let tK := ECIdentity.Uniqueness.cut R K P.t
    let A := ECIdentity.Flatten.mapBases (ECIdentity.Uniqueness.cut R K)
      (P.bases sep ε (fun i : Fin 0 => i.elim0))
    ECIdentity.Uniqueness.cut R K (P.net sep ε v) =
      ∑ l ∈ ECIdentity.Boxes.spanIdx K,
        (ECIdentity.Scales.thetaScale v A.g A.U A.x A.y).val *
          (ECIdentity.Boxes.zp (-1 : (ECIdentity.Flatten.Jet R K)ˣ) l *
            tK ^ ECIdentity.Duplication.degree l *
            ECIdentity.Boxes.zp (ECIdentity.Scales.argument v A.U) l) := by
  intro tK A
  have hcut := ECIdentity.Flatten.cut_ordinarySeries P.ht
    (P.bases sep ε (fun i : Fin 0 => i.elim0)) v K
  have hnet : P.net sep ε v =
      ECIdentity.TateAddition.seriesNet P.t
        (P.bases sep ε (fun i : Fin 0 => i.elim0)).g
        (P.bases sep ε (fun i : Fin 0 => i.elim0)).U
        (P.bases sep ε (fun i : Fin 0 => i.elim0)).x
        (P.bases sep ε (fun i : Fin 0 => i.elim0)).y v := rfl
  rw [hnet, hcut, ECIdentity.Joint.ordinary_sum]
  rfl

/-- Over ANY commutative ring `R`, the `K`-jet of `ECIdentity.TateModel.Coordinates.regular`
expands identically into the `g + 2` slope sectors `SectorChoice g` via `sum_sectorTerm_eq_cone`! -/
theorem tate_regular_eq_sector_sum {R ι : Type*} [CommRing R] [Fintype ι] [LinearOrder ι]
    {x : ι → PowerSeries R} (P : ECIdentity.TateModel.Coordinates x)
    (sep : ∀ i j, i < j → IsUnit (x j - x i))
    {K U V b g : ℕ} (hK : 0 < K) (hU : K < ECIdentity.Boxes.tri (U + 1)) (hb : 0 < b)
    (hV : b * (U + 1) + K + 1 ≤ V) (B : ℤ) (ε : ι → Bool) (v : ι → ℤ) :
    let tK := ECIdentity.Uniqueness.cut R K P.t
    let A := ECIdentity.Flatten.mapBases (ECIdentity.Uniqueness.cut R K)
      (P.bases sep ε (fun i : Fin 0 => i.elim0))
    ECIdentity.Uniqueness.cut R K (P.regular sep ε b v) =
      (ECIdentity.Scales.quotientScale (b : ℤ) v A.g A.U A.x A.y).val *
        (A.lam⁻¹).val *
        ∑ s : SectorChoice g, ∑ l ∈ ECIdentity.Boxes.spanIdx U,
          ∑ ν ∈ ECIdentity.Cone.window U, ∑ w ∈ ECIdentity.Cone.window V,
            sectorTerm K B g s tK (ECIdentity.Scales.argument v A.U) b l ν (w - b * l) := by
  intro tK A
  have ht : tK ^ (K + 1) = 0 := ECIdentity.Uniqueness.cut_nilpotent P.t P.ht K
  have hcut := ECIdentity.Flatten.cut_quotientSeries P.ht
    (P.bases sep ε (fun i : Fin 0 => i.elim0)) b v K
  have hlam : A.lam.val = ECIdentity.Boxes.jacobi K tK :=
    ECIdentity.Flatten.cut_lam P.ht (P.bases sep ε (fun i : Fin 0 => i.elim0)) P.lam_val K
  rw [P.as_quotientSeries sep ε b v (fun i : Fin 0 => i.elim0), hcut]
  unfold ECIdentity.Joint.quotient
  rw [sum_sectorTerm_eq_cone hK ht hU hb hV B g (ECIdentity.Scales.argument v A.U)]
  have hjac : (∏ n ∈ range K, (1 - tK ^ (n + 1)) ^ 3) = A.lam.val := by
    rw [Finset.prod_pow, ← ECIdentity.Boxes.jacobi_product ht, ← hlam]
  rw [hjac]
  calc (ECIdentity.Scales.quotientScale (b : ℤ) v A.g A.U A.x A.y).val *
        ECIdentity.Boxes.normalized ht (ECIdentity.Scales.argument v A.U) b
      = (ECIdentity.Scales.quotientScale (b : ℤ) v A.g A.U A.x A.y).val *
        ((A.lam⁻¹).val * A.lam.val *
          ECIdentity.Boxes.normalized ht (ECIdentity.Scales.argument v A.U) b) := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    _ = (ECIdentity.Scales.quotientScale (b : ℤ) v A.g A.U A.x A.y).val *
        (A.lam⁻¹).val *
        (ECIdentity.Boxes.normalized ht (ECIdentity.Scales.argument v A.U) b * A.lam.val) := by
          ring

/-! ### 2.3 Shifted Positive-Exponent Group Polynomials & Exact Truncation Agreement (Section 7) -/

/-- The ordinary lifted polynomial `Ĥ(t) ∈ R[X]` for one group `(chain_step, branch, slope_choice)`
matching `lifting.tex` equations `(40)`–`(42)` and Lemma 10.2 `eq:localterm`:
`Ĥ(X) = ∑_{z ∈ dom} wt(z) * X^{E(z)} * ∏_{r < r₀} U_r(X)^{P(z, r) + J₀} * U'_r(X)^{J₀}`.
Every exponent is strictly positive when `-J₀ < P(z, r)` and `0 < J₀`, and no negative power
of the formal indeterminate `X` ever appears in `Ĥ`. -/
def shiftedGroupPoly {R : Type*} [CommRing R] {α : Type*} (dom : Finset α)
    {r₀ : ℕ} (U U' : Fin r₀ → R[X]) (J₀ : ℕ)
    (wt : α → ℤ) (E : α → ℕ) (P : α → Fin r₀ → ℤ) : R[X] :=
  ∑ z ∈ dom, Polynomial.C (wt z : R) * Polynomial.X ^ E z *
    ∏ r : Fin r₀, shiftedPower (U r) (U' r) (P z r) J₀

/-- Exact scalar evaluation formula at a unit node `lam : R`:
`Ĥ.eval lam = ∑_{z ∈ dom} wt(z) * lam^{E(z)} * ∏_r (U_r(lam)^{P(z,r)+J₀} * U'_r(lam)^{J₀})`. -/
theorem shiftedGroupPoly_eval {R : Type*} [CommRing R] {α : Type*} (dom : Finset α)
    {r₀ : ℕ} (U U' : Fin r₀ → R[X]) (J₀ : ℕ)
    (wt : α → ℤ) (E : α → ℕ) (P : α → Fin r₀ → ℤ) (lam : R) :
    (shiftedGroupPoly dom U U' J₀ wt E P).eval lam =
      ∑ z ∈ dom, (wt z : R) * lam ^ E z *
        ∏ r : Fin r₀,
          ((U r).eval lam) ^ (P z r + (J₀ : ℤ)).toNat * ((U' r).eval lam) ^ J₀ := by
  unfold shiftedGroupPoly shiftedPower
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_prod]

/-- **Degree bound on `Ĥ` (`lifting.tex` eq. `eq:nodes`)**:
if `deg(U_r), deg(U'_r) ≤ K`, `E(z) ≤ E_*`, and `-J₀ < P(z, r) ≤ J₀` for all `z ∈ dom`,
then `Ĥ.natDegree ≤ E_* + 3 * K * r₀ * J₀ < 1 + E_* + 3 * K * r₀ * J₀ = N`. -/
theorem shiftedGroupPoly_natDegree_le {R : Type*} [CommRing R] {α : Type*} (dom : Finset α)
    {r₀ K E_max J₀ : ℕ} {U U' : Fin r₀ → R[X]}
    (hU : ∀ r, (U r).natDegree ≤ K) (hU' : ∀ r, (U' r).natDegree ≤ K)
    (wt : α → ℤ) (E : α → ℕ) (P : α → Fin r₀ → ℤ)
    (hE : ∀ z ∈ dom, E z ≤ E_max)
    (hP_lo : ∀ z ∈ dom, ∀ r, -(J₀ : ℤ) < P z r)
    (hP_hi : ∀ z ∈ dom, ∀ r, P z r ≤ (J₀ : ℤ)) :
    (shiftedGroupPoly dom U U' J₀ wt E P).natDegree ≤ E_max + 3 * K * r₀ * J₀ := by
  unfold shiftedGroupPoly
  refine Polynomial.natDegree_sum_le_of_forall_le dom _ fun z hz => ?_
  have h1 : (Polynomial.C (wt z : R) * Polynomial.X ^ E z).natDegree ≤ E_max := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    exact Polynomial.natDegree_X_pow_le (E z) |>.trans (hE z hz)
  have h2 : (∏ r : Fin r₀, shiftedPower (U r) (U' r) (P z r) J₀).natDegree ≤ 3 * K * r₀ * J₀ := by
    refine (Polynomial.natDegree_prod_le Finset.univ _).trans ?_
    calc (∑ r : Fin r₀, (shiftedPower (U r) (U' r) (P z r) J₀).natDegree)
        ≤ ∑ _r : Fin r₀, 3 * J₀ * K :=
          Finset.sum_le_sum fun r _ =>
            shiftedPower_natDegree_le_three_mul (hU r) (hU' r) (hP_lo z hz r) (hP_hi z hz r)
      _ = r₀ * (3 * J₀ * K) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ = 3 * K * r₀ * J₀ := by ring
  exact Polynomial.natDegree_mul_le.trans (add_le_add h1 h2)

/-- Product truncation agreement over any commutative ring `R`:
if `f_r ≡ g_r [mod X^(K+1)]` in `PowerSeries R` for all `r`, then `∏ f_r ≡ ∏ g_r [mod X^(K+1)]`. -/
lemma powerSeries_X_pow_dvd_prod_sub {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) {K : ℕ} (f g : ι → PowerSeries R)
    (h : ∀ r ∈ s, PowerSeries.X ^ (K + 1) ∣ f r - g r) :
    PowerSeries.X ^ (K + 1) ∣ (∏ r ∈ s, f r) - (∏ r ∈ s, g r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hsplit : f a * (∏ r ∈ s, f r) - g a * (∏ r ∈ s, g r) =
        (f a - g a) * (∏ r ∈ s, f r) + g a * ((∏ r ∈ s, f r) - (∏ r ∈ s, g r)) := by ring
    rw [hsplit]
    exact dvd_add
      (dvd_mul_of_dvd_left (h a (Finset.mem_insert_self a s)) _)
      (dvd_mul_of_dvd_right (ih fun r hr => h r (Finset.mem_insert_of_mem hr)) _)

/-- **Exact truncation agreement of `shiftedGroupPoly` with the formal power-series sum**
over ANY commutative ring `R`:
with `U r = trunc (K+1) (V r ^ a r)` and `U' r = trunc (K+1) (V r ^ (-a r))`,
for every `d ≤ K`, `(shiftedGroupPoly ...).coeff d` equals the `d`-th coefficient of the
exact formal power-series sum `∑ z ∈ dom, wt(z) * X^{E(z)} * ∏ r, V_r^{a_r * P(z, r)}`. -/
theorem shiftedGroupPoly_coeff_eq {R : Type*} [CommRing R] {α : Type*} (dom : Finset α)
    {r₀ K J₀ : ℕ} (V : Fin r₀ → (PowerSeries R)ˣ) (a : Fin r₀ → ℤ)
    (wt : α → ℤ) (E : α → ℕ) (P : α → Fin r₀ → ℤ)
    (hP_lo : ∀ z ∈ dom, ∀ r, -(J₀ : ℤ) < P z r) :
    let U : Fin r₀ → R[X] := fun r =>
      PowerSeries.trunc (K + 1) ((V r ^ a r : (PowerSeries R)ˣ) : PowerSeries R)
    let U' : Fin r₀ → R[X] := fun r =>
      PowerSeries.trunc (K + 1) ((V r ^ (-a r) : (PowerSeries R)ˣ) : PowerSeries R)
    ∀ d ≤ K,
      (shiftedGroupPoly dom U U' J₀ wt E P).coeff d =
        PowerSeries.coeff d
          (∑ z ∈ dom, (wt z : PowerSeries R) * PowerSeries.X ^ E z *
            ∏ r : Fin r₀, ((V r ^ (a r * P z r) : (PowerSeries R)ˣ) : PowerSeries R)) := by
  intro U U'
  have hdvd : PowerSeries.X ^ (K + 1) ∣
      ((shiftedGroupPoly dom U U' J₀ wt E P : R[X]) : PowerSeries R) -
        (∑ z ∈ dom, (wt z : PowerSeries R) * PowerSeries.X ^ E z *
          ∏ r : Fin r₀, ((V r ^ (a r * P z r) : (PowerSeries R)ˣ) : PowerSeries R)) := by
    unfold shiftedGroupPoly
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun z hz => ?_
    rw [map_mul, map_mul, map_pow, map_prod, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
    have hC : (PowerSeries.C (wt z : R)) = (wt z : PowerSeries R) := by simp
    rw [hC, ← mul_sub]
    refine dvd_mul_of_dvd_right ?_ _
    refine powerSeries_X_pow_dvd_prod_sub Finset.univ _ _ fun r _ => ?_
    rw [PadicLift.powerSeries_X_pow_dvd_sub_iff]
    intro d hd
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe]
    exact (shiftedPower_trunc_agrees_with_zpow (V r) (a r) (P z r) K J₀ (hP_lo z hz r)).2.2.2 d hd
  intro d hd
  have h := (PadicLift.powerSeries_X_pow_dvd_sub_iff.mp hdvd) d hd
  rwa [Polynomial.coeff_coe] at h

/-! ### 2.3 Group Recovery via Lagrange Interpolation + Late Exact Division -/

/-- Reconstructed truncated polynomial in `(AdjoinRoot f)[X]` for one group, obtained by
Lagrange interpolation over `LiftedRing p e fLift` at `N` distinct unit nodes followed by
coordinate-wise exact integer division by `p^e` and multiplication by `(D' : ZMod p)⁻¹`. -/
def recoveredGroupPoly {p : ℕ} [Fact p.Prime] {e m K N : ℕ}
    {fLift : (ZMod (p ^ (e + 1)))[X]} {f : (ZMod p)[X]}
    (hfLift : fLift.Monic) (hlift : fLift.map (redCoeff p e) = f) (hdeg : f.natDegree = m)
    (D' : ℕ) (lam : Fin N → LiftedRing p e fLift) (vals : Fin N → LiftedRing p e fLift) :
    (AdjoinRoot f)[X] :=
  let H_interp := lagrangeInterpolate lam vals
  ∑ d ∈ Finset.range (K + 1),
    Polynomial.monomial d (lateDivElem hfLift hlift hdeg D' (H_interp.coeff d))

theorem coeff_recoveredGroupPoly {p : ℕ} [Fact p.Prime] {e m K N : ℕ}
    {fLift : (ZMod (p ^ (e + 1)))[X]} {f : (ZMod p)[X]}
    (hfLift : fLift.Monic) (hlift : fLift.map (redCoeff p e) = f) (hdeg : f.natDegree = m)
    (D' : ℕ) (lam : Fin N → LiftedRing p e fLift) (vals : Fin N → LiftedRing p e fLift)
    {d : ℕ} (hd : d ≤ K) :
    (recoveredGroupPoly hfLift hlift hdeg (K := K) D' lam vals).coeff d =
      lateDivElem hfLift hlift hdeg D' ((lagrangeInterpolate lam vals).coeff d) := by
  unfold recoveredGroupPoly
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial_apply]
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_range, Nat.lt_succ_of_le hd]

theorem natDegree_recoveredGroupPoly_le {p : ℕ} [Fact p.Prime] {e m K N : ℕ}
    {fLift : (ZMod (p ^ (e + 1)))[X]} {f : (ZMod p)[X]}
    (hfLift : fLift.Monic) (hlift : fLift.map (redCoeff p e) = f) (hdeg : f.natDegree = m)
    (D' : ℕ) (lam : Fin N → LiftedRing p e fLift) (vals : Fin N → LiftedRing p e fLift) :
    (recoveredGroupPoly hfLift hlift hdeg (K := K) D' lam vals).natDegree ≤ K := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
  unfold recoveredGroupPoly
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun d hd => ?_
  rw [Polynomial.coeff_monomial_apply, if_neg (by rw [Finset.mem_range] at hd; omega)]

/-- **Single-group Section 6 + Section 7 recovery theorem**:
Given a group with cleared denominator `D_w = p^e * D'` (`¬ p ∣ D'`), shifted positive-exponent
polynomial `H_hat = shiftedGroupPoly dom U U' J₀ wt E P` of degree `< N`, and lifted canonical
series `H_can : PowerSeries (LiftedRing p e fLift)` such that the cleared formal power-series sum
agrees modulo `X^(K+1)` with `(D_w : PowerSeries R) * H_can` (as supplied by Lemma 6.2!),
evaluating `H_hat` at `N` lifts of distinct elements of `k = AdjoinRoot f`, Lagrange-interpolating
over `LiftedRing p e fLift`, and applying `lateDivElem` on coefficients `d ≤ K` recovers
`PowerSeries.trunc (K + 1) (H_can.map (reduce hlift))` EXACTLY in `k[X]`! -/
theorem group_recovery_exact {p : ℕ} [Fact p.Prime] {e m K N D_w D' : ℕ}
    {fLift : (ZMod (p ^ (e + 1)))[X]} {f : (ZMod p)[X]}
    (hfLift : fLift.Monic) (hlift : fLift.map (redCoeff p e) = f) (hdeg : f.natDegree = m)
    [Fact (Irreducible f)]
    (hDw : D_w = p ^ e * D') (hD' : ¬ p ∣ D')
    {lam : Fin N → LiftedRing p e fLift}
    (hinj : Function.Injective (fun i => reduce hlift (lam i)))
    {α : Type*} (dom : Finset α) {r₀ E_max J₀ : ℕ}
    (V : Fin r₀ → (PowerSeries (LiftedRing p e fLift))ˣ) (a : Fin r₀ → ℤ)
    (wt : α → ℤ) (E : α → ℕ) (P : α → Fin r₀ → ℤ)
    (hE : ∀ z ∈ dom, E z ≤ E_max)
    (hP_lo : ∀ z ∈ dom, ∀ r, -(J₀ : ℤ) < P z r)
    (hP_hi : ∀ z ∈ dom, ∀ r, P z r ≤ (J₀ : ℤ))
    (hN : E_max + 3 * K * r₀ * J₀ < N)
    (H_can : PowerSeries (LiftedRing p e fLift))
    (hcleared : ∀ d ≤ K,
      PowerSeries.coeff d
        (∑ z ∈ dom, (wt z : PowerSeries (LiftedRing p e fLift)) * PowerSeries.X ^ E z *
          ∏ r : Fin r₀, ((V r ^ (a r * P z r) : (PowerSeries (LiftedRing p e fLift))ˣ) :
            PowerSeries (LiftedRing p e fLift))) =
      (D_w : LiftedRing p e fLift) * PowerSeries.coeff d H_can) :
    let U : Fin r₀ → (LiftedRing p e fLift)[X] := fun r =>
      PowerSeries.trunc (K + 1) ((V r ^ a r : (PowerSeries (LiftedRing p e fLift))ˣ) :
        PowerSeries (LiftedRing p e fLift))
    let U' : Fin r₀ → (LiftedRing p e fLift)[X] := fun r =>
      PowerSeries.trunc (K + 1) ((V r ^ (-a r) : (PowerSeries (LiftedRing p e fLift))ˣ) :
        PowerSeries (LiftedRing p e fLift))
    let H_hat := shiftedGroupPoly dom U U' J₀ wt E P
    let vals : Fin N → LiftedRing p e fLift := fun r => H_hat.eval (lam r)
    recoveredGroupPoly hfLift hlift hdeg (K := K) D' lam vals =
      PowerSeries.trunc (K + 1) (H_can.map (reduce hlift)) := by
  intro U U' H_hat vals
  have hU_deg : ∀ r, (U r).natDegree ≤ K := fun r =>
    Nat.lt_succ_iff.mp (PowerSeries.natDegree_trunc_lt _ K)
  have hU'_deg : ∀ r, (U' r).natDegree ≤ K := fun r =>
    Nat.lt_succ_iff.mp (PowerSeries.natDegree_trunc_lt _ K)
  have hdegH : H_hat.natDegree < N :=
    (shiftedGroupPoly_natDegree_le dom hU_deg hU'_deg wt E P hE hP_lo hP_hi).trans_lt hN
  let H_can_poly : (LiftedRing p e fLift)[X] := PowerSeries.trunc (K + 1) H_can
  have hrel : ∀ d ≤ K, H_hat.coeff d = (D_w : LiftedRing p e fLift) * H_can_poly.coeff d := by
    intro d hd
    rw [shiftedGroupPoly_coeff_eq dom V a wt E P hP_lo d hd, hcleared d hd]
    simp [H_can_poly, PowerSeries.coeff_trunc, Nat.lt_succ_of_le hd]
  have hsec7 := section7_interpolate_then_divide hfLift hlift hdeg hDw hD' hinj hdegH hrel
  ext d
  by_cases hd : d ≤ K
  · rw [coeff_recoveredGroupPoly hfLift hlift hdeg D' lam vals hd,
      PowerSeries.coeff_trunc, if_pos (Nat.lt_succ_of_le hd), PowerSeries.coeff_map]
    have hrec := hsec7.2.2 d hd
    have hcp : H_can_poly.coeff d = PowerSeries.coeff d H_can := by
      simp [H_can_poly, PowerSeries.coeff_trunc, Nat.lt_succ_of_le hd]
    rw [hcp] at hrec
    exact hrec
  · have hlt : K < d := Nat.lt_of_not_le hd
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        ((natDegree_recoveredGroupPoly_le hfLift hlift hdeg D' lam vals).trans_lt hlt),
      PowerSeries.coeff_trunc, if_neg (by omega)]

/-! ### 2.4 Master Algebraic Recovery Theorem (`sphereSum_eq_lifted_interpolated`) -/

/-- Specification of the lifted group data for one `(chain_step, branch, slope_choice)` group
over `LiftedRing p e fLift`, packaging the Section 6 cleared denominator `D_w = p^e * D'`,
unit nodes `lam`, shifted positive-exponent polynomial `H_hat`, and Lemma 6.2 congruence. -/
structure LiftedGroupSpec {p m : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    (hdeg : f.natDegree = m) [Fact (Irreducible f)] (K : ℕ)
    (target_jet : PowerSeries (AdjoinRoot f)) where
  e : ℕ
  D_w : ℕ
  D' : ℕ
  hDw : D_w = p ^ e * D'
  hD' : ¬ p ∣ D'
  fLift : (ZMod (p ^ (e + 1)))[X]
  hfLift : fLift.Monic
  hlift : fLift.map (redCoeff p e) = f
  N : ℕ
  lam : Fin N → LiftedRing p e fLift
  hlam_inj : Function.Injective (fun i => reduce hlift (lam i))
  α : Type
  dom : Finset α
  r₀ : ℕ
  E_max : ℕ
  J₀ : ℕ
  V : Fin r₀ → (PowerSeries (LiftedRing p e fLift))ˣ
  a : Fin r₀ → ℤ
  wt : α → ℤ
  E : α → ℕ
  P : α → Fin r₀ → ℤ
  hE : ∀ z ∈ dom, E z ≤ E_max
  hP_lo : ∀ z ∈ dom, ∀ r, -(J₀ : ℤ) < P z r
  hP_hi : ∀ z ∈ dom, ∀ r, P z r ≤ (J₀ : ℤ)
  hN : E_max + 3 * K * r₀ * J₀ < N
  H_can : PowerSeries (LiftedRing p e fLift)
  hred_target : ∀ d ≤ K, reduce hlift (PowerSeries.coeff d H_can) = PowerSeries.coeff d target_jet
  hcleared : ∀ d ≤ K,
    PowerSeries.coeff d
      (∑ z ∈ dom, (wt z : PowerSeries (LiftedRing p e fLift)) * PowerSeries.X ^ E z *
        ∏ r : Fin r₀, ((V r ^ (a r * P z r) : (PowerSeries (LiftedRing p e fLift))ˣ) :
          PowerSeries (LiftedRing p e fLift))) =
    (D_w : LiftedRing p e fLift) * PowerSeries.coeff d H_can

/-- The exact scalar node values `Ĥ(λ_r) ∈ LiftedRing p e fLift` for a `LiftedGroupSpec`
(computed by Lemma 10.2 `eq:localterm`). -/
def LiftedGroupSpec.nodeValues {p m K : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    {hdeg : f.natDegree = m} [Fact (Irreducible f)] {target_jet : PowerSeries (AdjoinRoot f)}
    (G : LiftedGroupSpec hdeg K target_jet) : Fin G.N → LiftedRing p G.e G.fLift :=
  let U : Fin G.r₀ → (LiftedRing p G.e G.fLift)[X] := fun r =>
    PowerSeries.trunc (K + 1) ((G.V r ^ G.a r : (PowerSeries (LiftedRing p G.e G.fLift))ˣ) :
      PowerSeries (LiftedRing p G.e G.fLift))
  let U' : Fin G.r₀ → (LiftedRing p G.e G.fLift)[X] := fun r =>
    PowerSeries.trunc (K + 1) ((G.V r ^ (-G.a r) : (PowerSeries (LiftedRing p G.e G.fLift))ˣ) :
      PowerSeries (LiftedRing p G.e G.fLift))
  fun r => (shiftedGroupPoly G.dom U U' G.J₀ G.wt G.E G.P).eval (G.lam r)

/-- Reconstructed polynomial in `(AdjoinRoot f)[X]` for a `LiftedGroupSpec`. -/
def LiftedGroupSpec.recover {p m K : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    {hdeg : f.natDegree = m} [Fact (Irreducible f)] {target_jet : PowerSeries (AdjoinRoot f)}
    (G : LiftedGroupSpec hdeg K target_jet) : (AdjoinRoot f)[X] :=
  recoveredGroupPoly G.hfLift G.hlift hdeg (K := K) G.D' G.lam G.nodeValues

/-- Each `LiftedGroupSpec.recover` recovers `trunc (K+1) target_jet` identically! -/
theorem LiftedGroupSpec.recover_eq_trunc {p m K : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    {hdeg : f.natDegree = m} [Fact (Irreducible f)] {target_jet : PowerSeries (AdjoinRoot f)}
    (G : LiftedGroupSpec hdeg K target_jet) :
    G.recover = PowerSeries.trunc (K + 1) target_jet := by
  unfold LiftedGroupSpec.recover LiftedGroupSpec.nodeValues
  rw [group_recovery_exact G.hfLift G.hlift hdeg G.hDw G.hD' G.hlam_inj
    G.dom G.V G.a G.wt G.E G.P G.hE G.hP_lo G.hP_hi G.hN G.H_can G.hcleared]
  ext d
  by_cases hd : d ≤ K
  · rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, if_pos (Nat.lt_succ_of_le hd),
      if_pos (Nat.lt_succ_of_le hd), PowerSeries.coeff_map, G.hred_target d hd]
  · rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, if_neg (by omega), if_neg (by omega)]

/-- Complete algebraic specification of one chain-step normal-form sum over `k = AdjoinRoot f`:
- multiaffine degeneration polynomial `F_deg : MvPolynomial (Fin s) k[X]` (`deg_i ≤ 1`),
- input ordinates `y_in : Fin s → k[X]` giving `G_poly = MvPolynomial.eval y_in F_deg` of
  degree `≤ K`, with cleared denominator `D_poly : k[X]` (`(D_poly.eval 1)^e₀ ≠ 0`) and
  `target = (G_poly.eval 1) / (D_poly.eval 1)^e₀`,
- formal branches `Y_br : Fin s → Bool → PowerSeries k` with unit differences and branch
  weights `w_br` satisfying `ECIdentity.Branches.branches_to_polynomial`,
- slope-sector decomposition on each branch `ε` into `G_spec ε σ : LiftedGroupSpec` over
  `σ : Fin h₁ → SectorChoice g`. -/
structure ChainStepRecoverySpec {p m : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    (hdeg : f.natDegree = m) [Fact (Irreducible f)] (target : AdjoinRoot f) where
  K : ℕ
  s : ℕ
  g : ℕ
  h₁ : ℕ
  e₀ : ℕ
  D_poly : (AdjoinRoot f)[X]
  F_deg : MvPolynomial (Fin s) (AdjoinRoot f)[X]
  hF_deg : ∀ i : Fin s, F_deg.degreeOf i ≤ 1
  y_in : Fin s → (AdjoinRoot f)[X]
  hG_deg : (MvPolynomial.eval y_in F_deg).natDegree ≤ K
  htarget : target = (MvPolynomial.eval y_in F_deg).eval 1 / (D_poly.eval 1) ^ e₀
  Y_br : Fin s → Bool → PowerSeries (AdjoinRoot f)
  hY_unit : ∀ i : Fin s,
    IsUnit (PowerSeries.constantCoeff (Y_br i true) - PowerSeries.constantCoeff (Y_br i false))
  w_br : Fin s → Bool → PowerSeries (AdjoinRoot f)
  hw_br : ∀ i b, PowerSeries.trunc (K + 1) (w_br i b * (Y_br i b - Y_br i (!b))) =
    PowerSeries.trunc (K + 1) ((y_in i : PowerSeries (AdjoinRoot f)) - Y_br i (!b))
  sectorJet : (Fin s → Bool) → (Fin h₁ → SectorChoice g) → PowerSeries (AdjoinRoot f)
  hbranch_decomp : ∀ ε : Fin s → Bool,
    PowerSeries.trunc (K + 1)
      (F_deg.eval₂ Polynomial.coeToPowerSeries.ringHom (fun i => Y_br i (ε i))) =
    PowerSeries.trunc (K + 1) (∑ σ : Fin h₁ → SectorChoice g, sectorJet ε σ)
  groupSpec : ∀ (ε : Fin s → Bool) (σ : Fin h₁ → SectorChoice g),
    LiftedGroupSpec hdeg K (sectorJet ε σ)

/-- Reconstruct one chain-step normal-form sum from its lifted group evaluations,
Lagrange interpolation, late exact division, slope summation, branch recombination,
evaluation at `S = 1`, and division by `(D_poly.eval 1)^e₀`. -/
def ChainStepRecoverySpec.reconstruct {p m : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    {hdeg : f.natDegree = m} [Fact (Irreducible f)] {target : AdjoinRoot f}
    (S : ChainStepRecoverySpec hdeg target) : AdjoinRoot f :=
  let G_rec : (AdjoinRoot f)[X] :=
    PowerSeries.trunc (S.K + 1)
      (∑ ε : Fin S.s → Bool,
        (∑ σ : Fin S.h₁ → SectorChoice S.g, ((S.groupSpec ε σ).recover : PowerSeries (AdjoinRoot f))) *
        ∏ i : Fin S.s, S.w_br i (ε i))
  G_rec.eval 1 / (S.D_poly.eval 1) ^ S.e₀

/-- **Single Chain-Step Exact Recovery**:
`S.reconstruct = target` identically in `AdjoinRoot f`! -/
theorem ChainStepRecoverySpec.reconstruct_eq {p m : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    {hdeg : f.natDegree = m} [Fact (Irreducible f)] {target : AdjoinRoot f}
    (S : ChainStepRecoverySpec hdeg target) :
    S.reconstruct = target := by
  refine Eq.trans ?_ S.htarget.symm
  unfold ChainStepRecoverySpec.reconstruct
  have hG : MvPolynomial.eval S.y_in S.F_deg =
      PowerSeries.trunc (S.K + 1)
        (∑ ε : Fin S.s → Bool,
          (∑ σ : Fin S.h₁ → SectorChoice S.g,
            ((S.groupSpec ε σ).recover : PowerSeries (AdjoinRoot f))) *
          ∏ i : Fin S.s, S.w_br i (ε i)) := by
    refine branches_to_polynomial S.K S.F_deg S.hF_deg S.y_in S.hG_deg S.Y_br S.hY_unit
      (fun ε => ∑ σ : Fin S.h₁ → SectorChoice S.g,
        ((S.groupSpec ε σ).recover : PowerSeries (AdjoinRoot f)))
      ?_ S.w_br S.hw_br
    intro ε
    rw [S.hbranch_decomp ε, map_sum, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [(S.groupSpec ε σ).recover_eq_trunc, PowerSeries.trunc_coe_eq_self
      (PowerSeries.natDegree_trunc_lt _ _)]
  dsimp only
  rw [← hG]

/-- **Master Algebraic Recovery Theorem (`sphereSum_eq_lifted_interpolated`)**:
Given a sphere query `ECIdentity.Shell.sumAt (chainWeight F Y d M u) B k₀ C H` over
`k = AdjoinRoot f` (`f : (ZMod p)[X]` monic irreducible of degree `m`) decomposed into
`t = (oddSteps Y d 0 M).length ≤ 2 * d` chain steps, where each chain step `j : Fin t` is
supplied with its degeneration, branch, Tate-sector, and lifted-ring group data
`stepSpec j : ChainStepRecoverySpec hdeg (chainTerm j)`:
summing `ChainStepRecoverySpec.reconstruct (stepSpec j)` over `j : Fin t` (where each group
is computed by evaluating the shifted positive-exponent polynomial `Ĥ` at `N` distinct lifted
unit nodes in `LiftedRing p e fLift`, Lagrange-interpolating over `LiftedRing`, applying late
exact division by `p^e` and `(D' : ZMod p)⁻¹`, recombining sectors and branches, and dividing
by `D(1)^e₀`) recovers `ECIdentity.Shell.sumAt (chainWeight F Y d M u) B k₀ C H` **EXACTLY**
in `AdjoinRoot f`! -/
theorem sphereSum_eq_lifted_interpolated
    {p m : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    (hdeg : f.natDegree = m) [Fact (Irreducible f)]
    {A : Type*} [AddCommGroup A]
    (F : ECSolve.Frame A (AdjoinRoot f)) (Y d M : ℕ) (u : A)
    (B : ℤ) (k₀ : ℕ) (C H : ℤ)
    (stepSpec : ∀ j : Fin (oddSteps Y d 0 M).length,
      ChainStepRecoverySpec hdeg
        (∑ x ∈ shell k₀ H,
          let v := (C + ECIdentity.Balanced.value B x) • F.e - u
          let A_end := oddChainEndpoints Y d M
          F.C (A_end (j.val + 1) - A_end j.val) v *
          F.W (A_end (j.val + 1) • v + A_end j.val • v + (F.e + F.e)) *
          ∏ q ∈ rest (oddSteps Y d 0 M).length j.val, F.W (A_end q • v + F.e) ^ 2)) :
    (∑ j : Fin (oddSteps Y d 0 M).length, (stepSpec j).reconstruct) =
      sumAt (chainWeight F Y d M u) B k₀ C H := by
  unfold sumAt chainWeight ECSolve.Frame.mass weighted
  rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (stepSpec j).reconstruct_eq

end TateToSphere

/-!
## Part 3: Group, Degree, Dimension, and Short-Record Bit-Length Bounds (`SqrtTwelveRate.overhead`)
-/

section ParameterBounds

open Real ECIdentity.Rate SqrtTwelveRate Sqrt12.EllipticNetSphere Sqrt12.PTKit Sqrt12.ModularShell

/-- For every `q ≥ 2`, `bits q = 3 + Nat.clog 2 q ≥ 4`. -/
theorem bits_ge_four {q : ℕ} (hq : 2 ≤ q) : 4 ≤ bits q := by
  unfold bits
  have h1 : 1 ≤ Nat.clog 2 q := Nat.clog_pos (by decide : 1 < 2) (by omega)
  omega

/-- For every `n ≥ 4`, `(d n : ℝ) ≤ 4 * √n`. -/
theorem d_le_four_sqrt {n : ℕ} (hn : 4 ≤ n) :
    (SqrtTwelveRate.d n : ℝ) ≤ 4 * √(n : ℝ) := by
  have hnpos : (0 : ℝ) < n := by positivity
  have hsqn : (2 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hnpos.le]
    norm_num
    exact_mod_cast hn
  have hclog2 : (2 : ℝ) ≤ (Nat.clog 2 n : ℝ) := by
    have : 2 ≤ Nat.clog 2 n := by
      have hpow : 2 ^ 1 < n := by omega
      have hlt := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hpow
      omega
    exact_mod_cast this
  have hraw : √(12 : ℝ) * raw n ≤ 3 * √(n : ℝ) := by
    unfold raw
    rw [Real.sqrt_div hnpos.le, ← mul_div_assoc]
    have h6 : √(12 : ℝ) / √(Nat.clog 2 n : ℝ) ≤ 3 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))]
      have hsq1 : (√(12 : ℝ)) ^ 2 ≤ (3 * √(Nat.clog 2 n : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num), mul_pow, Real.sq_sqrt (by linarith)]
        linarith
      nlinarith [Real.sqrt_nonneg 12, Real.sqrt_nonneg (Nat.clog 2 n : ℝ)]
    calc √(12 : ℝ) * √(n : ℝ) / √(Nat.clog 2 n : ℝ)
        = (√(12 : ℝ) / √(Nat.clog 2 n : ℝ)) * √(n : ℝ) := by ring
      _ ≤ 3 * √(n : ℝ) := mul_le_mul_of_nonneg_right h6 (Real.sqrt_nonneg _)
  have h1 : (SqrtTwelveRate.d n : ℝ) < √12 * raw n + 1 :=
    Nat.ceil_lt_add_one (by unfold raw; positivity)
  linarith

/-- For every `n ≥ 4`, `g n * d n ≤ a n + d n ≤ 6 * √n`. -/
theorem g_mul_d_le_six_sqrt {n : ℕ} (hn : 4 ≤ n) :
    (SqrtTwelveRate.g n * SqrtTwelveRate.d n : ℝ) ≤ 6 * √(n : ℝ) := by
  have hn1 : 1 < n := by omega
  have hd_pos : (0 : ℝ) < (SqrtTwelveRate.d n : ℝ) := by
    exact_mod_cast SqrtTwelveRate.tuning.dim_pos hn1
  have hg : (SqrtTwelveRate.g n : ℝ) ≤ (SqrtTwelveRate.a n : ℝ) / (SqrtTwelveRate.d n : ℝ) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hmul : (SqrtTwelveRate.g n : ℝ) * (SqrtTwelveRate.d n : ℝ) ≤
      (SqrtTwelveRate.a n : ℝ) + (SqrtTwelveRate.d n : ℝ) := by
    have := mul_le_mul_of_nonneg_right hg hd_pos.le
    rw [add_mul, div_mul_cancel₀ _ hd_pos.ne', one_mul] at this
    exact this
  have ha := a_le_two_sqrt hn1
  have hd := d_le_four_sqrt hn
  linarith

/-- Elementary inequality: `2 * g + 4 ≤ 2 ^ (g + 3)` for all `g : ℕ`. -/
lemma two_mul_add_four_le_pow (g : ℕ) : 2 * g + 4 ≤ 2 ^ (g + 3) := by
  induction g with
  | zero => norm_num
  | succ g ih =>
    rw [show g + 1 + 3 = (g + 3) + 1 by omega, pow_succ]
    omega

/-- Slope-and-sign choice count `(2 * g n + 4) ^ (d n) ≤ overhead 18 n` for all `n ≥ 4`! -/
theorem slope_sign_choices_le_overhead {n : ℕ} (hn : 4 ≤ n) :
    ((2 * SqrtTwelveRate.g n + 4 : ℕ) : ℝ) ^ (SqrtTwelveRate.d n) ≤ overhead 18 n := by
  have hbase : ((2 * SqrtTwelveRate.g n + 4 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (SqrtTwelveRate.g n + 3) := by
    exact_mod_cast two_mul_add_four_le_pow (SqrtTwelveRate.g n)
  have hgd := g_mul_d_le_six_sqrt hn
  have hd := d_le_four_sqrt hn
  calc ((2 * SqrtTwelveRate.g n + 4 : ℕ) : ℝ) ^ (SqrtTwelveRate.d n)
      ≤ ((2 : ℝ) ^ (SqrtTwelveRate.g n + 3)) ^ (SqrtTwelveRate.d n) :=
        pow_le_pow_left₀ (by positivity) hbase _
    _ = (2 : ℝ) ^ (((SqrtTwelveRate.g n + 3) * SqrtTwelveRate.d n : ℕ) : ℝ) := by
        rw [← pow_mul, Real.rpow_natCast]
    _ ≤ overhead 18 n := by
        unfold overhead
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        push_cast
        linarith

/-- **Group-count bound (`group_count_le_overhead`)**:
For any column-count multiplier `c_s : ℕ` (with `s_cols ≤ c_s * (a n + g n * d n)`),
the total number of groups `(chain_step, branch, slope_and_sign_choice)` is bounded by
`overhead (8 * c_s + 26) n` for all `n ≥ 4`! -/
theorem group_count_le_overhead {c_s : ℕ} {n s_cols : ℕ} (hn : 4 ≤ n)
    (hs : s_cols ≤ c_s * (SqrtTwelveRate.a n + SqrtTwelveRate.g n * SqrtTwelveRate.d n)) :
    (2 * SqrtTwelveRate.d n : ℝ) * (2 : ℝ) ^ s_cols *
      ((2 * SqrtTwelveRate.g n + 4 : ℕ) : ℝ) ^ (SqrtTwelveRate.d n) ≤
      overhead (8 * (c_s : ℝ) + 26) n := by
  have hn1 : 1 < n := by omega
  have hsqn : (2 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
    exact_mod_cast hn
  have hd : (2 * SqrtTwelveRate.d n : ℝ) ≤ overhead 8 n := by
    have h1 : (2 * SqrtTwelveRate.d n : ℝ) ≤ 8 * √(n : ℝ) := by
      have := d_le_four_sqrt hn; linarith
    have h2 : 8 * √(n : ℝ) ≤ 4 * (n : ℝ) := by
      have hsq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
      nlinarith
    have h3 : (4 : ℝ) ≤ overhead 4 n := by
      have h2' := two_le_overhead (C := 2) (n := n) (by norm_num) (by omega)
      have := overhead_pow 2 n 2
      have h4 : (2 : ℝ) ^ 2 ≤ (overhead 2 n) ^ 2 := pow_le_pow_left₀ (by norm_num) h2' 2
      norm_num at h4 this
      linarith
    have h4 : (n : ℝ) ≤ overhead 4 n := nat_le_overhead_four (by omega)
    calc (2 * SqrtTwelveRate.d n : ℝ)
        ≤ 4 * (n : ℝ) := by linarith
      _ ≤ overhead 4 n * overhead 4 n := mul_le_mul h3 h4 (by positivity) (overhead_pos _ _).le
      _ = overhead 8 n := by rw [overhead_mul]; norm_num
  have hbr : (2 : ℝ) ^ s_cols ≤ overhead (8 * (c_s : ℝ)) n := by
    have hs_real : (s_cols : ℝ) ≤ 8 * (c_s : ℝ) * √(n : ℝ) := by
      have hs' : (s_cols : ℝ) ≤ (c_s : ℝ) * ((SqrtTwelveRate.a n : ℝ) +
          (SqrtTwelveRate.g n : ℝ) * (SqrtTwelveRate.d n : ℝ)) := by exact_mod_cast hs
      have ha := a_le_two_sqrt hn1
      have hgd := g_mul_d_le_six_sqrt hn
      nlinarith [Nat.cast_nonneg (α := ℝ) c_s]
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hs_real
  have hsl := slope_sign_choices_le_overhead hn
  calc (2 * SqrtTwelveRate.d n : ℝ) * (2 : ℝ) ^ s_cols *
        ((2 * SqrtTwelveRate.g n + 4 : ℕ) : ℝ) ^ (SqrtTwelveRate.d n)
      ≤ (overhead 8 n * overhead (8 * (c_s : ℝ)) n) * overhead 18 n :=
        mul_le_mul (mul_le_mul hd hbr (by positivity) (overhead_pos _ _).le) hsl
          (by positivity) (mul_nonneg (overhead_pos _ _).le (overhead_pos _ _).le)
    _ = overhead (8 * (c_s : ℝ) + 26) n := by
        rw [overhead_mul, overhead_mul]
        congr 1; ring

/-- **Summation variable dimension bound (`summation_vars_le_sqrt`)**:
The total number of integer summation variables per group (sphere digits `k₀ ≤ a n`,
ordinary theta digits/top vars `h₀ * (2 * g n + 1)` with `h₀ ≤ 4 * d n`, and
quotient cone digits/top vars `h₁ * (6 * g n + 3)` with `h₁ ≤ d n`) is at most
`114 * √n` (`O(√n)`) for ALL `n ≥ 4`! -/
theorem summation_vars_le_sqrt {n k₀ h₀ h₁ : ℕ} (hn : 4 ≤ n)
    (hk₀ : k₀ ≤ SqrtTwelveRate.a n)
    (hh₀ : h₀ ≤ 4 * SqrtTwelveRate.d n)
    (hh₁ : h₁ ≤ SqrtTwelveRate.d n) :
    ((k₀ + h₀ * (2 * SqrtTwelveRate.g n + 1) + h₁ * (6 * SqrtTwelveRate.g n + 3) : ℕ) : ℝ) ≤
      114 * √(n : ℝ) := by
  have hn1 : 1 < n := by omega
  have ha := a_le_two_sqrt hn1
  have hd := d_le_four_sqrt hn
  have hgd := g_mul_d_le_six_sqrt hn
  have hbound : (k₀ + h₀ * (2 * SqrtTwelveRate.g n + 1) + h₁ * (6 * SqrtTwelveRate.g n + 3)) ≤
      SqrtTwelveRate.a n + 14 * (SqrtTwelveRate.g n * SqrtTwelveRate.d n) + 7 * SqrtTwelveRate.d n := by
    have h1 : h₀ * (2 * SqrtTwelveRate.g n + 1) ≤ (4 * SqrtTwelveRate.d n) * (2 * SqrtTwelveRate.g n + 1) :=
      Nat.mul_le_mul_right _ hh₀
    have h2 : h₁ * (6 * SqrtTwelveRate.g n + 3) ≤ SqrtTwelveRate.d n * (6 * SqrtTwelveRate.g n + 3) :=
      Nat.mul_le_mul_right _ hh₁
    linarith [h1, h2]
  have hbound_r : ((k₀ + h₀ * (2 * SqrtTwelveRate.g n + 1) + h₁ * (6 * SqrtTwelveRate.g n + 3) : ℕ) : ℝ) ≤
      (SqrtTwelveRate.a n : ℝ) + 14 * ((SqrtTwelveRate.g n : ℝ) * (SqrtTwelveRate.d n : ℝ)) +
        7 * (SqrtTwelveRate.d n : ℝ) := by
    exact_mod_cast hbound
  linarith

/-- **Truncation degree bound (`truncation_K_le_overhead_Y_sq`)**:
For `K = max (4 * (Y n)^2) (128 * s^2 * (e₀ + 1))` (`tate.tex` eq. `eq:K`),
when `s ≤ c_s * (a n + g n * d n)`, `h₀ ≤ 4 * d n`, `h₁ ≤ d n`, `H_W ≤ Y n * M_W`,
`H_C ≤ M_C`, and `M_W, M_C ≤ overhead C₀ n` (`C₀ ≥ 1`), there is an explicit constant `C₂`
such that `(K : ℝ) ≤ overhead C₂ n * (Y n : ℝ) ^ 2` for ALL `n ≥ 4`! -/
theorem truncation_K_le_overhead_Y_sq {c_s : ℕ} {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ {n s h₀ h₁ H_W H_C : ℕ}, 4 ≤ n →
      s ≤ c_s * (SqrtTwelveRate.a n + SqrtTwelveRate.g n * SqrtTwelveRate.d n) →
      h₀ ≤ 4 * SqrtTwelveRate.d n →
      h₁ ≤ SqrtTwelveRate.d n →
      (H_W : ℝ) ≤ (SqrtTwelveRate.Y n : ℝ) * overhead C₀ n →
      (H_C : ℝ) ≤ overhead C₀ n →
      let e₀ : ℕ := h₀ * H_W ^ 2 + (H_C + 2) ^ 2 * (h₁ * (SqrtTwelveRate.Y n) ^ 2)
      let K : ℕ := max (4 * (SqrtTwelveRate.Y n) ^ 2) (128 * s ^ 2 * (e₀ + 1))
      (K : ℝ) ≤ overhead C₂ n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
  obtain ⟨C_cs, hC_cs0, hC_cs⟩ := const_le_overhead (8 * (c_s : ℝ) + 1)
  refine ⟨2 * C_cs + 2 * C₀ + 32, by linarith, fun {n s h₀ h₁ H_W H_C} hn hs hh₀ hh₁ hHW hHC => ?_⟩
  intro e₀ K
  have hn1 : 1 < n := by omega
  have hY1 : (1 : ℝ) ≤ (SqrtTwelveRate.Y n : ℝ) := by
    exact_mod_cast (Nat.one_le_pow (SqrtTwelveRate.g n) (SqrtTwelveRate.B n) (by
      have := B_ge_five hn1; omega))
  have hYsq : (1 : ℝ) ≤ (SqrtTwelveRate.Y n : ℝ) ^ 2 := one_le_pow₀ hY1
  have hovC0 : 1 ≤ overhead C₀ n := one_le_overhead (by linarith)
  have hov4 : (n : ℝ) ≤ overhead 4 n := nat_le_overhead_four (by omega)
  have hsqn_le : √(n : ℝ) ≤ overhead 4 n := by
    have h1 : √(n : ℝ) ≤ (n : ℝ) := by
      have : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn1.le)
      nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n)]
    linarith
  have hd_le : (SqrtTwelveRate.d n : ℝ) ≤ 4 * overhead 4 n := by
    have := d_le_four_sqrt hn; linarith
  have h4_le : (4 : ℝ) ≤ overhead 2 n := by
    have h2 := two_le_overhead (C := 1) (n := n) le_rfl (by omega)
    have hpow := overhead_pow 1 n 2
    have : (2 : ℝ) ^ 2 ≤ (overhead 1 n) ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
    norm_num at this hpow
    linarith
  have h128_le : (128 : ℝ) ≤ overhead 7 n := by
    have h2 := two_le_overhead (C := 1) (n := n) le_rfl (by omega)
    have hpow := overhead_pow 1 n 7
    have : (2 : ℝ) ^ 7 ≤ (overhead 1 n) ^ 7 := pow_le_pow_left₀ (by norm_num) h2 7
    norm_num at this hpow
    linarith
  have hs_le : (s : ℝ) ≤ overhead (C_cs + 4) n := by
    have hs1 : (s : ℝ) ≤ (c_s : ℝ) * ((SqrtTwelveRate.a n : ℝ) +
        (SqrtTwelveRate.g n : ℝ) * (SqrtTwelveRate.d n : ℝ)) := by exact_mod_cast hs
    have ha := a_le_two_sqrt hn1
    have hgd := g_mul_d_le_six_sqrt hn
    have hs2 : (s : ℝ) ≤ (8 * (c_s : ℝ) + 1) * √(n : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) c_s, Real.sqrt_nonneg (n : ℝ)]
    calc (s : ℝ) ≤ (8 * (c_s : ℝ) + 1) * √(n : ℝ) := hs2
      _ ≤ overhead C_cs n * overhead 4 n :=
        mul_le_mul (hC_cs (by omega)) hsqn_le (Real.sqrt_nonneg _) (overhead_pos _ _).le
      _ = overhead (C_cs + 4) n := overhead_mul _ _ _
  -- Bound `e₀ + 1 ≤ overhead (2 * C₀ + 12) n * Y^2`
  have he₀ : ((e₀ + 1 : ℕ) : ℝ) ≤ overhead (2 * C₀ + 12) n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
    have hHC2 : ((H_C + 2 : ℕ) : ℝ) ≤ 3 * overhead C₀ n := by
      push_cast; linarith
    have hterm1 : (h₀ : ℝ) * (H_W : ℝ) ^ 2 ≤
        16 * overhead 4 n * (overhead C₀ n) ^ 2 * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
      have hh0' : (h₀ : ℝ) ≤ 16 * overhead 4 n := by
        have : (h₀ : ℝ) ≤ 4 * (SqrtTwelveRate.d n : ℝ) := by exact_mod_cast hh₀
        linarith
      have hHW2 : (H_W : ℝ) ^ 2 ≤ (SqrtTwelveRate.Y n : ℝ) ^ 2 * (overhead C₀ n) ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hHW 2
      calc (h₀ : ℝ) * (H_W : ℝ) ^ 2
          ≤ (16 * overhead 4 n) * ((SqrtTwelveRate.Y n : ℝ) ^ 2 * (overhead C₀ n) ^ 2) :=
            mul_le_mul hh0' hHW2 (sq_nonneg _) (mul_nonneg (by norm_num) (overhead_pos _ _).le)
        _ = 16 * overhead 4 n * (overhead C₀ n) ^ 2 * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by ring
    have hterm2 : ((H_C + 2 : ℕ) : ℝ) ^ 2 * ((h₁ : ℝ) * (SqrtTwelveRate.Y n : ℝ) ^ 2) ≤
        36 * overhead 4 n * (overhead C₀ n) ^ 2 * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
      have hh1' : (h₁ : ℝ) ≤ 4 * overhead 4 n := by
        have : (h₁ : ℝ) ≤ (SqrtTwelveRate.d n : ℝ) := by exact_mod_cast hh₁
        linarith
      have hHC2sq : ((H_C + 2 : ℕ) : ℝ) ^ 2 ≤ 9 * (overhead C₀ n) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hHC2 2
        linarith [show (3 * overhead C₀ n) ^ 2 = 9 * (overhead C₀ n) ^ 2 by ring]
      calc ((H_C + 2 : ℕ) : ℝ) ^ 2 * ((h₁ : ℝ) * (SqrtTwelveRate.Y n : ℝ) ^ 2)
          ≤ (9 * (overhead C₀ n) ^ 2) * ((4 * overhead 4 n) * (SqrtTwelveRate.Y n : ℝ) ^ 2) :=
            mul_le_mul hHC2sq (mul_le_mul_of_nonneg_right hh1' (sq_nonneg _))
              (by positivity) (mul_nonneg (by norm_num) (sq_nonneg _))
        _ = 36 * overhead 4 n * (overhead C₀ n) ^ 2 * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by ring
    have h1_le : (1 : ℝ) ≤ overhead 4 n * (overhead C₀ n) ^ 2 * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
      have h1a : 1 ≤ overhead 4 n := one_le_overhead (by norm_num)
      have h1b : 1 ≤ (overhead C₀ n) ^ 2 := one_le_pow₀ hovC0
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1a h1b) hYsq
    have h53 : (53 : ℝ) ≤ overhead 8 n := by
      have : (53 : ℝ) ≤ 128 := by norm_num
      exact this.trans (h128_le.trans (overhead_mono (by norm_num)))
    have hsum : ((e₀ + 1 : ℕ) : ℝ) ≤
        53 * overhead 4 n * (overhead C₀ n) ^ 2 * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
      have hterm2' : ((H_C : ℝ) + 2) ^ 2 * ((h₁ : ℝ) * (SqrtTwelveRate.Y n : ℝ) ^ 2) ≤
          36 * overhead 4 n * (overhead C₀ n) ^ 2 * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
        simpa [Nat.cast_add, Nat.cast_ofNat] using hterm2
      unfold e₀; push_cast; linarith
    have hpow2 : (overhead C₀ n) ^ 2 = overhead (2 * C₀) n := by
      rw [overhead_pow]; congr 1; ring
    calc ((e₀ + 1 : ℕ) : ℝ)
        ≤ 53 * overhead 4 n * (overhead C₀ n) ^ 2 * (SqrtTwelveRate.Y n : ℝ) ^ 2 := hsum
      _ ≤ (overhead 8 n * overhead 4 n * overhead (2 * C₀) n) * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
          rw [hpow2]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h53 (overhead_pos _ _).le)
              (overhead_pos _ _).le)
            (sq_nonneg _)
      _ = overhead (2 * C₀ + 12) n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
          rw [overhead_mul, overhead_mul]; congr 1; ring
  -- Combine `K = max (4 * Y^2) (128 * s^2 * (e₀ + 1))`
  unfold K
  rw [Nat.cast_max]
  refine max_le ?_ ?_
  · push_cast
    have h4' : (4 : ℝ) ≤ overhead (2 * C_cs + 2 * C₀ + 32) n :=
      h4_le.trans (overhead_mono (by linarith))
    exact mul_le_mul_of_nonneg_right h4' (sq_nonneg _)
  · push_cast
    have hs2 : (s : ℝ) ^ 2 ≤ overhead (2 * C_cs + 8) n := by
      calc (s : ℝ) ^ 2 ≤ (overhead (C_cs + 4) n) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hs_le 2
        _ = overhead (2 * C_cs + 8) n := by rw [overhead_pow]; congr 1; ring
    have he₀' : ((e₀ : ℝ) + 1) ≤ overhead (2 * C₀ + 12) n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
      simpa [Nat.cast_add, Nat.cast_one] using he₀
    calc 128 * (s : ℝ) ^ 2 * ((e₀ : ℝ) + 1)
        ≤ (overhead 7 n * overhead (2 * C_cs + 8) n) *
            (overhead (2 * C₀ + 12) n * (SqrtTwelveRate.Y n : ℝ) ^ 2) :=
          mul_le_mul (mul_le_mul h128_le hs2 (sq_nonneg _) (overhead_pos _ _).le)
            he₀' (by positivity) (mul_nonneg (overhead_pos _ _).le (overhead_pos _ _).le)
      _ = overhead (2 * C_cs + 2 * C₀ + 27) n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
          rw [← mul_assoc, overhead_mul, overhead_mul]; congr 1; ring
      _ ≤ overhead (2 * C_cs + 2 * C₀ + 32) n * (SqrtTwelveRate.Y n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (overhead_mono (by linarith)) (sq_nonneg _)

/-- **Interpolation node count bound (`nodes_N_le_overhead_Y_sq`)**:
For `N = 1 + E_* + 3 * K * r₀ * J₀` (`lifting.tex` eq. `eq:nodes`),
when `K ≤ overhead C_K n * (Y n)^2`, `E_* ≤ overhead C_E n * (Y n)^2`,
`r₀ ≤ (s_var + 1)^2` with `s_var ≤ 114 * √n`, and `J₀ ≤ overhead C_J n`,
we have `(N : ℝ) ≤ overhead C_N n * (Y n)^2` for ALL `n ≥ 4`! -/
theorem nodes_N_le_overhead_Y_sq {C_K C_E C_J : ℝ} (hCK : 0 ≤ C_K) (hCE : 0 ≤ C_E) (hCJ : 0 ≤ C_J) :
    ∃ C_N : ℝ, 0 ≤ C_N ∧ ∀ {n K E_max r₀ J₀ s_var : ℕ}, 4 ≤ n →
      (K : ℝ) ≤ overhead C_K n * (SqrtTwelveRate.Y n : ℝ) ^ 2 →
      (E_max : ℝ) ≤ overhead C_E n * (SqrtTwelveRate.Y n : ℝ) ^ 2 →
      (s_var : ℝ) ≤ 114 * √(n : ℝ) →
      r₀ ≤ (s_var + 1) ^ 2 →
      (J₀ : ℝ) ≤ overhead C_J n →
      ((1 + E_max + 3 * K * r₀ * J₀ : ℕ) : ℝ) ≤
        overhead C_N n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
  refine ⟨max C_E (C_K + C_J + 24) + 2, by positivity,
    fun {n K E_max r₀ J₀ s_var} hn hK hE hs hr₀ hJ => ?_⟩
  have hn1 : 1 < n := by omega
  have hY1 : (1 : ℝ) ≤ (SqrtTwelveRate.Y n : ℝ) := by
    exact_mod_cast (Nat.one_le_pow (SqrtTwelveRate.g n) (SqrtTwelveRate.B n) (by
      have := B_ge_five hn1; omega))
  have hYsq : (1 : ℝ) ≤ (SqrtTwelveRate.Y n : ℝ) ^ 2 := one_le_pow₀ hY1
  have hsqn : (2 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn
  have h115 : ((s_var + 1 : ℕ) : ℝ) ≤ 115 * √(n : ℝ) := by push_cast; linarith
  have h3_115sq : (3 * 115 ^ 2 : ℝ) ≤ overhead 16 n := by
    have h2 := two_le_overhead (C := 1) (n := n) le_rfl (by omega)
    have hpow := overhead_pow 1 n 16
    have h16 : (2 : ℝ) ^ 16 ≤ (overhead 1 n) ^ 16 := pow_le_pow_left₀ (by norm_num) h2 16
    norm_num at h16 hpow
    linarith
  have h3r₀ : (3 * (r₀ : ℝ)) ≤ overhead 24 n := by
    have hr₀' : (r₀ : ℝ) ≤ ((s_var + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hr₀
    have hsq : ((s_var + 1 : ℕ) : ℝ) ^ 2 ≤ (115 * √(n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h115 2
    have hn_le : (n : ℝ) ≤ overhead 4 n := nat_le_overhead_four (by omega)
    have h48 : overhead 4 n ≤ overhead 8 n := overhead_mono (by norm_num)
    calc 3 * (r₀ : ℝ)
        ≤ 3 * (115 * √(n : ℝ)) ^ 2 := by linarith
      _ = (3 * 115 ^ 2) * (n : ℝ) := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      _ ≤ overhead 16 n * overhead 8 n :=
        mul_le_mul h3_115sq (hn_le.trans h48) (by positivity) (overhead_pos _ _).le
      _ = overhead 24 n := by rw [overhead_mul]; norm_num
  have hterm : (3 * (K : ℝ) * (r₀ : ℝ) * (J₀ : ℝ)) ≤
      overhead (C_K + C_J + 24) n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
    calc 3 * (K : ℝ) * (r₀ : ℝ) * (J₀ : ℝ)
        = (3 * (r₀ : ℝ)) * (J₀ : ℝ) * (K : ℝ) := by ring
      _ ≤ (overhead 24 n * overhead C_J n) * (overhead C_K n * (SqrtTwelveRate.Y n : ℝ) ^ 2) :=
          mul_le_mul (mul_le_mul h3r₀ hJ (Nat.cast_nonneg _) (overhead_pos _ _).le) hK
            (Nat.cast_nonneg _) (mul_nonneg (overhead_pos _ _).le (overhead_pos _ _).le)
      _ = overhead (C_K + C_J + 24) n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
          rw [← mul_assoc, overhead_mul, overhead_mul]; congr 1; ring
  have hC : max C_E (C_K + C_J + 24) ≥ 0 := le_trans hCE (le_max_left _ _)
  have hM1 : (1 : ℝ) ≤ overhead (max C_E (C_K + C_J + 24)) n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
    have := one_le_overhead (n := n) hC
    nlinarith
  have hME : (E_max : ℝ) ≤ overhead (max C_E (C_K + C_J + 24)) n * (SqrtTwelveRate.Y n : ℝ) ^ 2 :=
    hE.trans (mul_le_mul_of_nonneg_right (overhead_mono (le_max_left _ _)) (sq_nonneg _))
  have hMT : 3 * (K : ℝ) * (r₀ : ℝ) * (J₀ : ℝ) ≤
      overhead (max C_E (C_K + C_J + 24)) n * (SqrtTwelveRate.Y n : ℝ) ^ 2 :=
    hterm.trans (mul_le_mul_of_nonneg_right (overhead_mono (le_max_right _ _)) (sq_nonneg _))
  have h3_le : (3 : ℝ) ≤ overhead 2 n := by
    have h2 := two_le_overhead (C := 1) (n := n) le_rfl (by omega)
    have hpow := overhead_pow 1 n 2
    have : (2 : ℝ) ^ 2 ≤ (overhead 1 n) ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
    norm_num at this hpow
    linarith
  push_cast
  calc 1 + (E_max : ℝ) + 3 * (K : ℝ) * (r₀ : ℝ) * (J₀ : ℝ)
      ≤ 3 * (overhead (max C_E (C_K + C_J + 24)) n * (SqrtTwelveRate.Y n : ℝ) ^ 2) := by linarith
    _ ≤ overhead 2 n * (overhead (max C_E (C_K + C_J + 24)) n * (SqrtTwelveRate.Y n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right h3_le (by positivity [overhead_pos (max C_E (C_K + C_J + 24)) n])
    _ = overhead (max C_E (C_K + C_J + 24) + 2) n * (SqrtTwelveRate.Y n : ℝ) ^ 2 := by
        rw [← mul_assoc, overhead_mul]; congr 1; ring

/-- Helper: if `(X : ℝ) ≤ overhead C n` (`C ≥ 1`, `n ≥ 4`), then its bit-length
`Nat.clog 2 (X + 1)` satisfies `(Nat.clog 2 (X + 1) : ℝ) ≤ C * √n + 2 ≤ overhead (C + 4) n`! -/
theorem bitlength_le_overhead_of_val_le {C : ℝ} (hC : 1 ≤ C) {n X : ℕ} (hn : 4 ≤ n)
    (hX : (X : ℝ) ≤ overhead C n) :
    (Nat.clog 2 (X + 1) : ℝ) ≤ overhead (C + 4) n := by
  have hsqn : (2 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn
  have h2C : 1 ≤ overhead C n := one_le_overhead (by linarith)
  have hX1 : ((X + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (C * √(n : ℝ) + 1) := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    push_cast
    unfold overhead at hX h2C
    linarith
  have hceil : Nat.clog 2 (X + 1) ≤ Nat.ceil (C * √(n : ℝ) + 1) := by
    apply Nat.clog_le_of_le_pow
    have h1 : ((X + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil (C * √(n : ℝ) + 1) : ℕ) := by
      rw [← Real.rpow_natCast]
      exact hX1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _))
    exact_mod_cast h1
  have hclog_r : (Nat.clog 2 (X + 1) : ℝ) ≤ C * √(n : ℝ) + 2 := by
    have h1 : (Nat.clog 2 (X + 1) : ℝ) ≤ (Nat.ceil (C * √(n : ℝ) + 1) : ℝ) := by exact_mod_cast hceil
    have h2 : (Nat.ceil (C * √(n : ℝ) + 1) : ℝ) < C * √(n : ℝ) + 1 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  have hlin : C * √(n : ℝ) + 2 ≤ overhead (C + 4) n := by
    have hexp : C * √(n : ℝ) + 2 ≤ (C + 1) * √(n : ℝ) := by nlinarith
    have hC1 : (C + 1) * √(n : ℝ) ≤ (2 : ℝ) ^ ((C + 1) * √(n : ℝ)) := by
      have hx : 0 ≤ (C + 1) * √(n : ℝ) := by positivity
      have hl : (1 : ℝ) / 2 ≤ Real.log 2 := log_two_lower
      have h2x : (2 : ℝ) ^ ((C + 1) * √(n : ℝ)) = Real.exp ((C + 1) * √(n : ℝ) * Real.log 2) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      have hquad := Real.quadratic_le_exp_of_nonneg (show 0 ≤ (C + 1) * √(n : ℝ) * Real.log 2 by positivity)
      have h1 : (C + 1) * √(n : ℝ) * (1 / 2) ≤ (C + 1) * √(n : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hl hx
      have h2 : ((C + 1) * √(n : ℝ) * (1 / 2)) ^ 2 ≤ ((C + 1) * √(n : ℝ) * Real.log 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      have h_id : ((C + 1) * √(n : ℝ) * (1 / 2)) ^ 2 = ((C + 1) * √(n : ℝ)) ^ 2 / 4 := by ring
      have hpoly : (C + 1) * √(n : ℝ) ≤
          1 + (C + 1) * √(n : ℝ) * (1 / 2) + ((C + 1) * √(n : ℝ)) ^ 2 / 8 := by
        nlinarith [sq_nonneg ((C + 1) * √(n : ℝ) - 2)]
      rw [h2x]
      linarith [hquad, h1, h2, h_id, hpoly]
    exact hexp.trans (hC1.trans (overhead_mono (by linarith)))
  linarith

/-- **Shell cutoff bound (`shellCutoff_le_overhead`)**:
For `h ≤ 15 * d n` (covering all active coordinates at a level),
`H_h = shellCutoff (A n) h ≤ overhead 18 n` for ALL `n ≥ 4`! -/
theorem shellCutoff_le_overhead {n h : ℕ} (hn : 4 ≤ n) (hh : h ≤ 15 * SqrtTwelveRate.d n) :
    (shellCutoff (SqrtTwelveRate.A n) h : ℝ) ≤ overhead 18 n := by
  have hn1 : 1 < n := by omega
  have hsqn : (2 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn
  have hB : (SqrtTwelveRate.B n : ℝ) ≤ (2 : ℝ) ^ (√(n : ℝ) + 3) := B_le_overhead hn1
  have hcut : shellCutoff (SqrtTwelveRate.A n) h ≤ 2 * h * (SqrtTwelveRate.B n) ^ 2 := by
    unfold shellCutoff SqrtTwelveRate.B
    have hmul : h * (4 * (SqrtTwelveRate.A n ^ 2 + 1)) ^ 2 =
        16 * (h * (SqrtTwelveRate.A n ^ 2 + 1) ^ 2) := by ring
    have hrhs : 2 * h * (SqrtTwelveRate.A n ^ 2 + 1) ^ 2 =
        2 * (h * (SqrtTwelveRate.A n ^ 2 + 1) ^ 2) := by ring
    rw [hmul, hrhs]
    omega
  have hcut_r : (shellCutoff (SqrtTwelveRate.A n) h : ℝ) ≤
      2 * (h : ℝ) * (SqrtTwelveRate.B n : ℝ) ^ 2 := by exact_mod_cast hcut
  have hh_r : (h : ℝ) ≤ 60 * √(n : ℝ) := by
    have : (h : ℝ) ≤ 15 * (SqrtTwelveRate.d n : ℝ) := by exact_mod_cast hh
    have := d_le_four_sqrt hn
    linarith
  have h120 : 120 * √(n : ℝ) ≤ overhead 9 n := by
    have h60 : (60 : ℝ) ≤ overhead 6 n := by
      have h2 := two_le_overhead (C := 1) (n := n) le_rfl (by omega)
      have hpow := overhead_pow 1 n 6
      have : (2 : ℝ) ^ 6 ≤ (overhead 1 n) ^ 6 := pow_le_pow_left₀ (by norm_num) h2 6
      norm_num at this hpow; linarith
    have h2sq : 2 * √(n : ℝ) ≤ overhead 3 n := by
      have h1 : √(n : ℝ) ≤ (n : ℝ) := by
        have : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn1.le)
        nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n)]
      have h2 : 2 * √(n : ℝ) ≤ Real.exp (3 * √(n : ℝ) * Real.log 2) := by
        have hl : (1 : ℝ) / 2 ≤ Real.log 2 := log_two_lower
        have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 3 * √(n : ℝ) * Real.log 2 by positivity)
        have : (3 / 2 : ℝ) * √(n : ℝ) ≤ 3 * √(n : ℝ) * Real.log 2 := by nlinarith
        nlinarith [sq_nonneg (3 * √(n : ℝ) * Real.log 2)]
      calc 2 * √(n : ℝ) ≤ Real.exp (3 * √(n : ℝ) * Real.log 2) := h2
        _ = overhead 3 n := by
          unfold overhead
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2)]
    calc 120 * √(n : ℝ) = 60 * (2 * √(n : ℝ)) := by ring
      _ ≤ overhead 6 n * overhead 3 n := mul_le_mul h60 h2sq (by positivity) (overhead_pos _ _).le
      _ = overhead 9 n := by rw [overhead_mul]; norm_num
  have hB2 : (SqrtTwelveRate.B n : ℝ) ^ 2 ≤ overhead 9 n := by
    calc (SqrtTwelveRate.B n : ℝ) ^ 2
        ≤ ((2 : ℝ) ^ (√(n : ℝ) + 3)) ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hB 2
      _ = (2 : ℝ) ^ (2 * √(n : ℝ) + 6) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1; ring
      _ ≤ overhead 9 n := by
          unfold overhead
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          linarith
  calc (shellCutoff (SqrtTwelveRate.A n) h : ℝ)
      ≤ 2 * (h : ℝ) * (SqrtTwelveRate.B n : ℝ) ^ 2 := hcut_r
    _ ≤ (120 * √(n : ℝ)) * (SqrtTwelveRate.B n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ ≤ overhead 9 n * overhead 9 n := mul_le_mul h120 hB2 (sq_nonneg _) (overhead_pos _ _).le
    _ = overhead 18 n := by rw [overhead_mul]; norm_num

/-- **Short-record bit-length bounds (`short_record_bitlengths_le_overhead`)**:
Every short-record bound (`J₀`, `H_h`, `V_*`, and `M₀ = p^(e+1)`) has bit-length
`Nat.clog 2 (· + 1) ≤ overhead C₃ n` for all `n ≥ 4` (and in particular for `n = bits q`, `q ≥ 2`)! -/
theorem short_record_bitlengths_le_overhead {C_J C_V C_D : ℝ}
    (hCJ : 1 ≤ C_J) (hCV : 1 ≤ C_V) (hCD : 1 ≤ C_D) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ {n h J₀ V_star p e D_w : ℕ}, 4 ≤ n →
      h ≤ 15 * SqrtTwelveRate.d n →
      (J₀ : ℝ) ≤ overhead C_J n →
      (V_star : ℝ) ≤ overhead C_V n →
      p ≤ 2 ^ n →
      p ^ e ≤ D_w →
      (Nat.clog 2 (D_w + 1) : ℝ) ≤ overhead C_D n →
      (Nat.clog 2 (J₀ + 1) : ℝ) ≤ overhead C₃ n ∧
      (Nat.clog 2 (shellCutoff (SqrtTwelveRate.A n) h + 1) : ℝ) ≤ overhead C₃ n ∧
      (Nat.clog 2 (V_star + 1) : ℝ) ≤ overhead C₃ n ∧
      (Nat.clog 2 (p ^ (e + 1) + 1) : ℝ) ≤ overhead C₃ n := by
  let C_max : ℝ := max (max (C_J + 4) (C_V + 4)) (max 22 (max C_D 4 + 2))
  refine ⟨C_max, by positivity, fun {n h J₀ V_star p e D_w} hn hh hJ hV hp hpe hDw => ?_⟩
  have h1 : (Nat.clog 2 (J₀ + 1) : ℝ) ≤ overhead C_max n :=
    (bitlength_le_overhead_of_val_le hCJ hn hJ).trans
      (overhead_mono (le_trans (le_max_left _ _) (le_max_left _ _)))
  have h2 : (Nat.clog 2 (shellCutoff (SqrtTwelveRate.A n) h + 1) : ℝ) ≤ overhead C_max n :=
    (bitlength_le_overhead_of_val_le (by norm_num : (1 : ℝ) ≤ 18) hn
      (shellCutoff_le_overhead hn hh)).trans
      (overhead_mono (by
        have h22 : (18 : ℝ) + 4 = 22 := by norm_num
        rw [h22]
        exact le_trans (le_max_left _ _) (le_max_right _ _)))
  have h3 : (Nat.clog 2 (V_star + 1) : ℝ) ≤ overhead C_max n :=
    (bitlength_le_overhead_of_val_le hCV hn hV).trans
      (overhead_mono (le_trans (le_max_right _ _) (le_max_left _ _)))
  -- Bound `Nat.clog 2 (p^(e+1) + 1) ≤ n + Nat.clog 2 (D_w + 1) + 1`
  have hM0_le : p ^ (e + 1) + 1 ≤ 2 ^ (n + Nat.clog 2 (D_w + 1) + 1) := by
    have hD_pow : D_w + 1 ≤ 2 ^ Nat.clog 2 (D_w + 1) := Nat.le_pow_clog (by decide : 1 < 2) _
    have hpe1 : p ^ (e + 1) ≤ 2 ^ n * D_w := by
      rw [pow_succ']
      exact Nat.mul_le_mul hp hpe
    calc p ^ (e + 1) + 1
        ≤ 2 ^ n * D_w + 2 ^ n := by
          have : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
          omega
      _ = 2 ^ n * (D_w + 1) := by ring
      _ ≤ 2 ^ n * 2 ^ Nat.clog 2 (D_w + 1) := Nat.mul_le_mul_left _ hD_pow
      _ = 2 ^ (n + Nat.clog 2 (D_w + 1)) := (pow_add 2 n _).symm
      _ ≤ 2 ^ (n + Nat.clog 2 (D_w + 1) + 1) :=
          Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  have hclog_M0 : Nat.clog 2 (p ^ (e + 1) + 1) ≤ n + Nat.clog 2 (D_w + 1) + 1 :=
    Nat.clog_le_of_le_pow hM0_le
  have h4 : (Nat.clog 2 (p ^ (e + 1) + 1) : ℝ) ≤ overhead C_max n := by
    have hclog_r : (Nat.clog 2 (p ^ (e + 1) + 1) : ℝ) ≤
        (n : ℝ) + (Nat.clog 2 (D_w + 1) : ℝ) + 1 := by exact_mod_cast hclog_M0
    have hn_le : (n : ℝ) ≤ overhead 4 n := nat_le_overhead_four (by omega)
    have hsum_le : (n : ℝ) + (Nat.clog 2 (D_w + 1) : ℝ) + 1 ≤
        3 * overhead (max C_D 4) n := by
      have ha : (n : ℝ) ≤ overhead (max C_D 4) n := hn_le.trans (overhead_mono (le_max_right _ _))
      have hb : (Nat.clog 2 (D_w + 1) : ℝ) ≤ overhead (max C_D 4) n :=
        hDw.trans (overhead_mono (le_max_left _ _))
      have hc : (1 : ℝ) ≤ overhead (max C_D 4) n := one_le_overhead (by positivity)
      linarith
    have h3_le : (3 : ℝ) ≤ overhead 2 n := by
      have h2' := two_le_overhead (C := 1) (n := n) le_rfl (by omega)
      have hpow := overhead_pow 1 n 2
      have : (2 : ℝ) ^ 2 ≤ (overhead 1 n) ^ 2 := pow_le_pow_left₀ (by norm_num) h2' 2
      norm_num at this hpow; linarith
    calc (Nat.clog 2 (p ^ (e + 1) + 1) : ℝ)
        ≤ 3 * overhead (max C_D 4) n := hclog_r.trans hsum_le
      _ ≤ overhead 2 n * overhead (max C_D 4) n :=
        mul_le_mul_of_nonneg_right h3_le (overhead_pos _ _).le
      _ = overhead (max C_D 4 + 2) n := by rw [overhead_mul]; congr 1; ring
      _ ≤ overhead C_max n :=
        overhead_mono (le_trans (le_max_right _ _) (le_max_right _ _))
  exact ⟨h1, h2, h3, h4⟩

end ParameterBounds

end Sqrt12.TateSphereBridge

#print axioms Sqrt12.TateSphereBridge.exists_cleared_shell_weights
#print axioms Sqrt12.TateSphereBridge.ClearedShellWeights.sum_paths
#print axioms Sqrt12.TateSphereBridge.top_mem_topBall
#print axioms Sqrt12.TateSphereBridge.assemble_bound_of_repDomain
#print axioms Sqrt12.TateSphereBridge.paritySub_value
#print axioms Sqrt12.TateSphereBridge.parityEquiv
#print axioms Sqrt12.TateSphereBridge.paritySub_reflect
#print axioms Sqrt12.TateSphereBridge.sum_sectorTerm_eq_cone
#print axioms Sqrt12.TateSphereBridge.front_sector_shell_weighted_eq
#print axioms Sqrt12.TateSphereBridge.off_face_sector_shell_weighted_eq
#print axioms Sqrt12.TateSphereBridge.lemma_6_2_multi_factor_cleared
#print axioms Sqrt12.TateSphereBridge.chainWeight_ne_zero_iff
#print axioms Sqrt12.TateSphereBridge.sphereSum_eq_chain_normalForm
#print axioms Sqrt12.TateSphereBridge.tate_net_eq_theta_sum
#print axioms Sqrt12.TateSphereBridge.tate_regular_eq_sector_sum
#print axioms Sqrt12.TateSphereBridge.shiftedGroupPoly_eval
#print axioms Sqrt12.TateSphereBridge.shiftedGroupPoly_natDegree_le
#print axioms Sqrt12.TateSphereBridge.shiftedGroupPoly_coeff_eq
#print axioms Sqrt12.TateSphereBridge.group_recovery_exact
#print axioms Sqrt12.TateSphereBridge.LiftedGroupSpec.recover_eq_trunc
#print axioms Sqrt12.TateSphereBridge.ChainStepRecoverySpec.reconstruct_eq
#print axioms Sqrt12.TateSphereBridge.sphereSum_eq_lifted_interpolated
#print axioms Sqrt12.TateSphereBridge.group_count_le_overhead
#print axioms Sqrt12.TateSphereBridge.summation_vars_le_sqrt
#print axioms Sqrt12.TateSphereBridge.truncation_K_le_overhead_Y_sq
#print axioms Sqrt12.TateSphereBridge.nodes_N_le_overhead_Y_sq
#print axioms Sqrt12.TateSphereBridge.shellCutoff_le_overhead
#print axioms Sqrt12.TateSphereBridge.short_record_bitlengths_le_overhead
