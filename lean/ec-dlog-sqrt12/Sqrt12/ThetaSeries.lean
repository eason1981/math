import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.ModularForms.QExpansion
import Sqrt12.WeilModule

set_option maxHeartbeats 400000

/-!
# Theta series for the residue-shell lattice `L_B^h`

This file constructs:
* The 1D shifted theta series `theta1D B u τ` with holomorphicity, limit at `∞`,
  and Poisson transformation under `S` (via `Complex.tsum_exp_neg_quadratic`),
* The 1-copy (`h = 1`) lattice theta series `theta1 A δ τ` and its `T` and `S` laws,
* The `h`-copy lattice theta series `theta A h δ τ`, its full `weilSubgroup A h` law,
  boundedness of all translates at `∞`, constant term at cusp `0`, and common multiplier
  on `Γ₁(N₀)` for linear combinations of integral cosets `deltaZ A h z`,
* The `q`-expansion of `theta A h (deltaZ A h z)` in terms of `shellCountNat A h z j`
  and the factoring bound when low-degree coefficients vanish.
-/

noncomputable section

namespace Sqrt12.Theta

open Complex Real Filter Topology ModularForm SlashAction Function
open UpperHalfPlane hiding I
open Sqrt12.Weil
open scoped Real UpperHalfPlane ModularForm MatrixGroups Manifold

/-! ### Elementary summability and geometric-sum helpers -/

lemma norm_cexp_two_pi_I_mul_sq (τ : ℂ) (x : ℝ) :
    ‖Complex.exp (2 * π * I * τ * (x : ℂ) ^ 2)‖ = Real.exp (-2 * π * τ.im * x ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  have h1 : (2 * π * I * τ * (x : ℂ) ^ 2 : ℂ) = ((2 * π * x ^ 2 : ℝ) : ℂ) * (I * τ) := by
    push_cast; ring
  rw [h1, Complex.re_ofReal_mul, Complex.I_mul_re]
  ring

lemma summable_real_pow_natAbs {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun p : ℤ => r ^ p.natAbs) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simpa using summable_geometric_of_lt_one hr0 hr1
  · simpa using summable_geometric_of_lt_one hr0 hr1

lemma summable_prod_of_fintype_left {β γ : Type*} [Fintype β] {g : β × γ → ℝ}
    (hg : ∀ b, Summable (fun c => g (b, c))) : Summable g := by
  classical
  have h1 : ∀ b : β, Summable (fun p : β × γ => if p.1 = b then g p else 0) := by
    intro b
    have hinj : Function.Injective (Prod.mk b : γ → β × γ) := fun _ _ h => (Prod.mk.inj h).2
    rw [← hinj.summable_iff (by
      intro p hp
      simp only [Set.mem_range, not_exists] at hp
      rw [if_neg (fun h => hp p.2 (Prod.ext h.symm rfl))])]
    simpa [Function.comp_def] using hg b
  have h2 := summable_sum (s := Finset.univ)
    (f := fun b (p : β × γ) => if p.1 = b then g p else 0) fun b _ => h1 b
  refine h2.congr fun p => ?_
  simp

lemma summable_exp_neg_mul_linear_sq {c : ℝ} (hc : 0 < c) {B : ℕ} (hB : 0 < B) (u : ℝ) :
    Summable (fun p : ℤ => Real.exp (-c * ((B : ℝ) * (p : ℝ) + u) ^ 2)) := by
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hbound : ∀ p : ℤ,
      Real.exp (-c * ((B : ℝ) * (p : ℝ) + u) ^ 2) ≤
        Real.exp (c * (1 + |u|)) * (Real.exp (-c)) ^ p.natAbs := by
    intro p
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have habs_p : (p.natAbs : ℝ) ≤ |(B : ℝ) * (p : ℝ) + u| + |u| := by
      have h1 : (p.natAbs : ℝ) = |(p : ℝ)| := by simp [Int.cast_abs]
      have h2 : |(p : ℝ)| ≤ (B : ℝ) * |(p : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) hB1
      have h3 : (B : ℝ) * |(p : ℝ)| = |(B : ℝ) * (p : ℝ)| := by
        rw [abs_mul, Nat.abs_cast]
      have h4 : |(B : ℝ) * (p : ℝ)| ≤ |(B : ℝ) * (p : ℝ) + u| + |u| := by
        simpa [add_sub_cancel_right] using abs_sub ((B : ℝ) * (p : ℝ) + u) u
      linarith
    have hsq : |(B : ℝ) * (p : ℝ) + u| ≤ ((B : ℝ) * (p : ℝ) + u) ^ 2 + 1 := by
      have h := sq_nonneg (|(B : ℝ) * (p : ℝ) + u| - 1)
      have h' : |(B : ℝ) * (p : ℝ) + u| ^ 2 = ((B : ℝ) * (p : ℝ) + u) ^ 2 := sq_abs _
      nlinarith
    nlinarith
  have hdom : Summable (fun p : ℤ => Real.exp (c * (1 + |u|)) * (Real.exp (-c)) ^ p.natAbs) :=
    (summable_real_pow_natAbs (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))).mul_left _
  exact hdom.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hbound

lemma sum_exp_fin (B : ℕ) (hB : 0 < B) (m : ℤ) :
    ∑ k : Fin B, Complex.exp (-2 * π * I * ((k.val : ℂ) * (m : ℂ) / (B : ℂ))) =
      if (B : ℤ) ∣ m then (B : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (-2 * π * I * (m : ℂ) / (B : ℂ))
  have hsum : ∑ k : Fin B, Complex.exp (-2 * π * I * ((k.val : ℂ) * (m : ℂ) / (B : ℂ))) =
      ∑ k ∈ Finset.range B, ζ ^ k := by
    rw [Fin.sum_univ_eq_sum_range (f := fun k => Complex.exp (-2 * π * I * ((k : ℂ) * (m : ℂ) / (B : ℂ))))]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [ζ, ← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hsum]
  have hBne : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  by_cases hdvd : (B : ℤ) ∣ m
  · rw [if_pos hdvd]
    obtain ⟨q, rfl⟩ := hdvd
    have hζ : ζ = 1 := by
      simp only [ζ, Int.cast_mul, Int.cast_natCast]
      have harg : -2 * π * I * ((B : ℂ) * (q : ℂ)) / (B : ℂ) = ((-q : ℤ) : ℂ) * (2 * π * I) := by
        field_simp [hBne]
        push_cast
        ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I (-q)
    simp [hζ]
  · rw [if_neg hdvd]
    have hζne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have h2pi : (2 : ℂ) * π * I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hmEq : (-(m : ℂ)) = (B : ℂ) * (n : ℂ) := by
        have hmul := congrArg (· * (B : ℂ)) hn
        field_simp [hBne, h2pi] at hmul
        exact hmul
      have hmInt : -m = (B : ℤ) * n := by exact_mod_cast hmEq
      exact hdvd ⟨-n, by linarith⟩
    have hζB : ζ ^ B = 1 := by
      simp only [ζ, ← Complex.exp_nat_mul]
      have harg : (B : ℂ) * (-2 * π * I * (m : ℂ) / (B : ℂ)) = ((-m : ℤ) : ℂ) * (2 * π * I) := by
        field_simp [hBne]
        push_cast
        ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I (-m)
    have hgeom := geom_sum_mul ζ B
    rw [hζB, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζne)

/-! ### 1D shifted theta series `theta1D` -/

/-- One-dimensional shifted theta series `∑' p : ℤ, exp(2πi τ (Bp + u)^2)`. -/
def theta1D (B : ℕ) (u : ℝ) (τ : ℍ) : ℂ :=
  ∑' p : ℤ, Complex.exp (2 * π * I * (τ : ℂ) * (((B : ℝ) * (p : ℝ) + u : ℝ) : ℂ) ^ 2)

lemma summable_norm_theta1D {B : ℕ} (hB : 0 < B) (u : ℝ) (τ : ℍ) :
    Summable (fun p : ℤ =>
      ‖Complex.exp (2 * π * I * (τ : ℂ) * (((B : ℝ) * (p : ℝ) + u : ℝ) : ℂ) ^ 2)‖) := by
  have hc : 0 < 2 * π * τ.im := by positivity [Real.pi_pos, τ.im_pos]
  refine (summable_exp_neg_mul_linear_sq hc hB u).congr fun p => ?_
  rw [norm_cexp_two_pi_I_mul_sq, UpperHalfPlane.coe_im]
  congr 1
  ring

lemma summable_theta1D {B : ℕ} (hB : 0 < B) (u : ℝ) (τ : ℍ) :
    Summable (fun p : ℤ =>
      Complex.exp (2 * π * I * (τ : ℂ) * (((B : ℝ) * (p : ℝ) + u : ℝ) : ℂ) ^ 2)) :=
  (summable_norm_theta1D hB u τ).of_norm

lemma mdifferentiable_theta1D {B : ℕ} (hB : 0 < B) (u : ℝ) :
    MDiff (theta1D B u) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro w hw
  have hε : 0 < w.im / 2 := half_pos hw
  let U : Set ℂ := {z : ℂ | w.im / 2 < z.im}
  have hUopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hwU : w ∈ U := by change w.im / 2 < w.im; linarith
  have hdiffU : DifferentiableOn ℂ
      (fun z : ℂ => ∑' p : ℤ, Complex.exp (2 * π * I * z * (((B : ℝ) * (p : ℝ) + u : ℝ) : ℂ) ^ 2))
      U := by
    refine differentiableOn_tsum_of_summable_norm
      (u := fun p : ℤ => Real.exp (-(2 * π * (w.im / 2)) * ((B : ℝ) * (p : ℝ) + u) ^ 2))
      (summable_exp_neg_mul_linear_sq (by positivity [Real.pi_pos, hε]) hB u)
      (fun p => ?_) hUopen (fun p z hz => ?_)
    · fun_prop
    · rw [norm_cexp_two_pi_I_mul_sq]
      apply Real.exp_le_exp.mpr
      have hz' : 2 * π * (w.im / 2) ≤ 2 * π * z.im := by
        have h : w.im / 2 < z.im := hz
        nlinarith [Real.pi_pos]
      have hsq : 0 ≤ ((B : ℝ) * (p : ℝ) + u) ^ 2 := sq_nonneg _
      have hmul := mul_le_mul_of_nonneg_right hz' hsq
      linarith
  have hEq : (fun z : ℂ => theta1D B u (UpperHalfPlane.ofComplex z)) =ᶠ[𝓝 w]
      (fun z : ℂ => ∑' p : ℤ, Complex.exp (2 * π * I * z * (((B : ℝ) * (p : ℝ) + u : ℝ) : ℂ) ^ 2)) := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hw] with z hz
    simp only [theta1D, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  exact ((hdiffU.differentiableAt (hUopen.mem_nhds hwU)).congr_of_eventuallyEq hEq).differentiableWithinAt

/-- Limit of `theta1D B u τ` as `Im τ → ∞`: `1` if `u ∈ Bℤ`, `0` otherwise. -/
lemma tendsto_theta1D_atImInfty {B : ℕ} (hB : 0 < B) (u : ℝ) :
    Tendsto (theta1D B u) atImInfty
      (𝓝 (∑' p : ℤ, if (B : ℝ) * (p : ℝ) + u = 0 then (1 : ℂ) else 0)) := by
  have hbound : Summable (fun p : ℤ => Real.exp (-(2 * π) * ((B : ℝ) * (p : ℝ) + u) ^ 2)) :=
    summable_exp_neg_mul_linear_sq (by positivity [Real.pi_pos]) hB u
  refine tendsto_tsum_of_dominated_convergence hbound (fun p => ?_) ?_
  · by_cases hp : (B : ℝ) * (p : ℝ) + u = 0
    · simp only [hp, ↓reduceIte, Complex.ofReal_zero, sq, mul_zero, Complex.exp_zero]
      exact tendsto_const_nhds
    · simp only [hp, ↓reduceIte]
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hsq : 0 < ((B : ℝ) * (p : ℝ) + u) ^ 2 := sq_pos_of_ne_zero hp
      have hcoef : 0 < 2 * π * ((B : ℝ) * (p : ℝ) + u) ^ 2 := by positivity [Real.pi_pos]
      have ht : Tendsto (fun τ : ℍ => Real.exp (-(2 * π * ((B : ℝ) * (p : ℝ) + u) ^ 2) * τ.im))
          atImInfty (𝓝 0) := by
        have h1 : Tendsto (fun τ : ℍ => τ.im) atImInfty atTop := tendsto_comap
        have h2 : Tendsto (fun y : ℝ => -(2 * π * ((B : ℝ) * (p : ℝ) + u) ^ 2) * y) atTop atBot :=
          tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hcoef)
        exact Real.tendsto_exp_atBot.comp (h2.comp h1)
      refine ht.congr fun τ => ?_
      rw [norm_cexp_two_pi_I_mul_sq, UpperHalfPlane.coe_im]
      congr 1
      ring
  · rw [atImInfty, Filter.eventually_comap]
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy τ hτ p
    rw [norm_cexp_two_pi_I_mul_sq, UpperHalfPlane.coe_im, hτ]
    apply Real.exp_le_exp.mpr
    have hsq : 0 ≤ ((B : ℝ) * (p : ℝ) + u) ^ 2 := sq_nonneg _
    have h2 : 2 * π ≤ 2 * π * y := by nlinarith [Real.pi_pos]
    have hmul := mul_le_mul_of_nonneg_right h2 hsq
    linarith

/-- Poisson transformation of `theta1D B u` under `S : τ ↦ -1 / τ`. -/
lemma theta1D_S {B : ℕ} (hB : 0 < B) (u : ℝ) (τ : ℍ) :
    theta1D B u (ModularGroup.S • τ) =
      ((-I * (τ : ℂ)) / (2 * (B : ℂ) ^ 2)) ^ (1 / 2 : ℂ) *
        ∑' n : ℤ, Complex.exp
          (2 * π * I * (τ : ℂ) * ((n : ℂ) / (2 * (B : ℂ))) ^ 2 -
            2 * π * I * (u : ℂ) * (n : ℂ) / (B : ℂ)) := by
  let a : ℂ := (-I * (τ : ℂ)) / (2 * (B : ℂ) ^ 2)
  let b : ℂ := (-I * (u : ℂ)) / (B : ℂ)
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hBne : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have ha_re : 0 < a.re := by
    have h1 : a = (((2 * (B : ℝ) ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * (-I * (τ : ℂ)) := by
      simp only [a]
      push_cast
      ring
    rw [h1, Complex.re_ofReal_mul]
    have h2 : (-I * (τ : ℂ)).re = τ.im := by simp
    rw [h2]
    positivity [τ.im_pos]
  have ha_ne : a ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at ha_re
    exact lt_irrefl 0 ha_re
  have hapow_ne : a ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
    exact Or.inl ha_ne
  have hpois := Complex.tsum_exp_neg_quadratic ha_re b
  have hLHS : (∑' n : ℤ, Complex.exp (-π * a * (n : ℂ) ^ 2 + 2 * π * b * (n : ℂ))) =
      ∑' n : ℤ, Complex.exp
        (2 * π * I * (τ : ℂ) * ((n : ℂ) / (2 * (B : ℂ))) ^ 2 -
          2 * π * I * (u : ℂ) * (n : ℂ) / (B : ℂ)) := by
    refine tsum_congr fun n => ?_
    congr 1
    simp only [a, b]
    field_simp [hBne]
    ring
  have hRHS : (∑' n : ℤ, Complex.exp (-π / a * ((n : ℂ) + I * b) ^ 2)) =
      theta1D B u (ModularGroup.S • τ) := by
    simp only [theta1D, UpperHalfPlane.modular_S_smul]
    refine tsum_congr fun n => ?_
    congr 1
    have hτne : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
    simp only [a, b]
    push_cast
    field_simp [hBne, hτne, Complex.I_ne_zero]
    ring_nf
    simp [Complex.I_sq]
  rw [hLHS, hRHS] at hpois
  have hmul := congrArg (a ^ (1 / 2 : ℂ) * ·) hpois
  rw [← mul_assoc, mul_one_div_cancel hapow_ne, one_mul] at hmul
  exact hmul.symm

lemma summable_dual_1D {B : ℕ} (hB : 0 < B) (u : ℝ) (τ : ℍ) :
    Summable (fun n : ℤ => Complex.exp
      (2 * π * I * (τ : ℂ) * ((n : ℂ) / (2 * (B : ℂ))) ^ 2 -
        2 * π * I * (u : ℂ) * (n : ℂ) / (B : ℂ))) := by
  apply Summable.of_norm
  have hc : 0 < 2 * π * τ.im / (4 * (B : ℝ) ^ 2) := by
    have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
    positivity [Real.pi_pos, τ.im_pos]
  have hsum : Summable (fun n : ℤ => Real.exp (-(2 * π * τ.im / (4 * (B : ℝ) ^ 2)) * ((1 : ℕ) * (n : ℝ) + 0) ^ 2)) :=
    summable_exp_neg_mul_linear_sq hc Nat.one_pos 0
  refine hsum.congr fun n => ?_
  rw [Complex.norm_exp]
  congr 1
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have h1 : (2 * π * I * (τ : ℂ) * ((n : ℂ) / (2 * (B : ℂ))) ^ 2 -
      2 * π * I * (u : ℂ) * (n : ℂ) / (B : ℂ)).re =
      -2 * π * τ.im * (n : ℝ) ^ 2 / (4 * (B : ℝ) ^ 2) := by
    have hsplit : 2 * π * I * (τ : ℂ) * ((n : ℂ) / (2 * (B : ℂ))) ^ 2 -
        2 * π * I * (u : ℂ) * (n : ℂ) / (B : ℂ) =
        (((2 * π * (n : ℝ) ^ 2 / (4 * (B : ℝ) ^ 2) : ℝ) : ℂ) * (I * (τ : ℂ))) -
        (((2 * π * u * (n : ℝ) / (B : ℝ) : ℝ) : ℂ) * I) := by
      push_cast
      field_simp [Nat.cast_ne_zero.mpr hB.ne']
      ring
    rw [hsplit, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.I_mul_re, Complex.I_re, UpperHalfPlane.coe_im]
    ring
  rw [h1]
  simp only [Nat.cast_one, one_mul, add_zero]
  field_simp [hBne]

/-! ### 1-copy (`h = 1`) theta series `theta1 A δ` -/

/-- First Euclidean coordinate of `vec(a, b) + m e₁ + n e₂`. -/
def coordX (A : ℕ) (a b m n : ℤ) : ℝ :=
  ((a * (Bval A : ℤ) - b * (A : ℤ) : ℤ) : ℝ) / (2 * (Bval A : ℝ)) +
    (m : ℝ) * (Bval A : ℝ) - (n : ℝ) * (A : ℝ)

/-- Second Euclidean coordinate of `vec(a, b) + m e₁ + n e₂`. -/
def coordY (A : ℕ) (b n : ℤ) : ℝ :=
  (b : ℝ) / (2 * (Bval A : ℝ)) + (n : ℝ)

/-- Shift parameters for the `Fin (Bval A)` decomposition of `theta1`. -/
def shiftX (A : ℕ) (δ : D1 A) (k : Fin (Bval A)) : ℝ :=
  (((δ.1.val : ℤ) * (Bval A : ℤ) - (δ.2.val : ℤ) * (A : ℤ) : ℤ) : ℝ) / (2 * (Bval A : ℝ)) -
    (k.val : ℝ) * (A : ℝ)

def shiftY (A : ℕ) (δ : D1 A) (k : Fin (Bval A)) : ℝ :=
  (δ.2.val : ℝ) / (2 * (Bval A : ℝ)) + (k.val : ℝ)

/-- 1-copy lattice theta series `θ_δ^{(1)}(τ)` for `δ ∈ D1 A`. -/
def theta1 (A : ℕ) (δ : D1 A) (τ : ℍ) : ℂ :=
  ∑ k : Fin (Bval A), theta1D (Bval A) (shiftX A δ k) τ * theta1D (Bval A) (shiftY A δ k) τ

lemma mdifferentiable_theta1 (A : ℕ) (δ : D1 A) : MDiff (theta1 A δ) := by
  have hfn : theta1 A δ = ∑ k : Fin (Bval A),
      (theta1D (Bval A) (shiftX A δ k) * theta1D (Bval A) (shiftY A δ k)) := by
    ext τ; simp [theta1]
  rw [hfn]
  refine MDifferentiable.sum fun k _ => ?_
  exact (mdifferentiable_theta1D (Bval_pos A) _).mul (mdifferentiable_theta1D (Bval_pos A) _)

/-- Equivalence `(ℤ × ℤ) × Fin B ≃ ℤ × ℤ` splitting `n = B q + k` and `m = p + A q`. -/
def splitLatEquiv (A : ℕ) : (ℤ × ℤ) × Fin (Bval A) ≃ ℤ × ℤ where
  toFun pqk := (pqk.1.1 + (A : ℤ) * pqk.1.2, (Bval A : ℤ) * pqk.1.2 + (pqk.2.val : ℤ))
  invFun mn :=
    let q : ℤ := mn.2 / (Bval A : ℤ)
    let r : ℤ := mn.2 % (Bval A : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg mn.2 (by exact_mod_cast (Bval_pos A).ne')
    have hrlt : r.toNat < Bval A := by
      have hlt : r < (Bval A : ℤ) := Int.emod_lt_of_pos mn.2 (by exact_mod_cast Bval_pos A)
      omega
    ((mn.1 - (A : ℤ) * q, q), ⟨r.toNat, hrlt⟩)
  left_inv := by
    rintro ⟨⟨p, q⟩, ⟨k, hk⟩⟩
    have hBpos : (0 : ℤ) < (Bval A : ℤ) := by exact_mod_cast Bval_pos A
    have hdiv : ((Bval A : ℤ) * q + (k : ℤ)) / (Bval A : ℤ) = q := by
      rw [Int.mul_add_ediv_left _ _ hBpos.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega),
        add_zero]
    have hmod : ((Bval A : ℤ) * q + (k : ℤ)) % (Bval A : ℤ) = (k : ℤ) := by
      rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    ext
    · simp [hdiv]
    · simp [hdiv]
    · simp [hmod]
  right_inv := by
    rintro ⟨m, n⟩
    have hBpos : (0 : ℤ) < (Bval A : ℤ) := by exact_mod_cast Bval_pos A
    have hr0 : 0 ≤ n % (Bval A : ℤ) := Int.emod_nonneg n hBpos.ne'
    ext
    · dsimp only; ring
    · dsimp only
      rw [Int.toNat_of_nonneg hr0, Int.mul_ediv_add_emod]

lemma coordX_splitLat (A : ℕ) (δ : D1 A) (p q : ℤ) (k : Fin (Bval A)) :
    coordX A δ.1.val δ.2.val (p + (A : ℤ) * q) ((Bval A : ℤ) * q + k.val) =
      (Bval A : ℝ) * (p : ℝ) + shiftX A δ k := by
  simp only [coordX, shiftX]
  push_cast
  ring

lemma coordY_splitLat (A : ℕ) (δ : D1 A) (q : ℤ) (k : Fin (Bval A)) :
    coordY A δ.2.val ((Bval A : ℤ) * q + k.val) =
      (Bval A : ℝ) * (q : ℝ) + shiftY A δ k := by
  simp only [coordY, shiftY]
  push_cast
  ring

lemma summable_norm_theta1_tsum (A : ℕ) (δ : D1 A) (τ : ℍ) :
    Summable (fun mn : ℤ × ℤ =>
      ‖Complex.exp (2 * π * I * (τ : ℂ) *
        ((coordX A δ.1.val δ.2.val mn.1 mn.2 : ℂ) ^ 2 +
          (coordY A δ.2.val mn.2 : ℂ) ^ 2))‖) := by
  rw [← (splitLatEquiv A).summable_iff]
  have hfin : ∀ k : Fin (Bval A), Summable (fun pq : ℤ × ℤ =>
      ‖Complex.exp (2 * π * I * (τ : ℂ) *
        ((coordX A δ.1.val δ.2.val (pq.1 + (A : ℤ) * pq.2) ((Bval A : ℤ) * pq.2 + k.val) : ℂ) ^ 2 +
          (coordY A δ.2.val ((Bval A : ℤ) * pq.2 + k.val) : ℂ) ^ 2))‖) := by
    intro k
    have hx := summable_norm_theta1D (Bval_pos A) (shiftX A δ k) τ
    have hy := summable_norm_theta1D (Bval_pos A) (shiftY A δ k) τ
    have hprod := Summable.mul_of_nonneg hx hy (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    refine hprod.congr fun pq => ?_
    rw [coordX_splitLat, coordY_splitLat, mul_add, Complex.exp_add, norm_mul]
  exact (Equiv.prodComm (Fin (Bval A)) (ℤ × ℤ)).summable_iff.mp
    (summable_prod_of_fintype_left hfin)

lemma theta1_eq_tsum (A : ℕ) (δ : D1 A) (τ : ℍ) :
    theta1 A δ τ = ∑' mn : ℤ × ℤ,
      Complex.exp (2 * π * I * (τ : ℂ) *
        ((coordX A δ.1.val δ.2.val mn.1 mn.2 : ℂ) ^ 2 +
          (coordY A δ.2.val mn.2 : ℂ) ^ 2)) := by
  have hsum := (summable_norm_theta1_tsum A δ τ).of_norm
  let eqv := (Equiv.prodComm (Fin (Bval A)) (ℤ × ℤ)).trans (splitLatEquiv A)
  rw [← eqv.tsum_eq]
  have hsum' : Summable (fun x : Fin (Bval A) × (ℤ × ℤ) =>
      Complex.exp (2 * π * I * (τ : ℂ) *
        ((coordX A δ.1.val δ.2.val (eqv x).1 (eqv x).2 : ℂ) ^ 2 +
          (coordY A δ.2.val (eqv x).2 : ℂ) ^ 2))) :=
    eqv.summable_iff.mpr hsum
  rw [hsum'.tsum_prod' (fun k => hsum'.comp_injective (fun _ _ h => (Prod.mk.inj h).2)), tsum_fintype]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [theta1D]
  have hnx := summable_norm_theta1D (Bval_pos A) (shiftX A δ k) τ
  have hny := summable_norm_theta1D (Bval_pos A) (shiftY A δ k) τ
  rw [tsum_mul_tsum_of_summable_norm hnx hny]
  refine tsum_congr fun pq => ?_
  simp only [eqv, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, splitLatEquiv,
    Equiv.coe_fn_mk, coordX_splitLat, coordY_splitLat]
  rw [mul_add, Complex.exp_add]

/-- Exact identity `coordX^2 + coordY^2 = Q1Int (a + 2Bm) (b + 2Bn)`. -/
lemma coordX_sq_add_coordY_sq (A : ℕ) (a b m n : ℤ) :
    coordX A a b m n ^ 2 + coordY A b n ^ 2 =
      (Q1Int A (a + 2 * (Bval A : ℤ) * m) (b + 2 * (Bval A : ℤ) * n) : ℝ) := by
  have hBne : (Bval A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Bval_pos A).ne'
  have hBdef : (Bval A : ℝ) = (A : ℝ) ^ 2 + 1 := by simp [Bval_eq]
  simp only [coordX, coordY, Q1Int]
  push_cast
  field_simp [hBne]
  nlinarith [hBdef]

/-- `T`-transformation of `theta1 A δ`: `theta1 A δ (τ + 1) = e(Q1 A δ) * theta1 A δ τ`. -/
lemma theta1_T (A : ℕ) (δ : D1 A) :
    theta1 A δ ∣[(1 : ℤ)] ModularGroup.T = fun τ => e (Q1 A δ) * theta1 A δ τ := by
  ext τ
  rw [SL_slash_apply, UpperHalfPlane.modular_T_smul]
  have hdenom : UpperHalfPlane.denom ModularGroup.T τ = 1 := by
    simp [UpperHalfPlane.denom, ModularGroup.T]
  rw [hdenom, one_zpow, mul_one, theta1_eq_tsum, theta1_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun mn => ?_
  have hsq : ((coordX A δ.1.val δ.2.val mn.1 mn.2 : ℂ) ^ 2 +
      (coordY A δ.2.val mn.2 : ℂ) ^ 2) =
      ((Q1Int A (δ.1.val + 2 * (Bval A : ℤ) * mn.1) (δ.2.val + 2 * (Bval A : ℤ) * mn.2) : ℚ) : ℂ) := by
    have h := coordX_sq_add_coordY_sq A δ.1.val δ.2.val mn.1 mn.2
    exact_mod_cast h
  have hcongr : e (Q1 A δ) =
      e (Q1Int A (δ.1.val + 2 * (Bval A : ℤ) * mn.1) (δ.2.val + 2 * (Bval A : ℤ) * mn.2)) := by
    apply e_Q1_eq_of_lift A δ
    · have : ((2 * (Bval A : ℤ) : ℤ) : ZMod (2 * Bval A)) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨1, by simp⟩
      simp [this]
    · have : ((2 * (Bval A : ℤ) : ℤ) : ZMod (2 * Bval A)) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨1, by simp⟩
      simp [this]
  rw [UpperHalfPlane.coe_vadd, hcongr, e, ← Complex.exp_add]
  congr 1
  rw [hsq]
  push_cast
  ring

/-- Limit of `theta1 A δ τ` as `Im τ → ∞`: `1` if `δ = 0`, `0` otherwise. -/
lemma tendsto_theta1_atImInfty (A : ℕ) (δ : D1 A) :
    Tendsto (theta1 A δ) atImInfty (𝓝 (if δ = 0 then (1 : ℂ) else 0)) := by
  classical
  have hsum : Tendsto (theta1 A δ) atImInfty
      (𝓝 (∑ k : Fin (Bval A),
        (∑' p : ℤ, if (Bval A : ℝ) * (p : ℝ) + shiftX A δ k = 0 then (1 : ℂ) else 0) *
        (∑' q : ℤ, if (Bval A : ℝ) * (q : ℝ) + shiftY A δ k = 0 then (1 : ℂ) else 0))) := by
    refine tendsto_finsetSum Finset.univ fun k _ => ?_
    exact (tendsto_theta1D_atImInfty (Bval_pos A) _).mul (tendsto_theta1D_atImInfty (Bval_pos A) _)
  have hval : (∑ k : Fin (Bval A),
      (∑' p : ℤ, if (Bval A : ℝ) * (p : ℝ) + shiftX A δ k = 0 then (1 : ℂ) else 0) *
      (∑' q : ℤ, if (Bval A : ℝ) * (q : ℝ) + shiftY A δ k = 0 then (1 : ℂ) else 0)) =
      if δ = 0 then (1 : ℂ) else 0 := by
    have hBpos : (0 : ℝ) < (Bval A : ℝ) := Nat.cast_pos.mpr (Bval_pos A)
    have hBne : (Bval A : ℝ) ≠ 0 := hBpos.ne'
    have h1D_eq : ∀ u : ℝ,
        (∑' p : ℤ, if (Bval A : ℝ) * (p : ℝ) + u = 0 then (1 : ℂ) else 0) =
          if ∃ p : ℤ, (Bval A : ℝ) * (p : ℝ) + u = 0 then 1 else 0 := by
      intro u
      by_cases hex : ∃ p : ℤ, (Bval A : ℝ) * (p : ℝ) + u = 0
      · rw [if_pos hex]
        obtain ⟨p₀, hp₀⟩ := hex
        rw [tsum_eq_single p₀]
        · simp [hp₀]
        · intro p hp
          have hne : (Bval A : ℝ) * (p : ℝ) + u ≠ 0 := by
            intro h0
            have : (Bval A : ℝ) * ((p : ℝ) - (p₀ : ℝ)) = 0 := by linarith
            have hpEq : (p : ℝ) = (p₀ : ℝ) := sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hBne)
            exact hp (by exact_mod_cast hpEq)
          simp [hne]
      · rw [if_neg hex]
        have hall : ∀ p : ℤ, (Bval A : ℝ) * (p : ℝ) + u ≠ 0 := fun p h => hex ⟨p, h⟩
        simp [hall]
    simp_rw [h1D_eq]
    by_cases hδ : δ = 0
    · subst hδ
      rw [if_pos rfl]
      rw [Finset.sum_eq_single (0 : Fin (Bval A))]
      · have hx0 : ∃ p : ℤ, (Bval A : ℝ) * (p : ℝ) + shiftX A 0 0 = 0 :=
          ⟨0, by simp [shiftX]⟩
        have hy0 : ∃ q : ℤ, (Bval A : ℝ) * (q : ℝ) + shiftY A 0 0 = 0 :=
          ⟨0, by simp [shiftY]⟩
        simp [hx0, hy0]
      · intro k _ hk
        have hny : ¬ ∃ q : ℤ, (Bval A : ℝ) * (q : ℝ) + shiftY A 0 k = 0 := by
          rintro ⟨q, hq⟩
          simp only [shiftY, Prod.snd_zero, ZMod.val_zero, Nat.cast_zero, zero_div, zero_add] at hq
          have hInt : (Bval A : ℤ) * q + (k.val : ℤ) = 0 := by exact_mod_cast hq
          have hk0 : k.val = 0 := by
            have hklt := k.isLt
            have : ((k.val : ℤ)) % (Bval A : ℤ) = 0 := by
              have : (k.val : ℤ) = (Bval A : ℤ) * (-q) := by linarith
              rw [this, Int.mul_emod_right]
            rw [Int.emod_eq_of_lt (by omega) (by omega)] at this
            omega
          exact hk (Fin.ext hk0)
        simp [hny]
      · intro hi; exact (hi (Finset.mem_univ _)).elim
    · rw [if_neg hδ]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_contra hne
      have hx : ∃ p : ℤ, (Bval A : ℝ) * (p : ℝ) + shiftX A δ k = 0 := by
        by_contra h; simp [h] at hne
      have hy : ∃ q : ℤ, (Bval A : ℝ) * (q : ℝ) + shiftY A δ k = 0 := by
        by_contra h; simp [h] at hne
      obtain ⟨p, hp⟩ := hx
      obtain ⟨q, hq⟩ := hy
      have hcoordX : coordX A δ.1.val δ.2.val (p + (A : ℤ) * q) ((Bval A : ℤ) * q + k.val) = 0 := by
        rw [coordX_splitLat]; exact hp
      have hcoordY : coordY A δ.2.val ((Bval A : ℤ) * q + k.val) = 0 := by
        rw [coordY_splitLat]; exact hq
      set m := p + (A : ℤ) * q
      set n := (Bval A : ℤ) * q + (k.val : ℤ)
      have hb0 : (δ.2.val : ℤ) + 2 * (Bval A : ℤ) * n = 0 := by
        have h : (δ.2.val : ℝ) / (2 * (Bval A : ℝ)) + (n : ℝ) = 0 := hcoordY
        have h' : (δ.2.val : ℝ) + 2 * (Bval A : ℝ) * (n : ℝ) = 0 := by
          have := congrArg (· * (2 * (Bval A : ℝ))) h
          field_simp [hBne] at this
          linarith
        exact_mod_cast h'
      have ha0 : (δ.1.val : ℤ) + 2 * (Bval A : ℤ) * m = 0 := by
        have h : (((δ.1.val : ℤ) * (Bval A : ℤ) - (δ.2.val : ℤ) * (A : ℤ) : ℤ) : ℝ) /
            (2 * (Bval A : ℝ)) + (m : ℝ) * (Bval A : ℝ) - (n : ℝ) * (A : ℝ) = 0 := hcoordX
        have h' : (((δ.1.val : ℤ) * (Bval A : ℤ) - (δ.2.val : ℤ) * (A : ℤ) +
            2 * (Bval A : ℤ) * (m * (Bval A : ℤ) - n * (A : ℤ)) : ℤ) : ℝ) = 0 := by
          have hmul := congrArg (· * (2 * (Bval A : ℝ))) h
          field_simp [hBne] at hmul
          push_cast at hmul ⊢
          linarith
        have hInt : (δ.1.val : ℤ) * (Bval A : ℤ) - (δ.2.val : ℤ) * (A : ℤ) +
            2 * (Bval A : ℤ) * (m * (Bval A : ℤ) - n * (A : ℤ)) = 0 := by
          exact_mod_cast h'
        have hBposZ : (Bval A : ℤ) ≠ 0 := by exact_mod_cast (Bval_pos A).ne'
        have hmul : (Bval A : ℤ) * ((δ.1.val : ℤ) + 2 * (Bval A : ℤ) * m) = 0 := by nlinarith [hb0]
        exact (mul_eq_zero.mp hmul).resolve_left hBposZ
      apply hδ
      ext
      · have hdvd : ((2 * Bval A : ℕ) : ℤ) ∣ (δ.1.val : ℤ) := ⟨-m, by push_cast; linarith⟩
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (δ.1.val : ℤ) (2 * Bval A)).mpr hdvd
      · have hdvd : ((2 * Bval A : ℕ) : ℤ) ∣ (δ.2.val : ℤ) := ⟨-n, by push_cast; linarith⟩
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (δ.2.val : ℤ) (2 * Bval A)).mpr hdvd
  rwa [hval] at hsum

/-- Bijection between `ℤ × ℤ` and `{p : ℤ × ℤ | B ∣ (p.2 - A p.1)}`. -/
def dualSublatEquiv (A : ℕ) :
    ℤ × ℤ ≃ ({p : ℤ × ℤ | (Bval A : ℤ) ∣ p.2 - (A : ℤ) * p.1} : Set (ℤ × ℤ)) where
  toFun ab := ⟨(ab.1 * (Bval A : ℤ) - ab.2 * (A : ℤ), ab.2), by
    refine ⟨ab.2 - (A : ℤ) * ab.1, ?_⟩
    dsimp only
    have hB : (Bval A : ℤ) = (A : ℤ) ^ 2 + 1 := by simp [Bval_eq]
    rw [hB]
    ring⟩
  invFun p := ((p.1.1 + (A : ℤ) * p.1.2) / (Bval A : ℤ), p.1.2)
  left_inv := by
    rintro ⟨a, b⟩
    have hBne : (Bval A : ℤ) ≠ 0 := by exact_mod_cast (Bval_pos A).ne'
    ext
    · dsimp only
      have hnum : a * (Bval A : ℤ) - b * (A : ℤ) + (A : ℤ) * b = (Bval A : ℤ) * a := by ring
      rw [hnum, Int.mul_ediv_cancel_left _ hBne]
    · rfl
  right_inv := by
    rintro ⟨⟨n₁, n₂⟩, ⟨q, hq⟩⟩
    dsimp only at hq
    have hB : (Bval A : ℤ) = (A : ℤ) ^ 2 + 1 := by simp [Bval_eq]
    apply Subtype.ext
    ext
    · dsimp only
      have hdvd : (Bval A : ℤ) ∣ (n₁ + (A : ℤ) * n₂) := by
        refine ⟨n₁ + (A : ℤ) * q, ?_⟩
        linear_combination (A : ℤ) * hq + n₁ * hB.symm
      rw [Int.ediv_mul_cancel hdvd]
      ring
    · rfl

/-- Bijection `D1 A × (ℤ × ℤ) ≃ ℤ × ℤ` splitting `(a', b')` mod `2B`. -/
def splitMod2BEquiv (A : ℕ) : D1 A × (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun p := ((p.1.1.val : ℤ) + 2 * (Bval A : ℤ) * p.2.1,
    (p.1.2.val : ℤ) + 2 * (Bval A : ℤ) * p.2.2)
  invFun ab :=
    (((ab.1 : ZMod (2 * Bval A)), (ab.2 : ZMod (2 * Bval A))),
      (ab.1 / (2 * (Bval A : ℤ)), ab.2 / (2 * (Bval A : ℤ))))
  left_inv := by
    rintro ⟨⟨r₁, r₂⟩, ⟨m, n⟩⟩
    have h2Bpos : (0 : ℤ) < 2 * (Bval A : ℤ) := by exact_mod_cast two_Bval_pos A
    have h2B0 : ((2 * (Bval A : ℤ) : ℤ) : ZMod (2 * Bval A)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨1, by simp⟩
    have hr1lt : (r₁.val : ℤ) < 2 * (Bval A : ℤ) := by exact_mod_cast r₁.val_lt
    have hr2lt : (r₂.val : ℤ) < 2 * (Bval A : ℤ) := by exact_mod_cast r₂.val_lt
    ext
    · simp [h2B0]
    · simp [h2B0]
    · dsimp only
      rw [add_comm, Int.mul_add_ediv_left _ _ h2Bpos.ne',
        Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) hr1lt, add_zero]
    · dsimp only
      rw [add_comm, Int.mul_add_ediv_left _ _ h2Bpos.ne',
        Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) hr2lt, add_zero]
  right_inv := by
    rintro ⟨a, b⟩
    have h2Bpos : (0 : ℤ) < 2 * (Bval A : ℤ) := by exact_mod_cast two_Bval_pos A
    have hval : ∀ x : ℤ, ((x : ZMod (2 * Bval A)).val : ℤ) = x % (2 * (Bval A : ℤ)) := by
      intro x
      have := ZMod.val_intCast (n := 2 * Bval A) x
      have h0 : 0 ≤ x % (2 * (Bval A : ℤ)) := Int.emod_nonneg x h2Bpos.ne'
      simp only [Nat.cast_mul, Nat.cast_ofNat] at this
      omega
    ext
    · dsimp only; rw [hval a, add_comm, Int.mul_ediv_add_emod]
    · dsimp only; rw [hval b, add_comm, Int.mul_ediv_add_emod]

/-- `S`-transformation of `theta1 A δ`. -/
lemma theta1_S (A : ℕ) (δ : D1 A) :
    theta1 A δ ∣[(1 : ℤ)] ModularGroup.S =
      fun τ => ((-I) / (2 * (Bval A : ℂ))) * ∑ γ : D1 A, e (-beta1 A δ γ) * theta1 A γ τ := by
  ext τ
  rw [SL_slash_apply]
  have hdenom : UpperHalfPlane.denom ModularGroup.S τ = (τ : ℂ) := by
    simp [UpperHalfPlane.denom, ModularGroup.S]
  rw [hdenom, zpow_neg_one]
  simp only [theta1]
  have hBne : (Bval A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Bval_pos A).ne'
  have hτne : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  let a : ℂ := (-I * (τ : ℂ)) / (2 * (Bval A : ℂ) ^ 2)
  have ha_ne : a ≠ 0 := div_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hτne)
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hBne))
  have ha_sq : a ^ (1 / 2 : ℂ) * a ^ (1 / 2 : ℂ) = a := by
    rw [← Complex.cpow_add _ _ ha_ne]
    norm_num
  -- Rewrite each term using `theta1D_S` and merge the two 1D dual sums into a 2D dual sum
  have hterm : ∀ k : Fin (Bval A),
      theta1D (Bval A) (shiftX A δ k) (ModularGroup.S • τ) *
        theta1D (Bval A) (shiftY A δ k) (ModularGroup.S • τ) * (τ : ℂ)⁻¹ =
      ((-I) / (2 * (Bval A : ℂ) ^ 2)) *
        ∑' n : ℤ × ℤ,
          Complex.exp (2 * π * I * (τ : ℂ) *
            (((n.1 : ℂ) / (2 * (Bval A : ℂ))) ^ 2 + ((n.2 : ℂ) / (2 * (Bval A : ℂ))) ^ 2) -
            2 * π * I * ((shiftX A δ k : ℂ) * (n.1 : ℂ) + (shiftY A δ k : ℂ) * (n.2 : ℂ)) /
              (Bval A : ℂ)) := by
    intro k
    let fx : ℤ → ℂ := fun n => Complex.exp
      (2 * π * I * (τ : ℂ) * ((n : ℂ) / (2 * (Bval A : ℂ))) ^ 2 -
        2 * π * I * (shiftX A δ k : ℂ) * (n : ℂ) / (Bval A : ℂ))
    let fy : ℤ → ℂ := fun n => Complex.exp
      (2 * π * I * (τ : ℂ) * ((n : ℂ) / (2 * (Bval A : ℂ))) ^ 2 -
        2 * π * I * (shiftY A δ k : ℂ) * (n : ℂ) / (Bval A : ℂ))
    have hxS : theta1D (Bval A) (shiftX A δ k) (ModularGroup.S • τ) =
        a ^ (1 / 2 : ℂ) * ∑' n : ℤ, fx n := theta1D_S (Bval_pos A) (shiftX A δ k) τ
    have hyS : theta1D (Bval A) (shiftY A δ k) (ModularGroup.S • τ) =
        a ^ (1 / 2 : ℂ) * ∑' n : ℤ, fy n := theta1D_S (Bval_pos A) (shiftY A δ k) τ
    rw [hxS, hyS]
    have hmul_a : a ^ (1 / 2 : ℂ) * a ^ (1 / 2 : ℂ) * (τ : ℂ)⁻¹ =
        (-I) / (2 * (Bval A : ℂ) ^ 2) := by
      rw [ha_sq]
      simp only [a]
      field_simp [hτne, hBne]
    have hsum1 : Summable (fun n => ‖fx n‖) := (summable_dual_1D (Bval_pos A) (shiftX A δ k) τ).norm
    have hsum2 : Summable (fun n => ‖fy n‖) := (summable_dual_1D (Bval_pos A) (shiftY A δ k) τ).norm
    calc
      (a ^ (1 / 2 : ℂ) * ∑' n₁ : ℤ, fx n₁) * (a ^ (1 / 2 : ℂ) * ∑' n₂ : ℤ, fy n₂) * (τ : ℂ)⁻¹
          = (a ^ (1 / 2 : ℂ) * a ^ (1 / 2 : ℂ) * (τ : ℂ)⁻¹) *
            ((∑' n₁ : ℤ, fx n₁) * (∑' n₂ : ℤ, fy n₂)) := by ring
      _ = ((-I) / (2 * (Bval A : ℂ) ^ 2)) * ∑' n : ℤ × ℤ, fx n.1 * fy n.2 := by
            rw [hmul_a, tsum_mul_tsum_of_summable_norm hsum1 hsum2]
      _ = _ := by
            congr 1
            refine tsum_congr fun n => ?_
            simp only [fx, fy, ← Complex.exp_add]
            congr 1
            ring
  rw [Finset.sum_mul]
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  -- Pull the finite sum over `k : Fin (Bval A)` inside the 2D dual `tsum`
  have hsum2D : ∀ k : Fin (Bval A), Summable (fun n : ℤ × ℤ =>
      Complex.exp (2 * π * I * (τ : ℂ) *
        (((n.1 : ℂ) / (2 * (Bval A : ℂ))) ^ 2 + ((n.2 : ℂ) / (2 * (Bval A : ℂ))) ^ 2) -
        2 * π * I * ((shiftX A δ k : ℂ) * (n.1 : ℂ) + (shiftY A δ k : ℂ) * (n.2 : ℂ)) /
          (Bval A : ℂ))) := by
    intro k
    have hsum1 := (summable_dual_1D (Bval_pos A) (shiftX A δ k) τ).norm
    have hsum2 := (summable_dual_1D (Bval_pos A) (shiftY A δ k) τ).norm
    apply Summable.of_norm
    refine (Summable.mul_of_nonneg hsum1 hsum2 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr
      fun n => ?_
    rw [← norm_mul, ← Complex.exp_add]
    congr 2
    ring
  rw [← Summable.tsum_finsetSum (fun k _ => hsum2D k)]
  -- Evaluate the inner finite sum over `k : Fin (Bval A)`
  let basePhase (n : ℤ × ℤ) : ℂ :=
    Complex.exp (2 * π * I * (τ : ℂ) *
      (((n.1 : ℂ) / (2 * (Bval A : ℂ))) ^ 2 + ((n.2 : ℂ) / (2 * (Bval A : ℂ))) ^ 2) -
      2 * π * I * (((((δ.1.val : ℤ) * (Bval A : ℤ) - (δ.2.val : ℤ) * (A : ℤ) : ℤ) : ℂ) * (n.1 : ℂ) +
        (δ.2.val : ℂ) * (n.2 : ℂ)) / (2 * (Bval A : ℂ) ^ 2)))
  have hinner : ∀ n : ℤ × ℤ,
      (∑ k : Fin (Bval A), Complex.exp (2 * π * I * (τ : ℂ) *
        (((n.1 : ℂ) / (2 * (Bval A : ℂ))) ^ 2 + ((n.2 : ℂ) / (2 * (Bval A : ℂ))) ^ 2) -
        2 * π * I * ((shiftX A δ k : ℂ) * (n.1 : ℂ) + (shiftY A δ k : ℂ) * (n.2 : ℂ)) /
          (Bval A : ℂ))) =
      ({p : ℤ × ℤ | (Bval A : ℤ) ∣ p.2 - (A : ℤ) * p.1}).indicator
        (fun p => (Bval A : ℂ) * basePhase p) n := by
    intro n
    have hsplit : ∀ k : Fin (Bval A),
        Complex.exp (2 * π * I * (τ : ℂ) *
          (((n.1 : ℂ) / (2 * (Bval A : ℂ))) ^ 2 + ((n.2 : ℂ) / (2 * (Bval A : ℂ))) ^ 2) -
          2 * π * I * ((shiftX A δ k : ℂ) * (n.1 : ℂ) + (shiftY A δ k : ℂ) * (n.2 : ℂ)) /
            (Bval A : ℂ)) =
        basePhase n * Complex.exp (-2 * π * I * ((k.val : ℂ) * ((n.2 - (A : ℤ) * n.1 : ℤ) : ℂ) /
          (Bval A : ℂ))) := by
      intro k
      simp only [basePhase, shiftX, shiftY, ← Complex.exp_add]
      congr 1
      push_cast
      field_simp [hBne]
      ring
    simp_rw [hsplit]
    rw [← Finset.mul_sum, sum_exp_fin (Bval A) (Bval_pos A) (n.2 - (A : ℤ) * n.1),
      Set.indicator_apply]
    simp only [Set.mem_setOf_eq]
    split_ifs <;> ring
  simp_rw [hinner]
  rw [← tsum_subtype {p : ℤ × ℤ | (Bval A : ℤ) ∣ p.2 - (A : ℤ) * p.1}
    (fun p => (Bval A : ℂ) * basePhase p)]
  rw [tsum_mul_left, ← mul_assoc]
  have hcoef : (-I) / (2 * (Bval A : ℂ) ^ 2) * (Bval A : ℂ) = (-I) / (2 * (Bval A : ℂ)) := by
    field_simp [hBne]
  rw [hcoef]
  congr 1
  -- Reindex by `dualSublatEquiv A` and then `splitMod2BEquiv A`
  rw [← (dualSublatEquiv A).tsum_eq, ← (splitMod2BEquiv A).tsum_eq]
  have hident : ∀ γ : D1 A, ∀ mn : ℤ × ℤ,
      basePhase (dualSublatEquiv A (splitMod2BEquiv A (γ, mn))).1 =
        e (-beta1 A δ γ) *
          Complex.exp (2 * π * I * (τ : ℂ) *
            ((coordX A γ.1.val γ.2.val mn.1 mn.2 : ℂ) ^ 2 +
              (coordY A γ.2.val mn.2 : ℂ) ^ 2)) := by
    intro γ mn
    set a' : ℤ := (γ.1.val : ℤ) + 2 * (Bval A : ℤ) * mn.1
    set b' : ℤ := (γ.2.val : ℤ) + 2 * (Bval A : ℤ) * mn.2
    have hbeta : e (-beta1 A δ γ) = e (-beta1Int A δ.1.val δ.2.val a' b') := by
      rw [e_neg, e_neg]
      congr 1
      apply e_beta1_eq_of_lift A δ γ (by simp) (by simp)
      · have h2B0 : ((2 * (Bval A : ℤ) : ℤ) : ZMod (2 * Bval A)) = 0 := by
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨1, by simp⟩
        simp [a', h2B0]
      · have h2B0 : ((2 * (Bval A : ℤ) : ℤ) : ZMod (2 * Bval A)) = 0 := by
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨1, by simp⟩
        simp [b', h2B0]
    rw [hbeta]
    simp only [basePhase, dualSublatEquiv, splitMod2BEquiv, Equiv.coe_fn_mk, e, beta1Int,
      coordX, coordY, ← Complex.exp_add]
    congr 1
    have hBdef : (Bval A : ℂ) = (A : ℂ) ^ 2 + 1 := by simp [Bval_eq]
    have hq1 : ((a' * (Bval A : ℤ) - b' * (A : ℤ) : ℤ) : ℂ) / (2 * (Bval A : ℂ)) =
        ((((γ.1.val : ℤ) * (Bval A : ℤ) - (γ.2.val : ℤ) * (A : ℤ) : ℤ) : ℂ) / (2 * (Bval A : ℂ)) +
          (mn.1 : ℂ) * (Bval A : ℂ) - (mn.2 : ℂ) * (A : ℂ)) := by
      simp only [a', b']
      push_cast
      field_simp [hBne]
      ring
    have hq2 : (b' : ℂ) / (2 * (Bval A : ℂ)) = (γ.2.val : ℂ) / (2 * (Bval A : ℂ)) + (mn.2 : ℂ) := by
      simp only [b']
      push_cast
      field_simp [hBne]
    have hphase : (((((δ.1.val : ℤ) * (Bval A : ℤ) - (δ.2.val : ℤ) * (A : ℤ) : ℤ) : ℂ) *
          ((a' * (Bval A : ℤ) - b' * (A : ℤ) : ℤ) : ℂ) + (δ.2.val : ℂ) * (b' : ℂ)) /
          (2 * (Bval A : ℂ) ^ 2)) =
        (((Bval A : ℤ) * (δ.1.val : ℤ) * a' - (A : ℤ) * ((δ.1.val : ℤ) * b' + (δ.2.val : ℤ) * a') +
          (δ.2.val : ℤ) * b' : ℤ) : ℂ) / (2 * (Bval A : ℂ)) := by
      push_cast
      field_simp [hBne]
      rw [hBdef]
      ring
    simp only [a', b'] at hq1 hq2 hphase ⊢
    push_cast at hq1 hq2 hphase ⊢
    rw [hq1, hq2, hphase]
    ring
  have hsum_all : Summable (fun p : D1 A × (ℤ × ℤ) =>
      basePhase (dualSublatEquiv A (splitMod2BEquiv A p)).1) := by
    apply Summable.of_norm
    have hfin : ∀ γ : D1 A, Summable (fun mn : ℤ × ℤ =>
        ‖basePhase (dualSublatEquiv A (splitMod2BEquiv A (γ, mn))).1‖) := by
      intro γ
      refine ((summable_norm_theta1_tsum A γ τ).mul_left ‖e (-beta1 A δ γ)‖).congr fun mn => ?_
      rw [hident γ mn, norm_mul]
    exact summable_prod_of_fintype_left hfin
  rw [hsum_all.tsum_prod' (fun γ => hsum_all.comp_injective (fun _ _ h => (Prod.mk.inj h).2)),
    tsum_fintype]
  refine Finset.sum_congr rfl fun γ _ => ?_
  simp_rw [hident γ, tsum_mul_left, ← theta1_eq_tsum]
  rfl

/-! ### `h`-copy theta series `theta A h δ` and its Weil transformation -/

/-- `h`-copy lattice theta series `θ_δ(τ) = ∏ i, θ_{δ i}^{(1)}(τ)`. -/
def theta (A h : ℕ) (δ : D A h) (τ : ℍ) : ℂ :=
  ∏ i : Fin h, theta1 A (δ i) τ

lemma mdifferentiable_theta (A h : ℕ) (δ : D A h) : MDiff (theta A h δ) := by
  have hfn : theta A h δ = ∏ i : Fin h, theta1 A (δ i) := by
    ext τ; rw [theta, Finset.prod_apply]
  rw [hfn]
  exact MDifferentiable.prod fun i _ => mdifferentiable_theta1 A (δ i)

lemma theta_slash_prod (A h : ℕ) (δ : D A h) (M : SL(2, ℤ)) :
    theta A h δ ∣[(h : ℤ)] M = fun τ => ∏ i : Fin h, (theta1 A (δ i) ∣[(1 : ℤ)] M) τ := by
  have h1 : theta A h δ = ∏ i : Fin h, theta1 A (δ i) := by
    ext τ; simp [theta]
  have h2 := ModularForm.prod_slash (ι := Fin h) (k := (1 : ℤ))
    (g := (M : GL (Fin 2) ℝ)) (f := fun i => theta1 A (δ i)) (s := Finset.univ)
  have hdet : |((M : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det| = 1 := by
    have hM1 : ((M : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = 1 :=
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) M).prop
    rw [hM1, abs_one]
  simp only [Finset.card_univ, Fintype.card_fin, one_mul,
    Matrix.GeneralLinearGroup.val_det_apply, hdet, one_zpow] at h2
  rw [h1]
  change (∏ i : Fin h, theta1 A (δ i)) ∣[(h : ℤ)] (M : GL (Fin 2) ℝ) = _
  rw [h2]
  ext τ
  simp [ModularForm.SL_slash]

lemma theta_T (A h : ℕ) (δ : D A h) :
    theta A h δ ∣[(h : ℤ)] ModularGroup.T =
      ∑ γ : D A h, (U_T A h δ γ) • theta A h γ := by
  ext τ
  rw [theta_slash_prod]
  simp only [theta1_T, Finset.prod_mul_distrib]
  have hprod : (∏ i : Fin h, e (Q1 A (δ i))) = e (Q A h δ) := by
    simp [Q, e, Rat.cast_sum, Finset.mul_sum, Complex.exp_sum]
  rw [hprod]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, U_T, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single δ]
  · simp [theta]
  · intro γ _ hγ
    simp [Ne.symm hγ]
  · intro hi; exact (hi (Finset.mem_univ _)).elim

lemma theta_S (A h : ℕ) (δ : D A h) :
    theta A h δ ∣[(h : ℤ)] ModularGroup.S =
      ∑ γ : D A h, (U_S A h δ γ) • theta A h γ := by
  ext τ
  rw [theta_slash_prod]
  simp only [theta1_S, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Fintype.prod_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    U_S, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [div_pow]
  have hbeta : (∏ i : Fin h, e (-beta1 A (δ i) (γ i))) = e (-beta A h δ γ) := by
    simp only [beta, e, Rat.cast_neg, Rat.cast_sum, mul_neg, Finset.mul_sum,
      ← Finset.sum_neg_distrib, Complex.exp_sum]
  rw [hbeta]
  simp [theta, mul_assoc]

/-- Full Weil transformation law for `(M, U) ∈ weilSubgroup A h`. -/
lemma theta_weilSubgroup (A h : ℕ) {M : SL(2, ℤ)} {U : (Matrix (D A h) (D A h) ℂ)ˣ}
    (hMU : (M, U) ∈ weilSubgroup A h) :
    ∀ δ : D A h, theta A h δ ∣[(h : ℤ)] M = ∑ γ : D A h, (U.val δ γ) • theta A h γ := by
  refine Subgroup.closure_induction
    (p := fun p _ => ∀ δ : D A h,
      theta A h δ ∣[(h : ℤ)] p.1 = ∑ γ : D A h, (p.2.val δ γ) • theta A h γ)
    ?_ ?_ ?_ ?_ hMU
  · intro p hp δ
    rcases hp with rfl | rfl
    · exact theta_T A h δ
    · exact theta_S A h δ
  · intro δ
    simp only [Prod.fst_one, Prod.snd_one, Units.val_one, SlashAction.slash_one, Matrix.one_apply]
    rw [Finset.sum_eq_single δ]
    · simp
    · intro γ _ hγ; simp [Ne.symm hγ]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  · intro p₁ p₂ _ _ ih₁ ih₂ δ
    simp only [Prod.fst_mul, Prod.snd_mul, Units.val_mul]
    rw [SlashAction.slash_mul, ih₁ δ, SlashAction.sum_slash]
    simp_rw [ModularForm.SL_smul_slash, ih₂, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.sum_smul, Matrix.mul_apply]
  · intro p _ ih δ
    simp only [Prod.fst_inv, Prod.snd_inv]
    have hstep : ∀ μ : D A h, theta A h μ =
        ∑ γ : D A h, (p.2.val μ γ) • (theta A h γ ∣[(h : ℤ)] p.1⁻¹) := by
      intro μ
      have h := congrArg (· ∣[(h : ℤ)] p.1⁻¹) (ih μ)
      simpa [← SlashAction.slash_mul, SlashAction.sum_slash, ModularForm.SL_smul_slash] using h
    calc
      theta A h δ ∣[(h : ℤ)] p.1⁻¹
          = ∑ γ : D A h, ((1 : Matrix (D A h) (D A h) ℂ) δ γ) • (theta A h γ ∣[(h : ℤ)] p.1⁻¹) := by
              rw [Finset.sum_eq_single δ]
              · simp
              · intro γ _ hγ; simp [Ne.symm hγ]
              · intro hi; exact (hi (Finset.mem_univ _)).elim
      _ = ∑ γ : D A h, ((p.2⁻¹.val * p.2.val) δ γ) • (theta A h γ ∣[(h : ℤ)] p.1⁻¹) := by
              simp
      _ = ∑ γ : D A h, (∑ μ : D A h, p.2⁻¹.val δ μ * p.2.val μ γ) •
            (theta A h γ ∣[(h : ℤ)] p.1⁻¹) := by
              simp only [Matrix.mul_apply]
      _ = ∑ μ : D A h, p.2⁻¹.val δ μ •
            (∑ γ : D A h, p.2.val μ γ • (theta A h γ ∣[(h : ℤ)] p.1⁻¹)) := by
              simp_rw [Finset.sum_smul, Finset.smul_sum, smul_smul]
              exact Finset.sum_comm
      _ = ∑ μ : D A h, p.2⁻¹.val δ μ • theta A h μ := by
              refine Finset.sum_congr rfl fun μ _ => by rw [← hstep μ]

/-- Limit of `theta A h δ τ` as `Im τ → ∞`: `1` if `δ = 0`, `0` otherwise. -/
lemma tendsto_theta_atImInfty (A h : ℕ) (δ : D A h) :
    Tendsto (theta A h δ) atImInfty (𝓝 (if δ = 0 then (1 : ℂ) else 0)) := by
  have hprod : Tendsto (theta A h δ) atImInfty
      (𝓝 (∏ i : Fin h, if δ i = 0 then (1 : ℂ) else 0)) :=
    tendsto_finsetProd Finset.univ fun i _ => tendsto_theta1_atImInfty A (δ i)
  have hval : (∏ i : Fin h, if δ i = 0 then (1 : ℂ) else 0) = if δ = 0 then (1 : ℂ) else 0 := by
    by_cases hδ : δ = 0
    · subst hδ; simp
    · rw [if_neg hδ]
      have hex : ∃ i : Fin h, δ i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hδ (funext hall)
      obtain ⟨i, hi⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  rwa [hval] at hprod

lemma isBoundedAtImInfty_of_tendsto {f : ℍ → ℂ} {L : ℂ} (hf : Tendsto f atImInfty (𝓝 L)) :
    IsBoundedAtImInfty f := by
  rw [IsBoundedAtImInfty, Filter.BoundedAtFilter, Asymptotics.isBigO_iff]
  refine ⟨‖L‖ + 1, ?_⟩
  have hev := (Metric.tendsto_nhds.mp hf) 1 zero_lt_one
  filter_upwards [hev] with τ hτ
  simp only [Pi.one_apply, norm_one, mul_one]
  rw [dist_eq_norm] at hτ
  calc ‖f τ‖ = ‖(f τ - L) + L‖ := by ring_nf
    _ ≤ ‖f τ - L‖ + ‖L‖ := norm_add_le _ _
    _ ≤ ‖L‖ + 1 := by linarith

lemma isBoundedAtImInfty_theta (A h : ℕ) (δ : D A h) :
    IsBoundedAtImInfty (theta A h δ) :=
  isBoundedAtImInfty_of_tendsto (tendsto_theta_atImInfty A h δ)

lemma isBoundedAtImInfty_theta_slash (A h : ℕ) (δ : D A h) (M : SL(2, ℤ)) :
    IsBoundedAtImInfty (theta A h δ ∣[(h : ℤ)] M) := by
  obtain ⟨U, hU⟩ := exists_weilMatrix A h M
  rw [theta_weilSubgroup A h hU δ]
  rw [IsBoundedAtImInfty, Filter.BoundedAtFilter]
  apply Asymptotics.IsBigO.sum; intro γ _
  exact (isBoundedAtImInfty_theta A h γ).const_smul_left (U.val δ γ)

/-- Constant term at cusp `0`: `lim_{Im τ → ∞} (theta A h (deltaZ A h z) |_h S) τ = (-I)^h / (2B)^h`. -/
lemma tendsto_theta_deltaZ_S (A h : ℕ) (z : Fin h → ZMod (Bval A)) :
    Tendsto (theta A h (deltaZ A h z) ∣[(h : ℤ)] ModularGroup.S) atImInfty
      (𝓝 ((-I) ^ h / (2 * Bval A : ℂ) ^ h)) := by
  rw [theta_S]
  have hlim : Tendsto (fun τ : ℍ => ∑ γ : D A h, (U_S A h (deltaZ A h z) γ) * theta A h γ τ)
      atImInfty (𝓝 (∑ γ : D A h, U_S A h (deltaZ A h z) γ * (if γ = 0 then (1 : ℂ) else 0))) := by
    refine tendsto_finsetSum Finset.univ fun γ _ => ?_
    exact (tendsto_theta_atImInfty A h γ).const_mul _
  have hsum : (∑ γ : D A h, U_S A h (deltaZ A h z) γ * (if γ = 0 then (1 : ℂ) else 0)) =
      (-I) ^ h / (2 * Bval A : ℂ) ^ h := by
    rw [Finset.sum_eq_single 0]
    · simp only [↓reduceIte, mul_one, U_S, Matrix.of_apply]
      have h0 : beta A h (deltaZ A h z) 0 = 0 := by
        simp [beta, beta1, beta1Int]
      simp [h0, e_zero]
    · intro γ _ hγ; simp [hγ]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  rw [hsum] at hlim
  refine hlim.congr fun τ => ?_
  simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Common multiplier on `Γ₁(N₀)` for any linear combination `∑ z, b z • θ_{δ_z}`. -/
lemma linearComb_Gamma1_slash (A h : ℕ) (b : (Fin h → ZMod (Bval A)) → ℂ)
    {M : SL(2, ℤ)} (hM : M ∈ CongruenceSubgroup.Gamma1 (N0 A)) :
    ∃ c : ℂ, c ≠ 0 ∧
      (∑ z : Fin h → ZMod (Bval A), b z • theta A h (deltaZ A h z)) ∣[(h : ℤ)] M =
        c • (∑ z : Fin h → ZMod (Bval A), b z • theta A h (deltaZ A h z)) := by
  obtain ⟨U, hU⟩ := exists_weilMatrix A h M
  obtain ⟨c, hc0, hc⟩ := weilSubgroup_Gamma1_common_scalar A h hU hM
  refine ⟨c, hc0, ?_⟩
  rw [SlashAction.sum_slash, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [ModularForm.SL_smul_slash, theta_weilSubgroup A h hU (deltaZ A h z)]
  have hterm : (∑ γ : D A h, U.val (deltaZ A h z) γ • theta A h γ) =
      c • theta A h (deltaZ A h z) := by
    rw [Finset.sum_eq_single (deltaZ A h z)]
    · simp [hc z]
    · intro γ _ hγ; simp [hc z γ, hγ]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  rw [hterm, smul_comm]

/-! ### Shell counts and `q`-expansion of `theta A h (deltaZ A h z)` -/

/-- Bounding box `[-j, j]^h × [-j, j]^h` containing the `j`-shell. -/
def shellBox (h j : ℕ) : Finset ((Fin h → ℤ) × (Fin h → ℤ)) :=
  let box1 : Finset (Fin h → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(j : ℤ)) (j : ℤ)
  box1 ×ˢ box1

/-- The finite set of `(v, w) ∈ ℤ^h × ℤ^h` with `v i + A w i ≡ z i [ZMOD B]` and
`∑ i, (v i)^2 + (w i)^2 = j`. -/
def shellSet (A h : ℕ) (z : Fin h → ZMod (Bval A)) (j : ℕ) :
    Finset ((Fin h → ℤ) × (Fin h → ℤ)) :=
  (shellBox h j).filter fun vw =>
    (∀ i : Fin h, ((vw.1 i + (A : ℤ) * vw.2 i : ℤ) : ZMod (Bval A)) = z i) ∧
    (∑ i : Fin h, (vw.1 i ^ 2 + vw.2 i ^ 2)) = (j : ℤ)

/-- Natural-number count of lattice points on the `j`-shell in residue class `z`. -/
def shellCountNat (A h : ℕ) (z : Fin h → ZMod (Bval A)) (j : ℕ) : ℕ :=
  (shellSet A h z j).card

lemma mem_shellSet (A h : ℕ) (z : Fin h → ZMod (Bval A)) (j : ℕ)
    (vw : (Fin h → ℤ) × (Fin h → ℤ)) :
    vw ∈ shellSet A h z j ↔
      (∀ i : Fin h, ((vw.1 i + (A : ℤ) * vw.2 i : ℤ) : ZMod (Bval A)) = z i) ∧
      (∑ i : Fin h, (vw.1 i ^ 2 + vw.2 i ^ 2)) = (j : ℤ) := by
  rw [shellSet, Finset.mem_filter]
  refine and_iff_right_of_imp ?_
  rintro ⟨_, hsum⟩
  rw [shellBox, Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
  have hle : ∀ i : Fin h, vw.1 i ^ 2 + vw.2 i ^ 2 ≤ (j : ℤ) := fun i => by
    have h1 := Finset.single_le_sum (f := fun k => vw.1 k ^ 2 + vw.2 k ^ 2)
      (fun k _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i)
    omega
  have hint_le : ∀ x : ℤ, x ^ 2 ≤ (j : ℤ) → -(j : ℤ) ≤ x ∧ x ≤ (j : ℤ) := fun x hx => by
    have h1 : x ≤ x ^ 2 := by nlinarith [sq_nonneg x]
    have h2 : -x ≤ x ^ 2 := by nlinarith [sq_nonneg x]
    constructor <;> linarith
  constructor
  · intro i
    rw [Finset.mem_Icc]
    exact hint_le (vw.1 i) (by nlinarith [hle i, sq_nonneg (vw.2 i)])
  · intro i
    rw [Finset.mem_Icc]
    exact hint_le (vw.2 i) (by nlinarith [hle i, sq_nonneg (vw.1 i)])

/-- Bijection between `ℤ × ℤ` and `{(v, w) : ℤ × ℤ // v + A w ≡ z [ZMOD B]}`. -/
def residue1Equiv (A : ℕ) (z : ZMod (Bval A)) :
    ℤ × ℤ ≃ {vw : ℤ × ℤ // ((vw.1 + (A : ℤ) * vw.2 : ℤ) : ZMod (Bval A)) = z} where
  toFun mn := ⟨((z.val : ℤ) + mn.1 * (Bval A : ℤ) - mn.2 * (A : ℤ), mn.2), by
    have h1 : (z.val : ℤ) + mn.1 * (Bval A : ℤ) - mn.2 * (A : ℤ) + (A : ℤ) * mn.2 =
        (z.val : ℤ) + mn.1 * (Bval A : ℤ) := by ring
    rw [h1]
    simp⟩
  invFun vw := ((vw.1.1 + (A : ℤ) * vw.1.2 - (z.val : ℤ)) / (Bval A : ℤ), vw.1.2)
  left_inv := by
    rintro ⟨m, n⟩
    have hBne : (Bval A : ℤ) ≠ 0 := by exact_mod_cast (Bval_pos A).ne'
    ext
    · dsimp only
      have h1 : (z.val : ℤ) + m * (Bval A : ℤ) - n * (A : ℤ) + (A : ℤ) * n - (z.val : ℤ) =
          m * (Bval A : ℤ) := by ring
      rw [h1, Int.mul_ediv_cancel _ hBne]
    · rfl
  right_inv := by
    rintro ⟨⟨v, w⟩, hvw⟩
    apply Subtype.ext
    ext
    · dsimp only
      have hdvd : (Bval A : ℤ) ∣ (v + (A : ℤ) * w - (z.val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hvw, Int.cast_natCast,
          ZMod.natCast_zmod_val, sub_self]
      rw [Int.ediv_mul_cancel hdvd]
      ring
    · rfl

private lemma complex_natAbs_sq (x : ℤ) : ((x.natAbs : ℂ) ^ 2) = (x : ℂ) ^ 2 := by
  rw [← Int.cast_natCast x.natAbs, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]

lemma theta1_deltaZ1_eq_tsum (A : ℕ) (z : ZMod (Bval A)) (τ : ℍ) :
    theta1 A (deltaZ1 A z) τ =
      ∑' vw : {p : ℤ × ℤ // ((p.1 + (A : ℤ) * p.2 : ℤ) : ZMod (Bval A)) = z},
        (Periodic.qParam 1 τ) ^ (vw.1.1.natAbs ^ 2 + vw.1.2.natAbs ^ 2) := by
  rw [theta1_eq_tsum, ← (residue1Equiv A z).tsum_eq]
  have hBne : (Bval A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Bval_pos A).ne'
  refine tsum_congr fun mn => ?_
  have hval1 : ((deltaZ1 A z).1.val : ℤ) = 2 * (z.val : ℤ) := by
    simp only [deltaZ1]
    have hlt : 2 * z.val < 2 * Bval A := Nat.mul_lt_mul_of_pos_left z.val_lt (by decide)
    exact_mod_cast ZMod.val_natCast_of_lt hlt
  have hval2 : ((deltaZ1 A z).2.val : ℤ) = 0 := by simp [deltaZ1]
  have hx : coordX A (deltaZ1 A z).1.val (deltaZ1 A z).2.val mn.1 mn.2 =
      ((residue1Equiv A z mn).1.1 : ℝ) := by
    simp only [coordX, hval1, hval2, residue1Equiv, Equiv.coe_fn_mk]
    push_cast
    field_simp [hBne]
    ring
  have hy : coordY A (deltaZ1 A z).2.val mn.2 = ((residue1Equiv A z mn).1.2 : ℝ) := by
    simp only [coordY, hval2, residue1Equiv, Equiv.coe_fn_mk]
    simp
  rw [hx, hy]
  simp only [Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  rw [complex_natAbs_sq, complex_natAbs_sq]
  ring

lemma summable_norm_theta1_deltaZ1 (A : ℕ) (z : ZMod (Bval A)) (τ : ℍ) :
    Summable (fun vw : {p : ℤ × ℤ // ((p.1 + (A : ℤ) * p.2 : ℤ) : ZMod (Bval A)) = z} =>
      ‖(Periodic.qParam 1 τ) ^ (vw.1.1.natAbs ^ 2 + vw.1.2.natAbs ^ 2)‖) := by
  rw [← (residue1Equiv A z).summable_iff]
  have hBne : (Bval A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Bval_pos A).ne'
  refine (summable_norm_theta1_tsum A (deltaZ1 A z) τ).congr fun mn => ?_
  have hval1 : ((deltaZ1 A z).1.val : ℤ) = 2 * (z.val : ℤ) := by
    simp only [deltaZ1]
    have hlt : 2 * z.val < 2 * Bval A := Nat.mul_lt_mul_of_pos_left z.val_lt (by decide)
    exact_mod_cast ZMod.val_natCast_of_lt hlt
  have hval2 : ((deltaZ1 A z).2.val : ℤ) = 0 := by simp [deltaZ1]
  have hx : coordX A (deltaZ1 A z).1.val (deltaZ1 A z).2.val mn.1 mn.2 =
      ((residue1Equiv A z mn).1.1 : ℝ) := by
    simp only [coordX, hval1, hval2, residue1Equiv, Equiv.coe_fn_mk]
    push_cast
    field_simp [hBne]
    ring
  have hy : coordY A (deltaZ1 A z).2.val mn.2 = ((residue1Equiv A z mn).1.2 : ℝ) := by
    simp only [coordY, hval2, residue1Equiv, Equiv.coe_fn_mk]
    simp
  rw [hx, hy]
  congr 1
  simp only [Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  rw [complex_natAbs_sq, complex_natAbs_sq]
  ring

/-- Helper: product of `h` absolutely convergent `tsum`s over `Fin h` on a fixed index type `α`. -/
private lemma prod_tsum_fin {h : ℕ} {α : Type} {f : Fin h → α → ℂ}
    (hf : ∀ i, Summable (fun x => ‖f i x‖)) :
    Summable (fun x : Fin h → α => ‖∏ i, f i (x i)‖) ∧
      (∏ i : Fin h, ∑' x : α, f i x) = ∑' x : Fin h → α, ∏ i, f i (x i) := by
  induction h with
  | zero =>
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    simp
  | succ h ih =>
    obtain ⟨hsum', hprod'⟩ := ih (f := fun i => f i.succ) (fun i => hf i.succ)
    let e : (α × (Fin h → α)) ≃ (Fin (h + 1) → α) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun x => (x 0, fun i => x i.succ)
        left_inv := fun ⟨a, g⟩ => by
          apply Prod.ext
          · simp
          · funext i; simp
        right_inv := fun x => by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp }
    have hcons : ∀ p : α × (Fin h → α),
        (∏ i : Fin (h + 1), f i (e p i)) = f 0 p.1 * ∏ i : Fin h, f i.succ (p.2 i) := by
      intro p
      rw [Fin.prod_univ_succ]
      simp [e]
    have hnorm : Summable (fun p : α × (Fin h → α) =>
        ‖f 0 p.1 * ∏ i : Fin h, f i.succ (p.2 i)‖) :=
      Summable.mul_norm (f := f 0) (g := fun x : Fin h → α => ∏ i : Fin h, f i.succ (x i))
        (hf 0) hsum'
    have hnorm_e : Summable (fun x : Fin (h + 1) → α => ‖∏ i, f i (x i)‖) := by
      rw [← e.summable_iff]
      refine hnorm.congr fun p => ?_
      change ‖f 0 p.1 * ∏ i : Fin h, f i.succ (p.2 i)‖ = ‖∏ i : Fin (h + 1), f i (e p i)‖
      rw [hcons p]
    refine ⟨hnorm_e, ?_⟩
    rw [Fin.prod_univ_succ, hprod',
      tsum_mul_tsum_of_summable_norm (f := f 0)
        (g := fun x : Fin h → α => ∏ i : Fin h, f i.succ (x i)) (hf 0) hsum',
      ← e.tsum_eq]
    refine tsum_congr fun p => (hcons p).symm

/-- Exact `q`-expansion of `theta A h (deltaZ A h z)` and absolute summability. -/
lemma theta_deltaZ_qExpansion (A h : ℕ) (z : Fin h → ZMod (Bval A)) (τ : ℍ) :
    Summable (fun j : ℕ => (shellCountNat A h z j : ℝ) * ‖Periodic.qParam 1 τ‖ ^ j) ∧
      theta A h (deltaZ A h z) τ =
        ∑' j : ℕ, (shellCountNat A h z j : ℂ) * (Periodic.qParam 1 τ) ^ j := by
  let q := Periodic.qParam 1 τ
  let term1 (i : Fin h) (mn : ℤ × ℤ) : ℂ :=
    q ^ ((residue1Equiv A (z i) mn).1.1.natAbs ^ 2 + (residue1Equiv A (z i) mn).1.2.natAbs ^ 2)
  have h1 : ∀ i : Fin h, Summable (fun mn : ℤ × ℤ => ‖term1 i mn‖) := by
    intro i
    have h0 := (residue1Equiv A (z i)).summable_iff.mpr (summable_norm_theta1_deltaZ1 A (z i) τ)
    exact h0
  obtain ⟨hsum_pi, hprod_pi⟩ := prod_tsum_fin (α := ℤ × ℤ) (f := term1) h1
  let R (x : Fin h → ℤ × ℤ) : ℕ :=
    ∑ i : Fin h, ((residue1Equiv A (z i) (x i)).1.1.natAbs ^ 2 +
      (residue1Equiv A (z i) (x i)).1.2.natAbs ^ 2)
  have hterm_eq : ∀ x : Fin h → ℤ × ℤ, (∏ i : Fin h, term1 i (x i)) = q ^ R x := by
    intro x
    simp only [term1, R, Finset.prod_pow_eq_pow_sum]
  have hsum_R_norm : Summable (fun x : Fin h → ℤ × ℤ => ‖q ^ R x‖) :=
    hsum_pi.congr fun x => by rw [hterm_eq]
  -- Bijection between the `j`-fiber of `R` and `shellSet A h z j`
  have hfiber_equiv : ∀ j : ℕ, {x : Fin h → ℤ × ℤ // R x = j} ≃ shellSet A h z j := by
    intro j
    refine
      { toFun := fun ⟨x, hx⟩ =>
          ⟨(fun i => (residue1Equiv A (z i) (x i)).1.1, fun i => (residue1Equiv A (z i) (x i)).1.2),
            (mem_shellSet A h z j _).mpr ⟨fun i => (residue1Equiv A (z i) (x i)).2, by
              have h1 : (∑ i : Fin h, ((residue1Equiv A (z i) (x i)).1.1 ^ 2 +
                  (residue1Equiv A (z i) (x i)).1.2 ^ 2)) = (R x : ℤ) := by
                simp only [R, Nat.cast_sum, Nat.cast_add, Nat.cast_pow, Int.natAbs_sq]
              rw [h1, hx]⟩⟩
        invFun := fun ⟨vw, hvw⟩ =>
          ⟨fun i => (residue1Equiv A (z i)).symm
              ⟨(vw.1 i, vw.2 i), ((mem_shellSet A h z j vw).mp hvw).1 i⟩, by
            have h2 := ((mem_shellSet A h z j vw).mp hvw).2
            have h1 : ((∑ i : Fin h, ((vw.1 i).natAbs ^ 2 + (vw.2 i).natAbs ^ 2) : ℕ) : ℤ) =
                (j : ℤ) := by
              simpa [Nat.cast_sum, Nat.cast_add, Nat.cast_pow, Int.natAbs_sq] using h2
            have hR : R (fun i => (residue1Equiv A (z i)).symm
                ⟨(vw.1 i, vw.2 i), ((mem_shellSet A h z j vw).mp hvw).1 i⟩) =
                ∑ i : Fin h, ((vw.1 i).natAbs ^ 2 + (vw.2 i).natAbs ^ 2) := by
              simp only [R, Equiv.apply_symm_apply]
            rw [hR]
            exact_mod_cast h1⟩
        left_inv := by
          rintro ⟨x, hx⟩
          apply Subtype.ext
          funext i
          exact (residue1Equiv A (z i)).symm_apply_apply (x i)
        right_inv := by
          rintro ⟨⟨v, w⟩, hvw⟩
          apply Subtype.ext
          ext i <;> simp }
  -- Group by fibers of `R` using `Equiv.sigmaFiberEquiv R`
  let eqv := Equiv.sigmaFiberEquiv R
  have hsum_sig_norm : Summable (fun s : Σ j : ℕ, {x : Fin h → ℤ × ℤ // R x = j} =>
      ‖q ^ s.1‖) := by
    refine (eqv.summable_iff.mpr hsum_R_norm).congr fun s => ?_
    simp [eqv, s.2.2]
  have hsum_j_norm : Summable (fun j : ℕ => (shellCountNat A h z j : ℝ) * ‖q‖ ^ j) := by
    have h0 := hsum_sig_norm.sigma
    refine h0.congr fun j => ?_
    haveI : Fintype {x : Fin h → ℤ × ℤ // R x = j} :=
      Fintype.ofEquiv _ (hfiber_equiv j).symm
    rw [tsum_fintype]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, norm_pow]
    congr 1
    exact_mod_cast (Fintype.card_congr (hfiber_equiv j)).trans (Fintype.card_coe _)
  refine ⟨hsum_j_norm, ?_⟩
  have htheta : theta A h (deltaZ A h z) τ = ∑' x : Fin h → ℤ × ℤ, q ^ R x := by
    calc
      theta A h (deltaZ A h z) τ = ∏ i : Fin h, theta1 A (deltaZ1 A (z i)) τ := rfl
      _ = ∏ i : Fin h, ∑' mn : ℤ × ℤ, term1 i mn := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [theta1_deltaZ1_eq_tsum A (z i) τ, ← (residue1Equiv A (z i)).tsum_eq]
      _ = ∑' x : Fin h → ℤ × ℤ, ∏ i : Fin h, term1 i (x i) := hprod_pi
      _ = ∑' x : Fin h → ℤ × ℤ, q ^ R x := tsum_congr hterm_eq
  rw [htheta, ← eqv.tsum_eq]
  have hsum_sig : Summable (fun s : Σ j : ℕ, {x : Fin h → ℤ × ℤ // R x = j} => q ^ s.1) :=
    hsum_sig_norm.of_norm
  have heqv_val : (fun s : Σ j : ℕ, {x : Fin h → ℤ × ℤ // R x = j} => q ^ R (eqv s)) =
      (fun s => q ^ s.1) := by
    funext s; simp [eqv, s.2.2]
  rw [heqv_val, hsum_sig.tsum_sigma' (fun j => by
    haveI : Fintype {x : Fin h → ℤ × ℤ // R x = j} :=
      Fintype.ofEquiv _ (hfiber_equiv j).symm
    exact (hasSum_fintype _).summable)]
  refine tsum_congr fun j => ?_
  haveI : Fintype {x : Fin h → ℤ × ℤ // R x = j} :=
    Fintype.ofEquiv _ (hfiber_equiv j).symm
  rw [tsum_fintype]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  exact_mod_cast (Fintype.card_congr (hfiber_equiv j)).trans (Fintype.card_coe _)

/-- If a linear combination `F = ∑ z, b z • θ_{δ_z}` vanishes through degree `H`,
then `F τ = q ^ (H + 1) * Ftilde τ` for a function `Ftilde` bounded as `Im τ → ∞`. -/
lemma linearComb_factor_qPow (A h H : ℕ) (b : (Fin h → ZMod (Bval A)) → ℂ)
    (hvan : ∀ j ≤ H, ∑ z : Fin h → ZMod (Bval A), b z * (shellCountNat A h z j : ℂ) = 0) :
    ∃ Ftilde : ℍ → ℂ, IsBoundedAtImInfty Ftilde ∧
      ∀ τ : ℍ, (∑ z : Fin h → ZMod (Bval A), b z * theta A h (deltaZ A h z) τ) =
        (Periodic.qParam 1 τ) ^ (H + 1) * Ftilde τ := by
  let c : ℕ → ℂ := fun j => ∑ z : Fin h → ZMod (Bval A), b z * (shellCountNat A h z j : ℂ)
  let Ftilde : ℍ → ℂ := fun τ => ∑' k : ℕ, c (k + (H + 1)) * (Periodic.qParam 1 τ) ^ k
  have hsum_c_norm : ∀ τ : ℍ, Summable (fun j : ℕ => ‖c j‖ * ‖Periodic.qParam 1 τ‖ ^ j) := by
    intro τ
    have hdom : Summable (fun j : ℕ =>
        ∑ z : Fin h → ZMod (Bval A), ‖b z‖ * ((shellCountNat A h z j : ℝ) * ‖Periodic.qParam 1 τ‖ ^ j)) :=
      summable_sum fun z _ => (theta_deltaZ_qExpansion A h z τ).1.mul_left ‖b z‖
    refine hdom.of_nonneg_of_le (fun j => mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))
      fun j => ?_
    have htri : ‖c j‖ ≤ ∑ z : Fin h → ZMod (Bval A), ‖b z‖ * (shellCountNat A h z j : ℝ) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
      rw [norm_mul, Complex.norm_natCast]
    calc
      ‖c j‖ * ‖Periodic.qParam 1 τ‖ ^ j
          ≤ (∑ z : Fin h → ZMod (Bval A), ‖b z‖ * (shellCountNat A h z j : ℝ)) *
              ‖Periodic.qParam 1 τ‖ ^ j :=
            mul_le_mul_of_nonneg_right htri (pow_nonneg (norm_nonneg _) _)
      _ = ∑ z : Fin h → ZMod (Bval A), ‖b z‖ * ((shellCountNat A h z j : ℝ) *
            ‖Periodic.qParam 1 τ‖ ^ j) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun z _ => by ring
  refine ⟨Ftilde, ?_, ?_⟩
  · -- Boundedness of `Ftilde` at `∞`: compare with `τ = UpperHalfPlane.I` for `Im τ ≥ 1`
    let r : ℝ := ‖Periodic.qParam 1 UpperHalfPlane.I‖
    have hr_pos : 0 < r := by
      simp only [r, Periodic.qParam, Complex.ofReal_one, div_one, Complex.norm_exp]
      exact Real.exp_pos _
    have hsum_I : Summable (fun j : ℕ => ‖c j‖ * r ^ j) := hsum_c_norm UpperHalfPlane.I
    have hsum_shift : Summable (fun k : ℕ => ‖c (k + (H + 1))‖ * r ^ k) := by
      have h1 : Summable (fun k : ℕ => ‖c (k + (H + 1))‖ * r ^ (k + (H + 1))) :=
        hsum_I.comp_injective (add_left_injective (H + 1))
      refine (h1.mul_left (r ^ (H + 1))⁻¹).congr fun k => ?_
      have hpow : r ^ (k + (H + 1)) = r ^ (H + 1) * r ^ k := by rw [pow_add, mul_comm]
      rw [hpow]
      field_simp [pow_ne_zero (H + 1) hr_pos.ne']
    rw [IsBoundedAtImInfty, Filter.BoundedAtFilter, Asymptotics.isBigO_iff]
    refine ⟨∑' k : ℕ, ‖c (k + (H + 1))‖ * r ^ k, ?_⟩
    rw [atImInfty, Filter.eventually_comap]
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy τ hτ
    simp only [Pi.one_apply, norm_one, mul_one]
    have hq_le : ‖Periodic.qParam 1 τ‖ ≤ r := by
      simp only [r, Periodic.qParam, Complex.ofReal_one, div_one, Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hre : ∀ w : ℍ, (2 * π * I * (w : ℂ)).re = -2 * π * w.im := fun w => by
        have : 2 * π * I * (w : ℂ) = ((2 * π : ℝ) : ℂ) * (I * (w : ℂ)) := by push_cast; ring
        rw [this, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]
        ring
      have hIim : UpperHalfPlane.I.im = 1 := by simp [UpperHalfPlane.I]
      rw [hre τ, hre UpperHalfPlane.I, hIim, hτ]
      nlinarith [Real.pi_pos]
    have hterm_le : ∀ k : ℕ, ‖c (k + (H + 1)) * (Periodic.qParam 1 τ) ^ k‖ ≤
        ‖c (k + (H + 1))‖ * r ^ k := fun k => by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq_le k) (norm_nonneg _)
    have hsum_τ : Summable (fun k : ℕ => ‖c (k + (H + 1)) * (Periodic.qParam 1 τ) ^ k‖) :=
      hsum_shift.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
    exact (norm_tsum_le_tsum_norm hsum_τ).trans (hsum_τ.tsum_le_tsum hterm_le hsum_shift)
  · intro τ
    have hsum_z : ∀ z : Fin h → ZMod (Bval A),
        Summable (fun j : ℕ => b z * ((shellCountNat A h z j : ℂ) * (Periodic.qParam 1 τ) ^ j)) := by
      intro z
      apply Summable.of_norm
      simpa [norm_mul, norm_pow] using (theta_deltaZ_qExpansion A h z τ).1.mul_left ‖b z‖
    have hF : (∑ z : Fin h → ZMod (Bval A), b z * theta A h (deltaZ A h z) τ) =
        ∑' j : ℕ, c j * (Periodic.qParam 1 τ) ^ j := by
      calc
        ∑ z : Fin h → ZMod (Bval A), b z * theta A h (deltaZ A h z) τ
            = ∑ z : Fin h → ZMod (Bval A),
                ∑' j : ℕ, b z * ((shellCountNat A h z j : ℂ) * (Periodic.qParam 1 τ) ^ j) := by
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [(theta_deltaZ_qExpansion A h z τ).2, tsum_mul_left]
        _ = ∑' j : ℕ, ∑ z : Fin h → ZMod (Bval A),
                b z * ((shellCountNat A h z j : ℂ) * (Periodic.qParam 1 τ) ^ j) :=
              (Summable.tsum_finsetSum (fun z _ => hsum_z z)).symm
        _ = ∑' j : ℕ, c j * (Periodic.qParam 1 τ) ^ j := by
              refine tsum_congr fun j => ?_
              simp only [c, Finset.sum_mul]
              refine Finset.sum_congr rfl fun z _ => by ring
    rw [hF]
    have hsum_c : Summable (fun j : ℕ => c j * (Periodic.qParam 1 τ) ^ j) :=
      (hsum_c_norm τ).of_norm_bounded (fun j => by simp [norm_pow])
    rw [← hsum_c.sum_add_tsum_nat_add (H + 1)]
    have hlow : ∑ j ∈ Finset.range (H + 1), c j * (Periodic.qParam 1 τ) ^ j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      simp only [c]
      rw [hvan j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), zero_mul]
    rw [hlow, zero_add]
    simp only [Ftilde, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [pow_add]
    ring

end Sqrt12.Theta
