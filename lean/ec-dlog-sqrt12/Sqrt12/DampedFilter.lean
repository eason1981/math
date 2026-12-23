import ECIdentity.Fourier
import ECIdentity.PrimeSupply
import ECIdentity.ShortCRT
import ECIdentity.Window
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 8: Multi-constraint damped congruences and integer reconstruction

This module formalizes Section 8.2 of the paper (`arithmetic.tex`):
1. The damped congruence replacement (8.3) for `h` simultaneous quadratic
   constraints `J_i(z) ≤ m_i` with periods `L_i' = 8 * h * (m_i + 1)` and
   damping parameter `P_f`, exact inside the feasible region and exponentially
   small outside (`V(z) ≥ 8 * h`).
2. Finite Fourier inversion replacing the congruences by quadratic phases
   `b_i * J_i(z) / L_i'` and outer coefficients, with total weight bound `W_f`
   and frequency count `N_f = ∏_i L_i'`.
3. Error propagation for approximating the outer coefficients and inner
   interval-window Gaussian sums to precision `η`, plus the outer `f_{P(z) mod (ℓ-1)}`
   Fourier transform and final rounding within `< 1/4` to recover the exact integer.
-/

namespace Sqrt12.DampedFilter

open Finset Complex Real

noncomputable section

/-- Complex character `e(t) = exp(2π i t)`. -/
def ee (t : ℝ) : ℂ := Complex.exp (2 * (π : ℂ) * I * (t : ℂ))

theorem ee_zero : ee 0 = 1 := by
  simp [ee]

theorem ee_add (x y : ℝ) : ee (x + y) = ee x * ee y := by
  unfold ee
  push_cast
  rw [mul_add, Complex.exp_add]

theorem ee_neg (x : ℝ) : ee (-x) = (ee x)⁻¹ := by
  unfold ee
  push_cast
  rw [mul_neg, Complex.exp_neg]

theorem norm_ee (t : ℝ) : ‖ee t‖ = 1 := by
  unfold ee
  rw [show (2 : ℂ) * (π : ℂ) * I * (t : ℂ) = ((2 * π * t : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem ee_int (k : ℤ) : ee (k : ℝ) = 1 := by
  unfold ee
  rw [show (2 : ℂ) * (π : ℂ) * I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * (π : ℂ) * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

/-- Primitive root of unity `ee (1 / L)` has order `L`. -/
theorem ee_inv_primitive {L : ℕ} (hL : 0 < L) :
    IsPrimitiveRoot (ee (1 / (L : ℝ))) L := by
  have h : ee (1 / (L : ℝ)) = Complex.exp (2 * (π : ℂ) * I / (L : ℂ)) := by
    unfold ee
    push_cast
    ring_nf
  rw [h]
  exact Complex.isPrimitiveRoot_exp L hL.ne'

theorem ee_pow_nat (x : ℝ) (n : ℕ) : ee x ^ n = ee ((n : ℝ) * x) := by
  unfold ee
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Finite Fourier orthogonality for `ee (b * (J - j) / L)` over `b ∈ Fin L`. -/
theorem fourier_congruence {L : ℕ} (hL : 0 < L) (J j : ℕ) (hj : j < L) :
    (∑ b : Fin L, ee ((b.val : ℝ) * ((J : ℝ) - (j : ℝ)) / (L : ℝ))) / (L : ℂ) =
      if J % L = j then 1 else 0 := by
  let ζ := ee (1 / (L : ℝ))
  have hζ : IsPrimitiveRoot ζ L := ee_inv_primitive hL
  have hterm (b : Fin L) :
      ee ((b.val : ℝ) * ((J : ℝ) - (j : ℝ)) / (L : ℝ)) =
        ((ζ ^ j)⁻¹) ^ b.val * (ζ ^ J) ^ b.val := by
    simp only [ζ, ee_pow_nat, ← ee_neg, ← ee_add]
    congr 1
    field_simp
    ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun v => ((ζ ^ j)⁻¹) ^ v * (ζ ^ J) ^ v)]
  exact ECIdentity.Window.shell_eq hζ hj J

section MultiConstraint

variable {h : ℕ}

/-- Normalized potential `V(z) = ∑ i, J_i(z) / (m_i + 1)`. -/
def potential (m : Fin h → ℕ) (J : Fin h → ℕ) : ℝ :=
  ∑ i : Fin h, (J i : ℝ) / ((m i + 1 : ℕ) : ℝ)

theorem potential_nonneg (m : Fin h → ℕ) (J : Fin h → ℕ) :
    0 ≤ potential m J :=
  sum_nonneg fun _ _ => by positivity

/-- Period for constraint `i`: `L_i' = 8 * h * (m_i + 1)`. -/
def period (h : ℕ) (m : Fin h → ℕ) (i : Fin h) : ℕ :=
  8 * h * (m i + 1)

theorem period_pos (hh : 0 < h) (m : Fin h → ℕ) (i : Fin h) :
    0 < period h m i := by
  unfold period
  positivity

theorem m_lt_period (hh : 0 < h) (m : Fin h → ℕ) (i : Fin h) :
    m i < period h m i := by
  unfold period
  have : 1 ≤ h := hh
  nlinarith

/-- Single-axis exact table weight (0 outside `[0, m_i]`). -/
def exactAxis (m : ℕ) (a : ℕ → ℝ) (J : ℕ) : ℝ :=
  if J ≤ m then a J else 0

/-- Single-axis damped congruence replacement from equation (8.3). -/
def dampedAxis (Pf : ℝ) (L m : ℕ) (a : ℕ → ℝ) (J : ℕ) : ℝ :=
  Real.exp (-π * Pf * (J : ℝ) / ((m + 1 : ℕ) : ℝ)) *
    ∑ j ∈ range (m + 1),
      if J % L = j then a j * Real.exp (π * Pf * (j : ℝ) / ((m + 1 : ℕ) : ℝ)) else 0

/-- Single-axis Fourier coefficient at frequency `b : Fin L`. -/
def axisCoeff (Pf : ℝ) (L m : ℕ) (a : ℕ → ℝ) (b : Fin L) : ℂ :=
  (∑ j ∈ range (m + 1),
    ((a j * Real.exp (π * Pf * (j : ℝ) / ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
      ee (-((b.val : ℝ) * (j : ℝ) / (L : ℝ)))) / (L : ℂ)

/-- Fourier expansion of `dampedAxis`: exact identity for every `J : ℕ`. -/
theorem dampedAxis_eq_fourier {L m : ℕ} (hL : m < L) (Pf : ℝ) (a : ℕ → ℝ) (J : ℕ) :
    (dampedAxis Pf L m a J : ℂ) =
      ∑ b : Fin L,
        axisCoeff Pf L m a b *
          ((Real.exp (-π * Pf * (J : ℝ) / ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
          ee ((b.val : ℝ) * (J : ℝ) / (L : ℝ)) := by
  have hLpos : 0 < L := by omega
  unfold dampedAxis axisCoeff
  have hpull :
      ∑ b : Fin L,
        (∑ j ∈ range (m + 1),
          ((a j * Real.exp (π * Pf * (j : ℝ) / ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
            ee (-((b.val : ℝ) * (j : ℝ) / (L : ℝ)))) / (L : ℂ) *
          ((Real.exp (-π * Pf * (J : ℝ) / ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
          ee ((b.val : ℝ) * (J : ℝ) / (L : ℝ)) =
      ((Real.exp (-π * Pf * (J : ℝ) / ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
        ∑ j ∈ range (m + 1),
          ((a j * Real.exp (π * Pf * (j : ℝ) / ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
            ((∑ b : Fin L, ee ((b.val : ℝ) * ((J : ℝ) - (j : ℝ)) / (L : ℝ))) / (L : ℂ)) := by
    rw [mul_sum]
    conv_rhs =>
      arg 2; ext j
      rw [← mul_assoc, mul_div_assoc', mul_sum, div_eq_mul_inv, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [div_eq_mul_inv, sum_mul, sum_mul, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    have he : ee (-((b.val : ℝ) * (j : ℝ) / (L : ℝ))) * ee ((b.val : ℝ) * (J : ℝ) / (L : ℝ)) =
        ee ((b.val : ℝ) * ((J : ℝ) - (j : ℝ)) / (L : ℝ)) := by
      rw [← ee_add]
      congr 1
      ring
    calc
      ((a j * Real.exp (π * Pf * (j : ℝ) / ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
          ee (-((b.val : ℝ) * (j : ℝ) / (L : ℝ))) * (L : ℂ)⁻¹ *
          ((Real.exp (-π * Pf * (J : ℝ) / ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
          ee ((b.val : ℝ) * (J : ℝ) / (L : ℝ))
        = ((Real.exp (-π * Pf * (J : ℝ) / ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
          ((a j * Real.exp (π * Pf * (j : ℝ) / ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
          (ee (-((b.val : ℝ) * (j : ℝ) / (L : ℝ))) * ee ((b.val : ℝ) * (J : ℝ) / (L : ℝ))) * (L : ℂ)⁻¹ := by
            ring
      _ = _ := by rw [he]
  rw [hpull, Complex.ofReal_mul, Complex.ofReal_sum]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hjL : j < L := (mem_range.mp hj).trans_le hL
  rw [fourier_congruence hLpos J j hjL]
  split_ifs <;> simp

/-- Exactness of `dampedAxis` whenever `J ≤ m < L`. -/
theorem dampedAxis_eq_exact {L m : ℕ} (hL : m < L) (Pf : ℝ) (a : ℕ → ℝ) {J : ℕ} (hJ : J ≤ m) :
    dampedAxis Pf L m a J = a J := by
  unfold dampedAxis
  have hmod : J % L = J := Nat.mod_eq_of_lt (hJ.trans_lt hL)
  rw [sum_eq_single J]
  · rw [if_pos hmod, ← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
    have hzero : -(π * Pf * (J : ℝ) / ((m + 1 : ℕ) : ℝ)) +
        π * Pf * (J : ℝ) / ((m + 1 : ℕ) : ℝ) = 0 := by ring
    rw [show -π * Pf * (J : ℝ) / ((m + 1 : ℕ) : ℝ) =
        -(π * Pf * (J : ℝ) / ((m + 1 : ℕ) : ℝ)) by ring, hzero, Real.exp_zero, mul_one]
  · intro j _ hne
    rw [if_neg (by rw [hmod]; exact hne.symm)]
  · intro hnot
    exact (hnot (mem_range.mpr (by omega))).elim

/-- Pointwise bound on `|dampedAxis|` for arbitrary `J : ℕ`. -/
theorem abs_dampedAxis_le {L m : ℕ} {Pf Astar : ℝ}
    (hPf : 0 ≤ Pf) (hA : 0 ≤ Astar)
    (a : ℕ → ℝ) (ha : ∀ j ≤ m, |a j| ≤ Astar) (J : ℕ) :
    |dampedAxis Pf L m a J| ≤
      Astar * Real.exp (π * Pf) * Real.exp (-π * Pf * (J : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
  unfold dampedAxis
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  by_cases hhit : J % L ≤ m
  · rw [sum_eq_single (J % L)]
    · rw [if_pos rfl, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hratio : ((J % L : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact_mod_cast (by omega : J % L ≤ m + 1)
      have hexp : Real.exp (π * Pf * ((J % L : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤ Real.exp (π * Pf) := by
        apply Real.exp_le_exp.mpr
        rw [mul_div_assoc]
        exact mul_le_of_le_one_right (mul_nonneg pi_pos.le hPf) hratio
      have hprod := mul_le_mul (ha (J % L) hhit) hexp (Real.exp_pos _).le hA
      calc
        Real.exp (-π * Pf * (J : ℝ) / ((m + 1 : ℕ) : ℝ)) *
            (|a (J % L)| * Real.exp (π * Pf * ((J % L : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)))
          ≤ Real.exp (-π * Pf * (J : ℝ) / ((m + 1 : ℕ) : ℝ)) * (Astar * Real.exp (π * Pf)) :=
            mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
        _ = _ := by ring
    · intro j _ hne
      rw [if_neg hne.symm]
    · intro hnot
      exact (hnot (mem_range.mpr (by omega))).elim
  · have hzero : (∑ j ∈ range (m + 1),
        if J % L = j then a j * Real.exp (π * Pf * (j : ℝ) / ((m + 1 : ℕ) : ℝ)) else 0) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      have hj' : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [if_neg (by omega)]
    rw [hzero, abs_zero, mul_zero]
    positivity

/-- If `dampedAxis ≠ 0` and `J > m`, then `J ≥ L`. -/
theorem ge_period_of_dampedAxis_ne_zero {L m : ℕ} (Pf : ℝ) (a : ℕ → ℝ)
    {J : ℕ} (hgt : m < J) (hne : dampedAxis Pf L m a J ≠ 0) : L ≤ J := by
  by_contra hlt
  push Not at hlt
  apply hne
  unfold dampedAxis
  have hmod : J % L = J := Nat.mod_eq_of_lt hlt
  have hzero : (∑ j ∈ range (m + 1),
      if J % L = j then a j * Real.exp (π * Pf * (j : ℝ) / ((m + 1 : ℕ) : ℝ)) else 0) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    have hj' : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [if_neg (by omega)]
  rw [hzero, mul_zero]

/-- Multi-constraint exact product. -/
def exactProd (m : Fin h → ℕ) (a : Fin h → ℕ → ℝ) (J : Fin h → ℕ) : ℝ :=
  ∏ i : Fin h, exactAxis (m i) (a i) (J i)

/-- Multi-constraint damped congruence product. -/
def dampedProd (Pf : ℝ) (m : Fin h → ℕ) (a : Fin h → ℕ → ℝ) (J : Fin h → ℕ) : ℝ :=
  ∏ i : Fin h, dampedAxis Pf (period h m i) (m i) (a i) (J i)

/-- Inside all constraints (`∀ i, J i ≤ m i`), the damped product is exact. -/
theorem dampedProd_eq_exact (hh : 0 < h) (Pf : ℝ) (m : Fin h → ℕ) (a : Fin h → ℕ → ℝ)
    (J : Fin h → ℕ) (hJ : ∀ i, J i ≤ m i) :
    dampedProd Pf m a J = exactProd m a J := by
  unfold dampedProd exactProd
  refine prod_congr rfl fun i _ => ?_
  rw [dampedAxis_eq_exact (m_lt_period hh m i) Pf (a i) (hJ i), exactAxis, if_pos (hJ i)]

/-- Outside the constraints, any nonzero `dampedProd` forces `V(J) ≥ 8 * h`. -/
theorem potential_ge_of_outside (Pf : ℝ) (m : Fin h → ℕ) (a : Fin h → ℕ → ℝ)
    (J : Fin h → ℕ) (hout : ¬ ∀ i, J i ≤ m i) (hne : dampedProd Pf m a J ≠ 0) :
    (8 * h : ℝ) ≤ potential m J := by
  push Not at hout
  obtain ⟨i₀, hi₀⟩ := hout
  have haxis : dampedAxis Pf (period h m i₀) (m i₀) (a i₀) (J i₀) ≠ 0 := by
    intro h0
    apply hne
    unfold dampedProd
    exact prod_eq_zero (mem_univ i₀) h0
  have hge : period h m i₀ ≤ J i₀ :=
    ge_period_of_dampedAxis_ne_zero Pf (a i₀) hi₀ haxis
  have hterm : (8 * h : ℝ) ≤ (J i₀ : ℝ) / ((m i₀ + 1 : ℕ) : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    have hge' : (8 * (h : ℝ)) * ((m i₀ + 1 : ℕ) : ℝ) ≤ (J i₀ : ℝ) := by
      exact_mod_cast hge
    exact hge'
  exact hterm.trans (single_le_sum (f := fun i => (J i : ℝ) / ((m i + 1 : ℕ) : ℝ))
    (fun _ _ => by positivity) (mem_univ i₀))

/-- Pointwise aliasing error bound outside the constraints (Section 8.2, equation after (8.3)):
`|(dampedProd - exactProd)(J)| ≤ A_*^h * exp(-3π P_f h) * exp(-π V(J) / 2)` when `P_f ≥ 1`. -/
theorem alias_pointwise_bound (hh : 0 < h) {Pf Astar : ℝ}
    (hPf : 1 ≤ Pf) (hA : 0 ≤ Astar)
    (m : Fin h → ℕ) (a : Fin h → ℕ → ℝ)
    (ha : ∀ i, ∀ j ≤ m i, |a i j| ≤ Astar) (J : Fin h → ℕ) :
    |dampedProd Pf m a J - exactProd m a J| ≤
      Astar ^ h * Real.exp (-3 * π * Pf * (h : ℝ)) * Real.exp (-π * potential m J / 2) := by
  by_cases hin : ∀ i, J i ≤ m i
  · rw [dampedProd_eq_exact hh Pf m a J hin, sub_self, abs_zero]
    positivity
  · have hexact : exactProd m a J = 0 := by
      push Not at hin
      obtain ⟨i₀, hi₀⟩ := hin
      unfold exactProd
      apply prod_eq_zero (mem_univ i₀)
      unfold exactAxis
      rw [if_neg (not_le.mpr hi₀)]
    rw [hexact, sub_zero]
    by_cases hne : dampedProd Pf m a J = 0
    · rw [hne, abs_zero]
      positivity
    · have hV : (8 * h : ℝ) ≤ potential m J :=
        potential_ge_of_outside Pf m a J hin hne
      have hprod : |dampedProd Pf m a J| ≤
          Astar ^ h * Real.exp (π * Pf * (h : ℝ)) * Real.exp (-π * Pf * potential m J) := by
        unfold dampedProd
        rw [Finset.abs_prod]
        calc
          ∏ i : Fin h, |dampedAxis Pf (period h m i) (m i) (a i) (J i)|
            ≤ ∏ i : Fin h, (Astar * Real.exp (π * Pf) *
                Real.exp (-π * Pf * (J i : ℝ) / ((m i + 1 : ℕ) : ℝ))) :=
              prod_le_prod₀ (fun _ _ => abs_nonneg _)
                (fun i _ => abs_dampedAxis_le (by linarith) hA (a i) (ha i) (J i))
          _ = (∏ _i : Fin h, Astar) * (∏ _i : Fin h, Real.exp (π * Pf)) *
                (∏ i : Fin h, Real.exp (-π * Pf * (J i : ℝ) / ((m i + 1 : ℕ) : ℝ))) := by
              rw [prod_mul_distrib, prod_mul_distrib]
          _ = Astar ^ h * Real.exp (π * Pf * (h : ℝ)) * Real.exp (-π * Pf * potential m J) := by
              rw [prod_const, card_univ, Fintype.card_fin,
                prod_const, card_univ, Fintype.card_fin, ← Real.exp_nat_mul,
                ← Real.exp_sum, potential, mul_sum]
              have hsum : (∑ x : Fin h, -π * Pf * (J x : ℝ) / ((m x + 1 : ℕ) : ℝ)) =
                  ∑ i : Fin h, -π * Pf * ((J i : ℝ) / ((m i + 1 : ℕ) : ℝ)) :=
                sum_congr rfl fun _ _ => by ring
              rw [hsum, show (h : ℝ) * (π * Pf) = π * Pf * (h : ℝ) by ring]
      refine hprod.trans ?_
      rw [mul_assoc (Astar ^ h), mul_assoc (Astar ^ h), ← Real.exp_add, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have hpi : 0 < π := Real.pi_pos
      have hh' : (0 : ℝ) < h := by exact_mod_cast hh
      have hstep : 4 * Pf * (h : ℝ) ≤ (Pf - 1 / 2) * potential m J := by
        calc
          4 * Pf * (h : ℝ) = (Pf / 2) * (8 * (h : ℝ)) := by ring
          _ ≤ (Pf - 1 / 2) * potential m J :=
            mul_le_mul (by linarith) hV (by positivity) (by linarith)
      nlinarith

/-- Product Fourier expansion of `dampedProd` over `b : ∀ i : Fin h, Fin (period h m i)`. -/
def prodCoeff (Pf : ℝ) (m : Fin h → ℕ) (a : Fin h → ℕ → ℝ)
    (b : ∀ i : Fin h, Fin (period h m i)) : ℂ :=
  ∏ i : Fin h, axisCoeff Pf (period h m i) (m i) (a i) (b i)

theorem dampedProd_eq_fourier (hh : 0 < h) (Pf : ℝ) (m : Fin h → ℕ) (a : Fin h → ℕ → ℝ)
    (J : Fin h → ℕ) :
    (dampedProd Pf m a J : ℂ) =
      ∑ b : (∀ i : Fin h, Fin (period h m i)),
        prodCoeff Pf m a b *
          ((Real.exp (-π * Pf * potential m J) : ℝ) : ℂ) *
          ee (∑ i : Fin h, ((b i).val : ℝ) * (J i : ℝ) / ((period h m i : ℕ) : ℝ)) := by
  unfold dampedProd
  rw [Complex.ofReal_prod]
  have haxis (i : Fin h) :
      (dampedAxis Pf (period h m i) (m i) (a i) (J i) : ℂ) =
        ∑ bi : Fin (period h m i),
          axisCoeff Pf (period h m i) (m i) (a i) bi *
            ((Real.exp (-π * Pf * (J i : ℝ) / ((m i + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
            ee ((bi.val : ℝ) * (J i : ℝ) / ((period h m i : ℕ) : ℝ)) :=
    dampedAxis_eq_fourier (m_lt_period hh m i) Pf (a i) (J i)
  simp_rw [haxis]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [prod_mul_distrib, prod_mul_distrib]
  congr 1
  · congr 1
    rw [← Complex.ofReal_prod, ← Real.exp_sum, potential, mul_sum]
    have hsum : (∑ x : Fin h, -π * Pf * (J x : ℝ) / ((m x + 1 : ℕ) : ℝ)) =
        ∑ i : Fin h, -π * Pf * ((J i : ℝ) / ((m i + 1 : ℕ) : ℝ)) :=
      sum_congr rfl fun _ _ => by ring
    rw [hsum]
  · unfold ee
    rw [← Complex.exp_sum, Complex.ofReal_sum, mul_sum]

/-- Bound on each single-axis Fourier coefficient:
`|axisCoeff Pf L m a b| ≤ (m + 1) * exp(π * Pf) * A_* / L ≤ (m + 1) * 2^(5 * Pf) * A_*`. -/
theorem norm_axisCoeff_le {L m : ℕ} (hL : 0 < L) {Pf Astar : ℝ}
    (hPf : 0 ≤ Pf) (a : ℕ → ℝ) (ha : ∀ j ≤ m, |a j| ≤ Astar)
    (b : Fin L) :
    ‖axisCoeff Pf L m a b‖ ≤ ((m + 1 : ℕ) : ℝ) * Real.exp (π * Pf) * Astar / (L : ℝ) := by
  unfold axisCoeff
  rw [norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    ‖∑ j ∈ range (m + 1),
        ((a j * Real.exp (π * Pf * (j : ℝ) / ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
          ee (-((b.val : ℝ) * (j : ℝ) / (L : ℝ)))‖
      ≤ ∑ j ∈ range (m + 1),
          ‖((a j * Real.exp (π * Pf * (j : ℝ) / ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
            ee (-((b.val : ℝ) * (j : ℝ) / (L : ℝ)))‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ range (m + 1), (Real.exp (π * Pf) * Astar) := by
        refine sum_le_sum fun j hj => ?_
        have hj' : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
        rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_mul, abs_of_pos (Real.exp_pos _)]
        have hratio : (j : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact_mod_cast (by omega : j ≤ m + 1)
        have hexp : Real.exp (π * Pf * (j : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤ Real.exp (π * Pf) := by
          apply Real.exp_le_exp.mpr
          rw [mul_div_assoc]
          exact mul_le_of_le_one_right (mul_nonneg pi_pos.le hPf) hratio
        rw [mul_comm]
        exact mul_le_mul hexp (ha j hj') (abs_nonneg _) (Real.exp_pos _).le
    _ = ((m + 1 : ℕ) : ℝ) * Real.exp (π * Pf) * Astar := by
        rw [sum_const, card_range, nsmul_eq_mul]
        ring

/-- Bound on `exp(π * Pf) ≤ 2^(5 * Pf)` since `π < 3.465 < 5 * ln 2`. -/
theorem exp_pi_le_two_pow_five {Pf : ℝ} (hPf : 0 ≤ Pf) :
    Real.exp (π * Pf) ≤ (2 : ℝ) ^ (5 * Pf) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  have hpi : π < 3.15 := Real.pi_lt_d2
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  nlinarith

/-- Total frequency count `N_f = ∏ i, period h m i`. -/
def freqCount (h : ℕ) (m : Fin h → ℕ) : ℕ :=
  ∏ i : Fin h, period h m i

theorem card_freqs (h : ℕ) (m : Fin h → ℕ) :
    Fintype.card (∀ i : Fin h, Fin (period h m i)) = freqCount h m := by
  simp [freqCount, Fintype.card_pi]

/-- Rounding recovery: if `|approx - (n : ℂ)| < 1/4` for an integer `n : ℤ`, then
`round approx.re = n`. -/
theorem round_exact_int {z : ℂ} {n : ℤ} (h : ‖z - (n : ℂ)‖ < 1 / 4) :
    round z.re = n := by
  have hre : |z.re - (n : ℝ)| < 1 / 4 := by
    have h1 : |z.re - (n : ℝ)| = |(z - (n : ℂ)).re| := by simp
    rw [h1]
    exact (Complex.abs_re_le_norm _).trans_lt h
  rw [abs_lt] at hre
  exact (round_eq_iff (x := z.re) (n := n)).mpr ⟨by linarith, by linarith⟩

/-- Error propagation for summing `N` approximate products `c_hat_k * s_hat_k` where
`|c_hat_k - c_k| ≤ η`, `|s_hat_k - s_k| ≤ η`, `|s_k| ≤ B_*`, `∑ |c_k| ≤ W_f`. -/
theorem sum_product_approx_error {ι : Type*} (S : Finset ι)
    (c c_hat s s_hat : ι → ℂ) {η Bstar Wf : ℝ}
    (hη : 0 ≤ η)
    (hc : ∀ k ∈ S, ‖c_hat k - c k‖ ≤ η)
    (hs : ∀ k ∈ S, ‖s_hat k - s k‖ ≤ η)
    (hSb : ∀ k ∈ S, ‖s k‖ ≤ Bstar)
    (hWf : ∑ k ∈ S, ‖c k‖ ≤ Wf) :
    ‖(∑ k ∈ S, c_hat k * s_hat k) - (∑ k ∈ S, c k * s k)‖ ≤
      η * ((S.card : ℝ) * (Bstar + η) + Wf) := by
  rw [← sum_sub_distrib]
  calc
    ‖∑ k ∈ S, (c_hat k * s_hat k - c k * s k)‖
      ≤ ∑ k ∈ S, ‖c_hat k * s_hat k - c k * s k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ S, (η * (Bstar + η) + η * ‖c k‖) := by
        refine sum_le_sum fun k hk => ?_
        have hsplit : c_hat k * s_hat k - c k * s k =
            (c_hat k - c k) * s k + (c_hat k - c k) * (s_hat k - s k) +
              c k * (s_hat k - s k) := by ring
        rw [hsplit]
        calc
          ‖(c_hat k - c k) * s k + (c_hat k - c k) * (s_hat k - s k) + c k * (s_hat k - s k)‖
            ≤ ‖(c_hat k - c k) * s k + (c_hat k - c k) * (s_hat k - s k)‖ +
                ‖c k * (s_hat k - s k)‖ := norm_add_le _ _
          _ ≤ ‖(c_hat k - c k) * s k‖ + ‖(c_hat k - c k) * (s_hat k - s k)‖ +
                ‖c k * (s_hat k - s k)‖ := by linarith [norm_add_le ((c_hat k - c k) * s k) ((c_hat k - c k) * (s_hat k - s k))]
          _ = ‖c_hat k - c k‖ * ‖s k‖ + ‖c_hat k - c k‖ * ‖s_hat k - s k‖ +
                ‖c k‖ * ‖s_hat k - s k‖ := by simp only [norm_mul]
          _ ≤ η * Bstar + η * η + ‖c k‖ * η := by
              have h1 := mul_le_mul (hc k hk) (hSb k hk) (norm_nonneg _) hη
              have h2 := mul_le_mul (hc k hk) (hs k hk) (norm_nonneg _) hη
              have h3 := mul_le_mul_of_nonneg_left (hs k hk) (norm_nonneg (c k))
              linarith
          _ = η * (Bstar + η) + η * ‖c k‖ := by ring
    _ = (S.card : ℝ) * (η * (Bstar + η)) + η * ∑ k ∈ S, ‖c k‖ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    _ ≤ η * ((S.card : ℝ) * (Bstar + η) + Wf) := by
        have := mul_le_mul_of_nonneg_left hWf hη
        linarith

end MultiConstraint

end

end Sqrt12.DampedFilter

#print axioms Sqrt12.DampedFilter.fourier_congruence
#print axioms Sqrt12.DampedFilter.dampedAxis_eq_fourier
#print axioms Sqrt12.DampedFilter.dampedAxis_eq_exact
#print axioms Sqrt12.DampedFilter.dampedProd_eq_exact
#print axioms Sqrt12.DampedFilter.alias_pointwise_bound
#print axioms Sqrt12.DampedFilter.dampedProd_eq_fourier
#print axioms Sqrt12.DampedFilter.norm_axisCoeff_le
#print axioms Sqrt12.DampedFilter.round_exact_int
#print axioms Sqrt12.DampedFilter.sum_product_approx_error
