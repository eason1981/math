import ECIdentity.LatticeBudget
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section

namespace ECIdentity.Poisson
open Finset
open scoped Real RealInnerProductSpace

open Complex (I)

/-!
# Gaussian Poisson identities in lattice coordinates

The one-variable input is mathlib's complex Gaussian identity. All further
changes of infinite summation order are justified by absolute convergence.
Translations and frequencies are real and need not be lattice points.

* `basis_pair` proves Poisson on a lattice in its span. The basis may
  be oblique and may lie in an ambient space of higher dimension.
* `poisson_one` and `poisson_two` are the first transform of the
  bilinear sum and the partial transform of the shifted lattice.
* `two_steps` composes them under an arbitrary split basis of the same
  integer lattice. The original and the projected systems are proved
  injective. Equality of ranges is required of the replacement basis.
* `coset_chart` and `split_lengths` identify the actual squared norms
  with the triangular model in LatticeBudget, up to a nonnegative
  constant in case of an ambient orthogonal complement.
* `finite_poisson` controls the cardinality and the discarded complex
  mass. It uses the displayed HKZ block, split, rank, radius and
  amplification bounds. It concerns leaves of the enumeration and
  truncation error, not the cost of finding a basis, the arithmetic
  bit complexity or rounding the retained terms.
* `manuscript_radius` derives the dimension and amplification bound
  in the same theorem, from the original widths and the inverse block
  map. The assumptions on the lattice basis and its split remain.
-/

def mass (u : ℝ) : ℝ := Real.exp (-π * u)

def wave (u t : ℝ) : ℂ :=
  Complex.exp (((-π * u : ℝ) : ℂ) + ((2 * π * t : ℝ) : ℂ) * I)

@[simp] theorem norm_wave (u t : ℝ) : ‖wave u t‖ = mass u := by
  simp [wave, mass, Complex.norm_exp]

theorem wave_add (u t v p : ℝ) : wave (u + v) (t + p) = wave u t * wave v p := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

@[simp] theorem wave_real (u : ℝ) : wave u 0 = (mass u : ℂ) := by
  simp [wave, mass, Complex.ofReal_exp]

@[simp] theorem mass_zero : mass 0 = 1 := by simp [mass]

theorem mass_add (u v : ℝ) : mass (u + v) = mass u * mass v := by
  simp [mass, mul_add, Real.exp_add]

theorem mass_pos (u : ℝ) : 0 < mass u := Real.exp_pos _

section Axis

def source (s x f : ℝ) (z : ℤ) : ℂ :=
  wave ((s * ((z : ℝ) + x)) ^ 2) (f * ((z : ℝ) + x))

def image (s x f : ℝ) (z : ℤ) : ℂ :=
  wave ((((z : ℝ) - f) / s) ^ 2) ((z : ℝ) * x)

private def linearTerm (s x f : ℝ) : ℂ := -((s:ℂ)^2) * x + I * f

private theorem source_factor (s x f : ℝ) (z : ℤ) :
    source s x f z = wave ((s*x)^2) (f*x) *
      Complex.exp (-π * (s:ℂ)^2 * (z:ℂ)^2 + 2 * π * linearTerm s x f * z) := by
  unfold source wave linearTerm
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem image_factor {s : ℝ} (hs : 0 < s) (x f : ℝ) (k : ℤ) :
    wave ((s*x)^2) (f*x) * Complex.exp
      (-π / (s:ℂ)^2 * ((k:ℂ) + I * linearTerm s x f)^2) = image s x f k := by
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hl : I * linearTerm s x f = -I * (s:ℂ)^2 * x - f := by
    rw [linearTerm, mul_add, ← mul_assoc I I, Complex.I_mul_I]
    ring
  unfold image wave
  rw [← Complex.exp_add, hl]
  congr 1
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Poisson on a shifted and modulated one-dimensional lattice of step s. -/
theorem axis_poisson {s : ℝ} (hs : 0 < s) (x f : ℝ) :
    (∑' z : ℤ, source s x f z) = (s:ℂ)⁻¹ * ∑' k : ℤ, image s x f k := by
  have hs2 : 0 < ((s:ℂ)^2).re := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
    positivity
  have hroot : ((s:ℂ)^2) ^ (1/2 : ℂ) = (s : ℂ) := by
    have he := Complex.ofReal_cpow (sq_nonneg s) (1/2)
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hs.le] at he
    push_cast at he
    exact he.symm
  simp_rw [source_factor]
  rw [tsum_mul_left, Complex.tsum_exp_neg_quadratic hs2, hroot, one_div, mul_left_comm,
    ← tsum_mul_left]
  simp_rw [image_factor hs]

theorem sum_source {s : ℝ} (hs : 0 < s) (x f : ℝ) : Summable (source s x f) := by
  have hneg : (-(π:ℂ) * (s:ℂ)^2).re < 0 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) (by positivity)
  have hd := (cexp_neg_quadratic_isLittleO_abs_rpow_cocompact hneg
    (2 * π * linearTerm s x f) (-2)).isBigO.comp_tendsto Int.tendsto_coe_cofinite
  have ht := summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two) hd
  refine (ht.mul_left (wave ((s*x)^2) (f*x))).congr ?_
  intro z
  simp only [Function.comp_apply, Complex.ofReal_intCast, source_factor]

theorem sum_axis_mass {s : ℝ} (hs : 0 < s) (x : ℝ) :
    Summable (fun z : ℤ => mass ((s * ((z : ℝ) + x)) ^ 2)) := by
  simpa only [source, norm_wave] using (sum_source hs x 0).norm

theorem sum_image_mass {s : ℝ} (hs : 0 < s) (f : ℝ) :
    Summable (fun z : ℤ => mass ((((z : ℝ) - f) / s) ^ 2)) := by
  simpa only [div_eq_inv_mul, sub_eq_add_neg] using sum_axis_mass (inv_pos.mpr hs) (-f)

/-- A translate of the real theta series is uniformly bounded by the
absolute mass of the dual series, including its covolume factor. -/
theorem axis_bound {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, (∑' z : ℤ, mass ((s * ((z:ℝ) + x))^2)) ≤ C := by
  refine ⟨s⁻¹ * (∑' z : ℤ, mass ((((z:ℝ) - 0) / s)^2)),
    mul_nonneg (inv_pos.mpr hs).le (tsum_nonneg fun _ => (mass_pos _).le), ?_⟩
  intro x
  have hi : Summable (fun k : ℤ => ‖image s x 0 k‖) := by
    simp only [image, norm_wave]
    exact sum_image_mass hs 0
  have hb := norm_tsum_le_tsum_norm hi
  have hnorm : ‖∑' z : ℤ, source s x 0 z‖ =
      ∑' z : ℤ, mass ((s * ((z : ℝ) + x))^2) := by
    simp_rw [source, zero_mul, wave_real]
    rw [← Complex.ofReal_tsum, Complex.norm_real, Real.norm_of_nonneg]
    exact tsum_nonneg fun _ => (mass_pos _).le
  rw [← hnorm, axis_poisson hs, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hs.le]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hs).le
  simpa only [image, norm_wave] using hb

end Axis

/-! ## Absolute convergence across varying translates -/

section Bounds

/-- The second factor can depend on the first index. A common bound for
its mass is enough for absolute summability on the product. -/
theorem block_bound {α β : Type*} (a : α → ℝ) (b : α → β → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i j, 0 ≤ b i j)
    (sa : Summable a) {C : ℝ}
    (sb : ∀ i, Summable (b i) ∧ ∑' j, b i j ≤ C) :
    Summable (fun p : α × β => a p.1 * b p.1 p.2) ∧
      (∑' p : α × β, a p.1 * b p.1 p.2) ≤ (∑' i, a i) * C := by
  let F := fun p : α × β => a p.1 * b p.1 p.2
  have hF : 0 ≤ F := fun p => mul_nonneg (ha p.1) (hb p.1 p.2)
  have he : ∀ i, ∑' j, F (i, j) ≤ a i * C := by
    intro i
    simp only [F, tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (sb i).2 (ha i)
  have ss : Summable (fun i => ∑' j, F (i, j)) :=
    (sa.mul_right C).of_nonneg_of_le (fun i => tsum_nonneg fun j => hF (i,j)) he
  have sf : Summable F :=
    (summable_prod_of_nonneg hF).mpr ⟨fun i => (sb i).1.mul_left (a i), ss⟩
  refine ⟨sf, ?_⟩
  change (∑' p, F p) ≤ _
  rw [sf.tsum_prod, ← tsum_mul_right]
  exact ss.tsum_le_tsum he (sa.mul_right C)

private theorem move_bound {α β : Type*} (e : α ≃ β) {f : α → ℝ} {g : β → ℝ}
    {R S : ℝ} (h : Summable f ∧ ∑' i, f i ≤ R)
    (eq : ∀ i, g (e i) = f i) (hrs : R ≤ S) :
    Summable g ∧ ∑' j, g j ≤ S := by
  refine ⟨e.summable_iff.mp (h.1.congr fun i => (eq i).symm), ?_⟩
  rw [← e.tsum_eq g]
  exact (tsum_congr eq).le.trans (h.2.trans hrs)

end Bounds

abbrev VectorR (n : ℕ) := Fin n → ℝ
abbrev VectorZ (n : ℕ) := Fin n → ℤ
abbrev Energy (n : ℕ) := VectorR n → ℝ

variable {n : ℕ}

def coords (z : VectorZ n) : VectorR n := fun i => z i

def tail {α : Type*} (x : Fin (n+1) → α) : Fin n → α := fun i => x i.succ

def dot (x y : VectorR n) : ℝ := ∑ i, x i * y i

def joinZ (n : ℕ) : ℤ × VectorZ n ≃ VectorZ (n+1) :=
  Fin.consEquiv (fun _ => ℤ)

@[simp] theorem coords_join (z : ℤ) (u : VectorZ n) :
    coords (joinZ n (z,u)) 0 = (z:ℝ) := by
  simp [coords, joinZ]

@[simp] theorem tail_coords_join (z : ℤ) (u : VectorZ n) :
    tail (coords (joinZ n (z,u))) = coords u := by
  funext i
  simp [tail, coords, joinZ]

@[simp] theorem tail_add (x y : VectorR (n+1)) : tail (x+y) = tail x + tail y := rfl

@[simp] theorem tail_sub (x y : VectorR (n+1)) : tail (x-y) = tail x - tail y := rfl

theorem dot_step (x y : VectorR (n+1)) :
    dot x y = x 0 * y 0 + dot (tail x) (tail y) :=
  Fin.sum_univ_succ _

theorem dot_add_smul (x y z : VectorR n) (a : ℝ) :
    dot (x + a • y) z = dot x z + a * dot y z := by
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib,
    mul_sum, mul_assoc]

/-- The two types of summands in primal and reciprocal coordinates. -/
def primal (Q : Energy n) (x f : VectorR n) (z : VectorZ n) : ℂ :=
  wave (Q (coords z + x)) (dot f (coords z + x))

def dual (D : Energy n) (x f : VectorR n) (k : VectorZ n) : ℂ :=
  wave (D (coords k - f)) (dot (coords k) x)

def weight (Q : Energy n) (x : VectorR n) (z : VectorZ n) : ℝ :=
  mass (Q (coords z + x))

/-- Joint absolute convergence and a mass bound uniform in the center. -/
def Bounded (Q : Energy n) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : VectorR n, Summable (weight Q x) ∧ ∑' z, weight Q x z ≤ C

theorem Bounded.summable {Q : Energy n} (h : Bounded Q) (x : VectorR n) :
    Summable (weight Q x) := by
  obtain ⟨_, _, hh⟩ := h
  exact (hh x).1

theorem Bounded.sum_primal {Q : Energy n} (h : Bounded Q) (x f : VectorR n) :
    Summable (primal Q x f) := by
  apply Summable.of_norm
  have hs := h.summable x; unfold weight at hs; simpa only [primal, norm_wave] using hs

theorem Bounded.sum_dual {D : Energy n} (h : Bounded D) (x f : VectorR n) :
    Summable (dual D x f) := by
  apply Summable.of_norm
  have hs := h.summable (-f); unfold weight at hs; simpa only [dual, norm_wave, sub_eq_add_neg] using hs

/-- Energy split at one Gram-Schmidt coordinate. -/
def extend (s : ℝ) (ρ : VectorR n) (Q : Energy n) : Energy (n+1) :=
  fun x => (s * (x 0 + dot ρ (tail x)))^2 + Q (tail x)

/-- Reciprocal split. The offset multiplies the head frequency. -/
def extendDual (s : ℝ) (ρ : VectorR n) (D : Energy n) : Energy (n+1) :=
  fun x => (x 0 / s)^2 + D (tail x - x 0 • ρ)

theorem Bounded.extend_bound {s : ℝ} (hs : 0 < s) (ρ : VectorR n)
    {Q : Energy n} (h : Bounded Q) : Bounded (extend s ρ Q) := by
  obtain ⟨C, hC, hq⟩ := h
  obtain ⟨B, hB, hb⟩ := axis_bound hs
  refine ⟨C * B, mul_nonneg hC hB, ?_⟩
  intro x
  let off := fun u => x 0 + dot ρ (coords u + tail x)
  let b := fun (u : VectorZ n) (z : ℤ) => mass ((s * ((z:ℝ) + off u))^2)
  have hb' : ∀ u, Summable (b u) ∧ ∑' z, b u z ≤ B :=
    fun u => ⟨sum_axis_mass hs _, hb _⟩
  have hsum := block_bound (weight Q (tail x)) b
    (fun _ => (mass_pos _).le) (fun _ _ => (mass_pos _).le) (hq _).1 hb'
  refine move_bound ((Equiv.prodComm _ _).trans (joinZ n)) hsum ?_
    (mul_le_mul_of_nonneg_right (hq _).2 hB)
  rintro ⟨u, z⟩
  simp only [Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap, weight, extend, Pi.add_apply,
    coords_join, tail_add, tail_coords_join, mass_add, b, off, add_assoc]
  rw [mul_comm]

theorem Bounded.extendDual_bound {s : ℝ} (hs : 0 < s) (ρ : VectorR n)
    {D : Energy n} (h : Bounded D) : Bounded (extendDual s ρ D) := by
  obtain ⟨C, hC, hd⟩ := h
  obtain ⟨B, hB, hb⟩ := axis_bound (inv_pos.mpr hs)
  refine ⟨B * C, mul_nonneg hB hC, ?_⟩
  intro x
  let a := fun z : ℤ => mass ((s⁻¹ * ((z:ℝ) + x 0))^2)
  let off := fun z : ℤ => tail x - ((z:ℝ) + x 0) • ρ
  have hsum := block_bound a (fun z => weight D (off z))
    (fun _ => (mass_pos _).le) (fun _ _ => (mass_pos _).le)
    (sum_axis_mass (inv_pos.mpr hs) _) (fun z => hd _)
  refine move_bound (joinZ n) hsum ?_ (mul_le_mul_of_nonneg_right (hb (x 0)) hC)
  rintro ⟨z, u⟩
  simp only [weight, extendDual, Pi.add_apply, coords_join, tail_add, tail_coords_join,
    mass_add, div_eq_inv_mul, a, off, add_sub_assoc]

/-! ## Induction with an arbitrary shear at every step -/

structure Pair (Q D : Energy n) (V : ℝ) : Prop where
  positive : 0 < V
  input : Bounded Q
  output : Bounded D
  transform : ∀ x f : VectorR n,
    (∑' z, primal Q x f z) = (V:ℂ)⁻¹ * ∑' k, dual D x f k

private theorem head_first (g : VectorZ (n+1) → ℂ) (h : Summable g) :
    (∑' z, g z) = ∑' k : ℤ, ∑' u : VectorZ n, g (joinZ n (k,u)) := by
  rw [← (joinZ n).tsum_eq g]
  exact ((joinZ n).summable_iff.mpr h).tsum_prod

private theorem tail_first (g : VectorZ (n+1) → ℂ) (h : Summable g) :
    (∑' z, g z) = ∑' u : VectorZ n, ∑' k : ℤ, g (joinZ n (k,u)) := by
  let e := (Equiv.prodComm (VectorZ n) ℤ).trans (joinZ n)
  rw [← e.tsum_eq g]
  exact (e.summable_iff.mpr h).tsum_prod

def newFreq (ρ : VectorR n) (f : VectorR (n+1)) (k : ℤ) : VectorR n :=
  tail f + ((k:ℝ) - f 0) • ρ

/-- The intermediate series, before summing the complementary coordinates. -/
def mixed (s : ℝ) (ρ : VectorR n) (Q : Energy n) (x f : VectorR (n+1))
    (k : ℤ) (u : VectorZ n) : ℂ :=
  image s (x 0) (f 0) k * primal Q (tail x) (newFreq ρ f k) u

theorem sum_mixed {s : ℝ} (hs : 0 < s) (ρ : VectorR n)
    {Q : Energy n} (h : Bounded Q) (x f : VectorR (n+1)) :
    Summable (Function.uncurry (mixed s ρ Q x f)) := by
  apply Summable.of_norm
  have hp := (sum_image_mass hs (f 0)).mul_of_nonneg (h.summable (tail x))
    (fun _ => (mass_pos _).le) (fun _ => (mass_pos _).le)
  refine hp.congr ?_
  rintro ⟨k,u⟩
  simp only [Function.uncurry, mixed, primal, image, norm_mul, norm_wave, weight]

theorem first_axis {s : ℝ} (hs : 0 < s) (ρ : VectorR n) (Q : Energy n)
    (x f : VectorR (n+1)) (u : VectorZ n) :
    (∑' z : ℤ, primal (extend s ρ Q) x f (joinZ n (z,u))) =
      (s:ℂ)⁻¹ * ∑' k : ℤ, mixed s ρ Q x f k u := by
  let X := coords u + tail x
  let b := dot ρ X
  let c := dot (tail f) X - f 0 * b
  have he : ∀ z : ℤ, primal (extend s ρ Q) x f (joinZ n (z,u)) =
      source s (x 0 + b) (f 0) z * wave (Q X) c := by
    intro z
    simp only [primal, extend, dot_step, source, ← wave_add, Pi.add_apply,
      coords_join, tail_add, tail_coords_join, X, b, c]
    congr 1 <;> ring
  have hd : ∀ k : ℤ, image s (x 0 + b) (f 0) k * wave (Q X) c =
      mixed s ρ Q x f k u := by
    intro k
    simp only [mixed, image, primal, ← wave_add, newFreq, dot_add_smul, X, b, c]
    congr 1
    ring
  simp_rw [he]
  rw [tsum_mul_right, axis_poisson hs, mul_assoc, ← tsum_mul_right]
  simp_rw [hd]

theorem reciprocal_axis (s : ℝ) (ρ : VectorR n) (D : Energy n)
    (x f : VectorR (n+1)) (k : ℤ) (u : VectorZ n) :
    dual (extendDual s ρ D) x f (joinZ n (k,u)) =
      image s (x 0) (f 0) k * dual D (tail x) (newFreq ρ f k) u := by
  simp only [dual, extendDual, dot_step, image, ← wave_add, newFreq,
    Pi.sub_apply, coords_join, tail_sub, tail_coords_join, sub_add_eq_sub_sub]

/-- One exact recursion of Poisson summation on a nonorthogonal basis. -/
theorem Pair.extend_pair {Q D : Energy n} {V : ℝ} (h : Pair Q D V)
    {s : ℝ} (hs : 0 < s) (ρ : VectorR n) :
    Pair (extend s ρ Q) (extendDual s ρ D) (s*V) := by
  have h₁ := Bounded.extend_bound hs ρ h.input
  have h₂ := Bounded.extendDual_bound hs ρ h.output
  refine ⟨mul_pos hs h.positive, h₁, h₂, ?_⟩
  intro x f
  rw [tail_first _ (h₁.sum_primal x f), head_first _ (h₂.sum_dual x f)]
  simp_rw [first_axis hs, reciprocal_axis]
  rw [tsum_mul_left, (sum_mixed hs ρ h.input x f).tsum_comm]
  simp_rw [mixed, tsum_mul_left, h.transform]
  rw [Complex.ofReal_mul, mul_inv, mul_assoc]
  congr 1
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  ring

theorem pair_zero : Pair (fun _ : VectorR 0 => 0) (fun _ => 0) 1 := by
  have h : Bounded (fun _ : VectorR 0 => 0) := by
    refine ⟨1, zero_le_one, ?_⟩
    intro x
    refine ⟨Summable.of_finite, ?_⟩
    rw [tsum_fintype, Fintype.sum_unique]
    simp [weight]
  refine ⟨zero_lt_one, h, h, ?_⟩
  intro x f
  simp [primal, dual, dot]

/-! ## Gram-Schmidt reduction of reciprocal systems -/

section Geometric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def combine (v : Fin n → E) (x : VectorR n) : E := ∑ i, x i • v i

def evals (v : Fin n → E) (a : E) : VectorR n := fun i => ⟪v i, a⟫

def energy (v : Fin n → E) : Energy n := fun x => ‖combine v x‖^2

/-- A lattice basis and dual basis in their common span. The second
condition says that each of the original vectors lies in the dual span,
in explicit dual coordinates. Neither basis needs to span the ambient E. -/
structure Reciprocal (v w : Fin n → E) : Prop where
  pair : ∀ i j, ⟪v i, w j⟫ = if i = j then 1 else 0
  expansion : ∀ i, combine w (evals v (v i)) = v i

theorem combine_head (v : Fin (n+1) → E) (x : VectorR (n+1)) :
    combine v x = x 0 • v 0 + combine (tail v) (tail x) :=
  Fin.sum_univ_succ _

theorem combine_inner (v : Fin n → E) (x : VectorR n) (a : E) :
    ⟪combine v x, a⟫ = dot x (evals v a) := by
  simp only [combine, sum_inner, real_inner_smul_left, dot, evals]

theorem combine_sub (v : Fin n → E) (x y : VectorR n) :
    combine v (x-y) = combine v x - combine v y := by
  simp only [combine, Pi.sub_apply, sub_smul, sum_sub_distrib]

theorem combine_smul (v : Fin n → E) (a : ℝ) (x : VectorR n) :
    combine v (a • x) = a • combine v x := by
  simp only [combine, Pi.smul_apply, smul_eq_mul, mul_smul, smul_sum]

def shear (v : Fin (n+1) → E) : VectorR n :=
  fun i => ⟪v 0, v i.succ⟫ / ‖v 0‖^2

def project (v : Fin (n+1) → E) : Fin n → E :=
  fun i => v i.succ - shear v i • v 0

/-- Product of the Gram-Schmidt lengths in the given column order. -/
def volume : {m : ℕ} → (Fin m → E) → ℝ
  | 0, _ => 1
  | _ + 1, v => ‖v 0‖ * volume (project v)

variable {v w : Fin (n+1) → E}

theorem Reciprocal.head_pos (h : Reciprocal v w) : 0 < ‖v 0‖ := by
  apply norm_pos_iff.mpr
  intro hz
  have := h.pair 0 0
  simp [hz] at this

theorem project_orth (hv : 0 < ‖v 0‖) (i : Fin n) :
    ⟪v 0, project v i⟫ = 0 := by
  rw [project, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    shear, div_mul_cancel₀ _ (pow_ne_zero _ hv.ne'), sub_self]

theorem Reciprocal.projected (h : Reciprocal v w) : Reciprocal (project v) (tail w) := by
  constructor
  · intro i j
    simp [project, tail, inner_sub_left, real_inner_smul_left, h.pair, (fun i : Fin n => (Fin.succ_ne_zero i).symm)]
  · intro i
    have hs : combine w (evals v (project v i)) = project v i := by
      have he : evals v (project v i) =
          evals v (v i.succ) - shear v i • evals v (v 0) := by
        funext j
        simp [evals, project, inner_sub_right, real_inner_smul_right]
      rw [he, combine_sub, combine_smul, h.expansion, h.expansion]
      rfl
    rw [combine_head, show evals v (project v i) 0 = 0 from project_orth h.head_pos i,
      zero_smul, zero_add] at hs
    have he : evals (project v) (project v i) = tail (evals v (project v i)) := by
      funext j
      change ⟪v j.succ - shear v j • v 0, project v i⟫ = ⟪v j.succ, project v i⟫
      rw [inner_sub_left, real_inner_smul_left, project_orth h.head_pos, mul_zero, sub_zero]
    rw [he]
    exact hs

theorem combine_project (v : Fin (n+1) → E) (x : VectorR n) :
    combine (project v) x = combine (tail v) x - dot (shear v) x • v 0 := by
  simp only [combine, project, smul_sub, smul_smul, sum_sub_distrib, dot, sum_smul, tail]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [mul_comm]

theorem energy_split (hv : 0 < ‖v 0‖) :
    energy v = extend ‖v 0‖ (shear v) (energy (project v)) := by
  funext x
  have he : combine v x = (x 0 + dot (shear v) (tail x)) • v 0 +
      combine (project v) (tail x) := by
    rw [combine_head, combine_project, add_smul]
    abel
  have orth : ⟪v 0, combine (project v) (tail x)⟫ = 0 := by
    simp only [combine, inner_sum, real_inner_smul_right, project_orth hv, mul_zero, sum_const_zero]
  unfold energy extend
  rw [he, norm_add_sq_real, real_inner_smul_left, orth, mul_zero, mul_zero, add_zero,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

theorem Reciprocal.dual_head (h : Reciprocal v w) :
    w 0 + combine (tail w) (shear v) = (‖v 0‖^2)⁻¹ • v 0 := by
  have hne : ‖v 0‖^2 ≠ 0 := pow_ne_zero _ h.head_pos.ne'
  have hρ : shear v = (‖v 0‖^2)⁻¹ • tail (evals v (v 0)) := by
    funext i
    change ⟪v 0, v i.succ⟫ / ‖v 0‖^2 = (‖v 0‖^2)⁻¹ * ⟪v i.succ, v 0⟫
    rw [div_eq_inv_mul, real_inner_comm]
  have expansion := congrArg (fun u : E => (‖v 0‖^2)⁻¹ • u) (h.expansion 0)
  rw [combine_head, smul_add, smul_smul,
    show evals v (v 0) 0 = ‖v 0‖^2 from real_inner_self_eq_norm_sq _, inv_mul_cancel₀ hne,
    one_smul, ← combine_smul, ← hρ] at expansion
  exact expansion

theorem Reciprocal.energy_dual_split (h : Reciprocal v w) :
    energy w = extendDual ‖v 0‖ (shear v) (energy (tail w)) := by
  funext x
  let y := tail x - x 0 • shear v
  have he : combine w x = (x 0 / ‖v 0‖^2) • v 0 + combine (tail w) y := by
    rw [combine_head, div_eq_mul_inv, mul_smul, ← h.dual_head, smul_add]
    dsimp only [y]
    rw [combine_sub, combine_smul]
    abel
  have orth : ⟪v 0, combine (tail w) y⟫ = 0 := by
    simp [combine, inner_sum, real_inner_smul_right, tail, h.pair, (fun i : Fin n => (Fin.succ_ne_zero i).symm)]
  have hn := h.head_pos.ne'
  change ‖combine w x‖^2 = (x 0 / ‖v 0‖)^2 + ‖combine (tail w) y‖^2
  rw [he, norm_add_sq_real, real_inner_smul_left, orth, mul_zero, mul_zero, add_zero,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp

/-- Poisson for every reciprocal pair of real lattice bases, in coordinates
of those bases. This includes the empty basis and nonorthogonal bases. -/
theorem frame_pair {u t : Fin n → E} (h : Reciprocal u t) :
    Pair (energy u) (energy t) (volume u) := by
  induction n with
  | zero =>
    have hzero : ∀ a : Fin 0 → E, energy a = (fun _ => 0) := by
      intro a
      funext x
      simp [energy, combine]
    rw [hzero, hzero]
    exact pair_zero
  | succ n ih =>
    rw [energy_split h.head_pos, h.energy_dual_split]
    exact (ih h.projected).extend_pair h.head_pos _

end Geometric

/-! ## Summing whole families of translates -/

section Families

variable {α : Type*}

def lhs (Q : Energy n) (q p : α → ℝ) (x f : α → VectorR n)
    (u : α × VectorZ n) : ℂ :=
  wave (q u.1) (p u.1) * primal Q (x u.1) (f u.1) u.2

def rhs (D : Energy n) (q p : α → ℝ) (x f : α → VectorR n)
    (u : α × VectorZ n) : ℂ :=
  wave (q u.1) (p u.1) * dual D (x u.1) (f u.1) u.2

theorem family_mass {Q : Energy n} (hQ : Bounded Q) {q : α → ℝ}
    (hq : Summable (fun i => mass (q i))) (x : α → VectorR n) :
    Summable (fun u : α × VectorZ n => mass (q u.1) * weight Q (x u.1) u.2) := by
  obtain ⟨C, _, h⟩ := hQ
  exact (block_bound (fun i => mass (q i)) (fun i => weight Q (x i))
    (fun _ => (mass_pos _).le) (fun _ _ => (mass_pos _).le) hq (fun i => h (x i))).1

/-- A summable outer Gaussian permits arbitrary shifts and frequencies
depending on the outer index. Both product-indexed sums converge absolutely. -/
theorem Pair.families {Q D : Energy n} {V : ℝ} (h : Pair Q D V) {q : α → ℝ}
    (hq : Summable (fun i => mass (q i))) (p : α → ℝ) (x f : α → VectorR n) :
    Summable (lhs Q q p x f) ∧ Summable (rhs D q p x f) ∧
      (∑' u, lhs Q q p x f u) = (V:ℂ)⁻¹ * ∑' u, rhs D q p x f u := by
  have hL : Summable (lhs Q q p x f) := by
    apply Summable.of_norm
    simpa only [lhs, primal, weight, norm_mul, norm_wave] using family_mass h.input hq x
  have hR : Summable (rhs D q p x f) := by
    apply Summable.of_norm
    simpa only [rhs, dual, weight, norm_mul, norm_wave, sub_eq_add_neg] using
      family_mass h.output hq (fun i => -f i)
  refine ⟨hL, hR, ?_⟩
  rw [hL.tsum_prod, hR.tsum_prod, ← tsum_mul_left]
  apply tsum_congr
  intro i
  simp only [lhs, rhs, tsum_mul_left, h.transform]
  ring

end Families

/-! ## First transform: a rectangular grid with bilinear phase -/

def shortAxis (R : VectorR n) : Energy n := fun x => ∑ i, (x i / R i)^2

def longAxis (R : VectorR n) : Energy n := fun x => ∑ i, (R i * x i)^2

theorem diagonal_pair {R : VectorR n} (hR : ∀ i, 0 < R i) :
    Pair (shortAxis R) (longAxis R) (∏ i, R i)⁻¹ := by
  induction n with
  | zero =>
    have hQ : shortAxis R = (fun _ : VectorR 0 => 0) := by funext z; simp [shortAxis]
    have hD : longAxis R = (fun _ : VectorR 0 => 0) := by funext z; simp [longAxis]
    simpa [hQ, hD] using pair_zero
  | succ n ih =>
    have h := ih (R := tail R) (fun i => hR i.succ)
    have hQ : shortAxis R = extend (R 0)⁻¹ 0 (shortAxis (tail R)) := by
      funext x
      rw [shortAxis, Fin.sum_univ_succ]
      simp [extend, shortAxis, dot, tail, div_eq_inv_mul]
    have hD : longAxis R = extendDual (R 0)⁻¹ 0 (longAxis (tail R)) := by
      funext x
      rw [longAxis, Fin.sum_univ_succ]
      simp [extendDual, longAxis, tail, div_inv_eq_mul, mul_comm]
    rw [hQ, hD, Fin.prod_univ_succ, mul_inv]
    exact h.extend_pair (inv_pos.mpr (hR 0)) _

def frequency (A : Fin n → Fin n → ℝ) (g : VectorR n) (u : VectorZ n) : VectorR n :=
  fun j => (∑ i, coords u i * A i j) + g j

def bilinear (R a b : VectorR n) (A : Fin n → Fin n → ℝ) (f g : VectorR n)
    (c : ℝ) (p : VectorZ n × VectorZ n) : ℂ :=
  wave (shortAxis R (coords p.1 - a) + shortAxis R (coords p.2 - b))
    (c + dot f (coords p.1) + dot (frequency A g p.1) (coords p.2))

/-- The two blocks are (u-a)/R and R(k-Aᵀu-g). -/
def latticeTerm (R a b : VectorR n) (A : Fin n → Fin n → ℝ) (f g : VectorR n)
    (p : VectorZ n × VectorZ n) : ℂ :=
  let t := coords p.2 - frequency A g p.1
  wave (shortAxis R (coords p.1 - a) + longAxis R t)
    (dot (R*f) ((coords p.1-a)/R) + dot (-(b/R)) (R*t))

theorem dot_sub_right (x y z : VectorR n) : dot x (y-z) = dot x y - dot x z := by
  simp only [dot, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem dot_comm (x y : VectorR n) : dot x y = dot y x := by
  unfold dot
  apply sum_congr rfl
  intro i _
  exact mul_comm _ _

private theorem dot_cancel {R : VectorR n} (hR : ∀ i, 0 < R i) (x y : VectorR n) :
    dot (R*x) (y/R) = dot x y := by
  unfold dot
  apply sum_congr rfl
  intro i _
  rw [Pi.mul_apply, Pi.div_apply]
  have hn := (hR i).ne'
  field_simp

private theorem dot_cancel_neg {R : VectorR n} (hR : ∀ i, 0 < R i) (x y : VectorR n) :
    dot (-(x/R)) (R*y) = -dot x y := by
  unfold dot
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [Pi.neg_apply, Pi.mul_apply, Pi.div_apply]
  have hn := (hR i).ne'
  field_simp

/-- First Poisson step in the manuscript, with arbitrary real inputs.
The determinant is the product of the positive diagonal widths. -/
theorem poisson_one {R : VectorR n} (hR : ∀ i, 0 < R i) (a b : VectorR n)
    (A : Fin n → Fin n → ℝ) (f g : VectorR n) (c : ℝ) :
    Summable (bilinear R a b A f g c) ∧ Summable (latticeTerm R a b A f g) ∧
    (∑' p, bilinear R a b A f g c p) =
      wave 0 (c + dot f a) * ((∏ i, R i : ℝ) : ℂ) * ∑' p, latticeTerm R a b A f g p := by
  let q := fun u : VectorZ n => shortAxis R (coords u - a)
  let t := fun u => frequency A g u
  let r := fun u => c + dot f (coords u) + dot (t u) b
  let x := fun _ : VectorZ n => -b
  have h := diagonal_pair hR
  have hq : Summable (fun u => mass (q u)) := by
    have hs := h.input.summable (-a); unfold weight at hs; simpa only [q, sub_eq_add_neg] using hs
  obtain ⟨hl, hr, he⟩ := h.families hq r x t
  have el : lhs (shortAxis R) q r x t = bilinear R a b A f g c := by
    funext p
    simp only [lhs, primal, ← wave_add, bilinear, q, x, t, r, ← sub_eq_add_neg,
      dot_sub_right]
    congr 1
    ring
  have er : rhs (longAxis R) q r x t = fun p =>
      wave 0 (c + dot f a) * latticeTerm R a b A f g p := by
    funext p
    simp only [rhs, dual, latticeTerm, ← wave_add, q, x, t, r, zero_add,
      dot_cancel hR, dot_cancel_neg hR, dot_sub_right]
    congr 1
    have hh : dot (coords p.2) (-b) = -dot b (coords p.2) := by
      rw [dot_comm]
      simp only [dot, Pi.neg_apply, neg_mul, sum_neg_distrib]
    rw [hh, dot_comm (frequency A g p.1) b]
    ring
  rw [el] at hl he
  rw [er] at hr he
  refine ⟨hl, ?_, ?_⟩
  · apply Summable.of_norm
    simpa only [norm_mul, norm_wave, mass_zero, one_mul] using hr.norm
  · rw [Complex.ofReal_inv, inv_inv, tsum_mul_left] at he
    rw [he]
    ring

/-! ## Dual columns and orthogonal projection in the ambient space -/

section Geometry

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {v : Fin n → E}

/-- The j-th column of C(CᵀC)⁻¹ for the column family C. -/
def reciprocal (v : Fin n → E) (j : Fin n) : E :=
  ∑ i, (Matrix.gram ℝ v)⁻¹ i j • v i

theorem gram_reciprocal (hv : LinearIndependent ℝ v) : Reciprocal v (reciprocal v) := by
  let G := Matrix.gram ℝ v
  have hG : IsUnit G.det := isUnit_iff_ne_zero.mpr
    (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hv)
  constructor
  · intro i j
    calc
      ⟪v i, reciprocal v j⟫ = (G * G⁻¹) i j := by
        simp only [reciprocal, inner_sum, real_inner_smul_right, Matrix.mul_apply]
        apply sum_congr rfl
        intro k _
        exact mul_comm (G⁻¹ k j) (G i k)
      _ = _ := by rw [Matrix.mul_nonsing_inv G hG, Matrix.one_apply]
  · intro i
    calc
      combine (reciprocal v) (evals v (v i)) = ∑ k, (G⁻¹ * G) k i • v k := by
        simp only [combine, evals, reciprocal, smul_sum, smul_smul, Matrix.mul_apply, sum_smul]
        rw [sum_comm]
        apply sum_congr rfl
        intro k _
        apply sum_congr rfl
        intro j _
        rw [mul_comm]
        rfl
      _ = _ := by simp [Matrix.nonsing_inv_mul G hG, Matrix.one_apply, ite_smul]

/-- Poisson for any linearly independent ordered real column family. -/
theorem basis_pair (hv : LinearIndependent ℝ v) :
    Pair (energy v) (energy (reciprocal v)) (volume v) :=
  frame_pair (gram_reciprocal hv)

theorem combine_add (v : Fin n → E) (x y : VectorR n) :
    combine v (x+y) = combine v x + combine v y := by
  simp only [combine, Pi.add_apply, add_smul, sum_add_distrib]

theorem combine_neg (v : Fin n → E) (x : VectorR n) :
    combine v (-x) = -combine v x := by
  simp only [combine, Pi.neg_apply, neg_smul, sum_neg_distrib]

theorem coordinates (hv : LinearIndependent ℝ v) (a : VectorR n) (i : Fin n) :
    ⟪reciprocal v i, combine v a⟫ = a i := by
  rw [real_inner_comm]
  simp [combine, sum_inner, real_inner_smul_left, (gram_reciprocal hv).pair]

/-- P and 1-P for the span of the given columns. -/
def tangent (v : Fin n → E) (x : E) : E := combine v (evals (reciprocal v) x)

def normal (v : Fin n → E) (x : E) : E := x - tangent v x

theorem orth_dual (hv : LinearIndependent ℝ v) (x : E) (i : Fin n) :
    ⟪reciprocal v i, normal v x⟫ = 0 := by
  rw [normal, inner_sub_right, tangent, coordinates hv]
  exact sub_self _

theorem orth_primal (hv : LinearIndependent ℝ v) (x : E) (i : Fin n) :
    ⟪v i, normal v x⟫ = 0 := by
  calc
    ⟪v i, normal v x⟫ = ⟪combine (reciprocal v) (evals v (v i)), normal v x⟫ :=
      congrArg (fun z => ⟪z, normal v x⟫) ((gram_reciprocal hv).expansion i).symm
    _ = 0 := by
      simp only [combine, sum_inner, real_inner_smul_left, orth_dual hv, mul_zero, sum_const_zero]

theorem tangent_dual (hv : LinearIndependent ℝ v) (x : E) :
    tangent v x = combine (reciprocal v) (evals v x) := by
  have hr : ∀ y : VectorR n, combine (reciprocal v) (evals v (combine v y)) = combine v y := by
    intro y
    calc
      _ = ∑ i, y i • combine (reciprocal v) (evals v (v i)) := by
        simp only [combine, evals, inner_sum, real_inner_smul_right, sum_smul,
          smul_sum, smul_smul]
        rw [sum_comm]
      _ = _ := by
        rw [show combine v y = ∑ i, y i • v i from rfl]
        simp only [(gram_reciprocal hv).expansion]
  have he : evals v x = evals v (tangent v x) := by
    funext i
    have hh := orth_primal hv x i
    rw [normal, inner_sub_right, sub_eq_zero] at hh
    exact hh
  rw [he]
  exact (hr _).symm

theorem normal_add (v : Fin n → E) (x y : E) :
    normal v (x+y) = normal v x + normal v y := by
  have he : evals (reciprocal v) (x+y) = evals (reciprocal v) x + evals (reciprocal v) y := by
    funext i
    exact inner_add_right _ _ _
  unfold normal tangent
  rw [he, combine_add]
  abel

theorem normal_combine (v : Fin n → E) (u : Fin m → E) (x : VectorR m) :
    normal v (combine u x) = combine (fun i => normal v (u i)) x := by
  have he : tangent v (combine u x) = ∑ i, x i • tangent v (u i) := by
    simp only [tangent, combine, evals, inner_sum, real_inner_smul_right,
      sum_smul, smul_sum, smul_smul]
    rw [sum_comm]
  rw [normal, he]
  simp only [normal, combine, smul_sub, sum_sub_distrib]

theorem shifted_norm (hv : LinearIndependent ℝ v) (t : E) (x : VectorR n) :
    ‖t + combine v x‖^2 =
      ‖normal v t‖^2 + energy v (x + evals (reciprocal v) t) := by
  have he : t + combine v x = normal v t + combine v (x + evals (reciprocal v) t) := by
    rw [normal, tangent, combine_add]
    abel
  have ho : ∀ y, ⟪normal v t, combine v y⟫ = 0 := by
    intro y
    rw [real_inner_comm]
    simp only [combine, sum_inner, real_inner_smul_left, orth_primal hv, mul_zero, sum_const_zero]
  rw [he, norm_add_sq_real, ho, mul_zero, add_zero]
  rfl

theorem lattice_mass (hv : LinearIndependent ℝ v) (t : E) :
    Summable (fun z : VectorZ n => mass (‖t + combine v (coords z)‖^2)) := by
  have h := (basis_pair hv).input.summable (evals (reciprocal v) t)
  simp_rw [shifted_norm hv, mass_add]
  exact h.mul_left (mass (‖normal v t‖^2))

/-- The orthogonal images of the complementary columns are independent.
This gives a genuine lattice in the perpendicular subspace. -/
theorem projected_independent {u : Fin m → E}
    (hu : LinearIndependent ℝ (Sum.elim v u)) :
    LinearIndependent ℝ (fun i => normal v (u i)) := by
  rw [Fintype.linearIndependent_iff]
  intro x hx i
  let y := evals (reciprocal v) (combine u x)
  have hz : normal v (combine u x) = 0 := by rw [normal_combine]; exact hx
  let g : Fin n ⊕ Fin m → ℝ := Sum.elim (-y) x
  have hg : ∑ j, g j • Sum.elim v u j = 0 := by
    rw [Fintype.sum_sum_type]
    change combine v (-y) + combine u x = 0
    rw [combine_neg, add_comm, ← sub_eq_add_neg]
    exact hz
  exact Fintype.linearIndependent_iff.mp hu g hg (.inr i)

theorem projected_mass {u : Fin m → E} (hu : LinearIndependent ℝ (Sum.elim v u)) (h : E) :
    Summable (fun z : VectorZ m => mass (‖normal v (h + combine u (coords z))‖^2)) := by
  simp_rw [normal_add, normal_combine]
  exact lattice_mass (projected_independent hu) (normal v h)

end Geometry

/-! ## Partial Poisson in a sublattice of arbitrary rank -/

section Sublattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {v : Fin n → E} {m : ℕ} {u : Fin m → E} {α : Type*}

theorem dot_evals (v : Fin n → E) (x : VectorR n) (ξ : E) :
    dot (evals v ξ) x = ⟪ξ, combine v x⟫ := by
  rw [real_inner_comm, combine_inner, dot_comm]

theorem dot_reciprocal (hv : LinearIndependent ℝ v) (x : VectorR n) (t : E) :
    dot x (evals (reciprocal v) t) = ⟪combine (reciprocal v) x, tangent v t⟫ := by
  have ho : ⟪combine (reciprocal v) x, normal v t⟫ = 0 := by
    simp only [combine, sum_inner, real_inner_smul_left, orth_dual hv, mul_zero, sum_const_zero]
  rw [normal, inner_sub_right, sub_eq_zero] at ho
  exact (combine_inner _ _ _).symm.trans ho

/-- Coordinates of the original affine lattice points, with one
outer representative for each coset. -/
def cosetSource (v : Fin n → E) (t : α → E) (ξ : E)
    (p : α × VectorZ n) : ℂ :=
  let x := t p.1 + combine v (coords p.2)
  wave (‖x‖^2) ⟪ξ, x⟫

/-- The second real Gaussian is centered at Pξ. The translation term in
the phase uses w itself, without subtracting Pξ. -/
def cosetImage (v : Fin n → E) (t : α → E) (ξ : E)
    (p : α × VectorZ n) : ℂ :=
  let w := combine (reciprocal v) (coords p.2)
  wave (‖normal v (t p.1)‖^2 + ‖w - tangent v ξ‖^2)
    (⟪ξ, normal v (t p.1)⟫ + ⟪w, tangent v (t p.1)⟫)

theorem coset_poisson (hv : LinearIndependent ℝ v) (t : α → E)
    (ht : Summable (fun i => mass (‖normal v (t i)‖^2))) (ξ : E) :
    Summable (cosetSource v t ξ) ∧ Summable (cosetImage v t ξ) ∧
      (∑' z, cosetSource v t ξ z) = (volume v : ℂ)⁻¹ * ∑' p, cosetImage v t ξ p := by
  let q := fun i => ‖normal v (t i)‖^2
  let phase := fun i => ⟪ξ, normal v (t i)⟫
  let shift := fun i => evals (reciprocal v) (t i)
  let freq := fun _ : α => evals v ξ
  have he := (basis_pair hv).families (q := q) ht phase shift freq
  have hl : lhs (energy v) q phase shift freq = cosetSource v t ξ := by
    funext p
    simp only [lhs, primal, ← wave_add, cosetSource, q, phase, shift, freq, dot_evals]
    rw [shifted_norm hv]
    congr 1
    rw [← inner_add_right, combine_add]
    change ⟪ξ, t p.1 - tangent v (t p.1) + (combine v (coords p.2) + tangent v (t p.1))⟫ = _
    congr 1
    abel
  have hr : rhs (energy (reciprocal v)) q phase shift freq = cosetImage v t ξ := by
    funext p
    simp only [rhs, dual, ← wave_add, cosetImage, q, phase, shift, freq,
      dot_reciprocal hv, energy, combine_sub, ← tangent_dual hv]
  rw [hl, hr] at he
  exact he

/-- Integer coordinates in an independent frame give distinct points. -/
theorem coord_injective (hv : LinearIndependent ℝ v) :
    Function.Injective (fun z : VectorZ n => combine v (coords z)) := by
  intro z y he
  have hz : combine v (coords z - coords y) = 0 := by
    rw [combine_sub, sub_eq_zero]
    exact he
  funext i
  have hi := Fintype.linearIndependent_iff.mp hv _ hz i
  simp only [Pi.sub_apply, coords, sub_eq_zero] at hi
  exact_mod_cast hi

theorem reciprocal_independent (hv : LinearIndependent ℝ v) :
    LinearIndependent ℝ (reciprocal v) := by
  rw [Fintype.linearIndependent_iff]
  intro f h i
  have hh := congrArg (fun x => ⟪v i, x⟫) h
  simpa [inner_sum, real_inner_smul_right, (gram_reciprocal hv).pair] using hh

/-- As the complementary integer coefficients vary, the projected
representatives are injective. -/
theorem projected_injective (hu : LinearIndependent ℝ (Sum.elim v u)) (h : E) :
    Function.Injective (fun z : VectorZ m => normal v (h + combine u (coords z))) := by
  intro z y he
  simp only [normal_add, normal_combine, add_right_inj] at he
  exact coord_injective (projected_independent hu) he

/-- Second Poisson step. The only hypothesis is linear independence of
the full column family, with n columns in the sublattice and m columns
giving representatives. Either number can be zero. -/
theorem poisson_two (hu : LinearIndependent ℝ (Sum.elim v u)) (h ξ : E) :
    let t := fun z : VectorZ m => h + combine u (coords z)
    Summable (cosetSource v t ξ) ∧ Summable (cosetImage v t ξ) ∧
      (∑' z, cosetSource v t ξ z) = (volume v : ℂ)⁻¹ * ∑' p, cosetImage v t ξ p := by
  have hv : LinearIndependent ℝ v := hu.comp Sum.inl Sum.inl_injective
  exact coset_poisson hv _ (projected_mass hu h) ξ

end Sublattice

/-! ## Covolume and the Gram determinant -/

section Volume

private def column (ρ : VectorR n) : VectorR (n+1) :=
  Fin.cons (α := fun _ => ℝ) 0 ρ

/-- Eliminate the first scalar product from each of the other rows. -/
private def eliminate (ρ : VectorR n) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - (if j = 0 then column ρ i else 0)

private theorem det_eliminate (ρ : VectorR n) : (eliminate ρ).det = 1 := by
  have hs : (eliminate ρ).submatrix Fin.succ Fin.succ = 1 := by
    ext i j
    simp [eliminate, Matrix.one_apply]
  have h0 : ∀ j, eliminate ρ 0 j = if 0 = j then 1 else 0 := by
    intro j
    simp [eliminate, column]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [h0, fun i : Fin n => (Fin.succ_ne_zero i).symm, hs]

private theorem eliminate_mul (ρ : VectorR n) (G : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (i j : Fin (n+1)) :
    (eliminate ρ * G) i j = G i j - column ρ i * G 0 j := by
  rw [Matrix.mul_apply]
  simp [eliminate, sub_mul, sum_sub_distrib, ite_mul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem gram_det_split {v : Fin (n+1) → E} (hv : 0 < ‖v 0‖) :
    (Matrix.gram ℝ v).det = ‖v 0‖^2 * (Matrix.gram ℝ (project v)).det := by
  let G := Matrix.gram ℝ v
  let C := eliminate (shear v) * G
  have hd : C.det = G.det := by
    rw [show C = eliminate (shear v) * G from rfl, Matrix.det_mul, det_eliminate, one_mul]
  have he : ∀ i j, C i.succ j = ⟪project v i, v j⟫ := by
    intro i j
    simp only [C, G, eliminate_mul, column, Fin.cons_succ, Matrix.gram_apply, project,
      inner_sub_left, real_inner_smul_left]
  have h0 : C 0 0 = ‖v 0‖^2 := by
    simp [C, G, eliminate_mul, column, Matrix.gram_apply]
  have hz : ∀ i : Fin n, C i.succ 0 = 0 := by
    intro i
    rw [he, real_inner_comm, project_orth hv]
  have ht : C.submatrix Fin.succ Fin.succ = Matrix.gram ℝ (project v) := by
    ext i j
    rw [Matrix.submatrix_apply, he, Matrix.gram_apply]
    change ⟪project v i, v j.succ⟫ =
      ⟪project v i, v j.succ - shear v j • v 0⟫
    rw [inner_sub_right, real_inner_smul_right, real_inner_comm (v 0) (project v i),
      project_orth hv, mul_zero, sub_zero]
  change G.det = _
  rw [← hd, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [h0, hz, ht]

theorem Reciprocal.volume_sq {v w : Fin n → E} (h : Reciprocal v w) :
    volume v ^ 2 = (Matrix.gram ℝ v).det := by
  induction n with
  | zero => simp [volume]
  | succ n ih =>
    rw [volume, mul_pow, ih h.projected, gram_det_split h.head_pos]

theorem volume_eq_sqrt_gram {v : Fin n → E} (hv : LinearIndependent ℝ v) :
    volume v = Real.sqrt (Matrix.gram ℝ v).det := by
  rw [← (gram_reciprocal hv).volume_sq, Real.sqrt_sq (basis_pair hv).positive.le]

end Volume

/-! ## Reindexing the first lattice before the second transform -/

section Reindex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {v : Fin n → E} {u : Fin m → E}

/-- Coordinates in a possibly reduced basis. The complementary columns
are indexed first to agree with the outer sum over representatives. -/
def regroup (v : Fin n → E) (u : Fin m → E) (p : VectorZ m × VectorZ n) : E :=
  combine u (coords p.1) + combine v (coords p.2)

theorem regroup_injective (hu : LinearIndependent ℝ (Sum.elim v u)) :
    Function.Injective (regroup v u) := by
  rintro ⟨x,y⟩ ⟨x',y'⟩ he
  change combine u (coords x) + combine v (coords y) =
    combine u (coords x') + combine v (coords y') at he
  let g := Sum.elim (coords y - coords y') (coords x - coords x')
  have hg : ∑ i, g i • Sum.elim v u i = 0 := by
    rw [Fintype.sum_sum_type]
    change combine v (coords y - coords y') + combine u (coords x - coords x') = 0
    rw [combine_sub, combine_sub]
    rw [← sub_eq_zero] at he
    convert he using 1
    abel
  have hh := Fintype.linearIndependent_iff.mp hu g hg
  have hx : x = x' := by
    funext i
    have heq : (x i:ℝ) - x' i = 0 := hh (.inr i)
    exact_mod_cast sub_eq_zero.mp heq
  have hy : y = y' := by
    funext i
    have heq : (y i:ℝ) - y' i = 0 := hh (.inl i)
    exact_mod_cast sub_eq_zero.mp heq
  rw [hx, hy]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem reindex {α β : Type*} {F : α → E} {G : β → E}
    (hF : Function.Injective F) (hG : Function.Injective G)
    (same : Set.range F = Set.range G) (p : E → ℂ) :
    (∑' i, p (F i)) = ∑' j, p (G j) := by
  calc
    _ = ∑' i : Set.range F, p i.val :=
      (Equiv.ofInjective F hF).tsum_eq (fun i : Set.range F => p i.val)
    _ = ∑' i : Set.range G, p i.val := by rw [same]
    _ = _ := ((Equiv.ofInjective G hG).tsum_eq (fun i : Set.range G => p i.val)).symm

end Reindex

section Together

abbrev Blocks (n : ℕ) := EuclideanSpace ℝ (Fin n ⊕ Fin n)

def pack (x y : VectorR n) : Blocks n := WithLp.toLp 2 (Sum.elim x y)

theorem pack_inner (x y z t : VectorR n) :
    ⟪pack x y, pack z t⟫ = dot x z + dot y t := by
  rw [real_inner_comm]
  change dotProduct (Sum.elim x y) (star (Sum.elim z t)) = _
  simp [dotProduct, dot, Fintype.sum_sum_type]

theorem pack_norm (x y : VectorR n) :
    ‖pack x y‖^2 = (∑ i, (x i)^2) + ∑ j, (y j)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
  rfl

/-- The unshifted F(Z^{2n}) from the first transformation. -/
def grid (R : VectorR n) (A : Fin n → Fin n → ℝ)
    (p : VectorZ n × VectorZ n) : Blocks n :=
  pack (coords p.1 / R) (R * (coords p.2 - frequency A 0 p.1))

def offset (R a g : VectorR n) : Blocks n := pack (-(a/R)) (-(R*g))

def probe (R b f : VectorR n) : Blocks n := pack (R*f) (-(b/R))

theorem grid_injective {R : VectorR n} (hR : ∀ i, 0 < R i)
    (A : Fin n → Fin n → ℝ) : Function.Injective (grid R A) := by
  rintro ⟨u,k⟩ ⟨v,l⟩ h
  have hu : u = v := by
    funext i
    have hi := congrArg (fun t : Blocks n => t (.inl i)) h
    change (u i:ℝ) / R i = (v i:ℝ) / R i at hi
    exact_mod_cast (div_left_inj' (hR i).ne').mp hi
  subst v
  have hk : k = l := by
    funext i
    have hi := congrArg (fun t : Blocks n => t (.inr i)) h
    change R i * ((k i:ℝ) - frequency A 0 u i) =
      R i * ((l i:ℝ) - frequency A 0 u i) at hi
    exact_mod_cast sub_left_inj.mp (mul_left_cancel₀ (hR i).ne' hi)
  rw [hk]

theorem offset_grid (R a g : VectorR n) (A : Fin n → Fin n → ℝ)
    (p : VectorZ n × VectorZ n) :
    offset R a g + grid R A p =
      pack ((coords p.1 - a) / R) (R * (coords p.2 - frequency A g p.1)) := by
  apply PiLp.ext
  rintro (i | i)
  · change -(a i / R i) + coords p.1 i / R i = (coords p.1 i - a i) / R i
    ring
  · change -(R i * g i) + R i * (coords p.2 i - frequency A 0 p.1 i) =
      R i * (coords p.2 i - frequency A g p.1 i)
    simp only [frequency, Pi.zero_apply]
    ring

theorem lattice_coordinates (R a b : VectorR n) (A : Fin n → Fin n → ℝ)
    (f g : VectorR n) (p : VectorZ n × VectorZ n) :
    latticeTerm R a b A f g p =
      wave (‖offset R a g + grid R A p‖^2) ⟪probe R b f, offset R a g + grid R A p⟫ := by
  rw [offset_grid, pack_norm, probe, pack_inner]
  rfl

/-- Full composition, allowing *any* independent split basis which
generates the first lattice as a set. No equality of sums is assumed.
Both infinite changes of variables and all three summability statements
are part of the conclusion. -/
theorem two_steps {R : VectorR n} (hR : ∀ i, 0 < R i) (a b : VectorR n)
    (A : Fin n → Fin n → ℝ) (f g : VectorR n) (c : ℝ)
    {m k : ℕ} {v : Fin k → Blocks n} {u : Fin m → Blocks n}
    (hu : LinearIndependent ℝ (Sum.elim v u))
    (same : Set.range (grid R A) = Set.range (regroup v u)) :
    let t := fun z : VectorZ m => offset R a g + combine u (coords z)
    let ξ := probe R b f
    Summable (bilinear R a b A f g c) ∧ Summable (latticeTerm R a b A f g) ∧
      Summable (cosetImage v t ξ) ∧
      (∑' p, bilinear R a b A f g c p) =
        wave 0 (c + dot f a) * ((∏ i, R i : ℝ) : ℂ) / (volume v : ℂ) *
          ∑' p, cosetImage v t ξ p := by
  let h := offset R a g
  let t := fun z : VectorZ m => h + combine u (coords z)
  let ξ := probe R b f
  obtain ⟨s₁, s₂, h₁⟩ := poisson_one hR a b A f g c
  obtain ⟨_, s₃, h₂⟩ := poisson_two hu h ξ
  have bridge : (∑' p, latticeTerm R a b A f g p) = ∑' p, cosetSource v t ξ p := by
    simp_rw [lattice_coordinates]
    have he := reindex (grid_injective hR A) (regroup_injective hu) same
      (fun w => wave (‖h + w‖^2) ⟪ξ, h + w⟫)
    simpa only [h, ξ, t, cosetSource, regroup, add_assoc] using he
  refine ⟨s₁, s₂, s₃, ?_⟩
  rw [h₁, bridge, h₂, div_eq_mul_inv]
  simp only [h, ξ, mul_assoc]

end Together

/-! ## From actual lattice coordinates to the triangular enumeration model -/

section Triangular

open ECIdentity.LatticeBudget

/-- To append a form, the shift may depend on the indices already chosen.
This stronger induction statement also handles the reversed dual order. -/
def Appends (L : List ℝ) (Q : Energy n) : Prop :=
  ∀ {X : Type} {T : List ℝ} {B : X → ℝ}, Triangular T B → ∀ x : X → VectorR n,
    ∃ (Y : Type) (F : Y → ℝ) (e : Y ≃ X × VectorZ n),
      Triangular (L ++ T) F ∧
        ∀ y, F y = B (e y).1 + Q (coords (e y).2 + x (e y).1)

theorem appends_zero : Appends [] (fun _ : VectorR 0 => 0) := by
  intro X T B h x
  refine ⟨X, B, (Equiv.prodUnique X _).symm, h, ?_⟩
  intro y
  rw [add_zero]
  rfl

variable {L : List ℝ}

theorem Appends.primal_step {Q : Energy n} (h : Appends L Q)
    (s : ℝ) (ρ : VectorR n) : Appends (s :: L) (extend s ρ Q) := by
  intro X T B ht x
  obtain ⟨Y, F, e, hF, he⟩ := h ht (fun i => tail (x i))
  let c := fun y => -(x (e y).1 0 + dot ρ (coords (e y).2 + tail (x (e y).1)))
  let g : Y × ℤ ≃ X × VectorZ (n+1) :=
    (Equiv.prodCongr e (Equiv.refl ℤ)).trans
      ((Equiv.prodAssoc _ _ _).trans
        (Equiv.prodCongr (Equiv.refl X) ((Equiv.prodComm _ _).trans (joinZ n))))
  refine ⟨Y × ℤ, _, g, Triangular.step s c hF, ?_⟩
  rintro ⟨y,z⟩
  change F y + (s * ((z:ℝ) - c y))^2 = B (e y).1 +
    extend s ρ Q (coords (joinZ n (z, (e y).2)) + x (e y).1)
  rw [he]
  simp only [extend, c, Pi.add_apply, coords_join, tail_add, tail_coords_join]
  ring

theorem Appends.reciprocal_step {D : Energy n} (h : Appends L D)
    (s : ℝ) (ρ : VectorR n) : Appends (L ++ [s⁻¹]) (extendDual s ρ D) := by
  intro X T B ht x
  let c := fun i => -x i 0
  let z := fun p : X × ℤ => tail (x p.1) - ((p.2:ℝ) + x p.1 0) • ρ
  obtain ⟨Y, F, e, hF, he⟩ := h (Triangular.step s⁻¹ c ht) z
  let g : Y ≃ X × VectorZ (n+1) :=
    e.trans ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl X) (joinZ n)))
  refine ⟨Y, F, g, by rw [List.append_assoc]; exact hF, ?_⟩
  intro y
  change F y = B (e y).1.1 +
    extendDual s ρ D (coords (joinZ n ((e y).1.2, (e y).2)) + x (e y).1.1)
  rw [he]
  simp only [extendDual, c, z, Pi.add_apply, coords_join, tail_add, tail_coords_join,
    add_sub_assoc, sub_neg_eq_add, div_eq_inv_mul, add_assoc]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {v w : Fin n → E}

/-- Orthogonal lengths, with the first basis column processed first. -/
def lengths : {m : ℕ} → (Fin m → E) → List ℝ
  | 0, _ => []
  | _ + 1, v => ‖v 0‖ :: lengths (project v)

@[simp] theorem lengths_size (v : Fin n → E) : (lengths v).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [lengths, List.length_cons, ih]

theorem lengths_volume (v : Fin n → E) : (lengths v).prod = volume v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [lengths, List.prod_cons, ih, volume]

theorem Reciprocal.lengths_positive (h : Reciprocal v w) : Positive (lengths v) := by
  induction n with
  | zero =>
    intro x hx
    simp [lengths] at hx
  | succ n ih =>
    intro x hx
    rw [lengths, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h.head_pos
    · exact ih h.projected _ hx

theorem Reciprocal.triangular (h : Reciprocal v w) :
    Appends (lengths v) (energy v) ∧
    Appends (LatticeBudget.dual (lengths v)) (energy w) := by
  induction n with
  | zero =>
    have he : ∀ f : Fin 0 → E, energy f = (fun _ => 0) := by
      intro f
      funext x
      simp [energy, combine]
    rw [he, he]
    exact ⟨appends_zero, appends_zero⟩
  | succ n ih =>
    obtain ⟨p, q⟩ := ih h.projected
    rw [lengths, energy_split h.head_pos, h.energy_dual_split]
    rw [show LatticeBudget.dual (‖v 0‖ :: lengths (project v)) =
      LatticeBudget.dual (lengths (project v)) ++ [(‖v 0‖)⁻¹] by simp [LatticeBudget.dual]]
    exact ⟨p.primal_step _ _, q.reciprocal_step _ _⟩

variable {m : ℕ} {u : Fin m → E}

theorem Appends.product {Q : Energy m} {D : Energy n} {K : List ℝ}
    (p : Appends L Q) (q : Appends K D) (x : VectorR m) (y : VectorR n) :
    ∃ (J : Type) (F : J → ℝ) (e : J ≃ VectorZ m × VectorZ n),
      Triangular (K ++ L) F ∧
      ∀ j, F j = Q (coords (e j).1 + x) + D (coords (e j).2 + y) := by
  obtain ⟨X, B, e, hb, eb⟩ := p Triangular.root (fun _ => x)
  obtain ⟨Y, F, f, hf, ef⟩ := q hb (fun _ => y)
  let g := e.trans ((Equiv.prodComm _ _).trans (Equiv.prodUnique _ Unit))
  let j := f.trans (Equiv.prodCongr g (Equiv.refl _))
  refine ⟨Y, F, j, by simpa only [List.append_nil] using hf, ?_⟩
  intro i
  rw [ef, eb, zero_add]
  rfl

def projected (v : Fin n → E) (u : Fin m → E) : Fin m → E :=
  fun i => normal v (u i)

def afterSplit (v : Fin n → E) (u : Fin m → E) : List ℝ :=
  LatticeBudget.dual (lengths v) ++ lengths (projected v u)

def finalEnergy (v : Fin n → E) (u : Fin m → E) (h ξ : E) (p : VectorZ m × VectorZ n) : ℝ :=
  ‖normal v (h + combine u (coords p.1))‖^2 +
  ‖combine (reciprocal v) (coords p.2) - tangent v ξ‖^2

@[simp] theorem split_size (v : Fin n → E) (u : Fin m → E) :
    (afterSplit v u).length = n + m := by simp [afterSplit]

theorem split_positive (h : LinearIndependent ℝ (Sum.elim v u)) :
    Positive (afterSplit v u) := by
  have hv : LinearIndependent ℝ v := h.comp Sum.inl Sum.inl_injective
  exact (dual_positive (gram_reciprocal hv).lengths_positive).join
    (gram_reciprocal (projected_independent h)).lengths_positive

/-- The post-Poisson Gaussian argument has triangular coordinates.
A constant orthogonal residue is retained if the columns do not span
the whole ambient space. This constant is always nonnegative. -/
theorem coset_chart (hu : LinearIndependent ℝ (Sum.elim v u)) (h ξ : E) :
    ∃ (J : Type) (F : J → ℝ) (e : J ≃ VectorZ m × VectorZ n) (c : ℝ),
      0 ≤ c ∧ Triangular (afterSplit v u) F ∧
      ∀ j, finalEnergy v u h ξ (e j) = c + F j := by
  have hv : LinearIndependent ℝ v := hu.comp Sum.inl Sum.inl_injective
  have hp : LinearIndependent ℝ (projected v u) := projected_independent hu
  obtain ⟨J, F, e, hF, he⟩ :=
    Appends.product (gram_reciprocal hp).triangular.1 (gram_reciprocal hv).triangular.2
      (evals (reciprocal (projected v u)) (normal v h)) (-evals v ξ)
  refine ⟨J, F, e, _, sq_nonneg (‖normal (projected v u) (normal v h)‖), hF, ?_⟩
  intro j
  rw [he, finalEnergy, normal_add, normal_combine, tangent_dual hv]
  change ‖normal v h + combine (projected v u) _‖^2 + _ = _
  rw [shifted_norm hp, add_assoc]
  simp only [energy, ← sub_eq_add_neg, combine_sub]

end Triangular

/-! ## Identifying the lengths before and after the split -/

section Concat

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {v w : Fin n → E}

theorem Reciprocal.independent (h : Reciprocal v w) : LinearIndependent ℝ v := by
  rw [Fintype.linearIndependent_iff]
  intro x hx i
  have hi := congrArg (fun a => ⟪a, w i⟫) hx
  simpa [sum_inner, real_inner_smul_left, h.pair] using hi

theorem normal_on_span (hv : LinearIndependent ℝ v) (x : VectorR n) :
    normal v (combine v x) = 0 := by
  have he : evals (reciprocal v) (combine v x) = x := funext (coordinates hv x)
  rw [normal, tangent, he, sub_self]

theorem normal_perpendicular (hv : LinearIndependent ℝ v) {x : E}
    (hx : ∀ i, ⟪v i, x⟫ = 0) : normal v x = x := by
  have he : evals v x = 0 := funext hx
  rw [normal, tangent_dual hv, he]
  simp [combine]

def remove (a x : E) := x - (⟪a, x⟫ / ‖a‖^2) • a

theorem remove_add (a x y : E) : remove a (x+y) = remove a x + remove a y := by
  unfold remove
  rw [inner_add_right, add_div, add_smul]
  abel

theorem remove_first {v : Fin (n+1) → E} (hv : LinearIndependent ℝ v)
    (x : VectorR (n+1)) :
    remove (v 0) (combine v x) = combine (project v) (tail x) := by
  have hzero : remove (v 0) (x 0 • v 0) = 0 := by
    have hn := pow_ne_zero 2 (norm_pos_iff.mpr (hv.ne_zero 0)).ne'
    rw [remove, real_inner_smul_right, real_inner_self_eq_norm_sq,
      mul_div_cancel_right₀ _ hn, sub_self]
  have htail : ⟪v 0, combine (tail v) (tail x)⟫ / ‖v 0‖^2 = dot (shear v) (tail x) := by
    simp only [combine, inner_sum, real_inner_smul_right, sum_div, dot, shear, tail]
    apply sum_congr rfl
    intro i _
    ring
  rw [combine_head, remove_add, hzero, zero_add, combine_project, remove, htail]

/-- Projecting away the head and then away from its projected tail
equals orthogonal projection away from the entire prefix. -/
theorem normal_project {v : Fin (n+1) → E} (hv : LinearIndependent ℝ v) (x : E) :
    normal (project v) (remove (v 0) x) = normal v x := by
  have hp := (gram_reciprocal hv).projected.independent
  have ho : ∀ i, ⟪project v i, normal v x⟫ = 0 := by
    intro i
    rw [project, inner_sub_left, real_inner_smul_left, orth_primal hv, orth_primal hv, mul_zero,
      sub_zero]
  have hh : remove (v 0) x = normal v x +
      combine (project v) (tail (evals (reciprocal v) x)) := by
    have hx : remove (v 0) (normal v x) = normal v x := by
      rw [remove, orth_primal hv, zero_div, zero_smul, sub_zero]
    calc
      _ = remove (v 0) (normal v x + tangent v x) := by rw [normal, sub_add_cancel]
      _ = _ := by rw [remove_add, hx, tangent, remove_first hv]
  rw [hh, normal_add, normal_on_span hp, add_zero, normal_perpendicular hp ho]

/-- First v, then u. The type index is written as m+n for recursion on
the prefix length n. -/
def concatenate : {k : ℕ} → (Fin k → E) → (Fin m → E) → Fin (m+k) → E
  | 0, _, u => u
  | _ + 1, a, u => Fin.cons (α := fun _ => E) (a 0) (concatenate (tail a) u)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem concatenate_map (f : E → E) (v : Fin n → E) (u : Fin m → E) :
    (fun i => f (concatenate v u i)) =
      concatenate (fun i => f (v i)) (fun i => f (u i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact congrFun (ih (tail v)) j

theorem concatenate_project (v : Fin (n+1) → E) (u : Fin m → E) :
    project (n := m+n) (concatenate (k := n+1) v u) =
      concatenate (project v) (fun i => remove (v 0) (u i)) :=
  concatenate_map (remove (v 0)) (tail v) u

theorem split_lengths (hv : LinearIndependent ℝ v) (u : Fin m → E) :
    lengths (concatenate v u) = lengths v ++ lengths (projected v u) := by
  induction n generalizing u with
  | zero =>
    have he : projected v u = u := by
      funext i
      simp [projected, normal, tangent, combine]
    rw [he]
    rfl
  | succ n ih =>
    have hp := (gram_reciprocal hv).projected.independent
    have he : projected (project v) (fun i => remove (v 0) (u i)) = projected v u :=
      funext (fun i => normal_project hv (u i))
    rw [lengths, concatenate_project, ih hp, he]
    rfl

end Concat

/-! ## Truncating the transformed series -/

section Truncation

open ECIdentity.LatticeBudget

/-- Translate the scalar estimates to the actual coordinates by an
equivalence. A constant nonnegative orthogonal residual can only make
the cardinality and Gaussian bounds smaller. -/
theorem chart_truncation {X Y : Type} {L : List ℝ} {F : X → ℝ} (tri : Triangular L F)
    (hp : Positive L) (e : X ≃ Y) (g : Y → ℂ) (q : Y → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hq : ∀ i, q (e i) = c + F i)
    (hn : ∀ j, ‖g j‖ = mass (q j)) (hs : Summable g)
    {U : ℝ} (hU : 0 ≤ U) :
    ∃ T : Finset Y, (∀ j, j ∈ T ↔ q j ≤ U^2) ∧
      (T.card : ℝ) ≤ volumeFactor (2*U) L ∧
      ‖(∑' j, g j) - ∑ j ∈ T, g j‖ ≤
        Real.exp (-π * U^2 / 2) * volumeFactor (Real.sqrt 2) L := by
  classical
  let S := {j : Y | q j ≤ U^2}
  let B := {i : X | F i ≤ U^2}
  have hsub : ∀ j ∈ S, e.symm j ∈ B := by
    intro j hj
    have he := hq (e.symm j)
    rw [e.apply_symm_apply] at he
    change q j ≤ U^2 at hj
    change F (e.symm j) ≤ U^2
    linarith
  have hB : B.Finite := tri.finite hp hU
  have hS : S.Finite := (hB.preimage e.symm.injective.injOn).subset (fun j hj => hsub j hj)
  let T := hS.toFinset
  have hmem : ∀ j, j ∈ T ↔ q j ≤ U^2 := fun j => hS.mem_toFinset
  refine ⟨T, hmem, ?_, ?_⟩
  · have hcard := Set.ncard_le_ncard_of_injOn e.symm hsub e.symm.injective.injOn hB
    have hl : T.card ≤ B.ncard := by
      rw [Set.ncard_eq_toFinset_card _ hS] at hcard
      exact hcard
    exact (Nat.cast_le.mpr hl).trans (tri.coarse hp hU)
  · let δ := Real.exp (-π * U^2 / 2)
    let rest := fun j => if U^2 < q j then g j else 0
    have hd : ∀ i, ‖rest (e i)‖ ≤ δ * density (Real.sqrt 2) (F i) := by
      intro i
      have he : ‖rest (e i)‖ = outside U (q (e i)) := by
        unfold rest outside
        split
        · exact hn _
        · exact norm_zero
      rw [he]
      apply (outside_le _ _).trans
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      rw [hq, density, density, Real.exp_le_exp]
      exact mul_le_mul_of_nonpos_left (le_add_of_nonneg_left hc) (by
        exact neg_nonpos.mpr (div_nonneg Real.pi_pos.le (sq_nonneg _)))
    obtain ⟨sumd, hdens⟩ := tri.mass hp (show 0 < Real.sqrt 2 by positivity)
    have sumr := (sumd.mul_left δ).of_nonneg_of_le (fun _ => norm_nonneg _) hd
    have sr : Summable rest := e.summable_iff.mp sumr.of_norm
    have hfinite : (∑' j, (g j - rest j)) = ∑ j ∈ T, g j := by
      rw [tsum_eq_sum (s := T) (fun j hj => ?_)]
      · apply sum_congr rfl
        intro j hj
        simp only [rest, if_neg (not_lt.mpr ((hmem j).mp hj)), sub_zero]
      · have hlarge := lt_of_not_ge (fun hle => hj ((hmem j).mpr hle))
        simp only [rest, if_pos hlarge, sub_self]
    rw [← hfinite, hs.tsum_sub sr, sub_sub_cancel, ← e.tsum_eq rest]
    apply (norm_tsum_le_tsum_norm sumr).trans
    apply (sumr.tsum_le_tsum hd (sumd.mul_left δ)).trans
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hdens (Real.exp_pos _).le

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {v : Fin n → E} {u : Fin m → E}

/-- Finiteness of the actual ellipsoid and an absolute complex tail bound.
There is no assumption on reduction quality in this result. -/
theorem partial_truncation (hu : LinearIndependent ℝ (Sum.elim v u)) (h ξ : E)
    {U : ℝ} (hU : 0 ≤ U) :
    let t := fun z : VectorZ m => h + combine u (coords z)
    let g := cosetImage v t ξ
    ∃ T : Finset (VectorZ m × VectorZ n),
      (∀ j, j ∈ T ↔ finalEnergy v u h ξ j ≤ U^2) ∧
      (T.card : ℝ) ≤ volumeFactor (2*U) (afterSplit v u) ∧
      ‖(∑' j, g j) - ∑ j ∈ T, g j‖ ≤
        Real.exp (-π * U^2 / 2) * volumeFactor (Real.sqrt 2) (afterSplit v u) := by
  obtain ⟨X, F, e, c, hc, tri, hq⟩ := coset_chart hu h ξ
  exact chart_truncation tri (split_positive hu) e _ _ hc hq
    (fun j => norm_wave _ _) (poisson_two hu h ξ).2.1 hU

/-- The reduction hypothesis is precisely the consecutive-block volume
bound HKZ of LatticeBudget, imposed on the actual original length list.
The prefix has lengths at most one and the nonempty suffix starts
with a length at least one. The strict prefix convention also qualifies. -/
theorem split_factor (hu : LinearIndependent ℝ (Sum.elim v u))
    (hk : HKZ (lengths (concatenate v u)))
    (hsmall : ∀ x ∈ lengths v, x ≤ 1) (hlarge : StartsAt 1 (lengths (projected v u)))
    {t : ℝ} (ht : 0 ≤ t) :
    volumeFactor t (afterSplit v u) ≤
      (1+t)^(n+m) * (Real.sqrt (↑(n+m) : ℝ))^(n+m) := by
  have hv : LinearIndependent ℝ v := hu.comp Sum.inl Sum.inl_injective
  rw [split_lengths hv] at hk
  by_cases hzero : n+m = 0
  · have hnil := List.length_eq_zero_iff.mp ((split_size v u).trans hzero)
    simp [hnil, hzero, volumeFactor]
  have hh : 1 ≤ Real.sqrt (↑(n+m) : ℝ) := by
    have h1 : 1 ≤ n+m := by omega
    simpa using Real.sqrt_le_sqrt (Nat.cast_le (α := ℝ) |>.mpr h1)
  have hc := (coarse_split hk hsmall hlarge hh (by simp)).2.2
  have hb := coarse_factor (split_positive hu) ht
  rw [split_size] at hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [afterSplit, List.length_append, lengths_size] using hc

end Truncation

/-! ## Applying the manuscript's truncation radius to the exact sums -/

section Accuracy

open ECIdentity.LatticeBudget

/-- Both transformations followed by a finite ball. The HKZ assumption is
the consecutive-block inequality, not an assumption on the Gaussian sum.
The integers d and b₀ bound the logarithms of eight times the rank and of
the actual amplification respectively. No precision assertion about
rounding the individual retained exponentials is made here. -/
theorem finite_poisson {R : VectorR n} (hR : ∀ i, 0 < R i) (a b : VectorR n)
    (A : Fin n → Fin n → ℝ) (f g : VectorR n) (c : ℝ)
    {m k : ℕ} {v : Fin k → Blocks n} {u : Fin m → Blocks n}
    (hu : LinearIndependent ℝ (Sum.elim v u))
    (same : Set.range (grid R A) = Set.range (regroup v u))
    (hk : HKZ (lengths (concatenate v u)))
    (hsmall : ∀ x ∈ lengths v, x ≤ 1) (hlarge : StartsAt 1 (lengths (projected v u)))
    {U : ℝ} {d b₀ p : ℕ} (hU : 0 ≤ U) (hs : 1 ≤ k+m) (hd : 8*(k+m) ≤ 2^d)
    (hb : (∏ i, R i) / volume v ≤ 2^b₀)
    (hr : 4 * ((p+b₀+(k+m)*d+10 : ℕ) : ℝ) ≤ U^2) :
    let t := fun z : VectorZ m => offset R a g + combine u (coords z)
    let ξ := probe R b f
    let B := wave 0 (c + dot f a) * ((∏ i, R i : ℝ) : ℂ) / (volume v : ℂ)
    ∃ T : Finset (VectorZ m × VectorZ k),
      (∀ j, j ∈ T ↔ finalEnergy v u (offset R a g) ξ j ≤ U^2) ∧
      (T.card : ℝ) ≤ (1 + 2*U)^(k+m) * (Real.sqrt (↑(k+m) : ℝ))^(k+m) ∧
      ‖(∑' j, bilinear R a b A f g c j) - B * ∑ j ∈ T, cosetImage v t ξ j‖ <
        ((2 : ℝ)^(p+3))⁻¹ := by
  let t := fun z : VectorZ m => offset R a g + combine u (coords z)
  let ξ := probe R b f
  let r := cosetImage v t ξ
  let B := wave 0 (c + dot f a) * ((∏ i, R i : ℝ) : ℂ) / (volume v : ℂ)
  have hv : LinearIndependent ℝ v := hu.comp Sum.inl Sum.inl_injective
  have hdet : 0 ≤ ∏ i, R i := (prod_pos fun i _ => hR i).le
  have hB : ‖B‖ = (∏ i, R i) / volume v := by
    unfold B
    rw [norm_div, norm_mul, norm_wave, mass_zero, one_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hdet,
      Real.norm_of_nonneg (basis_pair hv).positive.le]
  obtain ⟨_, _, _, he⟩ := two_steps hR a b A f g c hu same
  obtain ⟨T, hT, hc, hx⟩ := partial_truncation hu (offset R a g) ξ hU
  refine ⟨T, hT, hc.trans (split_factor hu hk hsmall hlarge (by positivity)), ?_⟩
  change ‖(∑' j, bilinear R a b A f g c j) - B * ∑ j ∈ T, r j‖ < _
  change (∑' j, bilinear R a b A f g c j) = B * ∑' j, r j at he
  rw [he, ← mul_sub, norm_mul]
  apply coarse_precision hs hd (norm_nonneg _) (hB.le.trans hb) hr
  apply hx.trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (split_factor hu hk hsmall hlarge (Real.sqrt_nonneg _))
    (Real.exp_pos _).le

end Accuracy

/-! ## Bounding the amplification by a real inverse norm estimate -/

section Distortion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {v w : Fin n → E}

theorem integral_gram_volume (hv : LinearIndependent ℝ v)
    (hi : ∀ i j, ∃ z : ℤ, (z:ℝ) = ⟪v i, v j⟫) : 1 ≤ volume v := by
  choose g hg using hi
  let G : Matrix (Fin n) (Fin n) ℤ := Matrix.of g
  have hm : (Int.castRingHom ℝ).mapMatrix G = Matrix.gram ℝ v := by
    ext i j
    exact hg i j
  have hd : (G.det:ℝ) = volume v ^ 2 := by
    rw [(gram_reciprocal hv).volume_sq, ← hm]
    exact (Int.castRingHom ℝ).map_det G
  have hpos := (basis_pair hv).positive
  have hdet : 0 < (G.det:ℝ) := by rw [hd]; positivity
  have hdet' : (0:ℤ) < G.det := by exact_mod_cast hdet
  apply (sq_le_sq₀ zero_le_one hpos.le).mp
  rw [one_pow, ← hd]
  exact_mod_cast (show 1 ≤ G.det by omega)

private def prependR (a : ℝ) (x : VectorR n) : VectorR (n+1) :=
  Fin.cons (α := fun _ => ℝ) a x

private theorem first_energy {v : Fin (n+1) → E} (hv : LinearIndependent ℝ v)
    (a : ℝ) (x : VectorR n) :
    energy v (prependR a x) =
      (‖v 0‖ * (a + dot (shear v) x))^2 + energy (project v) x := by
  rw [energy_split (norm_pos_iff.mpr (hv.ne_zero 0))]
  rfl

private theorem head_energy {v : Fin (n+1) → E} (hv : LinearIndependent ℝ v) :
    energy v (prependR 1 0) = ‖v 0‖^2 := by
  rw [first_energy hv]
  simp [dot, energy, combine]

/-- Compare volumes by projecting away the first vector in each basis.
The lift minimizing the original norm bounds the transformed minimum. -/
theorem volume_distortion (hv : LinearIndependent ℝ v) (hw : LinearIndependent ℝ w)
    {W : ℝ} (hW : 0 ≤ W) (bound : ∀ x, energy w x ≤ W^2 * energy v x) :
    volume w ≤ W^n * volume v := by
  induction n with
  | zero => simp [volume]
  | succ n ih =>
    have hv' := (gram_reciprocal hv).projected.independent
    have hw' := (gram_reciprocal hw).projected.independent
    have hb : ‖w 0‖ ≤ W * ‖v 0‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [mul_pow, ← head_energy hw, ← head_energy hv]
      exact bound _
    have ht : ∀ x, energy (project w) x ≤ W^2 * energy (project v) x := by
      intro x
      have h := bound (prependR (-(dot (shear v) x)) x)
      rw [first_energy hw, first_energy hv, neg_add_cancel, mul_zero, zero_pow (by decide : 2 ≠ 0),
        zero_add] at h
      exact (le_add_of_nonneg_left (sq_nonneg _)).trans h
    have hh := ih hv' hw' ht
    rw [volume, volume, pow_succ]
    calc
      _ ≤ (W * ‖v 0‖) * (W^n * volume (project v)) :=
        mul_le_mul hb hh (basis_pair hw').positive.le (by positivity)
      _ = _ := by ring

end Distortion

/-! ## The inverse block map and its integral image -/

section InverseBlock

def inverseBlock (R : VectorR n) (A : Fin n → Fin n → ℝ) :
    Blocks n →ₗ[ℝ] Blocks n where
  toFun p := pack (fun i => R i * p (.inl i))
    (fun j => p (.inr j) / R j + ∑ i, (R i * p (.inl i)) * A i j)
  map_add' p q := by
    apply PiLp.ext
    rintro (i | j)
    · simp [pack, mul_add]
    · simp [pack, add_div, mul_add, add_mul, sum_add_distrib]
      ring
  map_smul' a p := by
    apply PiLp.ext
    rintro (i | j)
    · simp [pack, mul_comm, mul_left_comm]
    · simp only [pack, PiLp.toLp_apply, Sum.elim_inr, PiLp.smul_apply, smul_eq_mul,
        RingHom.id_apply, mul_add, mul_sum]
      congr 1
      · ring
      · apply sum_congr rfl
        intro i _
        ring

theorem inverse_injective {R : VectorR n} (hR : ∀ i, 0 < R i)
    (A : Fin n → Fin n → ℝ) : Function.Injective (inverseBlock R A) := by
  intro x y he
  have h₁ : ∀ i, x (.inl i) = y (.inl i) := by
    intro i
    have h := congrArg (fun p : Blocks n => p (.inl i)) he
    exact mul_left_cancel₀ (hR i).ne' h
  apply PiLp.ext
  rintro (i | j)
  · exact h₁ i
  · have h := congrArg (fun p : Blocks n => p (.inr j)) he
    change x (.inr j) / R j + (∑ i, (R i * x (.inl i)) * A i j) =
      y (.inr j) / R j + ∑ i, (R i * y (.inl i)) * A i j at h
    simp_rw [h₁] at h
    exact (div_left_inj' (hR j).ne').mp (add_right_cancel h)

theorem inverse_grid {R : VectorR n} (hR : ∀ i, 0 < R i)
    (A : Fin n → Fin n → ℝ) (p : VectorZ n × VectorZ n) :
    inverseBlock R A (grid R A p) = pack (coords p.1) (coords p.2) := by
  apply PiLp.ext
  have hu : ∀ i, R i * grid R A p (.inl i) = coords p.1 i := by
    intro i
    change R i * (coords p.1 i / R i) = _
    exact mul_div_cancel₀ _ (hR i).ne'
  rintro (i | j)
  · exact hu i
  · change R j * (coords p.2 j - frequency A 0 p.1 j) / R j +
      (∑ i, (R i * grid R A p (.inl i)) * A i j) = coords p.2 j
    rw [mul_div_cancel_left₀ _ (hR j).ne']
    simp [hu, frequency]

theorem integral_grid {R : VectorR n} (hR : ∀ i, 0 < R i)
    (A : Fin n → Fin n → ℝ) {x y : Blocks n}
    (hx : x ∈ Set.range (grid R A)) (hy : y ∈ Set.range (grid R A)) :
    ∃ a : ℤ, (a:ℝ) = ⟪inverseBlock R A x, inverseBlock R A y⟫ := by
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨q, rfl⟩ := hy
  refine ⟨(∑ i, p.1 i * q.1 i) + ∑ i, p.2 i * q.2 i, ?_⟩
  rw [inverse_grid hR, inverse_grid hR, pack_inner]
  simp [dot, coords]

theorem grid_volume {k : ℕ} {R : VectorR n} (hR : ∀ i, 0 < R i)
    (A : Fin n → Fin n → ℝ) {v : Fin k → Blocks n} (hv : LinearIndependent ℝ v)
    (hin : ∀ i, v i ∈ Set.range (grid R A)) {W : ℝ} (hW : 0 ≤ W)
    (bound : ∀ x, ‖inverseBlock R A x‖^2 ≤ W^2 * ‖x‖^2) :
    1 ≤ W^k * volume v := by
  have hw := hv.map' (inverseBlock R A) (LinearMap.ker_eq_bot.mpr (inverse_injective hR A))
  have hdet := integral_gram_volume hw (fun i j => integral_grid hR A (hin i) (hin j))
  apply hdet.trans
  refine volume_distortion hv hw hW ?_
  intro x
  simpa only [energy, combine, Function.comp_apply, map_sum, map_smul] using bound (combine v x)

theorem prefix_in_grid {R : VectorR n} {A : Fin n → Fin n → ℝ} {k m : ℕ}
    {v : Fin k → Blocks n} {u : Fin m → Blocks n}
    (same : Set.range (grid R A) = Set.range (regroup v u)) (i : Fin k) :
    v i ∈ Set.range (grid R A) := by
  rw [same]
  refine ⟨(0, fun j => if j = i then 1 else 0), ?_⟩
  simp [regroup, combine, coords, ite_smul]

end InverseBlock

/-! ## Cauchy-Schwarz estimate for the block inverse -/

section Amplitude

private theorem matrix_squared {A : Fin n → Fin n → ℝ} (hA : ∀ i j, |A i j| ≤ 1)
    (u d : VectorR n) :
    (∑ j, (d j + ∑ i, u i * A i j)^2) ≤
      2 * (∑ j, (d j)^2) + 2 * (n:ℝ)^2 * ∑ i, (u i)^2 := by
  have hj : ∀ j, (∑ i, u i * A i j)^2 ≤ (n:ℝ) * ∑ i, (u i)^2 := by
    intro j
    have hb : ∑ i, (A i j)^2 ≤ (n:ℝ) := by
      calc
        _ ≤ ∑ _i : Fin n, (1:ℝ)^2 := by
          refine sum_le_sum fun i _ => sq_le_sq.mpr ?_
          simpa using hA i j
        _ = _ := by simp
    apply (sum_mul_sq_le_sq_mul_sq univ u (fun i => A i j)).trans
    rw [mul_comm (n:ℝ)]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  calc
    _ ≤ ∑ j, (2 * (d j)^2 + 2 * ((n:ℝ) * ∑ i, (u i)^2)) := by
      refine sum_le_sum ?_
      intro j _
      nlinarith only [hj j, sq_nonneg (d j - ∑ i, u i * A i j)]
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

private theorem diagonal_squared {R : VectorR n} {D : ℝ} (hr : ∀ i, |R i| ≤ D)
    (x : VectorR n) :
    (∑ i, (R i * x i)^2) ≤ D^2 * ∑ i, (x i)^2 := by
  rw [mul_sum]
  refine sum_le_sum ?_
  intro i _
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((hr i).trans (le_abs_self D))) (sq_nonneg _)

/-- A uniform upper bound for the inverse of the block lattice map.
The matrix entries are first reduced in absolute value to at most one. -/
theorem inverse_bound {R : VectorR n} {A : Fin n → Fin n → ℝ} {D : ℝ}
    (hR : ∀ i, 0 < R i) (hr : ∀ i, R i ≤ D) (hi : ∀ i, (R i)⁻¹ ≤ D)
    (hA : ∀ i j, |A i j| ≤ 1) (z : Blocks n) :
    ‖inverseBlock R A z‖^2 ≤ (2 * ((n:ℝ)+1) * D)^2 * ‖z‖^2 := by
  let x := fun i => z (.inl i)
  let y := fun i => z (.inr i)
  let u := fun i => R i * x i
  let d := fun i => y i / R i
  have hz : z = pack x y := by
    apply PiLp.ext
    rintro (i | i) <;> rfl
  have hx : ∑ i, (u i)^2 ≤ D^2 * ∑ i, (x i)^2 :=
    diagonal_squared (R := R) (fun i => by rw [abs_of_pos (hR i)]; exact hr i) x
  have hy : ∑ i, (d i)^2 ≤ D^2 * ∑ i, (y i)^2 := by
    simpa only [d, div_eq_inv_mul] using diagonal_squared (R := fun i => (R i)⁻¹)
      (D := D) (fun i => by rw [abs_of_pos (inv_pos.mpr (hR i))]; exact hi i) y
  have hb : inverseBlock R A z = pack u (fun j => d j + ∑ i, u i * A i j) := rfl
  rw [hb, pack_norm, hz, pack_norm]
  calc
    _ ≤ (1 + 2 * (n:ℝ)^2) * (∑ i, (u i)^2) + 2 * ∑ i, (d i)^2 := by
      linarith only [matrix_squared hA u d]
    _ ≤ (1 + 2 * (n:ℝ)^2) * (D^2 * ∑ i, (x i)^2) + 2 * (D^2 * ∑ i, (y i)^2) :=
      add_le_add (mul_le_mul_of_nonneg_left hx (by positivity))
        (mul_le_mul_of_nonneg_left hy (by norm_num))
    _ ≤ _ := by
      have he : (2 * ((n:ℝ)+1) * D)^2 = (4 * ((n:ℝ)+1)^2) * D^2 := by ring
      rw [he, mul_add, mul_assoc, mul_assoc (4 * ((n:ℝ)+1)^2)]
      apply add_le_add
      · apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith [sq_nonneg (n:ℝ), Nat.cast_nonneg (α := ℝ) n]
      · apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith [sq_nonneg (n:ℝ), Nat.cast_nonneg (α := ℝ) n]

/-- The Gram determinant of the integral inverse images is a positive
integer. The volume comparison therefore charges only one factor W per
prefix column. No bound on the size of the change-of-basis matrix is used. -/
theorem amplification {R : VectorR n} {A : Fin n → Fin n → ℝ} {D W : ℝ}
    (hR : ∀ i, 0 < R i) (hD : 0 < D) (hr : ∀ i, R i ≤ D) (hi : ∀ i, (R i)⁻¹ ≤ D)
    (hA : ∀ i j, |A i j| ≤ 1) (hw : 2 * ((n:ℝ)+1) * D ≤ W)
    {m k : ℕ} {v : Fin k → Blocks n} {u : Fin m → Blocks n}
    (hu : LinearIndependent ℝ (Sum.elim v u))
    (same : Set.range (grid R A) = Set.range (regroup v u)) :
    (∏ i, R i) / volume v ≤ W^(n+k) := by
  have hv : LinearIndependent ℝ v := hu.comp Sum.inl Sum.inl_injective
  have hpos : 0 < W := lt_of_lt_of_le (by positivity) hw
  have hmax : D ≤ W := le_trans (le_mul_of_one_le_left hD.le (by
    have := Nat.cast_nonneg (α := ℝ) n
    linarith)) hw
  have hdet : (∏ i, R i) ≤ W^n := by
    calc
      _ ≤ ∏ _i : Fin n, W :=
        Finset.prod_le_prod₀ (fun i _ => (hR i).le) (fun i _ => (hr i).trans hmax)
      _ = _ := by simp
  have hvol : 1 ≤ W^k * volume v := by
    refine grid_volume hR A hv (prefix_in_grid same) hpos.le ?_
    intro z
    exact (inverse_bound hR hr hi hA z).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hw 2) (sq_nonneg _))
  rw [div_le_iff₀ (basis_pair hv).positive, pow_add, mul_assoc]
  exact hdet.trans (le_mul_of_one_le_right (by positivity) hvol)

end Amplitude

/-! ## Dimension and explicit width parameters -/

section FullRank

variable {m k : ℕ}

/-- The rank of every admissible replacement family is the full
dimension. The inverse block map takes its integer span onto the
integer coordinate grid, which contains every coordinate vector. -/
theorem replacement_rank {R : VectorR n} (hR : ∀ i, 0 < R i)
    {A : Fin n → Fin n → ℝ} {v : Fin k → Blocks n} {u : Fin m → Blocks n}
    (hu : LinearIndependent ℝ (Sum.elim v u))
    (same : Set.range (grid R A) = Set.range (regroup v u)) :
    k + m = 2 * n := by
  let w := inverseBlock R A ∘ Sum.elim v u
  let B := Submodule.span ℝ (Set.range w)
  have hmem : ∀ p : VectorZ n × VectorZ n, pack (coords p.1) (coords p.2) ∈ B := by
    intro p
    have hx : grid R A p ∈ Set.range (regroup v u) := by
      rw [← same]
      exact ⟨p, rfl⟩
    obtain ⟨q, hq⟩ := hx
    rw [← inverse_grid hR A, ← hq]
    simp only [regroup, combine, map_add, map_sum, map_smul]
    apply B.add_mem
    · apply B.sum_mem
      intro i _
      exact B.smul_mem _ (Submodule.subset_span ⟨.inr i, rfl⟩)
    · apply B.sum_mem
      intro i _
      exact B.smul_mem _ (Submodule.subset_span ⟨.inl i, rfl⟩)
  have hfull : ⊤ ≤ B := by
    rw [← (EuclideanSpace.basisFun (Fin n ⊕ Fin n) ℝ).toBasis.span_eq,
      OrthonormalBasis.coe_toBasis]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    let x : VectorZ n := fun i => if Sum.inl i = j then 1 else 0
    let y : VectorZ n := fun i => if Sum.inr i = j then 1 else 0
    have he : EuclideanSpace.single j (1:ℝ) = pack (coords x) (coords y) := by
      apply PiLp.ext
      rintro (i|i) <;> simp [pack, coords, x, y]
    rw [EuclideanSpace.basisFun_apply, he]
    exact hmem (x,y)
  have hli : LinearIndependent ℝ w :=
    hu.map' (inverseBlock R A) (LinearMap.ker_eq_bot.mpr (inverse_injective hR A))
  have heq := Module.finrank_eq_card_basis (Module.Basis.mk hli hfull)
  simp only [Blocks, finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin] at heq
  omega

/-- The widths at the bilinear step are R = S / √2. The parameter L
can be taken to be 2^K for the maximum bisection depth K. -/
theorem width_estimate {S : VectorR n} {B T L : ℝ} (hB : 1 ≤ B)
    (hT : 1 ≤ T) (hL : 1 ≤ L)
    (hS : ∀ i, (8*T*L)⁻¹ ≤ S i ∧ S i ≤ B) :
    let R := fun i => S i / Real.sqrt 2
    let D := 16*T*L*B
    (∀ i, 0 < R i) ∧ 0 < D ∧ (∀ i, R i ≤ D) ∧ (∀ i, (R i)⁻¹ ≤ D) ∧
      2 * ((n:ℝ)+1) * D ≤ 64 * ((n:ℝ)+1) * T * L * B := by
  have hlow : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hupp : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hpos : ∀ i, 0 < S i := fun i => lt_of_lt_of_le (by positivity) (hS i).1
  refine ⟨fun i => div_pos (hpos i) (by positivity), by positivity, ?_, ?_, ?_⟩
  · intro i
    apply (div_le_self (hpos i).le hlow).trans
    apply (hS i).2.trans
    exact le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hT) hL)
  · intro i
    have hr : (S i)⁻¹ ≤ 8*T*L := by
      rw [inv_le_iff_one_le_mul₀ (hpos i)]
      exact (inv_le_iff_one_le_mul₀' (by positivity : 0 < 8*T*L)).mp (hS i).1
    change (S i / Real.sqrt 2)⁻¹ ≤ _
    rw [inv_div, div_eq_mul_inv]
    calc
      _ ≤ 2 * (8*T*L) := mul_le_mul hupp hr (inv_pos.mpr (hpos i)).le (by norm_num)
      _ = 16*T*L := by ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hB
  · calc
      _ = 32 * ((n:ℝ)+1) * T * L * B := by ring
      _ ≤ _ := by gcongr; norm_num

end FullRank

section EndToEnd

open ECIdentity.LatticeBudget

/-- The explicit radius from the bilinear stage, where L denotes 2^K.
The inequalities involving the natural numbers d and w replace ceiling
logarithms. The rank and the bound for the total scalar factor are
derived from the input data, not assumed. The split may be empty or full. -/
theorem manuscript_radius {S R : VectorR n} (hn : 1 ≤ n)
    {B T L : ℝ} (hB : 1 ≤ B) (hT : 1 ≤ T) (hL : 1 ≤ L)
    (hS : ∀ i, (8*T*L)⁻¹ ≤ S i ∧ S i ≤ B)
    (hscale : R = fun i => S i / Real.sqrt 2)
    (a b : VectorR n) (A : Fin n → Fin n → ℝ) (hA : ∀ i j, |A i j| ≤ 1)
    (f g : VectorR n) (c : ℝ)
    {m k : ℕ} {v : Fin k → Blocks n} {u : Fin m → Blocks n}
    (hu : LinearIndependent ℝ (Sum.elim v u))
    (same : Set.range (grid R A) = Set.range (regroup v u))
    (hk : HKZ (lengths (concatenate v u)))
    (hsmall : ∀ x ∈ lengths v, x ≤ 1) (hlarge : StartsAt 1 (lengths (projected v u)))
    {U : ℝ} {d w p : ℕ} (hU : 0 ≤ U) (hd : 8*(2*n) ≤ 2^d)
    (hw : 64 * ((n:ℝ)+1) * T * L * B ≤ 2^w)
    (hr : 4 * ((p+(n+k)*w+(2*n)*d+10 : ℕ) : ℝ) ≤ U^2) :
    let t := fun z : VectorZ m => offset R a g + combine u (coords z)
    let ξ := probe R b f
    let C := wave 0 (c + dot f a) * ((∏ i, R i : ℝ) : ℂ) / (volume v : ℂ)
    ∃ T₀ : Finset (VectorZ m × VectorZ k),
      (∀ j, j ∈ T₀ ↔ finalEnergy v u (offset R a g) ξ j ≤ U^2) ∧
      (T₀.card : ℝ) ≤ (1 + 2*U)^(2*n) * (Real.sqrt (↑(2*n) : ℝ))^(2*n) ∧
      ‖(∑' j, bilinear R a b A f g c j) - C * ∑ j ∈ T₀, cosetImage v t ξ j‖ <
        ((2 : ℝ)^(p+3))⁻¹ := by
  subst R
  obtain ⟨hR, hD, hmax, hmin, hsize⟩ := width_estimate hB hT hL hS
  have hdim := replacement_rank hR hu same
  have hamp := amplification hR hD hmax hmin hA (hsize.trans hw) hu same
  rw [← pow_mul, Nat.mul_comm w (n+k)] at hamp
  have has := finite_poisson hR a b A f g c hu same hk hsmall hlarge hU (by omega)
    (d := d) (p := p) (by rwa [hdim]) hamp (by rwa [hdim])
  simpa only [hdim] using has

end EndToEnd

/-! ## Kernel audit -/

#print axioms norm_wave
#print axioms wave_add
#print axioms wave_real
#print axioms mass_zero
#print axioms mass_add
#print axioms mass_pos
#print axioms source_factor
#print axioms image_factor
#print axioms axis_poisson
#print axioms sum_source
#print axioms sum_axis_mass
#print axioms sum_image_mass
#print axioms axis_bound
#print axioms block_bound
#print axioms move_bound
#print axioms coords_join
#print axioms tail_coords_join
#print axioms tail_add
#print axioms tail_sub
#print axioms dot_step
#print axioms dot_add_smul
#print axioms Bounded.summable
#print axioms Bounded.sum_primal
#print axioms Bounded.sum_dual
#print axioms Bounded.extend_bound
#print axioms Bounded.extendDual_bound
#print axioms head_first
#print axioms tail_first
#print axioms sum_mixed
#print axioms first_axis
#print axioms reciprocal_axis
#print axioms Pair.extend_pair
#print axioms pair_zero
#print axioms combine_head
#print axioms combine_inner
#print axioms combine_sub
#print axioms combine_smul
#print axioms Reciprocal.head_pos
#print axioms project_orth
#print axioms Reciprocal.projected
#print axioms combine_project
#print axioms energy_split
#print axioms Reciprocal.dual_head
#print axioms Reciprocal.energy_dual_split
#print axioms frame_pair
#print axioms family_mass
#print axioms Pair.families
#print axioms diagonal_pair
#print axioms dot_sub_right
#print axioms dot_comm
#print axioms dot_cancel
#print axioms dot_cancel_neg
#print axioms poisson_one
#print axioms gram_reciprocal
#print axioms basis_pair
#print axioms combine_add
#print axioms combine_neg
#print axioms coordinates
#print axioms orth_dual
#print axioms orth_primal
#print axioms tangent_dual
#print axioms normal_add
#print axioms normal_combine
#print axioms shifted_norm
#print axioms lattice_mass
#print axioms projected_independent
#print axioms projected_mass
#print axioms dot_evals
#print axioms dot_reciprocal
#print axioms coset_poisson
#print axioms coord_injective
#print axioms reciprocal_independent
#print axioms projected_injective
#print axioms poisson_two
#print axioms det_eliminate
#print axioms eliminate_mul
#print axioms gram_det_split
#print axioms Reciprocal.volume_sq
#print axioms volume_eq_sqrt_gram
#print axioms regroup_injective
#print axioms reindex
#print axioms pack_inner
#print axioms pack_norm
#print axioms grid_injective
#print axioms offset_grid
#print axioms lattice_coordinates
#print axioms two_steps
#print axioms appends_zero
#print axioms Appends.primal_step
#print axioms Appends.reciprocal_step
#print axioms lengths_size
#print axioms lengths_volume
#print axioms Reciprocal.lengths_positive
#print axioms Reciprocal.triangular
#print axioms Appends.product
#print axioms split_size
#print axioms split_positive
#print axioms coset_chart
#print axioms Reciprocal.independent
#print axioms normal_on_span
#print axioms normal_perpendicular
#print axioms remove_add
#print axioms remove_first
#print axioms normal_project
#print axioms concatenate_map
#print axioms concatenate_project
#print axioms split_lengths
#print axioms chart_truncation
#print axioms partial_truncation
#print axioms split_factor
#print axioms finite_poisson
#print axioms integral_gram_volume
#print axioms first_energy
#print axioms head_energy
#print axioms volume_distortion
#print axioms inverse_injective
#print axioms inverse_grid
#print axioms integral_grid
#print axioms grid_volume
#print axioms prefix_in_grid
#print axioms matrix_squared
#print axioms diagonal_squared
#print axioms inverse_bound
#print axioms amplification
#print axioms replacement_rank
#print axioms width_estimate
#print axioms manuscript_radius

end ECIdentity.Poisson
