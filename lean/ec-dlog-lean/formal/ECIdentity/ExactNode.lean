import ECIdentity.Fourier
import ECIdentity.Joint
import ECIdentity.Branches
import ECIdentity.Flatten

open Finset

/-!
# Good nodes as single integer-valued quadratic phases

Every nonzero base at a good node has a short exponent relative to a
single generator of the auxiliary prime field. Linear combinations of
the exponent polynomials are formed over the rationals. Only their
integer values are used as exponents, including when the period is even.

A node is evaluated from approximations to ordinary complex exponentials
and to quadratic phase sums. The finite linear combination, real-part
rounding and reduction in the prime field are exact. No complexity bound
for obtaining those approximations is asserted here.

`series_prefix` connects the series expression directly to the finite
list of quadratic phase queries. In `series_polynomial` the remaining
geometric hypothesis identifies each cleared branch with this series
expression modulo the first omitted power of the variable.

Checked with Lean 4.30.0-rc2 using
`lean -DwarningAsError=true formal/ECIdentity/ExactNode.lean`.
The 55 public theorem audits below use only the standard axioms
`propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace ECIdentity.ExactNode

noncomputable section

variable {ℓ : ℕ} [Fact ℓ.Prime]
variable {σ β : Type*} [Fintype β]

theorem period_pos (ℓ : ℕ) [Fact ℓ.Prime] : 0 < ℓ - 1 :=
  Nat.sub_pos_of_lt (Fact.out : ℓ.Prime).one_lt

/-- Cyclicity only concerns the multiplicative group of the auxiliary field. -/
theorem generator_exists (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ g : ZMod ℓ, IsPrimitiveRoot g (ℓ - 1) := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (ZMod ℓ)ˣ)
  refine ⟨u, ?_⟩
  rw [IsPrimitiveRoot.iff_orderOf, orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hu,
    Nat.card_units, Nat.card_eq_fintype_card, ZMod.card]

/-- There is exactly one exponent in the indicated half-open interval. -/
theorem short_exponent {g b : ZMod ℓ} (hg : IsPrimitiveRoot g (ℓ - 1)) (hb : b ≠ 0) :
    ∃! i : ℕ, i < ℓ - 1 ∧ b = g ^ i := by
  letI : NeZero (ℓ - 1) := ⟨(period_pos ℓ).ne'⟩
  obtain ⟨i, hi, he⟩ := hg.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hb)
  exact ⟨i, ⟨hi, he.symm⟩, fun j hj => hg.pow_inj hj.1 hi (hj.2.symm.trans he.symm)⟩

omit [Fintype β] in
theorem short_family {g : ZMod ℓ} {b : β → ZMod ℓ}
    (hg : IsPrimitiveRoot g (ℓ - 1)) (hb : ∀ i, b i ≠ 0) :
    ∃ α : β → ℕ, (∀ i, α i < ℓ - 1) ∧ ∀ i, b i = g ^ α i := by
  choose α ha using fun i => (short_exponent hg (hb i)).exists
  exact ⟨α, fun i => (ha i).1, fun i => (ha i).2⟩

def root (ℓ : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((ℓ - 1 : ℕ) : ℂ))

theorem root_primitive (ℓ : ℕ) [Fact ℓ.Prime] : IsPrimitiveRoot (root ℓ) (ℓ - 1) :=
  Complex.isPrimitiveRoot_exp _ (period_pos ℓ).ne'

def combined (α : β → ℕ) (p : β → (σ → ℤ) → ℤ) (z : σ → ℤ) : ℤ :=
  ∑ i, (α i : ℤ) * p i z

theorem combined_quadratic {p : β → (σ → ℤ) → ℤ}
    (hp : ∀ i, Joint.Poly id 2 (p i)) (α : β → ℕ) :
    Joint.Poly id 2 (combined α p) :=
  Joint.Poly.sum (p := fun i z => (α i : ℤ) * p i z) fun i => (hp i).const_mul _

/-- A certificate connects the one polynomial P to all the supplied
exponents. It does not contain any value of a sum over the box. -/
structure Prepared (b : β → ZMod ℓ) (p : β → (σ → ℤ) → ℤ)
    (g : ZMod ℓ) (P : MvPolynomial σ ℚ) : Prop where
  primitive : IsPrimitiveRoot g (ℓ - 1)
  degree : P.totalDegree ≤ 2
  powers : ∃ α : β → ℕ, (∀ i, α i < ℓ - 1) ∧ (∀ i, b i = g ^ α i) ∧
    ∀ z : σ → ℤ, Joint.evalInt z P = (combined α p z : ℚ)

variable {g : ZMod ℓ} {b : β → ZMod ℓ} {p : β → (σ → ℤ) → ℤ} {P : MvPolynomial σ ℚ}

theorem Prepared.integral (h : Prepared b p g P) (z : σ → ℤ) :
    ∃ k : ℤ, Joint.evalInt z P = (k : ℚ) := by
  obtain ⟨α, _, _, he⟩ := h.powers
  exact ⟨combined α p z, he z⟩

theorem prepare_with (hg : IsPrimitiveRoot g (ℓ - 1))
    (hb : ∀ i, b i ≠ 0) (hp : ∀ i, Joint.Poly id 2 (p i)) :
    ∃ P, Prepared b p g P := by
  obtain ⟨α, hα, he⟩ := short_family hg hb
  obtain ⟨P, hdeg, hval, _⟩ := combined_quadratic hp α
  exact ⟨P, hg, hdeg, α, hα, he, hval⟩

theorem prepare (hb : ∀ i, b i ≠ 0) (hp : ∀ i, Joint.Poly id 2 (p i)) :
    ∃ g P, Prepared b p g P := by
  obtain ⟨g, hg⟩ := generator_exists ℓ
  exact ⟨g, prepare_with hg hb hp⟩

/-- One generator works simultaneously for an arbitrary family of good
nodes and boxes. Nothing is required at the other indices. -/
theorem prepare_family {δ : Type*} (good : δ → Prop) (b : δ → β → ZMod ℓ)
    (p : δ → β → (σ → ℤ) → ℤ)
    (hb : ∀ x, good x → ∀ i, b x i ≠ 0)
    (hp : ∀ x, good x → ∀ i, Joint.Poly id 2 (p x i)) :
    ∃ g : ZMod ℓ, IsPrimitiveRoot g (ℓ - 1) ∧
      ∃ P : δ → MvPolynomial σ ℚ, ∀ x, good x → Prepared (b x) (p x) g (P x) := by
  classical
  obtain ⟨g, hg⟩ := generator_exists ℓ
  have hall (x : δ) : ∃ P, good x → Prepared (b x) (p x) g P := by
    by_cases hx : good x
    · obtain ⟨P, h⟩ := prepare_with hg (hb x hx) (hp x hx)
      exact ⟨P, fun _ => h⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose P hP using hall
  exact ⟨g, hg, P, hP⟩

/-- The rational argument is scaled before evaluation of the exponential. -/
def character (x : ℚ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))

def negative (ℓ h j : ℕ) : ℚ := -((h : ℚ) * j / ((ℓ - 1 : ℕ) : ℚ))

theorem negative_eq (ℓ h j : ℕ) :
    character (negative ℓ h j) = ((root ℓ ^ j)⁻¹) ^ h := by
  unfold character negative root
  push_cast
  rw [inv_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_neg]
  congr 1
  ring

def frequency (ℓ h : ℕ) (P : MvPolynomial σ ℚ) : MvPolynomial σ ℚ :=
  MvPolynomial.C ((h : ℚ) / ((ℓ - 1 : ℕ) : ℚ)) * P

theorem frequency_degree (hd : P.totalDegree ≤ 2) (ℓ h : ℕ) :
    (frequency ℓ h P).totalDegree ≤ 2 := by
  unfold frequency
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact hd

theorem frequency_value (P : MvPolynomial σ ℚ) (ℓ h : ℕ) (z : σ → ℤ) :
    Joint.evalInt z (frequency ℓ h P) =
      (h : ℚ) / ((ℓ - 1 : ℕ) : ℚ) * Joint.evalInt z P := by
  rw [frequency, Joint.evalInt, Joint.evalInt, map_mul, MvPolynomial.eval_C]

theorem positive_eq {z : σ → ℤ} {k : ℤ} (he : Joint.evalInt z P = (k : ℚ)) (ℓ h : ℕ) :
    character (Joint.evalInt z (frequency ℓ h P)) = (root ℓ ^ k) ^ h := by
  rw [frequency_value, he, character, root, ← Complex.exp_int_mul, ← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

def quadraticSum (box : Finset (σ → ℤ)) (P : MvPolynomial σ ℚ) : ℂ :=
  ∑ z ∈ box, character (Joint.evalInt z P)

theorem quadraticSum_eq {F : (σ → ℤ) → ℤ}
    (he : ∀ z, Joint.evalInt z P = (F z : ℚ)) (box : Finset (σ → ℤ)) (ℓ h : ℕ) :
    quadraticSum box (frequency ℓ h P) = Fourier.phase (root ℓ) box F h :=
  sum_congr rfl fun z _ => positive_eq (he z) ℓ h

section Accuracy

variable {L D : ℕ} {box : Finset (σ → ℤ)}
variable {W : ℚ → ℂ} {A : MvPolynomial σ ℚ → ℂ}

/-- It suffices to approximate the negative characters at the finitely
many arguments appearing in the first bracket. -/
def RootsAccurate (ℓ L D : ℕ) (W : ℚ → ℂ) : Prop :=
  ∀ h < ℓ - 1, ∀ j < ℓ - 1,
    ‖W (negative ℓ h j) - character (negative ℓ h j)‖ ≤
      1 / 2 ^ (Fourier.precision ℓ L D + 2 * Nat.clog 2 ℓ + 4)

/-- A per-polynomial hypothesis for exactly the frequencies that are used. -/
def PhaseAccurate (ℓ L D : ℕ) (box : Finset (σ → ℤ))
    (A : MvPolynomial σ ℚ → ℂ) (P : MvPolynomial σ ℚ) : Prop :=
  ∀ h < ℓ - 1, ‖A (frequency ℓ h P) - quadraticSum box (frequency ℓ h P)‖ ≤
    Fourier.tolerance ℓ L D

/-- The uniform quadratic approximation hypothesis concerns complex
sums only. It contains no reference to the desired field value. -/
def SumsAccurate (ℓ L D : ℕ) (box : Finset (σ → ℤ)) (A : MvPolynomial σ ℚ → ℂ) : Prop :=
  ∀ Q : MvPolynomial σ ℚ, Q.totalDegree ≤ 2 →
    ‖A Q - quadraticSum box Q‖ ≤ Fourier.tolerance ℓ L D

omit [Fact ℓ.Prime] in
theorem SumsAccurate.specialize (hA : SumsAccurate ℓ L D box A)
    (hd : P.totalDegree ≤ 2) : PhaseAccurate ℓ L D box A P :=
  fun h _ => hA _ (frequency_degree hd ℓ h)

def first (g : ZMod ℓ) (W : ℚ → ℂ) (h : ℕ) : ℂ :=
  ∑ j ∈ range (ℓ - 1), (Fourier.representatives g j : ℂ) * W (negative ℓ h j)

/-- The output depends only on the generator, phase polynomial and
the two arrays of approximations. -/
def observation (g : ZMod ℓ) (P : MvPolynomial σ ℚ)
    (W : ℚ → ℂ) (A : MvPolynomial σ ℚ → ℂ) : ZMod ℓ :=
  round (Fourier.average (ℓ - 1) (first g W) (fun h => A (frequency ℓ h P))).re

theorem first_error (g : ZMod ℓ) (hw : RootsAccurate ℓ L D W) {h : ℕ} (hh : h < ℓ - 1) :
    ‖first g W h - Fourier.weight (ℓ - 1) (root ℓ) (Fourier.representatives g) h‖ ≤
      Fourier.tolerance ℓ L D := by
  unfold first Fourier.tolerance
  apply Fourier.weight_error (h := h) (Nat.sub_le ℓ 1)
  · intro j _
    unfold Fourier.representatives
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (g ^ j).val_lt.le
  · intro j hj
    simpa only [negative_eq] using hw h hh j hj

/-- The signed formula works directly for arbitrary integer exponents.
The polynomial phase has integer values even off the box. -/
theorem Prepared.recover_signed (hc : Prepared b p g P)
    (hs : box.card ≤ (2 * L) ^ D) (hw : RootsAccurate ℓ L D W)
    (hA : PhaseAccurate ℓ L D box A P) :
    observation g P W A = ∑ z ∈ box, ∏ i, b i ^ p i z := by
  obtain ⟨α, _, hb, hval⟩ := hc.powers
  refine Fourier.recover_prime (P := combined α p) (root_primitive ℓ) hc.primitive
    univ b α p (fun i _ => hb i) (fun _ _ => rfl) hs
      (fun _ hh => first_error g hw hh) ?_
  intro h hh
  rw [← quadraticSum_eq hval]
  exact hA h hh

/-- Using natural powers is justified by a separate condition on the box. -/
theorem Prepared.recover (hc : Prepared b p g P)
    (hn : ∀ i, ∀ z ∈ box, 0 ≤ p i z) (hs : box.card ≤ (2 * L) ^ D)
    (hw : RootsAccurate ℓ L D W) (hA : PhaseAccurate ℓ L D box A P) :
    observation g P W A = ∑ z ∈ box, ∏ i, b i ^ (p i z).toNat := by
  rw [hc.recover_signed hs hw hA]
  refine sum_congr rfl fun z hz => prod_congr rfl fun i _ => ?_
  rw [← zpow_natCast, Int.toNat_of_nonneg (hn i z hz)]

/-- Entry point for natural powers, with neither a primitive root nor
a table of short exponents among the inputs. -/
theorem node (hb : ∀ i, b i ≠ 0) (hp : ∀ i, Joint.Poly id 2 (p i))
    (hn : ∀ i, ∀ z ∈ box, 0 ≤ p i z) (hs : box.card ≤ (2 * L) ^ D) :
    ∃ g P, Prepared b p g P ∧
      ∀ W A, RootsAccurate ℓ L D W → PhaseAccurate ℓ L D box A P →
        observation g P W A = ∑ z ∈ box, ∏ i, b i ^ (p i z).toNat := by
  obtain ⟨g, P, hc⟩ := prepare hb hp
  exact ⟨g, P, hc, fun _ _ hw hA => hc.recover hn hs hw hA⟩

/-- Intervals with endpoint difference at most L have at most 2L integer
points if L is positive. The ambient dimension may be zero. -/
theorem interval_card [Fintype σ] {lo hi : σ → ℤ}
    (hL : 0 < L) (hwidth : ∀ i, hi i - lo i ≤ (L : ℤ))
    (hbox : ∀ z ∈ box, ∀ i, lo i ≤ z i ∧ z i ≤ hi i) :
    box.card ≤ (2 * L) ^ Fintype.card σ := by
  classical
  let choices (i : σ) := Icc (lo i) (hi i)
  have hsub : box ⊆ Fintype.piFinset choices :=
    fun z hz => Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr (hbox z hz i)
  apply (card_le_card hsub).trans
  rw [Fintype.card_piFinset]
  calc
    _ ≤ ∏ _i : σ, 2 * L := by
      refine prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i _ => ?_
      unfold choices
      rw [Int.card_Icc, Int.toNat_le]
      have := hwidth i
      omega
    _ = _ := by rw [prod_const, card_univ]

end Accuracy

section Bounds

omit [Fact ℓ.Prime] in
/-- The total nonnegative exponent budget also bounds the combined
integer phase on the box. -/
theorem combined_range {α : β → ℕ} (hα : ∀ i, α i < ℓ - 1)
    {E : ℕ} {z : σ → ℤ} (hn : ∀ i, 0 ≤ p i z)
    (hE : ∑ i, (p i z).toNat ≤ E) :
    0 ≤ combined α p z ∧ combined α p z ≤ ((ℓ - 2 : ℕ) : ℤ) * E := by
  unfold combined
  constructor
  · exact sum_nonneg fun i _ => mul_nonneg (by positivity) (hn i)
  · have hsum : ∑ i, p i z ≤ (E : ℤ) := by
      have h : ((∑ i, (p i z).toNat : ℕ) : ℤ) ≤ E := by exact_mod_cast hE
      simpa only [Nat.cast_sum, Int.toNat_of_nonneg (hn _)] using h
    calc
      _ ≤ ∑ i, ((ℓ - 2 : ℕ) : ℤ) * p i z := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hn i)
        have := hα i
        omega
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hsum (by positivity)

/-- Integer grid witnesses for the two real components. -/
def Grid (n : ℕ) (z : ℂ) : Prop :=
  ∃ a b : ℤ, z.re = (a : ℝ) / 2 ^ n ∧ z.im = (b : ℝ) / 2 ^ n

private theorem grid_real (n : ℕ) (x : ℝ) :
    ∃ a : ℤ, |(a : ℝ) / 2 ^ n - x| ≤ 1 / 2 ^ n := by
  refine ⟨⌊x * 2 ^ n⌋, ?_⟩
  rw [abs_sub_comm, abs_of_nonneg, sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]
  · linarith [Int.lt_floor_add_one (x * 2 ^ n)]
  · rw [sub_nonneg, div_le_iff₀ (by positivity)]
    exact Int.floor_le _

theorem grid_complex (n : ℕ) (z : ℂ) :
    ∃ w : ℂ, Grid (n + 1) w ∧ ‖w - z‖ ≤ 1 / 2 ^ n := by
  obtain ⟨a, ha⟩ := grid_real (n + 1) z.re
  obtain ⟨b, hb⟩ := grid_real (n + 1) z.im
  let w : ℂ := ⟨(a : ℝ) / 2 ^ (n + 1), (b : ℝ) / 2 ^ (n + 1)⟩
  refine ⟨w, ⟨a, b, rfl, rfl⟩, ?_⟩
  apply (Complex.norm_le_abs_re_add_abs_im (w - z)).trans
  apply (add_le_add ha hb).trans
  rw [pow_succ, div_mul_eq_div_div]
  linarith

/-- The approximation predicates have dyadic witnesses. This existence
statement does not estimate the work of computing them. -/
theorem dyadic_witnesses (ℓ L D : ℕ) (box : Finset (σ → ℤ)) :
    ∃ (W : ℚ → ℂ) (A : MvPolynomial σ ℚ → ℂ),
      RootsAccurate ℓ L D W ∧ SumsAccurate ℓ L D box A ∧
      (∀ x, Grid (Fourier.precision ℓ L D + 2 * Nat.clog 2 ℓ + 4 + 1) (W x)) ∧
      (∀ Q, Grid (Fourier.precision ℓ L D + 1) (A Q)) := by
  choose W hW eW using fun x => grid_complex
    (Fourier.precision ℓ L D + 2 * Nat.clog 2 ℓ + 4) (character x)
  choose A hA eA using fun Q => grid_complex (Fourier.precision ℓ L D) (quadraticSum box Q)
  exact ⟨W, A, fun h _ j _ => eW (negative ℓ h j), fun Q _ => eA Q, hW, hA⟩

end Bounds

section Ordinary

open Polynomial
open PowerSeries (trunc)

variable {K E D L : ℕ} {box : Finset (σ → ℤ)}
variable {U : β → PowerSeries (ZMod ℓ)}

def valueAt (K : ℕ) (U : β → PowerSeries (ZMod ℓ)) (x : ZMod ℓ) (i : β) : ZMod ℓ :=
  (trunc (K + 1) (U i)).eval x

def ordinary (K : ℕ) (box : Finset (σ → ℤ)) (U : β → PowerSeries (ZMod ℓ))
    (p : β → (σ → ℤ) → ℤ) : (ZMod ℓ)[X] :=
  ∑ z ∈ box, ∏ i, (trunc (K + 1) (U i)) ^ (p i z).toNat

/-- A nonzero coefficient through order K suffices even for a nonunit
series. For t with zero constant term one may take j = 1. -/
theorem trunc_ne_zero {t : PowerSeries (ZMod ℓ)} {j : ℕ}
    (hj : j ≤ K) (ht : PowerSeries.coeff j t ≠ 0) : trunc (K + 1) t ≠ 0 := by
  intro he
  have h := PowerSeries.coeff_trunc j (K + 1) t
  rw [he, coeff_zero, if_pos (Nat.lt_succ_of_le hj)] at h
  exact ht h.symm

theorem trunc_unit {u : PowerSeries (ZMod ℓ)} (K : ℕ) (hu : IsUnit u) :
    trunc (K + 1) u ≠ 0 := by
  apply trunc_ne_zero (Nat.zero_le K)
  rw [PowerSeries.coeff_zero_eq_constantCoeff]
  exact (PowerSeries.isUnit_iff_constantCoeff.mp hu).ne_zero

/-- Node evaluation occurs after the ordinary polynomial has been formed. -/
theorem ordinary_node {x : ZMod ℓ} (hx : ∀ i, valueAt K U x i ≠ 0)
    (hp : ∀ i, Joint.Poly id 2 (p i)) (hn : ∀ i, ∀ z ∈ box, 0 ≤ p i z)
    (hs : box.card ≤ (2 * L) ^ D) :
    ∃ g P, Prepared (valueAt K U x) p g P ∧
      ∀ W A, RootsAccurate ℓ L D W → PhaseAccurate ℓ L D box A P →
        observation g P W A = (ordinary K box U p).eval x := by
  obtain ⟨g, P, hc, h⟩ := node hx hp hn hs
  refine ⟨g, P, hc, fun W A hw hA => ?_⟩
  rw [h W A hw hA]
  simp only [ordinary, valueAt, eval_finsetSum, eval_prod, eval_pow]

/-- With enough auxiliary field elements the polynomial and all its
retained coefficients are recovered from the approximate arrays alone.
The same g and the same negative characters work at every node. -/
theorem ordinary_interpolation (hu : ∀ i, trunc (K + 1) (U i) ≠ 0)
    (hlarge : K * E + K * Fintype.card β < ℓ)
    (hp : ∀ i, Joint.Poly id 2 (p i)) (hn : ∀ i, ∀ z ∈ box, 0 ≤ p i z)
    (bound : ∀ z ∈ box, ∑ i, (p i z).toNat ≤ E)
    (hs : box.card ≤ (2 * L) ^ D) :
    ∃ (nodes : Finset (ZMod ℓ)) (g : ZMod ℓ) (P : ZMod ℓ → MvPolynomial σ ℚ),
      nodes.card = K * E + 1 ∧ IsPrimitiveRoot g (ℓ - 1) ∧
      (∀ x ∈ nodes, ∀ i, valueAt K U x i ≠ 0) ∧
      (∀ x ∈ nodes, Prepared (valueAt K U x) p g (P x)) ∧
      ∀ W A, RootsAccurate ℓ L D W →
        (∀ x ∈ nodes, PhaseAccurate ℓ L D box A (P x)) →
        let H := Lagrange.interpolate nodes id (fun x => observation g (P x) W A)
        H = ordinary K box U p ∧
        trunc (K + 1) (H : PowerSeries (ZMod ℓ)) =
          trunc (K + 1) (∑ z ∈ box, ∏ i, U i ^ (p i z).toNat) := by
  obtain ⟨nodes, hcard, hg⟩ := Branches.enough_good_nodes K E univ U
    (fun i _ => hu i) (by simpa only [card_univ, ZMod.card] using hlarge)
  have hgood (x : ZMod ℓ) (hx : x ∈ nodes) (i : β) : valueAt K U x i ≠ 0 :=
    hg x hx i (mem_univ _)
  obtain ⟨g, hg', P, hc⟩ := prepare_family (· ∈ nodes) (valueAt K U)
    (fun _ => p) hgood (fun _ _ => hp)
  refine ⟨nodes, g, P, hcard, hg', hgood, hc, ?_⟩
  intro W A hw hA
  dsimp only
  have he (x : ZMod ℓ) (hx : x ∈ nodes) :=
    (hc x hx).recover hn hs hw (hA x hx)
  constructor
  · symm
    refine Lagrange.eq_interpolate_of_eval_eq _ (Set.injOn_id _) ?_ ?_
    · apply lt_of_le_of_lt degree_le_natDegree
      rw [Nat.cast_lt, hcard]
      exact Nat.lt_succ_of_le (Branches.ordinary_degree K E box univ U
        (fun z i => (p i z).toNat) bound)
    · intro x hx
      rw [he x hx]
      simp only [ordinary, valueAt, id_eq, eval_finsetSum, eval_prod, eval_pow]
  · exact Branches.interpolate_then_truncate K E box univ U
      (fun z i => (p i z).toNat) bound nodes (by omega)
      (fun x => observation g (P x) W A) he

end Ordinary

section Family

variable {μ δ : Type*} {K E D L : ℕ}

/-- A single generator and one short exponent for each base and node,
independent of the mode. The phase polynomials do depend on the mode. -/
theorem shared_table (good : δ → Prop) (b : δ → β → ZMod ℓ)
    (p : μ → β → (σ → ℤ) → ℤ)
    (hb : ∀ x, good x → ∀ i, b x i ≠ 0)
    (hp : ∀ s i, Joint.Poly id 2 (p s i)) :
    ∃ (g : ZMod ℓ) (α : δ → β → ℕ) (P : μ → δ → MvPolynomial σ ℚ),
      IsPrimitiveRoot g (ℓ - 1) ∧
      (∀ x, good x → (∀ i, α x i < ℓ - 1) ∧ ∀ i, b x i = g ^ α x i) ∧
      ∀ s x, (P s x).totalDegree ≤ 2 ∧
        ∀ z, Joint.evalInt z (P s x) = (combined (α x) (p s) z : ℚ) := by
  classical
  obtain ⟨g, hg⟩ := generator_exists ℓ
  have hin (x : δ) : ∃ α : β → ℕ,
      good x → (∀ i, α i < ℓ - 1) ∧ ∀ i, b x i = g ^ α i := by
    by_cases hx : good x
    · obtain ⟨α, hα⟩ := short_family hg (hb x hx)
      exact ⟨α, fun _ => hα⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose α hα using hin
  have hall (s : μ) (x : δ) := combined_quadratic (hp s) (α x)
  unfold Joint.Poly at hall
  choose P hdeg hval _ using hall
  exact ⟨g, α, P, hg, hα, fun s x => ⟨hdeg s x, hval s x⟩⟩

/-- Ordinary node interface with the canonical polynomial representatives
of a family of jets. It includes every member of the base family, even
when the original jet was a nonunit. -/
theorem prepared_ordinary {x : ZMod ℓ} {u : β → Flatten.Jet (ZMod ℓ) K}
    {box : Finset (σ → ℤ)} {W : ℚ → ℂ} {A : MvPolynomial σ ℚ → ℂ}
    (hc : Prepared (Flatten.values u x) p g P)
    (hn : ∀ i, ∀ z ∈ box, 0 ≤ p i z) (hs : box.card ≤ (2 * L) ^ D)
    (hw : RootsAccurate ℓ L D W) (hA : PhaseAccurate ℓ L D box A P) :
    observation g P W A = (Flatten.ordinaryPoly box u p).eval x := by
  rw [Flatten.eval_ordinary]
  exact hc.recover hn hs hw hA

variable [Fintype μ]

/-- A table of actual analytic inputs. Evaluation on the integer
lattice is integral everywhere and bounded explicitly on the box. -/
structure PhaseTable (box : μ → Finset (σ → ℤ)) (K E : ℕ)
    (nodes : Finset (ZMod ℓ)) (g : ZMod ℓ) (P : μ → ZMod ℓ → MvPolynomial σ ℚ) : Prop where
  cardinality : nodes.card = K * E + 1
  generator : IsPrimitiveRoot g (ℓ - 1)
  degree : ∀ s x, (P s x).totalDegree ≤ 2
  integral : ∀ s x z, ∃ k : ℤ, Joint.evalInt z (P s x) = (k : ℚ)
  bounded : ∀ s x, x ∈ nodes → ∀ z ∈ box s, ∃ k : ℤ,
    Joint.evalInt z (P s x) = (k : ℚ) ∧ 0 ≤ k ∧ k ≤ ((ℓ - 2 : ℕ) : ℤ) * E

/-- Combining the numerical data uses interpolation over the prime field
and only then reduction to a jet. -/
def assemble (K : ℕ) (nodes : Finset (ZMod ℓ)) (g : ZMod ℓ)
    (P : μ → ZMod ℓ → MvPolynomial σ ℚ)
    (W : ℚ → ℂ) (A : μ → MvPolynomial σ ℚ → ℂ) : Flatten.Jet (ZMod ℓ) K :=
  Uniqueness.cut (ZMod ℓ) K (Flatten.reconstructed nodes
    (fun s x => observation g (P s x) W (A s)))

/-- The table is chosen before any approximation is supplied.
Accuracy at other polynomials and at unused nodes is immaterial. -/
def Achievable (box : μ → Finset (σ → ℤ)) (E : ℕ) (answer : Flatten.Jet (ZMod ℓ) K) : Prop :=
  ∃ (nodes : Finset (ZMod ℓ)) (g : ZMod ℓ) (P : μ → ZMod ℓ → MvPolynomial σ ℚ),
    PhaseTable box K E nodes g P ∧
    ∀ (L D : ℕ), (∀ s, (box s).card ≤ (2 * L) ^ D) →
    ∀ W A, RootsAccurate ℓ L D W →
      (∀ s x, x ∈ nodes → PhaseAccurate ℓ L D (box s) (A s) (P s x)) →
        assemble K nodes g P W A = answer

/-- Discharge all ordinary node requirements of a flattened plan. The
premise provides the algebraic interpolation identity and the nonzero
bases, without asserting any node output for the approximate inputs. -/
theorem of_plan {box : μ → Finset (σ → ℤ)} {answer : Flatten.Jet (ZMod ℓ) K}
    (h : Flatten.Plan β box E answer) : Achievable box E answer := by
  obtain ⟨u, p, nodes, hcard, hgood, hp, hn, hE, _, hjet⟩ := h
  obtain ⟨g, α, P, hg, hα, hP⟩ :=
    shared_table (· ∈ nodes) (Flatten.values u) p hgood hp
  have hc (s : μ) (x : ZMod ℓ) (hx : x ∈ nodes) :
      Prepared (Flatten.values u x) (p s) g (P s x) :=
    ⟨hg, (hP s x).1, α x, (hα x hx).1, (hα x hx).2, (hP s x).2⟩
  refine ⟨nodes, g, P, ⟨hcard, hg, fun s x => (hP s x).1, ?_, ?_⟩, ?_⟩
  · exact fun s x z => ⟨_, (hP s x).2 z⟩
  · intro s x hx z hz
    exact ⟨_, (hP s x).2 z, combined_range (hα x hx).1
      (fun i => hn s i z hz) (hE s z hz)⟩
  · intro L D hsize W A hw hA
    unfold assemble
    apply hjet
    intro s x hx
    exact (hc s x hx).recover (hn s) (hsize s) hw (hA s x hx)

/-- Uniform estimates for quadratic polynomials can be restricted to the
finite table using the certified degree. -/
theorem plan_accuracy {box : μ → Finset (σ → ℤ)} {answer : Flatten.Jet (ZMod ℓ) K}
    (h : Flatten.Plan β box E answer) (hsize : ∀ s, (box s).card ≤ (2 * L) ^ D) :
    ∃ (nodes : Finset (ZMod ℓ)) (g : ZMod ℓ) (P : μ → ZMod ℓ → MvPolynomial σ ℚ),
      PhaseTable box K E nodes g P ∧
      ∀ W A, RootsAccurate ℓ L D W → (∀ s, SumsAccurate ℓ L D (box s) (A s)) →
        assemble K nodes g P W A = answer := by
  obtain ⟨nodes, g, P, ht, hc⟩ := of_plan h
  exact ⟨nodes, g, P, ht, fun W A hw hA => hc L D hsize W A hw
    (fun s x _ => (hA s).specialize (ht.degree s x))⟩

end Family

section FlatBoxes

open Joint

variable {B d h k M N : ℕ} {b' : Fin k → ℕ}

/-- The cardinality estimate for an actual joint box uses the already
proved bound on each axis. It does not assume a cardinality oracle. -/
theorem flat_card (hb : ∀ j, b' j ≤ B) (M h : ℕ) (s : Mode k)
    (u : Digits.Word B d) (l : Fin d) :
    (flatBox M h b' s u l).card ≤ (2 * M + B + 2) ^ (d + h + 3 * k) := by
  rw [flatBox, Fintype.card_piFinset]
  calc
    _ ≤ ∏ _i : Axis d h k, (2 * M + B + 2) :=
      prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i _ => side_bound hb M s u l i
    _ = _ := by rw [prod_const, card_univ, axes_count]

theorem flat_precision (hb : ∀ j, b' j ≤ B) (hh : h ≤ 4 * d - 1) (hk : k ≤ d)
    (M : ℕ) (s : Mode k) (u : Digits.Word B d) (l : Fin d) :
    (flatBox M h b' s u l).card ≤ (2 * (2 * M + B + 2)) ^ (8 * d - 1) := by
  have hdim := dimension_bound hh hk
  rw [axes_count] at hdim
  apply (flat_card hb M h s u l).trans
  exact (Nat.pow_le_pow_left (by omega : 2 * M + B + 2 ≤ 2 * (2 * M + B + 2)) _).trans
    (Nat.pow_le_pow_right (by omega) hdim)

/-- Explicit precision for a digit-box plan. -/
theorem flat_plan {K : ℕ} {answer : Flatten.Jet (ZMod ℓ) K}
    {u : Digits.Word B d} {l : Fin d}
    (hb : ∀ j, b' j ≤ B) (hh : h ≤ 4 * d - 1) (hk : k ≤ d)
    (hp : Flatten.Plan β (fun s => flatBox M h b' s u l) N answer) :
    ∃ (nodes : Finset (ZMod ℓ)) (g : ZMod ℓ) (P : Mode k → ZMod ℓ → MvPolynomial (Axis d h k) ℚ),
      PhaseTable (fun s => flatBox M h b' s u l) K N nodes g P ∧
      ∀ W A, RootsAccurate ℓ (2 * M + B + 2) (8 * d - 1) W →
        (∀ s, SumsAccurate ℓ (2 * M + B + 2) (8 * d - 1) (flatBox M h b' s u l) (A s)) →
          assemble K nodes g P W A = answer :=
  plan_accuracy hp (fun s => flat_precision hb hh hk M s u l)

end FlatBoxes

section Shifted

open Flatten

variable {ρ μ : Type*} [Fintype ρ] {K L D N : ℕ}

/-- At a node the polynomial representing a unit and the polynomial
representing its inverse receive independent exponents. No relation
between their two values at x is used. -/
theorem slot_phase (T : (σ → ℤ) → ℤ) (E : ρ → (σ → ℤ) → ℤ) (J : ρ → ℕ)
    (α : Slot ρ → ℕ) (z : σ → ℤ) :
    combined α (powers T E J) z =
      (α (.inl ()) : ℤ) * T z +
      ((∑ i, (α (.inr (.inl i)) : ℤ) * (E i z + J i)) +
       (∑ i, (α (.inr (.inr i)) : ℤ) * J i)) := by
  simp only [combined, powers, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_unique]

/-- Single-node specialization with one arbitrary jet parameter and
a list of signed unit powers. All signed exponents are shifted before
ordinary evaluation, while the parameter itself is never inverted. -/
theorem shifted_node {box : Finset (σ → ℤ)} (t : Jet (ZMod ℓ) K)
    (u : ρ → (Jet (ZMod ℓ) K)ˣ) {T : (σ → ℤ) → ℤ} {E : ρ → (σ → ℤ) → ℤ}
    (J : ρ → ℕ) (hT : Joint.Poly id 2 T) (hE : ∀ i, Joint.Poly id 2 (E i))
    (hn : ∀ z ∈ box, 0 ≤ T z) (hJ : ∀ i, ∀ z ∈ box, |E i z| ≤ (J i : ℤ))
    (hs : box.card ≤ (2 * L) ^ D) {x : ZMod ℓ} (hx : ∀ i, values (entries t u) x i ≠ 0) :
    ∃ g P, Prepared (values (entries t u) x) (powers T E J) g P ∧
      ∀ W A, RootsAccurate ℓ L D W → PhaseAccurate ℓ L D box A P →
        observation g P W A = (ordinaryPoly box (entries t u) (powers T E J)).eval x := by
  obtain ⟨g, P, hc⟩ := prepare hx (powers_poly J hT hE)
  refine ⟨g, P, hc, fun W A hw hA => prepared_ordinary hc ?_ hs hw hA⟩
  exact fun i z hz => powers_nonneg (hn z hz) (fun j => (abs_le.mp (hJ j z hz)).1) i

variable [Fintype μ]

/-- End-to-end identity for the signed sum with a nonunit parameter t.
A nonzero linear coefficient, the exponent bounds, and the size of the
auxiliary field ensure the needed good nodes exist. -/
theorem signed_recovery (box : μ → Finset (σ → ℤ))
    (t : PowerSeries (ZMod ℓ)) (hK : 1 ≤ K) (ht : PowerSeries.coeff 1 t ≠ 0)
    (u : ρ → (Jet (ZMod ℓ) K)ˣ) (T : μ → (σ → ℤ) → ℤ)
    (E : μ → ρ → (σ → ℤ) → ℤ) (J : ρ → ℕ)
    (hT : ∀ s, Joint.Poly id 2 (T s)) (hE : ∀ s i, Joint.Poly id 2 (E s i))
    (hn : ∀ s z, z ∈ box s → 0 ≤ T s z) (hN : ∀ s z, z ∈ box s → T s z ≤ (N : ℤ))
    (hJ : ∀ s i z, z ∈ box s → |E s i z| ≤ (J i : ℤ))
    (hcard : K * budget N J + K * (1 + 2 * Fintype.card ρ) < ℓ)
    (hs : ∀ s, (box s).card ≤ (2 * L) ^ D) :
    ∃ (nodes : Finset (ZMod ℓ)) (g : ZMod ℓ) (P : μ → ZMod ℓ → MvPolynomial σ ℚ),
      PhaseTable box K (budget N J) nodes g P ∧
      ∀ W A, RootsAccurate ℓ L D W → (∀ s, SumsAccurate ℓ L D (box s) (A s)) →
        assemble K nodes g P W A =
          ∑ s, ∑ z ∈ box s, (Uniqueness.cut (ZMod ℓ) K t) ^ (T s z).toNat *
            ∏ i, Boxes.zp (u i) (E s i z) := by
  have ht' := cut_parameter_ne_zero t hK ht
  have hplan := plan_of_bounds box ht' u T E N J hT hE hn hN hJ
    (by simpa only [ZMod.card] using hcard)
  exact plan_accuracy hplan hs

end Shifted

section Prefix

open Joint

variable {μ : Type*} [Fintype μ] {K E L D B d h k : ℕ}

/-- Only a finite list of quadratic approximations is required, with
the same absolute precision for all choices and all good nodes. -/
def AtPrecision (box : μ → Finset (σ → ℤ)) (E L D : ℕ)
    (answer : Flatten.Jet (ZMod ℓ) K) : Prop :=
  ∃ (nodes : Finset (ZMod ℓ)) (g : ZMod ℓ) (P : μ → ZMod ℓ → MvPolynomial σ ℚ),
    PhaseTable box K E nodes g P ∧
    ∀ W A, RootsAccurate ℓ L D W →
      (∀ s x, x ∈ nodes → PhaseAccurate ℓ L D (box s) (A s) (P s x)) →
        assemble K nodes g P W A = answer

theorem at_precision {box : μ → Finset (σ → ℤ)} {answer : Flatten.Jet (ZMod ℓ) K}
    (hp : Flatten.Plan β box E answer) (hs : ∀ s, (box s).card ≤ (2 * L) ^ D) :
    AtPrecision box E L D answer := by
  obtain ⟨nodes, g, P, ht, hc⟩ := of_plan hp
  exact ⟨nodes, g, P, ht, hc L D hs⟩

theorem prefix_plan {b' : Fin k → ℕ} {u : Digits.Word B d}
    {answer : Flatten.Jet (ZMod ℓ) K}
    (hb : ∀ j, b' j ≤ B) (hh : h ≤ 4 * d - 1) (hk : k ≤ d)
    (hp : Flatten.Plan β
      (fun m : Fin d × Mode k => flatBox K h b' m.2 u m.1) E answer) :
    AtPrecision (fun m : Fin d × Mode k => flatBox K h b' m.2 u m.1)
      E (2 * K + B + 2) (8 * d - 1) answer :=
  at_precision hp (fun m => flat_precision hb hh hk K m.2 u m.1)

omit [Fact ℓ.Prime] in
/-- Cardinality of the list of required quadratic sums if every mode,
node and frequency is queried once. Coincident inputs may be reused. -/
theorem prefix_query_count {nodes : Finset (ZMod ℓ)} (d k : ℕ)
    (hc : nodes.card = K * E + 1) :
    ((univ : Finset (Fin d × Mode k)) ×ˢ nodes ×ˢ range (ℓ - 1)).card =
      d * 4 ^ k * (K * E + 1) * (ℓ - 1) := by
  simp only [card_product, card_univ, card_range, Fintype.card_prod,
    Fintype.card_fin, mode_count, hc, mul_assoc]

end Prefix

section IntegerArithmetic

variable {r s : ℕ} {x y : ℂ}

theorem Grid.add (hx : Grid r x) (hy : Grid r y) : Grid r (x + y) := by
  obtain ⟨a, b, ha, hb⟩ := hx
  obtain ⟨c, d, hc, hd⟩ := hy
  exact ⟨a + c, b + d,
    by rw [Complex.add_re, ha, hc, Int.cast_add, add_div],
    by rw [Complex.add_im, hb, hd, Int.cast_add, add_div]⟩

theorem Grid.mul (hx : Grid r x) (hy : Grid s y) : Grid (r + s) (x * y) := by
  obtain ⟨a, b, ha, hb⟩ := hx
  obtain ⟨c, d, hc, hd⟩ := hy
  refine ⟨a * c - b * d, a * d + b * c, ?_, ?_⟩
  · rw [Complex.mul_re, ha, hb, hc, hd, pow_add]
    push_cast
    ring
  · rw [Complex.mul_im, ha, hb, hc, hd, pow_add]
    push_cast
    ring

theorem Grid.int_mul (a : ℤ) (hx : Grid r x) : Grid r ((a : ℂ) * x) := by
  have h : Grid 0 (a : ℂ) := ⟨a, 0, by simp, by simp⟩
  simpa only [zero_add] using h.mul hx

theorem Grid.sum {ι : Type*} {t : Finset ι} {f : ι → ℂ}
    (h : ∀ i ∈ t, Grid r (f i)) : Grid r (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact ⟨0, 0, by simp, by simp⟩
  | @insert i t hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- Euclidean integer division implements nearest-integer rounding
for a positive denominator, including negative numerators. -/
theorem round_fraction (a : ℤ) {m : ℕ} (hm : 0 < m) :
    round ((a : ℝ) / m) = (2 * a + m) / ((2 * m : ℕ) : ℤ) := by
  have he : (a : ℝ) / m + 1 / 2 =
      ((2 * a + m : ℤ) : ℝ) / ((2 * m : ℕ) : ℝ) := by
    push_cast
    field_simp
  rw [round_eq, he, Int.floor_div_natCast, Int.floor_intCast]

/-- Dyadic inputs give one common positive denominator and leave no
additional floating-point rounding step in the finite average. -/
theorem observation_fraction (g : ZMod ℓ) (P : MvPolynomial σ ℚ)
    {W : ℚ → ℂ} {A : MvPolynomial σ ℚ → ℂ}
    (hw : ∀ h < ℓ - 1, ∀ j < ℓ - 1, Grid r (W (negative ℓ h j)))
    (ha : ∀ h < ℓ - 1, Grid s (A (frequency ℓ h P))) :
    let m := 2 ^ (r + s) * (ℓ - 1)
    ∃ a : ℤ, (Fourier.average (ℓ - 1) (first g W) (fun h => A (frequency ℓ h P))).re =
        (a : ℝ) / m ∧
      observation g P W A = (((2 * a + m) / ((2 * m : ℕ) : ℤ) : ℤ) : ZMod ℓ) := by
  let m := 2 ^ (r + s) * (ℓ - 1)
  have hm : 0 < m := Nat.mul_pos (by positivity) (period_pos ℓ)
  have hfirst (h : ℕ) (hh : h < ℓ - 1) : Grid r (first g W h) :=
    Grid.sum fun j hj => Grid.int_mul _ (hw h hh j (mem_range.mp hj))
  have hnum : Grid (r + s)
      (∑ h ∈ range (ℓ - 1), first g W h * A (frequency ℓ h P)) :=
    Grid.sum fun h hh => (hfirst h (mem_range.mp hh)).mul (ha h (mem_range.mp hh))
  obtain ⟨a, _, he, _⟩ := hnum
  have hr : (Fourier.average (ℓ - 1) (first g W) (fun h => A (frequency ℓ h P))).re =
      (a : ℝ) / m := by
    rw [Fourier.average, Complex.div_natCast_re, he, ← div_mul_eq_div_div]
    unfold m
    push_cast
    rfl
  refine ⟨a, hr, ?_⟩
  rw [observation, hr, round_fraction a hm]

end IntegerArithmetic

section JointPrefix

open Joint
open Digits (Word IntAffine)
open Uniqueness (cut cut_nilpotent)

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {K B d h k a : ℕ} {b' : Fin k → ℕ}
variable {v : Fin h → Word B d → ι → ℤ} {w : Fin k → Word B d → ι → ℤ}
variable {Q : Fin a → Word B d → ℤ}

/-- Use any separately proved uniform shift and total degree bound.
The only conditions on the original parameter series force a nonzero
nilpotent jet. -/
theorem family_prefix {E : ℕ} {J : Tag ι a → ℕ}
    (F : Flatten.Family.{0} K b' v w Q) (hbound : F.Bound J E)
    (hK : 1 ≤ K) (hb : ∀ j, b' j ≤ B) (hh : h ≤ 4 * d - 1) (hk : k ≤ d)
    (hcard : K * E + K * (1 + 2 * Fintype.card (Tag ι a)) < ℓ)
    (t : PowerSeries (ZMod ℓ)) (ht₀ : t.constantCoeff = 0) (ht₁ : PowerSeries.coeff 1 t ≠ 0)
    (A : Bases (Flatten.Jet (ZMod ℓ) K) ι a)
    (hl : A.lam.val = Boxes.jacobi K (cut (ZMod ℓ) K t)) (u : Word B d) :
    AtPrecision (Flatten.prefixBoxes K h b' u) E (2 * K + B + 2) (8 * d - 1)
      (∑ l, Flatten.weighted (cut_nilpotent t ht₀ K) A b' v w Q u l) := by
  have hp := F.prefix_plan hbound (𝕜 := ZMod ℓ)
    (by simpa only [ZMod.card] using hcard)
    (Flatten.cut_parameter_ne_zero t hK ht₁) (cut_nilpotent t ht₀ K) A hl u
  exact prefix_plan hb hh hk hp

/-- Prefix theorem without any node identities or supplied phase
polynomials. A finite exponent budget is chosen from the integer input
before the auxiliary prime, branch, and prefix are specified. -/
theorem joint_prefix (K : ℕ) (hK : 1 ≤ K) (b' : Fin k → ℕ)
    (hb : ∀ j, b' j ≤ B) (hh : h ≤ 4 * d - 1) (hk : k ≤ d)
    (hv : ∀ i r, IntAffine (fun z => v i z r))
    (hw : ∀ j r, IntAffine (fun z => w j z r))
    (hQ : ∀ i, Poly digitsVec 2 (Q i)) :
    ∃ E : ℕ, ∀ (pℓ : ℕ) [Fact pℓ.Prime],
      K * E + K * (1 + 2 * Fintype.card (Tag ι a)) < pℓ →
      ∀ (t : PowerSeries (ZMod pℓ)) (ht₀ : t.constantCoeff = 0),
      PowerSeries.coeff 1 t ≠ 0 →
      ∀ (A : Bases (Flatten.Jet (ZMod pℓ) K) ι a),
      A.lam.val = Boxes.jacobi K (cut (ZMod pℓ) K t) → ∀ u : Word B d,
        AtPrecision (Flatten.prefixBoxes K h b' u) E (2 * K + B + 2) (8 * d - 1)
          (∑ l, Flatten.weighted (cut_nilpotent t ht₀ K) A b' v w Q u l) := by
  obtain ⟨E, hplan⟩ := Flatten.joint_plan.{0} K b' hv hw hQ
  refine ⟨E, ?_⟩
  intro pℓ _ hcard t ht₀ ht₁ A hl u
  have hp := hplan (𝕜 := ZMod pℓ) (by simpa only [ZMod.card] using hcard)
    (Flatten.cut_parameter_ne_zero t hK ht₁) (cut_nilpotent t ht₀ K) A hl u
  exact prefix_plan hb hh hk hp.2

end JointPrefix

section FinitePrecision

variable {μ : Type*} {K E L D : ℕ}
variable {box : μ → Finset (σ → ℤ)}

omit [Fact ℓ.Prime] in
/-- No inversion of a rational polynomial denominator in the auxiliary
field is needed. Every actual argument can be expressed with common
denominator ℓ − 1 and a bounded nonnegative numerator. -/
theorem PhaseTable.argument {nodes : Finset (ZMod ℓ)} {P : μ → ZMod ℓ → MvPolynomial σ ℚ}
    (ht : PhaseTable box K E nodes g P) {x : ZMod ℓ} (hx : x ∈ nodes) {h : ℕ} (hh : h < ℓ - 1)
    (s : μ) {z : σ → ℤ} (hz : z ∈ box s) :
    (frequency ℓ h (P s x)).totalDegree ≤ 2 ∧
      ∃ n : ℕ, n ≤ (ℓ - 2) ^ 2 * E ∧
        Joint.evalInt z (frequency ℓ h (P s x)) = (n : ℚ) / ((ℓ - 1 : ℕ) : ℚ) := by
  obtain ⟨k, he, hk, hbound⟩ := ht.bounded s x hx z hz
  have hb : k.toNat ≤ (ℓ - 2) * E := by
    rw [Int.toNat_le, Nat.cast_mul]
    exact hbound
  refine ⟨frequency_degree (ht.degree s x) _ _, h * k.toNat, ?_, ?_⟩
  · rw [sq, mul_assoc]
    exact Nat.mul_le_mul (by omega) hb
  · have hk' : (k.toNat : ℚ) = (k : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hk]
    rw [frequency_value, he, Nat.cast_mul, hk']
    ring

variable [Fintype μ]

/-- The same dyadic exponential data suffice for all boxes. This gives
witnesses for the numerical hypotheses, without a cost claim. -/
theorem dyadic_plan {answer : Flatten.Jet (ZMod ℓ) K}
    (hp : Flatten.Plan β box E answer) (hs : ∀ s, (box s).card ≤ (2 * L) ^ D) :
    ∃ (nodes : Finset (ZMod ℓ)) (g : ZMod ℓ) (P : μ → ZMod ℓ → MvPolynomial σ ℚ)
      (W : ℚ → ℂ) (A : μ → MvPolynomial σ ℚ → ℂ),
      PhaseTable box K E nodes g P ∧ RootsAccurate ℓ L D W ∧
      (∀ s, SumsAccurate ℓ L D (box s) (A s)) ∧
      (∀ x, Grid (Fourier.precision ℓ L D + 2 * Nat.clog 2 ℓ + 4 + 1) (W x)) ∧
      (∀ s Q, Grid (Fourier.precision ℓ L D + 1) (A s Q)) ∧
      assemble K nodes g P W A = answer := by
  obtain ⟨nodes, g, P, ht, hc⟩ := plan_accuracy hp hs
  choose W hW eW using fun x => grid_complex
    (Fourier.precision ℓ L D + 2 * Nat.clog 2 ℓ + 4) (character x)
  choose A hA eA using fun s Q => grid_complex
    (Fourier.precision ℓ L D) (quadraticSum (box s) Q)
  have hw : RootsAccurate ℓ L D W := fun h _ j _ => eW (negative ℓ h j)
  have ha (s : μ) : SumsAccurate ℓ L D (box s) (A s) := fun Q _ => eA s Q
  exact ⟨nodes, g, P, W, A, ht, hw, ha, hW, hA, hc W A hw ha⟩

end FinitePrecision

/-- Low-degree representatives satisfying the branch-weight identities
exist whenever the two constant coefficients differ by a unit. -/
theorem branch_weights {R ι : Type*} [CommRing R] (K : ℕ)
    (x : ι → Polynomial R) (y : ι → Bool → PowerSeries R)
    (hy : ∀ i, IsUnit ((y i true).constantCoeff - (y i false).constantCoeff)) :
    ∃ w : ι → Bool → Polynomial R,
      (∀ i j, (w i j).natDegree ≤ K) ∧
      ∀ i j, PowerSeries.trunc (K + 1)
          ((w i j : PowerSeries R) * (y i j - y i (!j))) =
        PowerSeries.trunc (K + 1) ((x i : PowerSeries R) - y i (!j)) := by
  let w (i : ι) (j : Bool) := PowerSeries.trunc (K + 1)
    (((x i : PowerSeries R) - y i (!j)) * Ring.inverse (y i j - y i (!j)))
  refine ⟨w, fun i j => Nat.lt_succ_iff.mp (PowerSeries.natDegree_trunc_lt _ _), ?_⟩
  intro i j
  have hd : IsUnit (y i j - y i (!j)) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [map_sub]
    cases j with
    | true => exact hy i
    | false => simpa only [Bool.not_false, neg_sub] using (hy i).neg
  unfold w
  rw [PowerSeries.trunc_trunc_mul, mul_assoc, mul_comm (Ring.inverse _),
    Ring.mul_inverse_cancel _ hd, mul_one]

section BranchRecovery

open Polynomial
open PowerSeries (trunc constantCoeff)
open Uniqueness (cut)

variable {μ ι : Type*} [Fintype μ] [Fintype ι] [DecidableEq ι]
variable {K E L D : ℕ}

/-- After clearing the common factor, a field polynomial follows from
the branch identities in the jet ring. The input identity concerns the
underlying algebraic branch, and has no numerical terms. All observations
are computed after the branch-specific tables have been fixed. -/
theorem polynomial_from_phases
    (F : MvPolynomial ι (ZMod ℓ)[X]) (hF : ∀ i, F.degreeOf i ≤ 1)
    (x : ι → (ZMod ℓ)[X]) (hG : (MvPolynomial.eval x F).natDegree ≤ K)
    (y : ι → Bool → PowerSeries (ZMod ℓ))
    (hy : ∀ i, IsUnit (constantCoeff (y i true) - constantCoeff (y i false)))
    (den : (ι → Bool) → PowerSeries (ZMod ℓ))
    (answer : (ι → Bool) → Flatten.Jet (ZMod ℓ) K)
    (hbranch : ∀ e, cut (ZMod ℓ) K
        (F.eval₂ coeToPowerSeries.ringHom (fun i => y i (e i))) =
      cut (ZMod ℓ) K (den e) * answer e)
    (w : ι → Bool → PowerSeries (ZMod ℓ))
    (hw : ∀ i b, trunc (K + 1) (w i b * (y i b - y i (!b))) =
      trunc (K + 1) ((x i : PowerSeries (ZMod ℓ)) - y i (!b)))
    (box : μ → Finset (σ → ℤ))
    (hbox : ∀ e, AtPrecision box E L D (answer e)) :
    ∃ (nodes : (ι → Bool) → Finset (ZMod ℓ)) (g : (ι → Bool) → ZMod ℓ)
      (P : (ι → Bool) → μ → ZMod ℓ → MvPolynomial σ ℚ),
      (∀ e, PhaseTable box K E (nodes e) (g e) (P e)) ∧
      ∀ W (A : (ι → Bool) → μ → MvPolynomial σ ℚ → ℂ), RootsAccurate ℓ L D W →
        (∀ e s x, x ∈ nodes e → PhaseAccurate ℓ L D (box s) (A e s) (P e s x)) →
        MvPolynomial.eval x F =
          trunc (K + 1) (∑ e : ι → Bool,
            (den e * Flatten.reconstructed (nodes e)
              (fun s z => observation (g e) (P e s z) W (A e s))) *
            ∏ i, w i (e i)) := by
  unfold AtPrecision at hbox
  choose nodes g P htable he using hbox
  refine ⟨nodes, g, P, htable, fun W A hW hA => ?_⟩
  apply Branches.branches_to_polynomial K F hF x hG y hy
    (fun e => den e * Flatten.reconstructed (nodes e)
      (fun s z => observation (g e) (P e s z) W (A e s))) _ w hw
  intro e
  rw [← Flatten.cut_iff_trunc, hbranch e, map_mul]
  exact congrArg (fun z => cut (ZMod ℓ) K (den e) * z) (he e W (A e) hW (hA e)).symm

end BranchRecovery

section SeriesPrefix

open Joint
open Digits (Word IntAffine)
open Uniqueness (cut)
open Polynomial
open PowerSeries (trunc constantCoeff)

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {K B d h k a : ℕ}
variable {v : Fin h → Word B d → ι → ℤ} {w : Fin k → Word B d → ι → ℤ}
variable {Q : Fin a → Word B d → ℤ}

/-- Full formal-series prefix with no supplied node values, primitive
roots, exponent tables or interpolation polynomials. -/
theorem series_prefix (hK : 1 ≤ K) (b' : Fin k → ℕ)
    (hb : ∀ j, b' j ≤ B) (hh : h ≤ 4 * d - 1) (hk : k ≤ d)
    (hv : ∀ i r, IntAffine (fun z => v i z r))
    (hw : ∀ j r, IntAffine (fun z => w j z r))
    (hQ : ∀ i, Poly digitsVec 2 (Q i)) :
    ∃ E : ℕ, ∀ (pℓ : ℕ) [Fact pℓ.Prime],
      K * E + K * (1 + 2 * Fintype.card (Tag ι a)) < pℓ →
      ∀ (t : PowerSeries (ZMod pℓ)), t.constantCoeff = 0 → PowerSeries.coeff 1 t ≠ 0 →
      ∀ (A : Bases (PowerSeries (ZMod pℓ)) ι a) (u : Word B d),
        AtPrecision (Flatten.prefixBoxes K h b' u) E (2 * K + B + 2) (8 * d - 1)
          (cut (ZMod pℓ) K (∑ l, Flatten.weightedSeries t A b' v w Q u l)) := by
  obtain ⟨E, hplan⟩ := Flatten.series_plan.{0} hK b' hv hw hQ
  refine ⟨E, ?_⟩
  intro pℓ _ hcard t ht₀ ht₁ A u
  have hp := hplan (𝕜 := ZMod pℓ) (by simpa only [ZMod.card] using hcard) ht₀ ht₁ A u
  exact prefix_plan hb hh hk hp

/-- End-to-end specialization of the tensor interpolation. The geometric
input is the identity for the full branch in the jet ring after clearing
its denominator. No scalar evaluation of that branch is an input.
The degree hypotheses on F and the substituted polynomial are separate. -/
theorem series_polynomial (hK : 1 ≤ K) (b' : Fin k → ℕ)
    (hb : ∀ j, b' j ≤ B) (hh : h ≤ 4 * d - 1) (hk : k ≤ d)
    (hv : ∀ i r, IntAffine (fun z => v i z r))
    (hw : ∀ j r, IntAffine (fun z => w j z r))
    (hQ : ∀ i, Poly digitsVec 2 (Q i)) :
    ∃ E : ℕ, ∀ (pℓ : ℕ) [Fact pℓ.Prime],
      K * E + K * (1 + 2 * Fintype.card (Tag ι a)) < pℓ →
      ∀ (u : Word B d) (F : MvPolynomial ι (ZMod pℓ)[X]) (x : ι → (ZMod pℓ)[X]),
      (∀ i, F.degreeOf i ≤ 1) → (MvPolynomial.eval x F).natDegree ≤ K →
      ∀ y : ι → Bool → PowerSeries (ZMod pℓ),
      (∀ i, IsUnit (constantCoeff (y i true) - constantCoeff (y i false))) →
      ∀ (t den : (ι → Bool) → PowerSeries (ZMod pℓ))
        (A : (ι → Bool) → Bases (PowerSeries (ZMod pℓ)) ι a),
      (∀ e, constantCoeff (t e) = 0) → (∀ e, PowerSeries.coeff 1 (t e) ≠ 0) →
      (∀ e, cut (ZMod pℓ) K (F.eval₂ coeToPowerSeries.ringHom (fun i => y i (e i))) =
        cut (ZMod pℓ) K (den e * ∑ l, Flatten.weightedSeries (t e) (A e) b' v w Q u l)) →
      ∀ weights : ι → Bool → PowerSeries (ZMod pℓ),
      (∀ i j, trunc (K + 1) (weights i j * (y i j - y i (!j))) =
        trunc (K + 1) ((x i : PowerSeries (ZMod pℓ)) - y i (!j))) →
      ∃ (nodes : (ι → Bool) → Finset (ZMod pℓ)) (g : (ι → Bool) → ZMod pℓ)
        (P : (ι → Bool) → Fin d × Mode k → ZMod pℓ → MvPolynomial (Axis d h k) ℚ),
        (∀ e, PhaseTable (Flatten.prefixBoxes K h b' u) K E (nodes e) (g e) (P e)) ∧
        ∀ W (S : (ι → Bool) → Fin d × Mode k → MvPolynomial (Axis d h k) ℚ → ℂ),
        RootsAccurate pℓ (2 * K + B + 2) (8 * d - 1) W →
        (∀ e m z, z ∈ nodes e →
          PhaseAccurate pℓ (2 * K + B + 2) (8 * d - 1)
            (Flatten.prefixBoxes K h b' u m) (S e m) (P e m z)) →
        MvPolynomial.eval x F =
          trunc (K + 1) (∑ e : ι → Bool,
            (den e * Flatten.reconstructed (nodes e)
              (fun m z => observation (g e) (P e m z) W (S e m))) *
            ∏ i, weights i (e i)) := by
  obtain ⟨E, hp⟩ := series_prefix hK b' hb hh hk hv hw hQ
  refine ⟨E, ?_⟩
  intro pℓ _ hcard u F x hF hG y hy t den A ht₀ ht₁ hbranch weights hweights
  let answer (e : ι → Bool) := cut (ZMod pℓ) K
    (∑ l, Flatten.weightedSeries (t e) (A e) b' v w Q u l)
  refine polynomial_from_phases F hF x hG y hy den answer ?_ weights hweights
    (Flatten.prefixBoxes K h b' u) (fun e => hp pℓ hcard (t e) (ht₀ e) (ht₁ e) (A e) u)
  intro e
  rw [hbranch, map_mul]

end SeriesPrefix

#print axioms period_pos
#print axioms generator_exists
#print axioms short_exponent
#print axioms short_family
#print axioms root_primitive
#print axioms combined_quadratic
#print axioms Prepared.integral
#print axioms prepare_with
#print axioms prepare
#print axioms prepare_family
#print axioms negative_eq
#print axioms frequency_degree
#print axioms frequency_value
#print axioms positive_eq
#print axioms quadraticSum_eq
#print axioms SumsAccurate.specialize
#print axioms first_error
#print axioms Prepared.recover_signed
#print axioms Prepared.recover
#print axioms node
#print axioms interval_card
#print axioms combined_range
#print axioms grid_complex
#print axioms dyadic_witnesses
#print axioms trunc_ne_zero
#print axioms trunc_unit
#print axioms ordinary_node
#print axioms ordinary_interpolation
#print axioms shared_table
#print axioms prepared_ordinary
#print axioms of_plan
#print axioms plan_accuracy
#print axioms flat_card
#print axioms flat_precision
#print axioms flat_plan
#print axioms slot_phase
#print axioms shifted_node
#print axioms signed_recovery
#print axioms at_precision
#print axioms prefix_plan
#print axioms prefix_query_count
#print axioms Grid.add
#print axioms Grid.mul
#print axioms Grid.int_mul
#print axioms Grid.sum
#print axioms round_fraction
#print axioms observation_fraction
#print axioms family_prefix
#print axioms joint_prefix
#print axioms PhaseTable.argument
#print axioms dyadic_plan
#print axioms branch_weights
#print axioms polynomial_from_phases
#print axioms series_prefix
#print axioms series_polynomial

end

end ECIdentity.ExactNode
