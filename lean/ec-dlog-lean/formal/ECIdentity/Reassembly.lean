import ECIdentity.Branches
import ECIdentity.ShortCRT
import ECIdentity.JetSpecialize

/-!
# From the integral multiaffine representative to its exact target value

This module works with integer polynomials before and after specializing
the curve coefficients and point coordinates. Its branch inputs are finite
jets, not values obtained by substituting a nonzero parameter in a quotient
by a nilpotent power. The arithmetic conclusions do not construct a Tate
parametrization or give a cost bound.
-/

noncomputable section

namespace ECIdentity.Reassembly

open Finset Polynomial JetHeight

/-- The sum of absolute values of all integer coefficients. -/
def size (f : ℤ[X]) : ℕ := ∑ j ∈ f.support, (f.coeff j).natAbs

theorem size_extend (p : ℤ[X]) {s : Finset ℕ} (h : p.support ⊆ s) :
    size p = ∑ j ∈ s, (p.coeff j).natAbs := by
  refine sum_subset h fun j _ hj => ?_
  rw [notMem_support_iff.mp hj, Int.natAbs_zero]

theorem coeff_le_size (p : ℤ[X]) (j : ℕ) : (p.coeff j).natAbs ≤ size p := by
  by_cases h : j ∈ p.support
  · exact single_le_sum (f := fun a => (p.coeff a).natAbs) (fun _ _ => Nat.zero_le _) h
  · rw [notMem_support_iff.mp h, Int.natAbs_zero]; exact Nat.zero_le _

theorem size_monomial (j : ℕ) (a : ℤ) : size (monomial j a) = a.natAbs := by
  rw [size_extend _ (support_monomial' j a)]
  simp

theorem size_int (a : ℤ) : size (a : ℤ[X]) = a.natAbs := by
  have h : (a : ℤ[X]) = monomial 0 a := by
    rw [← C_eq_intCast]
    rfl
  rw [h, size_monomial]

theorem size_one : size 1 = 1 := by
  simpa using size_int 1

theorem size_add (p q : ℤ[X]) : size (p+q) ≤ size p + size q := by
  rw [size_extend (p+q) support_add, size_extend p (subset_union_left (s₂ := q.support)),
      size_extend q (subset_union_right (s₁ := p.support)), ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [coeff_add]
  exact Int.natAbs_add_le _ _

theorem size_sum {γ : Type*} (s : Finset γ) (f : γ → ℤ[X]) :
    size (∑ j ∈ s, f j) ≤ ∑ j ∈ s, size (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [size]
  | @insert x s hx ih =>
      rw [sum_insert hx, sum_insert hx]
      exact (size_add _ _).trans (Nat.add_le_add_left ih _)

theorem size_mul (p q : ℤ[X]) : size (p*q) ≤ size p * size q := by
  have e (f : ℤ[X]) :
      f = ∑ j ∈ f.support, monomial j (f.coeff j) := (sum_monomial_eq f).symm
  conv_lhs => rw [e p, e q]
  conv_rhs => unfold size
  rw [sum_mul, sum_mul]
  refine (size_sum _ _).trans (sum_le_sum fun i _ => ?_)
  rw [mul_sum, mul_sum]
  refine (size_sum _ _).trans (sum_le_sum fun j _ => ?_)
  rw [monomial_mul_monomial, size_monomial, Int.natAbs_mul]

theorem size_prod {γ : Type*} (s : Finset γ) (f : γ → ℤ[X]) :
    size (∏ j ∈ s, f j) ≤ ∏ j ∈ s, size (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [size_one]
  | @insert x s hx ih =>
      rw [prod_insert hx, prod_insert hx]
      exact (size_mul _ _).trans (Nat.mul_le_mul_left _ ih)

theorem size_pow (p : ℤ[X]) (n : ℕ) : size (p^n) ≤ (size p)^n := by
  induction n with
  | zero => simp [size_one]
  | succ n ih =>
      rw [pow_succ, pow_succ]
      exact (size_mul _ _).trans (Nat.mul_le_mul_right _ ih)

variable {ι γ ρ : Type*}

/-- Every coordinate has degree weight at least one. -/
theorem sum_le_weight (v : Exps ι) : (∑ i ∈ v.support, v i) ≤ degWeight v := by
  rw [degWeight, Finsupp.weight_apply, Finsupp.sum]
  exact sum_le_sum fun i _ => by simp [degreeWeight, smul_eq_mul, mul_add]

theorem prod_growth {C d : ℕ} (hC : 1 ≤ C) (s : Finset γ) (p : γ → ℕ)
    (u : γ → ℤ[X]) (hu : ∀ i ∈ s, size (u i) ≤ C) (hs : (∑ i ∈ s, p i) ≤ d) :
    size (∏ i ∈ s, (u i)^(p i)) ≤ C^d := by
  apply (size_prod _ _).trans
  calc
    _ ≤ ∏ i ∈ s, C^(p i) := prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i hi =>
      (size_pow _ _).trans (Nat.pow_le_pow_left (hu i hi) _)
    _ = C^(∑ i ∈ s, p i) := prod_pow_eq_pow_sum _ _ _
    _ ≤ C^d := Nat.pow_le_pow_right hC hs

theorem prod_degree {e d : ℕ} (s : Finset γ) (p : γ → ℕ) (u : γ → ℤ[X])
    (hu : ∀ i ∈ s, (u i).natDegree ≤ e) (hs : (∑ i ∈ s, p i) ≤ d) :
    (∏ i ∈ s, (u i)^(p i)).natDegree ≤ d * e := by
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ i ∈ s, p i * e := sum_le_sum fun i hi =>
      natDegree_pow_le_of_le _ (hu i hi)
    _ = (∑ i ∈ s, p i) * e := (sum_mul _ _ _).symm
    _ ≤ d * e := Nat.mul_le_mul_right _ hs

/-- Specialization in one variable. The ordinate variables have already
been reduced in the universal ring, before being assigned their lifts. -/
def subst {A : Type*} [CommRing A] (x : Var ι → A) : Ground ι →+* A :=
  MvPolynomial.eval₂Hom (Int.castRingHom A) x

theorem subst_apply {A : Type*} [CommRing A] (x : Var ι → A) (f : Ground ι) :
    subst x f = ∑ v ∈ f.support,
      ((f.coeff v : ℤ) : A) * ∏ i ∈ v.support, x i ^ (v i) :=
  MvPolynomial.eval₂_eq _ _ _

theorem subst_map {A B : Type*} [CommRing A] [CommRing B] (σ : A →+* B)
    (x : Var ι → A) (f : Ground ι) :
    σ (subst x f) = subst (σ ∘ x) f := by
  simp only [subst_apply, map_sum, map_mul, map_prod, map_pow, map_intCast, Function.comp_apply]

theorem subst_size {C d L : ℕ} (hC : 1 ≤ C)
    {x : Var ι → ℤ[X]} (hx : ∀ i, size (x i) ≤ C)
    {f : Ground ι} (hf : Bound f d L) :
    size (subst x f) ≤ L*C^d := by
  rw [subst_apply]
  apply (size_sum _ _).trans
  calc
    _ ≤ ∑ v ∈ f.support, termMass v (f.coeff v) * C^d := by
      refine sum_le_sum fun v hv => (size_mul _ _).trans ?_
      apply Nat.mul_le_mul
      · rw [size_int, termMass]
        exact Nat.le_mul_of_pos_right _ (by positivity)
      · exact prod_growth hC _ _ _ (fun i _ => hx i) ((sum_le_weight v).trans (hf.deg v hv))
    _ = mass f * C^d := (sum_mul _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hf.size

theorem subst_degree {e d L : ℕ} {x : Var ι → ℤ[X]} (hx : ∀ i, (x i).natDegree ≤ e)
    {f : Ground ι} (hf : Bound f d L) :
    (subst x f).natDegree ≤ d*e := by
  rw [subst_apply]
  apply natDegree_sum_le_of_forall_le
  intro v hv
  apply natDegree_mul_le.trans
  rw [← C_eq_intCast, natDegree_C, zero_add]
  exact prod_degree _ _ _ (fun i _ => hx i) ((sum_le_weight v).trans (hf.deg v hv))

/-- The numerator G, with the fixed denominator cleared on each term
and a separate column for each shifted external exponent. -/
def numerator {A : Type*} [CommRing A] (s : Finset γ) (r : Finset ρ)
    (F : γ → Ground ι) (x : Var ι → A) (b : ρ → A) (p : γ → ρ → ℕ) : A :=
  ∑ z ∈ s, subst x (F z) * ∏ j ∈ r, b j ^ (p z j)

theorem numerator_map {A B : Type*} [CommRing A] [CommRing B] (σ : A →+* B)
    (s : Finset γ) (r : Finset ρ) (F : γ → Ground ι) (x : Var ι → A)
    (b : ρ → A) (p : γ → ρ → ℕ) :
    σ (numerator s r F x b p) = numerator s r F (σ ∘ x) (σ ∘ b) p := by
  simp only [numerator, map_sum, map_mul, map_prod, map_pow, subst_map, Function.comp_apply]

/-- A single bound works on every coordinate, including after reduction
of the ordinates. The quantity L bounds the weighted mass, not its logarithm. -/
theorem numerator_height {s : Finset γ} {r : Finset ρ} {F : γ → Ground ι}
    {x : Var ι → ℤ[X]} {b : ρ → ℤ[X]} {p : γ → ρ → ℕ}
    {C d L e J : ℕ} (hC : 1 ≤ C)
    (hf : ∀ z ∈ s, Bound (F z) d L)
    (hx : ∀ i, (x i).natDegree ≤ e ∧ size (x i) ≤ C)
    (hb : ∀ i ∈ r, (b i).natDegree ≤ e ∧ size (b i) ≤ C)
    (hp : ∀ z ∈ s, (∑ i ∈ r, p z i) ≤ J) :
    (numerator s r F x b p).natDegree ≤ (d+J)*e ∧
    size (numerator s r F x b p) ≤ s.card*L*C^(d+J) := by
  unfold numerator
  constructor
  · rw [add_mul]
    refine natDegree_sum_le_of_forall_le _ _ fun z hz => natDegree_mul_le.trans ?_
    exact Nat.add_le_add (subst_degree (fun i => (hx i).1) (hf z hz))
      (prod_degree _ _ _ (fun i hi => (hb i hi).1) (hp z hz))
  · apply (size_sum _ _).trans
    calc
      _ ≤ ∑ _z ∈ s, (L*C^d)*C^J := sum_le_sum fun z hz =>
        (size_mul _ _).trans (Nat.mul_le_mul
          (subst_size hC (fun i => (hx i).2) (hf z hz))
          (prod_growth hC _ _ _ (fun i hi => (hb i hi).2) (hp z hz)))
      _ = _ := by rw [sum_const, smul_eq_mul, pow_add]; ring

section Branches

open JetSpecialize
variable {A : Type*} [CommRing A]

/-- Only the y-coordinates vary among the 2^s branches. -/
def replaceY (x : Var ι → A) (y : ι → A) : Var ι → A
  | .y i => y i
  | v => x v

omit [CommRing A] in
@[simp] theorem replaceY_y (x : Var ι → A) (y : ι → A) (i : ι) :
    replaceY x y (.y i) = y i := rfl

theorem scalar_fixed (x : Var ι → A) (y : ι → A) (a : scalars ι) :
    subst (replaceY x y) (a : Ground ι) = subst x (a : Ground ι) := by
  rw [subst_apply, subst_apply]
  refine sum_congr rfl fun v hv => congrArg (_ * ·) ?_
  refine prod_congr rfl fun i hi => ?_
  cases i with
  | y j => exact False.elim (Finsupp.mem_support_iff.mp hi (a.property v hv j))
  | _ => rfl

theorem subst_yMon (x : Var ι → A) (I : Finset ι) :
    subst x (yMon I) = ∏ i ∈ I, x (.y i) := by
  rw [yMon_product, map_prod]
  exact prod_congr rfl fun i _ => by simp [genericY, subst]

variable [Fintype ι] [DecidableEq ι]

def factors (x : Var ι → A) (y : ι → Bool → A) (ε : ι → Bool) :=
  ∏ i, (x (.y i) - y i (!(ε i))) * Ring.inverse (y i (ε i) - y i (!(ε i)))

theorem monomial_moment (x : Var ι → A) (y : ι → Bool → A)
    (hy : ∀ i, IsUnit (y i true - y i false)) (I : Finset ι) :
    ∑ ε : ι → Bool, (∏ i ∈ I, y i (ε i)) * factors x y ε =
      ∏ i ∈ I, x (.y i) := by
  let k : ι → ℕ := fun i => if i ∈ I then 1 else 0
  have hk (z : ι → A) : (∏ i, z i ^ k i) = ∏ i ∈ I, z i := by
    rw [← prod_subset (subset_univ I) (f := fun i => z i ^ k i)
      (fun i _ hi => by simp [k, hi])]
    exact prod_congr rfl fun i hi => by simp [k, hi]
  have h := Branches.tensor_moment y (fun i => x (.y i)) hy k
    (fun i => by simp [k]; split <;> simp)
  rw [hk] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun ε _ => ?_
  rw [hk (fun i => y i (ε i))]
  rfl

theorem subst_from_branches (x : Var ι → A) (y : ι → Bool → A)
    (hy : ∀ i, IsUnit (y i true - y i false))
    {f : Ground ι} (hr : Reduced f) :
    subst x f = ∑ ε : ι → Bool,
      subst (replaceY x (fun i => y i (ε i))) f * factors x y ε := by
  let c := (coordinateBasis ι).repr (project ι f)
  have he : assemble (⇑c) = f :=
    reduced_injective (assemble_reduced _) hr (assemble_repr _)
  rw [← he]
  simp only [assemble, map_sum, map_mul, subst_yMon, scalar_fixed,
    replaceY_y, sum_mul, mul_assoc]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun I _ => ?_
  rw [← mul_sum, monomial_moment x y hy]

theorem numerator_from_branches (x : Var ι → A) (y : ι → Bool → A)
    (hy : ∀ i, IsUnit (y i true - y i false))
    (s : Finset γ) (r : Finset ρ) (F : γ → Ground ι) (b : ρ → A) (p : γ → ρ → ℕ)
    (hr : ∀ z ∈ s, Reduced (F z)) :
    numerator s r F x b p = ∑ ε : ι → Bool,
      numerator s r F (replaceY x (fun i => y i (ε i))) b p * factors x y ε := by
  simp only [numerator, sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun z hz => ?_
  rw [subst_from_branches x y hy (hr z hz), sum_mul]
  exact sum_congr rfl fun _ _ => mul_right_comm _ _ _

end Branches

section Jets

open PowerSeries (trunc constantCoeff)

/-- Formal evaluation of the scalar coefficients at one auxiliary prime. -/
def jetMap (ℓ : ℕ) : ℤ[X] →+* PowerSeries (ZMod ℓ) :=
  coeToPowerSeries.ringHom.comp (mapRingHom (Int.castRingHom (ZMod ℓ)))

theorem jetMap_apply (ℓ : ℕ) (p : ℤ[X]) :
    jetMap ℓ p = ((p.map (Int.castRingHom (ZMod ℓ))) : PowerSeries (ZMod ℓ)) := rfl

/-- Only finite-jet specifications are imposed on this output data. -/
structure Data (ι : Type*) (ℓ : ℕ) where
  y : ι → Bool → PowerSeries (ZMod ℓ)
  w : ι → Bool → PowerSeries (ZMod ℓ)
  value : (ι → Bool) → PowerSeries (ZMod ℓ)

variable {ℓ K : ℕ}

def Good (K : ℕ) (s : Finset γ) (r : Finset ρ) (F : γ → Ground ι)
    (x : Var ι → ℤ[X]) (b : ρ → ℤ[X]) (p : γ → ρ → ℕ) (D : Data ι ℓ) : Prop :=
  (∀ i, IsUnit (constantCoeff (D.y i true) - constantCoeff (D.y i false))) ∧
  (∀ i t, trunc (K+1) (D.w i t * (D.y i t - D.y i (!t))) =
    trunc (K+1) (jetMap ℓ (x (.y i)) - D.y i (!t))) ∧
  (∀ ε, trunc (K+1) (D.value ε) = trunc (K+1)
    (numerator s r F (replaceY (jetMap ℓ ∘ x) (fun i => D.y i (ε i))) (jetMap ℓ ∘ b) p))

variable [Fintype ι] [DecidableEq ι]

def join (K : ℕ) (D : Data ι ℓ) : (ZMod ℓ)[X] :=
  trunc (K+1) (∑ ε : ι → Bool, D.value ε * ∏ i, D.w i (ε i))

/-- The degree bound applies to the target after joining all branches.
It need not hold for any individual branch. -/
theorem join_eq {s : Finset γ} {r : Finset ρ} {F : γ → Ground ι}
    {x : Var ι → ℤ[X]} {b : ρ → ℤ[X]} {p : γ → ρ → ℕ} {D : Data ι ℓ}
    (hr : ∀ z ∈ s, Reduced (F z)) (hd : (numerator s r F x b p).natDegree ≤ K)
    (h : Good K s r F x b p D) :
    join K D = (numerator s r F x b p).map (Int.castRingHom (ZMod ℓ)) := by
  obtain ⟨hy,hw,hv⟩ := h
  have hu (i : ι) : IsUnit (D.y i true - D.y i false) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [map_sub]; exact hy i)
  have hs (i : ι) (t : Bool) : IsUnit (constantCoeff (D.y i t - D.y i (!t))) := by
    rw [map_sub]
    cases t with
    | true => exact hy i
    | false => simpa only [neg_sub, Bool.not_false] using (hy i).neg
  have he (ε : ι → Bool) : trunc (K+1) (factors (jetMap ℓ ∘ x) D.y ε) =
      trunc (K+1) (∏ i, D.w i (ε i)) :=
    Branches.trunc_prod_congr _ _ _ _ fun i _ =>
      Branches.weight_jet _ _ _ _ (hs i (ε i)) (hw i (ε i))
  have hd' : ((numerator s r F x b p).map (Int.castRingHom (ZMod ℓ))).natDegree < K+1 :=
    Nat.lt_succ_of_le (natDegree_map_le.trans hd)
  have hm : (numerator s r F x b p).map (Int.castRingHom (ZMod ℓ)) =
      trunc (K+1) (jetMap ℓ (numerator s r F x b p)) :=
    (PowerSeries.trunc_coe_eq_self hd').symm
  rw [hm, numerator_map, numerator_from_branches _ D.y hu _ _ _ _ _ hr, join,
    map_sum, map_sum]
  refine sum_congr rfl fun ε _ => ?_
  rw [← PowerSeries.trunc_trunc_mul_trunc, hv ε, ← he ε, PowerSeries.trunc_trunc_mul_trunc]

end Jets

section CRT

open ShortCRT

theorem modulus_lower {S : Finset ℕ} (h : ∀ i ∈ S, i.Prime) :
    2 ^ S.card ≤ modulus S := by
  rw [← prod_const]
  exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i hi => (h i hi).two_le)

theorem prime_budget {S : Finset ℕ} (h : ∀ i ∈ S, i.Prime)
    {A : ℕ} (hc : A+4 ≤ S.card) {p : ℤ[X]} (hs : size p ≤ 2^A) (j : ℕ) :
    8 * |p.coeff j| ≤ (modulus S : ℤ) := by
  have hnat : 8 * (p.coeff j).natAbs ≤ modulus S := by
    calc
      _ ≤ 2^4 * 2^A := Nat.mul_le_mul (by decide) ((coeff_le_size _ _).trans hs)
      _ = 2^(A+4) := by rw [pow_add, mul_comm]
      _ ≤ 2^S.card := Nat.pow_le_pow_right (by decide) hc
      _ ≤ _ := modulus_lower h
  have hz := Int.ofNat_le.mpr hnat
  simpa [Int.natCast_natAbs] using hz

variable {R : Type*} [CommRing R]

/-- Explicit carry computation of a single coefficient, directly
in the target ring. No element modulo the full product is an input. -/
def readCoeff (R : Type*) [CommRing R] (S : Finset ℕ)
    (P : ∀ ℓ : ℕ, (ZMod ℓ)[X]) (j : ℕ) : R :=
  let u := digit S (fun ℓ => (P ℓ).coeff j)
  (∑ i ∈ S, (u i : R) * ∏ k ∈ S.erase i, (k : R)) -
    (carry S u : R) * ∏ k ∈ S, (k : R)

/-- Reassemble only the target value, without keeping earlier coefficients. -/
def readValue (K : ℕ) (S : Finset ℕ) (P : ∀ ℓ : ℕ, (ZMod ℓ)[X]) (α : R) :=
  ∑ j ∈ range (K+1), readCoeff R S P j * α^j

theorem readValue_eq {K : ℕ} {S : Finset ℕ} (h : ∀ i ∈ S, i.Prime)
    {P : ∀ ℓ : ℕ, (ZMod ℓ)[X]} {p : ℤ[X]}
    (hP : ∀ ℓ ∈ S, P ℓ = p.map (Int.castRingHom (ZMod ℓ)))
    (hs : 8 * size p ≤ modulus S) (hd : p.natDegree ≤ K) (α : R) :
    readValue K S P α = p.eval₂ (Int.castRingHom R) α := by
  rw [readValue, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hd)]
  refine sum_congr rfl fun j _ => congrArg (· * α^j) ?_
  refine recover_in_ring R h (fun ℓ => (P ℓ).coeff j) (p.coeff j) ?_ ?_
  · intro ℓ hℓ
    change (P ℓ).coeff j = _
    rw [hP ℓ hℓ, coeff_map]
    rfl
  · have hz := Int.ofNat_le.mpr ((Nat.mul_le_mul_left 8 (coeff_le_size p j)).trans hs)
    simpa [Int.natCast_natAbs] using hz

variable [Fintype ι] [DecidableEq ι]

/-- One joint recovery result from the reduced universal polynomials.
All hypotheses concern local jets, scalar heights and prime counts. -/
theorem exact_value {s : Finset γ} {r : Finset ρ} {F : γ → Ground ι}
    {x : Var ι → ℤ[X]} {b : ρ → ℤ[X]} {p : γ → ρ → ℕ}
    {C d L e J K A : ℕ} (hC : 1 ≤ C)
    (hf : ∀ z ∈ s, Bound (F z) d L) (hr : ∀ z ∈ s, Reduced (F z))
    (hx : ∀ i, (x i).natDegree ≤ e ∧ size (x i) ≤ C)
    (hb : ∀ i ∈ r, (b i).natDegree ≤ e ∧ size (b i) ≤ C)
    (hp : ∀ z ∈ s, (∑ i ∈ r, p z i) ≤ J)
    (hK : (d+J)*e ≤ K) (hA : s.card*L*C^(d+J) ≤ 2^A)
    {S : Finset ℕ} (hS : ∀ i ∈ S, i.Prime) (hc : A+4 ≤ S.card)
    (D : ∀ ℓ : ℕ, Data ι ℓ) (hD : ∀ ℓ ∈ S, Good K s r F x b p (D ℓ)) (α : R) :
    let φ := eval₂RingHom (Int.castRingHom R) α
    readValue K S (fun ℓ => join K (D ℓ)) α =
      numerator s r F (φ ∘ x) (φ ∘ b) p := by
  intro φ
  obtain ⟨hd,hs⟩ := numerator_height hC hf hx hb hp
  have hd' := hd.trans hK
  have ht : 8 * size (numerator s r F x b p) ≤ modulus S := by
    calc
      _ ≤ 2^4 * 2^A := Nat.mul_le_mul (by decide) (hs.trans hA)
      _ = 2^(A+4) := by rw [pow_add, mul_comm]
      _ ≤ 2^S.card := Nat.pow_le_pow_right (by decide) hc
      _ ≤ _ := modulus_lower hS
  rw [← numerator_map]
  exact readValue_eq hS (fun ℓ hℓ => join_eq hr hd' (hD ℓ hℓ)) ht hd' _

end CRT

section Shift

variable {k : Type*} [Field k]

def shifted (q : γ → ρ → ℤ) (J : ρ → ℕ) (z : γ) (i : ρ) :=
  (q z i + (J i : ℤ)).toNat

theorem shift_sum {s : Finset γ} {r : Finset ρ} {q : γ → ρ → ℤ} {J : ρ → ℕ}
    (hq : ∀ z ∈ s, ∀ i ∈ r, |q z i| ≤ (J i : ℤ))
    (z : γ) (hz : z ∈ s) :
    (∑ i ∈ r, shifted q J z i) ≤ 2 * ∑ i ∈ r, J i := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨_,hu⟩ := abs_le.mp (hq z hz i hi)
  unfold shifted
  omega

theorem unshift {s : Finset γ} {r : Finset ρ} {q : γ → ρ → ℤ} {J : ρ → ℕ}
    (hq : ∀ z ∈ s, ∀ i ∈ r, |q z i| ≤ (J i : ℤ))
    {F : γ → Ground ι} {x : Var ι → k} {b : ρ → k} (hb : ∀ i ∈ r, b i ≠ 0)
    {a : γ → k} {Δ : k} (hΔ : Δ ≠ 0)
    (hf : ∀ z ∈ s, subst x (F z) = Δ * a z) :
    numerator s r F x b (shifted q J) / (Δ * ∏ i ∈ r, b i ^ J i) =
      ∑ z ∈ s, a z * ∏ i ∈ r, b i ^ q z i := by
  have hd : Δ * ∏ i ∈ r, b i ^ J i ≠ 0 :=
    mul_ne_zero hΔ (prod_ne_zero_iff.mpr fun i hi => pow_ne_zero _ (hb i hi))
  rw [div_eq_iff hd, numerator, sum_mul]
  refine sum_congr rfl fun z hz => ?_
  have hp : (∏ i ∈ r, b i ^ shifted q J z i) =
      (∏ i ∈ r, b i ^ q z i) * ∏ i ∈ r, b i ^ J i := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    obtain ⟨hl,_⟩ := abs_le.mp (hq z hz i hi)
    have h0 : 0 ≤ q z i + (J i : ℤ) := by omega
    rw [shifted, ← zpow_natCast, Int.toNat_of_nonneg h0, zpow_add₀ (hb i hi), zpow_natCast]
  rw [hf z hz, hp]
  ring

/-- Restoration of the weighted sum with the original signed exponents.
Here Δ is the evaluated common denominator, which can be a high power
of the coefficient D from the confluent determinant. -/
theorem exact_shifted [Fintype ι] [DecidableEq ι]
    {s : Finset γ} {r : Finset ρ} {F : γ → Ground ι}
    {x : Var ι → ℤ[X]} {b : ρ → ℤ[X]} {q : γ → ρ → ℤ} {J : ρ → ℕ}
    {C d L e K A : ℕ} (hC : 1 ≤ C)
    (hf : ∀ z ∈ s, Bound (F z) d L) (hr : ∀ z ∈ s, Reduced (F z))
    (hx : ∀ i, (x i).natDegree ≤ e ∧ size (x i) ≤ C)
    (hb : ∀ i ∈ r, (b i).natDegree ≤ e ∧ size (b i) ≤ C)
    (hq : ∀ z ∈ s, ∀ i ∈ r, |q z i| ≤ (J i : ℤ))
    (hK : (d+2*∑ i ∈ r, J i)*e ≤ K) (hA : s.card*L*C^(d+2*∑ i ∈ r, J i) ≤ 2^A)
    {S : Finset ℕ} (hS : ∀ i ∈ S, i.Prime) (hc : A+4 ≤ S.card)
    (D : ∀ ℓ : ℕ, Data ι ℓ)
    (hD : ∀ ℓ ∈ S, Good K s r F x b (shifted q J) (D ℓ))
    (α : k) {a : γ → k} {Δ : k} (hΔ : Δ ≠ 0)
    (hg : ∀ i ∈ r, eval₂RingHom (Int.castRingHom k) α (b i) ≠ 0)
    (he : ∀ z ∈ s, subst (eval₂RingHom (Int.castRingHom k) α ∘ x) (F z) = Δ * a z) :
    let g := eval₂RingHom (Int.castRingHom k) α ∘ b
    readValue K S (fun ℓ => join K (D ℓ)) α / (Δ * ∏ i ∈ r, g i ^ J i) =
      ∑ z ∈ s, a z * ∏ i ∈ r, g i ^ q z i := by
  intro g
  rw [exact_value hC hf hr hx hb (shift_sum hq) hK hA hS hc D hD α]
  exact unshift hq hg hΔ he

end Shift

section Family

/-- An explicit power-basis representative for each input element.
The length one case admits α = 1 even when the given linear modulus is T. -/
structure Encoding (k : Type*) [Field k] where
  p : ℕ
  m : ℕ
  hm : 0 < m
  α : k
  hα : α ≠ 0
  digits : k → Fin m → ℕ
  small : ∀ x i, digits x i < p
  represents : ∀ x, (∑ i : Fin m, (digits x i : k) * α^(i.val)) = x

theorem size_X : size X = 1 := by
  simpa [Polynomial.monomial_one_one_eq_X] using (size_monomial 1 1)

namespace Encoding

variable {k : Type*} [Field k]

def poly (M : Encoding k) (x : k) : ℤ[X] :=
  ∑ i : Fin M.m, monomial i.val (M.digits x i : ℤ)

def atRoot (M : Encoding k) : ℤ[X] →+* k := eval₂RingHom (Int.castRingHom k) M.α

theorem atRoot_X (M : Encoding k) : M.atRoot X = M.α := eval₂_X _ _

theorem atRoot_poly (M : Encoding k) (x : k) : M.atRoot (M.poly x) = x := by
  rw [poly, map_sum]
  refine Eq.trans ?_ (M.represents x)
  refine sum_congr rfl fun i _ => ?_
  rw [atRoot, coe_eval₂RingHom, eval₂_monomial]
  simp

theorem poly_degree (M : Encoding k) (x : k) : (M.poly x).natDegree ≤ M.m-1 := by
  unfold poly
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans ?_
  omega

theorem poly_size (M : Encoding k) (x : k) : size (M.poly x) ≤ M.m * M.p := by
  unfold poly
  apply (size_sum _ _).trans
  have h := sum_le_card_nsmul (univ : Finset (Fin M.m))
    (fun i => size (monomial i.val (M.digits x i : ℤ))) M.p
    (fun i _ => by simpa [size_monomial] using (M.small x i).le)
  simpa using h

/-- B_c(x;S). Its constant coefficient can be prescribed independently
of the value at α. -/
def lift (M : Encoding k) (c : ℤ) (x : k) : ℤ[X] :=
  (c : ℤ[X]) + X * M.poly ((x-c)/M.α)

theorem lift_zero (M : Encoding k) (c : ℤ) (x : k) :
    (M.lift c x).coeff 0 = c := by
  rw [lift, coeff_add, coeff_X_mul_zero, add_zero, ← C_eq_intCast]
  simp

theorem lift_value (M : Encoding k) (c : ℤ) (x : k) :
    M.atRoot (M.lift c x) = x := by
  rw [lift, map_add, map_intCast, map_mul, atRoot_X, atRoot_poly,
    mul_div_cancel₀ _ M.hα, add_sub_cancel]

theorem lift_bounds (M : Encoding k) (c : ℤ) (x : k) :
    (M.lift c x).natDegree ≤ M.m ∧ size (M.lift c x) ≤ c.natAbs + M.m*M.p := by
  unfold lift
  constructor
  · refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_mul_le.trans ?_))
    · rw [natDegree_intCast]; exact Nat.zero_le _
    · rw [natDegree_X]
      exact (Nat.add_le_add_left (M.poly_degree _) 1).trans (by have := M.hm; omega)
  · refine (size_add _ _).trans (Nat.add_le_add (size_int _).le ((size_mul _ _).trans ?_))
    rw [size_X, one_mul]
    exact M.poly_size _

/-- S plus a correction divisible by S^2, to prescribe the first
coefficient of the discriminant at the nodal fibre. -/
def sixth (M : Encoding k) (x : k) : ℤ[X] :=
  X + X^2 * M.poly ((x-M.α)/M.α^2)

theorem sixth_start (M : Encoding k) (x : k) :
    (M.sixth x).coeff 0 = 0 ∧ (M.sixth x).coeff 1 = 1 := by
  simp [sixth, coeff_X_pow_mul']

theorem sixth_value (M : Encoding k) (x : k) :
    M.atRoot (M.sixth x) = x := by
  rw [sixth, map_add, map_mul, map_pow, atRoot_X, atRoot_poly,
    mul_div_cancel₀ _ (pow_ne_zero _ M.hα), add_sub_cancel]

theorem sixth_bounds (M : Encoding k) (x : k) :
    (M.sixth x).natDegree ≤ M.m+1 ∧ size (M.sixth x) ≤ 1 + M.m*M.p := by
  unfold sixth
  constructor
  · refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_mul_le.trans ?_))
    · rw [natDegree_X]; omega
    · rw [natDegree_X_pow]
      exact (Nat.add_le_add_left (M.poly_degree _) 2).trans (by have := M.hm; omega)
  · refine (size_add _ _).trans (Nat.add_le_add size_X.le ((size_mul _ _).trans ?_))
    rw [X_pow_eq_monomial, size_monomial, Int.natAbs_one, one_mul]
    exact M.poly_size _

/-- The lift of the common curve parameters, all x-coordinates and the
separate integer representatives used in the linear y-evaluation. -/
def family (M : Encoding k) (c : ι → ℤ) (x : Var ι → k) : Var ι → ℤ[X]
  | .a₁ => M.lift 1 (x .a₁)
  | .a₂ => M.lift 0 (x .a₂)
  | .a₃ => M.lift 0 (x .a₃)
  | .a₄ => M.lift 0 (x .a₄)
  | .a₆ => M.sixth (x .a₆)
  | .x i => M.lift (c i) (x (.x i))
  | .y i => M.poly (x (.y i))

theorem family_value (M : Encoding k) (c : ι → ℤ) (x : Var ι → k) :
    M.atRoot ∘ M.family c x = x := by
  funext i
  cases i <;> simp [family, lift_value, sixth_value, atRoot_poly]

theorem external_value (M : Encoding k) (b : ρ → k) :
    M.atRoot ∘ (fun i => M.lift 1 (b i)) = b := by
  funext i
  exact M.lift_value _ _

theorem family_start (M : Encoding k) (c : ι → ℤ) (x : Var ι → k) :
    let a := M.family c x
    (a .a₁).coeff 0 = 1 ∧ (a .a₂).coeff 0 = 0 ∧ (a .a₃).coeff 0 = 0 ∧
    (a .a₄).coeff 0 = 0 ∧ (a .a₆).coeff 0 = 0 ∧ (a .a₆).coeff 1 = 1 ∧
    (∀ i, (a (.x i)).coeff 0 = c i) := by
  intro a
  exact ⟨M.lift_zero 1 _, M.lift_zero 0 _, M.lift_zero 0 _, M.lift_zero 0 _,
    (M.sixth_start _).1, (M.sixth_start _).2, fun i => M.lift_zero (c i) _⟩

theorem family_bounds (M : Encoding k) {c : ι → ℤ} {C : ℕ}
    (hC : 1 + M.m*M.p ≤ C) (hc : ∀ i, (c i).natAbs + M.m*M.p ≤ C)
    (x : Var ι → k) (i : Var ι) :
    (M.family c x i).natDegree ≤ M.m+1 ∧ size (M.family c x i) ≤ C := by
  have hb (a : ℤ) (b : k) (ha : a.natAbs + M.m*M.p ≤ C) :=
    And.intro ((M.lift_bounds a b).1.trans (Nat.le_succ _)) ((M.lift_bounds a b).2.trans ha)
  have h0 : (0 : ℤ).natAbs + M.m*M.p ≤ C := by simp; omega
  cases i with
  | a₁ => exact hb 1 _ hC
  | a₂ => exact hb 0 _ h0
  | a₃ => exact hb 0 _ h0
  | a₄ => exact hb 0 _ h0
  | a₆ => exact ⟨(M.sixth_bounds _).1, (M.sixth_bounds _).2.trans hC⟩
  | x j => exact hb (c j) _ (hc j)
  | y j => exact ⟨(M.poly_degree _).trans (by omega), (M.poly_size _).trans (by omega)⟩

end Encoding

/-- Numerical bounds of the common-parameter lift. The extra variable-count
term t is retained to match the conservative choice in the paper. -/
def degreeLimit (m d J t : ℕ) := (m+1)*(1+d+2*J+t)

def bitLimit (a N d J t C : ℕ) :=
  a + Nat.clog 2 (1+N) + t + (d+2*J+t)*Nat.clog 2 C + 2

theorem degree_limit (m d J t : ℕ) : (d+2*J)*(m+1) ≤ degreeLimit m d J t := by
  rw [degreeLimit, mul_comm]
  apply Nat.mul_le_mul_left
  omega

theorem bit_limit (a N d J t C : ℕ) :
    N * 2^a * C^(d+2*J) ≤ 2^(bitLimit a N d J t C) := by
  let v := Nat.clog 2 (1+N)
  let w := Nat.clog 2 C
  have hv : N ≤ 2^v :=
    (Nat.le_add_left N 1).trans (Nat.le_pow_clog (by decide : 1 < 2) (1+N))
  have hw : C ≤ 2^w := Nat.le_pow_clog (by decide : 1 < 2) C
  calc
    _ ≤ 2^v * 2^a * (2^w)^(d+2*J) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ hv) (Nat.pow_le_pow_left hw _)
    _ = 2^(v+a+w*(d+2*J)) := by rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      change v+a+w*(d+2*J) ≤ a+v+t+(d+2*J+t)*w+2
      rw [mul_comm w, add_mul (d+2*J) t w]
      omega

end Family

/-- Common lift, multiaffine evaluation, branch addition, coefficient recovery
and the final exact division. In particular, the values assigned to the
y-coordinates at the target need not give points on the nodal fibre. -/
theorem exact_lifted [Fintype ι] [DecidableEq ι] {k : Type*} [Field k]
    (M : Encoding k) {s : Finset γ} {r : Finset ρ} {F : γ → Ground ι}
    (x : Var ι → k) (b : ρ → k) (q : γ → ρ → ℤ) (J : ρ → ℕ) (c : ι → ℤ)
    {C d a : ℕ} (hC : 1 + M.m*M.p ≤ C) (hc : ∀ i, (c i).natAbs + M.m*M.p ≤ C)
    (hf : ∀ z ∈ s, Bound (F z) d (2^a)) (hr : ∀ z ∈ s, Reduced (F z))
    (hq : ∀ z ∈ s, ∀ i ∈ r, |q z i| ≤ (J i : ℤ))
    {S : Finset ℕ} (hS : ∀ i ∈ S, i.Prime)
    (hN : bitLimit a s.card d (∑ i ∈ r, J i) (Fintype.card ι) C + 4 ≤ S.card)
    (D : ∀ ℓ : ℕ, Data ι ℓ)
    (hD : ∀ ℓ ∈ S, Good (degreeLimit M.m d (∑ i ∈ r, J i) (Fintype.card ι))
      s r F (M.family c x) (fun i => M.lift 1 (b i)) (shifted q J) (D ℓ))
    {term : γ → k} {Δ : k} (hΔ : Δ ≠ 0) (hg : ∀ i ∈ r, b i ≠ 0)
    (he : ∀ z ∈ s, subst x (F z) = Δ * term z) :
    let K := degreeLimit M.m d (∑ i ∈ r, J i) (Fintype.card ι)
    readValue K S (fun ℓ => join K (D ℓ)) M.α / (Δ * ∏ i ∈ r, b i ^ J i) =
      ∑ z ∈ s, term z * ∏ i ∈ r, b i ^ q z i := by
  intro K
  have hb (i : ρ) (_ : i ∈ r) :
      (M.lift 1 (b i)).natDegree ≤ M.m+1 ∧ size (M.lift 1 (b i)) ≤ C :=
    ⟨(M.lift_bounds _ _).1.trans (Nat.le_succ _), (M.lift_bounds _ _).2.trans hC⟩
  have H := exact_value (by omega : 1 ≤ C) hf hr (M.family_bounds hC hc x) hb
    (shift_sum hq) (degree_limit M.m d _ (Fintype.card ι))
    (bit_limit a s.card d _ (Fintype.card ι) C) hS hN D hD M.α
  change readValue K S (fun ℓ => join K (D ℓ)) M.α =
    numerator s r F (M.atRoot ∘ M.family c x)
      (M.atRoot ∘ fun i => M.lift 1 (b i)) (shifted q J) at H
  rw [M.family_value, M.external_value] at H
  rw [H]
  exact unshift hq hg hΔ he

end ECIdentity.Reassembly

#print axioms ECIdentity.Reassembly.size_extend
#print axioms ECIdentity.Reassembly.coeff_le_size
#print axioms ECIdentity.Reassembly.size_monomial
#print axioms ECIdentity.Reassembly.size_int
#print axioms ECIdentity.Reassembly.size_one
#print axioms ECIdentity.Reassembly.size_add
#print axioms ECIdentity.Reassembly.size_sum
#print axioms ECIdentity.Reassembly.size_mul
#print axioms ECIdentity.Reassembly.size_prod
#print axioms ECIdentity.Reassembly.size_pow
#print axioms ECIdentity.Reassembly.sum_le_weight
#print axioms ECIdentity.Reassembly.prod_growth
#print axioms ECIdentity.Reassembly.prod_degree
#print axioms ECIdentity.Reassembly.subst_apply
#print axioms ECIdentity.Reassembly.subst_map
#print axioms ECIdentity.Reassembly.subst_size
#print axioms ECIdentity.Reassembly.subst_degree
#print axioms ECIdentity.Reassembly.numerator_map
#print axioms ECIdentity.Reassembly.numerator_height
#print axioms ECIdentity.Reassembly.replaceY_y
#print axioms ECIdentity.Reassembly.scalar_fixed
#print axioms ECIdentity.Reassembly.subst_yMon
#print axioms ECIdentity.Reassembly.monomial_moment
#print axioms ECIdentity.Reassembly.subst_from_branches
#print axioms ECIdentity.Reassembly.numerator_from_branches
#print axioms ECIdentity.Reassembly.jetMap_apply
#print axioms ECIdentity.Reassembly.join_eq
#print axioms ECIdentity.Reassembly.modulus_lower
#print axioms ECIdentity.Reassembly.prime_budget
#print axioms ECIdentity.Reassembly.readValue_eq
#print axioms ECIdentity.Reassembly.exact_value
#print axioms ECIdentity.Reassembly.shift_sum
#print axioms ECIdentity.Reassembly.unshift
#print axioms ECIdentity.Reassembly.exact_shifted
#print axioms ECIdentity.Reassembly.size_X
#print axioms ECIdentity.Reassembly.Encoding.atRoot_X
#print axioms ECIdentity.Reassembly.Encoding.atRoot_poly
#print axioms ECIdentity.Reassembly.Encoding.poly_degree
#print axioms ECIdentity.Reassembly.Encoding.poly_size
#print axioms ECIdentity.Reassembly.Encoding.lift_zero
#print axioms ECIdentity.Reassembly.Encoding.lift_value
#print axioms ECIdentity.Reassembly.Encoding.lift_bounds
#print axioms ECIdentity.Reassembly.Encoding.sixth_start
#print axioms ECIdentity.Reassembly.Encoding.sixth_value
#print axioms ECIdentity.Reassembly.Encoding.sixth_bounds
#print axioms ECIdentity.Reassembly.Encoding.family_value
#print axioms ECIdentity.Reassembly.Encoding.external_value
#print axioms ECIdentity.Reassembly.Encoding.family_start
#print axioms ECIdentity.Reassembly.Encoding.family_bounds
#print axioms ECIdentity.Reassembly.degree_limit
#print axioms ECIdentity.Reassembly.bit_limit
#print axioms ECIdentity.Reassembly.exact_lifted

