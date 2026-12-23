import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import ECIdentity.Witness

/-!
# Regular odd quotients with the actual Weierstrass division polynomials

Use the formal degree of the odd division polynomial, even when its top
coefficient vanishes. The generic net is an input. Its coordinate and
multiplication identities may be stated in a larger ring, for example a
fraction field. The regular quotients live in the original ring and commute
with arbitrary specializations.
-/

noncomputable section

namespace ECIdentity.Division

open Polynomial Finset ECIdentity.Telescope

variable {R S F : Type*} [CommRing R] [CommRing S] [CommRing F]
variable {A : Type*} [AddCommGroup A]

/-- The formal degree for odd indices, independent of the coefficient ring. -/
def formalDegree (b : ℕ) : ℕ := (b ^ 2 - 1) / 2

theorem two_degree_add_one {b : ℕ} (hb : Odd b) :
    2 * formalDegree b + 1 = b ^ 2 := by
  unfold formalDegree
  obtain ⟨k, hk⟩ := (show Odd (b ^ 2) from hb.pow)
  rw [hk, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ two_pos]

theorem odd_degree_le (E : WeierstrassCurve R) {b : ℕ} (hb : Odd b) :
    (E.preΨ' b).natDegree ≤ formalDegree b := by
  simpa only [formalDegree, if_neg (Nat.not_even_iff_odd.mpr hb)] using E.natDegree_preΨ'_le b

theorem odd_top_coeff (E : WeierstrassCurve R) {b : ℕ} (hb : Odd b) :
    (E.preΨ' b).coeff (formalDegree b) = (b : R) := by
  simpa only [formalDegree, if_neg (Nat.not_even_iff_odd.mpr hb)] using E.coeff_preΨ' b

/-- Mathlib uses the positive normalization of the second division polynomial. -/
theorem psi_two (E : WeierstrassCurve R) (x y : R) :
    (E.ψ 2).evalEval x y = 2*y + E.a₁*x + E.a₃ := by
  rw [E.ψ_two, WeierstrassCurve.ψ₂, WeierstrassCurve.Affine.evalEval_polynomialY]

/-- It is the bivariate division polynomial modulo the curve equation
that reduces to the univariate polynomial used below. -/
theorem eval_psi_odd {E : WeierstrassCurve R} {x y : R}
    (heq : E.toAffine.Equation x y) {b : ℕ} (hb : Odd b) :
    (E.ψ b).evalEval x y = (E.preΨ' b).eval x := by
  have h := WeierstrassCurve.Affine.CoordinateRing.mk_ψ E b
  rw [E.Ψ_ofNat, if_neg (Nat.not_even_iff_odd.mpr hb), mul_one] at h
  have heq0 : (E.toAffine.polynomial).evalEval x y = 0 := heq
  have he := congrArg (AdjoinRoot.evalEval (p := E.toAffine.polynomial)
    (x := x) (y := y) heq0) h
  simpa only [WeierstrassCurve.Affine.CoordinateRing.mk, AdjoinRoot.evalEval_mk,
    Polynomial.evalEval_C] using he

/-- The homogeneous form in the numerator and the squared denominator. -/
def form (E : WeierstrassCurve R) (b : ℕ) (X Z : R) : R :=
  homogeneous (E.preΨ' b).coeff (formalDegree b) X Z

theorem map_form (E : WeierstrassCurve R) (b : ℕ) (X Z : R) (σ : R →+* S) :
    σ (form E b X Z) = form (E.map σ) b (σ X) (σ Z) := by
  simp only [form, homogeneous, map_sum, map_mul, map_pow, E.map_preΨ', coeff_map]

/-- This formula includes the case where the characteristic divides b. -/
theorem form_at_infinity (E : WeierstrassCurve R) {b : ℕ} (hb : Odd b) (X : R) :
    form E b X 0 = b * X ^ formalDegree b := by
  have h := map_homogeneous_zero (RingHom.id R) (E.preΨ' b).coeff (formalDegree b)
    X 0 (map_zero _)
  simpa only [form, RingHom.id_apply, odd_top_coeff E hb] using h

/-- Homogeneous evaluation where the affine coordinate is available.
No power of the denominator is inverted. -/
theorem form_finite (E : WeierstrassCurve R) {b : ℕ} (hb : Odd b) (x s : R) :
    form E b (x * s ^ 2) (s ^ 2) = (E.preΨ' b).eval x * s ^ (2 * formalDegree b) := by
  have h1 : form E b x 1 = (E.preΨ' b).eval x := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le (odd_degree_le E hb))]
    simp only [form, homogeneous, one_pow, mul_one]
  rw [mul_comm x, ← h1, mul_comm (form E b x 1)]
  simpa only [form, mul_one] using
    homogeneous_scale (E.preΨ' b).coeff (formalDegree b) s x 1

/-- Cleared x-coordinate and the resulting odd-multiple quotient. -/
def numerator (W : A → R) (e : A) (x : R) (v : A) : R :=
  x * W v ^ 2 - W (v + e) * W (v - e)

def regular (E : WeierstrassCurve R) (W : A → R) (e : A) (x : R) (b : ℕ) (v : A) : R :=
  form E b (numerator W e x v) (W v ^ 2)

theorem map_regular (E : WeierstrassCurve R) (W : A → R) (e : A) (x : R)
    (b : ℕ) (v : A) (σ : R →+* S) :
    σ (regular E W e x b v) = regular (E.map σ) (σ ∘ W) e (σ x) b v := by
  simp only [regular, map_form, numerator, map_sub, map_mul, map_pow, Function.comp_apply]

theorem regular_at_zero (E : WeierstrassCurve R) {W : A → R} (e : A) (x : R)
    {b : ℕ} (hb : Odd b) {v : A} (hv : W v = 0) :
    regular E W e x b v = b * (- (W (v+e) * W (v-e))) ^ formalDegree b := by
  simp only [regular, numerator, hv, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero,
    zero_sub, form_at_infinity E hb]

theorem regular_zero_index (E : WeierstrassCurve R) {W : A → R} {e : A}
    (hw : NetLaw W e) (x : R) {b : ℕ} (hb : Odd b) :
    regular E W e x b 0 = b := by
  rw [regular_at_zero E e x hb hw.zero]
  simp [hw.odd, hw.one]

/-- General position is only used before the specialization to the target
curve. The univariate polynomial is obtained from the genuine bivariate
one by the equation of the generic point. -/
structure Generic (E : WeierstrassCurve R) (W : A → R) (e : A) (x : R)
    (ι : R →+* F) : Prop where
  injective : Function.Injective ι
  law : NetLaw W e
  nonzero : ∀ v, v ≠ 0 → W v ≠ 0
  point : ∀ v, v ≠ 0 → ∃ u y : F,
    (E.map ι).toAffine.Equation u y ∧
    ι (W (v + e)) * ι (W (v - e)) = (ι x - u) * ι (W v) ^ 2 ∧
    ∀ b : ℕ, Odd b →
      ι (W (b • v)) = ((E.map ι).ψ b).evalEval u y * ι (W v) ^ (b ^ 2)

variable {E : WeierstrassCurve R} {W : A → R} {e : A} {x : R} {ι : R →+* F}

theorem Generic.mul_odd (g : Generic E W e x ι) {b : ℕ} (hb : Odd b) (v : A) :
    W (b • v) = W v * regular E W e x b v := by
  by_cases hv : v = 0
  · subst v
    rw [smul_zero, g.law.zero, zero_mul]
  obtain ⟨u, y, hu, hx, hm⟩ := g.point v hv
  have hn : ι (numerator W e x v) = u * ι (W v) ^ 2 := by
    rw [numerator, map_sub, map_mul, map_pow, map_mul, hx]
    ring
  apply g.injective
  rw [hm b hb, eval_psi_odd hu hb, map_mul, regular, map_form, hn,
    map_pow, form_finite _ hb, ← two_degree_add_one hb, pow_succ]
  ring

theorem Generic.composition [IsDomain R] (g : Generic E W e x ι)
    {a b : ℕ} (ha : Odd a) (hb : Odd b) (v : A) :
    regular E W e x (a * b) v =
      regular E W e x a (b • v) * regular E W e x b v := by
  by_cases hv : v = 0
  · subst v
    rw [smul_zero, regular_zero_index E g.law x (ha.mul hb),
      regular_zero_index E g.law x ha, regular_zero_index E g.law x hb, Nat.cast_mul]
  apply mul_left_cancel₀ (g.nonzero v hv)
  rw [← g.mul_odd (ha.mul hb), mul_nsmul', g.mul_odd ha, g.mul_odd hb]
  ring

theorem Generic.specialized_composition [IsDomain R] (g : Generic E W e x ι)
    (σ : R →+* S) {a b : ℕ} (ha : Odd a) (hb : Odd b) (v : A) :
    regular (E.map σ) (σ ∘ W) e (σ x) (a * b) v =
      regular (E.map σ) (σ ∘ W) e (σ x) a (b • v) *
      regular (E.map σ) (σ ∘ W) e (σ x) b v := by
  simpa only [map_mul, map_regular] using congrArg σ (g.composition ha hb v)

/-- Quotient for doubling. Here `u` is the inverse of the value at `e + e`;
it exists in the localized generic ring in the application. -/
def twice (W : A → R) (e : A) (u : R) (v : A) : R :=
  (W (v + (e+e)) * W (v-e) ^ 2 - W (v - (e+e)) * W (v+e) ^ 2) * u

theorem twice_mul (hw : NetLaw W e) {u : R} (hu : W (e+e) * u = 1) (v : A) :
    W (2 • v) = W v * twice W e u v := by
  have h := polarized hw v (v - (e+e))
  rw [show v - (e+e) + e = v - e by abel, sub_add_cancel, sub_sub_cancel,
    show v + (v - (e+e)) + (e+e) = 2 • v by abel] at h
  calc
    _ = (W (e+e) * W (2 • v)) * u := by rw [mul_right_comm, hu, one_mul]
    _ = _ := by rw [← h, twice]; ring

theorem twice_zero_index (hw : NetLaw W e) {u : R} (hu : W (e+e) * u = 1) :
    twice W e u 0 = 2 := by
  rw [twice, zero_add, zero_sub, zero_sub, zero_add, hw.odd, hw.odd, hw.one]
  calc
    _ = 2 * (W (e+e) * u) := by ring
    _ = 2 := by rw [hu, mul_one]

/-- Extend to every index for the `Witness.Data` interface. No even-index
evaluation is required in the sum when every increment is odd. -/
def extended (E : WeierstrassCurve R) (W : A → R) (e : A) (x u : R)
    (b : ℕ) (v : A) : R :=
  if _hb : b = 0 then 0
  else if Odd b then regular E W e x b v
  else twice W e u ((b/2) • v) * extended E W e x u (b/2) v
termination_by b
decreasing_by omega

theorem extended_odd (E : WeierstrassCurve R) (W : A → R) (e : A) (x u : R)
    {b : ℕ} (hb : Odd b) (v : A) : extended E W e x u b v = regular E W e x b v := by
  rw [extended, dif_neg hb.pos.ne', if_pos hb]

theorem Generic.extended_spec (g : Generic E W e x ι)
    {u : R} (hu : W (e+e) * u = 1) (b : ℕ) :
    (∀ v, W (b • v) = W v * extended E W e x u b v) ∧ extended E W e x u b 0 = b := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases hb : b = 0
    · subst b
      constructor
      · intro v
        rw [zero_smul, g.law.zero, extended, dif_pos rfl, mul_zero]
      · rw [extended, dif_pos rfl, Nat.cast_zero]
    by_cases hd : Odd b
    · constructor
      · intro v
        rw [extended_odd E W e x u hd]
        exact g.mul_odd hd v
      · rw [extended_odd E W e x u hd, regular_zero_index E g.law x hd]
    have he : Even b := not_not.mp (fun h => hd (Nat.not_even_iff_odd.mp h))
    have h2 : 2 * (b/2) = b := Nat.mul_div_cancel' (even_iff_two_dvd.mp he)
    obtain ⟨ihm, ihz⟩ := ih (b/2) (by omega)
    constructor
    · intro v
      rw [extended, dif_neg hb, if_neg hd]
      conv_lhs => rw [← h2, mul_nsmul']
      rw [twice_mul g.law hu, ihm]
      ring
    · rw [extended, dif_neg hb, if_neg hd, smul_zero, twice_zero_index g.law hu, ihz,
        ← (by norm_num : ((2 : ℕ) : R) = 2), ← Nat.cast_mul, h2]

theorem Generic.specialized_chain [IsDomain R] (g : Generic E W e x ι)
    (σ : R →+* S) {c B : ℕ} (hc : Odd c) (hB : Odd B) (h : ℕ) (v : A) :
    regular (E.map σ) (σ ∘ W) e (σ x) (c * B ^ h) v =
      regular (E.map σ) (σ ∘ W) e (σ x) c (B ^ h • v) *
        ∏ j ∈ range h, regular (E.map σ) (σ ∘ W) e (σ x) B (B ^ j • v) := by
  have one (v : A) : regular E W e x 1 v = 1 := by
    simp [regular, form, homogeneous, formalDegree]
  have chain : ∀ h : ℕ, regular E W e x (B ^ h) v =
      ∏ j ∈ range h, regular E W e x B (B ^ j • v) := by
    intro k
    induction k with
    | zero => rw [pow_zero, one, range_zero, prod_empty]
    | succ k ih =>
      rw [pow_succ', g.composition hB hB.pow, ih, prod_range_succ, mul_comm]
  have key := g.composition hc (show Odd (B ^ h) from hB.pow) v
  rw [chain] at key
  simpa only [map_mul, map_prod, map_regular] using congrArg σ key

variable {G : Type*} [AddCommGroup G]

/-- A constructor for the witness. No quotient function, coefficient list,
degree, leading coefficient, value at the origin or regularization law is
assumed. Both shift conditions follow from the unit and normalization. -/
def Generic.witness [IsDomain R] [IsDomain S] (g : Generic E W e x ι)
    {u : R} (hu : W (e+e) * u = 1) (σ : R →+* S) (π : A →+ G)
    (a : ℕ → ℕ) (n : ℕ) (ha : a 0 = 0) (hmono : ∀ i < n, a i ≤ a (i+1))
    (hend : Odd (a n)) (hp : (a n : S) ≠ 0)
    (hlocus : ∀ v, σ (W v) = 0 ↔ π v = 0) (hkill : ∀ v, a n • π v = 0) :
    Witness.Data A R S G where
  e := e
  W := W
  K := extended E W e x u
  π := π
  σ := σ
  a := a
  n := n
  d := formalDegree (a n)
  x := x
  c := (E.preΨ' (a n)).coeff
  law := g.law
  generic := g.nonzero
  start := ha
  mono := hmono
  positive := hend.pos
  nonzero_scalar := hp
  mul k := (g.extended_spec hu k).1
  regularZero k := (g.extended_spec hu k).2
  locus := hlocus
  kills := hkill
  shift := (hlocus e).not.mp (by rw [g.law.one, map_one]; exact one_ne_zero)
  shift2 := by
    rw [← map_add]
    apply (hlocus (e+e)).not.mp
    intro hz
    have h := congrArg σ hu
    rw [map_mul, hz, zero_mul, map_one] at h
    exact zero_ne_one h
  regular v := extended_odd E W e x u hend v
  lead := odd_top_coeff E hend

/-- The weights in the support statement use only the specialized
Weierstrass polynomials at the actual, odd increments. -/
theorem Generic.odd_support [IsDomain R] [IsDomain S] (g : Generic E W e x ι)
    {u : R} (hu : W (e+e) * u = 1) (σ : R →+* S) (π : A →+ G)
    (a : ℕ → ℕ) (n : ℕ) (ha : a 0 = 0) (hmono : ∀ i < n, a i ≤ a (i+1))
    (hend : Odd (a n)) (hp : (a n : S) ≠ 0)
    (hlocus : ∀ v, σ (W v) = 0 ↔ π v = 0) (hkill : ∀ v, a n • π v = 0)
    (hodd : ∀ i < n, Odd (a (i+1) - a i)) (v : A) :
    weighted (σ ∘ W) e v a (fun k => regular (E.map σ) (σ ∘ W) e (σ x) k v) n ≠ 0 ↔
      π v = 0 := by
  let L := g.witness hu σ π a n ha hmono hend hp hlocus hkill
  have h : Witness.mass L v =
      weighted (σ ∘ W) e v a (fun k => regular (E.map σ) (σ ∘ W) e (σ x) k v) n := by
    change weighted (σ ∘ W) e v a (fun k => σ (extended E W e x u k v)) n = _
    unfold weighted
    refine sum_congr rfl ?_
    intro i hi
    simp only [extended_odd E W e x u (hodd i (mem_range.mp hi)), map_regular]
  rw [← h]
  exact Witness.mass_ne_zero L v

/-! ## Reduction of the generic multiplication input to three indices -/

/-- This is the unnormalized, three-argument Ward identity in subtraction form. -/
private lemma ward_sub (hw : NetLaw W e) (u w t : A) :
    W (u+w) * W (u-w) * W t ^ 2 =
      W (u+t) * W (u-t) * W w ^ 2 - W (w+t) * W (w-t) * W u ^ 2 := by
  have h := hw.ward u w t
  rw [add_comm t u, ← neg_sub u t, hw.odd, mul_neg, neg_mul, ← sub_eq_add_neg] at h
  exact eq_sub_iff_add_eq.mpr (sub_eq_zero.mp h)

private lemma succ_smul_index (k : ℕ) (v : A) : (k+1) • v = k • v + v := by
  rw [add_nsmul, one_nsmul]

private lemma smul_pred (k : ℕ) (v : A) : (k+1) • v - v = k • v := by
  rw [succ_smul_index, add_sub_cancel_right]

private lemma ward_even (hw : NetLaw W e) (v : A) (m : ℕ) :
    W ((2 * (m+3)) • v) * W (2 • v) * W v ^ 2 =
    W ((m+2) • v) ^ 2 * W ((m+3) • v) * W ((m+5) • v) -
    W ((m+1) • v) * W ((m+3) • v) * W ((m+4) • v) ^ 2 := by
  have h := ward_sub hw ((m+4) • v) ((m+2) • v) v
  rw [← add_nsmul, show m+4+(m+2) = 2*(m+3) by ring,
    show (m+4) • v - (m+2) • v = 2 • v by
      rw [sub_eq_iff_eq_add, ← add_nsmul, show 2+(m+2) = m+4 by ring],
    ← succ_smul_index, ← succ_smul_index, smul_pred (m+3), smul_pred (m+1)] at h
  rw [h]
  ring

private lemma ward_odd (hw : NetLaw W e) (v : A) (m : ℕ) :
    W ((2 * (m+2)+1) • v) * W v ^ 3 =
    W ((m+4) • v) * W ((m+2) • v) ^ 3 -
    W ((m+1) • v) * W ((m+3) • v) ^ 3 := by
  have h := ward_sub hw ((m+3) • v) ((m+2) • v) v
  rw [← add_nsmul, show m+3+(m+2) = 2*(m+2)+1 by ring,
    show (m+3) • v - (m+2) • v = v by
      rw [sub_eq_iff_eq_add, add_comm v, ← succ_smul_index],
    ← succ_smul_index, ← succ_smul_index, smul_pred (m+2), smul_pred (m+1)] at h
  rw [pow_succ' (W v), ← mul_assoc, h]
  ring

/-- Values of the bivariate polynomials before reducing modulo the curve equation. -/
def psi (E : WeierstrassCurve F) (u y : F) (b : ℕ) : F := (E.ψ b).evalEval u y

private lemma psi_even (D : WeierstrassCurve F) (u y : F) (m : ℕ) :
    psi D u y (2*(m+3)) * psi D u y 2 =
    psi D u y (m+2) ^ 2 * psi D u y (m+3) * psi D u y (m+5) -
    psi D u y (m+1) * psi D u y (m+3) * psi D u y (m+4) ^ 2 := by
  unfold psi
  push_cast
  rw [D.ψ_two, ← evalEval_mul, D.ψ_even, show (m:ℤ)+3-1 = m+2 by ring,
    show (m:ℤ)+3+2 = m+5 by ring, show (m:ℤ)+3-2 = m+1 by ring,
    show (m:ℤ)+3+1 = m+4 by ring]
  simp only [evalEval_sub, evalEval_mul, evalEval_pow]

private lemma psi_odd (D : WeierstrassCurve F) (u y : F) (m : ℕ) :
    psi D u y (2*(m+2)+1) =
    psi D u y (m+4) * psi D u y (m+2) ^ 3 -
    psi D u y (m+1) * psi D u y (m+3) ^ 3 := by
  unfold psi
  push_cast
  rw [D.ψ_odd, show (m:ℤ)+2+2 = m+4 by ring, show (m:ℤ)+2-1 = m+1 by ring,
    show (m:ℤ)+2+1 = m+3 by ring]
  simp only [evalEval_sub, evalEval_mul, evalEval_pow]

/-- For a fixed nonzero index, the generic multiplication formula only needs
to be checked at 2, 3 and 4. Neither cancellation uses a specialized value. -/
theorem multiplication_from_small [IsDomain F] (hw : NetLaw W e) (ι : R →+* F)
    (D : WeierstrassCurve F) (v : A) (u y : F) (hv : ι (W v) ≠ 0)
    (h2v : ι (W (2 • v)) ≠ 0)
    (base : ∀ k : ℕ, 2 ≤ k → k ≤ 4 → ι (W (k • v)) = psi D u y k * ι (W v) ^ (k ^ 2))
    (n : ℕ) : ι (W (n • v)) = psi D u y n * ι (W v) ^ (n ^ 2) := by
  induction n using normEDSRec with
  | zero => simp [psi, hw.zero]
  | one => simp [psi]
  | two => exact base 2 (by decide) (by decide)
  | three => exact base 3 (by decide) (by decide)
  | four => exact base 4 (by decide) (by decide)
  | even m h1 h2 h3 h4 h5 =>
    apply mul_right_cancel₀ (mul_ne_zero h2v (pow_ne_zero 2 hv))
    have h := congrArg ι (ward_even hw v m)
    simp only [map_mul, map_pow, map_sub, h1, h2, h3, h4, h5] at h
    rw [← mul_assoc, h, base 2 (by decide) (by decide)]
    calc
      _ = (psi D u y (m+2) ^ 2 * psi D u y (m+3) * psi D u y (m+5) -
           psi D u y (m+1) * psi D u y (m+3) * psi D u y (m+4) ^ 2) *
          ι (W v) ^ ((2*(m+3))^2+6) := by ring
      _ = _ := by rw [← psi_even]; ring
  | odd m h1 h2 h3 h4 =>
    apply mul_right_cancel₀ (pow_ne_zero 3 hv)
    have h := congrArg ι (ward_odd hw v m)
    simp only [map_mul, map_pow, map_sub, h1, h2, h3, h4] at h
    rw [h, psi_odd]
    ring

/-- In a torsion-free index group it suffices to supply three fixed
multiplication identities on each generic point. -/
theorem Generic.of_small [IsDomain F] [IsAddTorsionFree A]
    (hi : Function.Injective ι) (hw : NetLaw W e) (hnz : ∀ v, v ≠ 0 → W v ≠ 0)
    (points : ∀ v, v ≠ 0 → ∃ u y : F,
      (E.map ι).toAffine.Equation u y ∧
      ι (W (v + e)) * ι (W (v - e)) = (ι x - u) * ι (W v) ^ 2 ∧
      ∀ b : ℕ, 2 ≤ b → b ≤ 4 →
        ι (W (b • v)) = psi (E.map ι) u y b * ι (W v) ^ (b ^ 2)) :
    Generic E W e x ι := by
  refine ⟨hi, hw, hnz, ?_⟩
  intro v hv
  obtain ⟨u, y, heq, hx, base⟩ := points v hv
  have hv2 : 2 • v ≠ 0 := (nsmul_eq_zero_iff_right (by decide : 2 ≠ (0:ℕ))).not.mpr hv
  have h1 : ι (W v) ≠ 0 := (map_ne_zero_iff ι hi).mpr (hnz _ hv)
  have h2 : ι (W (2 • v)) ≠ 0 := (map_ne_zero_iff ι hi).mpr (hnz _ hv2)
  exact ⟨u, y, heq, hx, fun k _ =>
    multiplication_from_small hw ι (E.map ι) v u y h1 h2 base k⟩

/-! ## The tangent law suffices for the remaining small indices -/

private lemma psi_two_eq (D : WeierstrassCurve F) (u y : F) :
    psi D u y 2 = 2*y + D.a₁*u + D.a₃ := psi_two D u y

private lemma psi_two_sq {D : WeierstrassCurve F} {u y : F}
    (heq : D.toAffine.Equation u y) :
    psi D u y 2 ^ 2 = D.Ψ₂Sq.eval u := by
  have h := congrArg (evalEval u y) D.ψ₂_sq
  rw [evalEval_pow, evalEval_add, evalEval_C, evalEval_mul,
    show D.toAffine.polynomial.evalEval u y = 0 from heq, mul_zero, add_zero] at h
  rw [psi, Nat.cast_ofNat, D.ψ_two]
  exact h

/-- A polynomial tangent relation, with no division by 2 or by the tangent
denominator. -/
theorem psi_three_tangent {D : WeierstrassCurve F} {u y m : F}
    (heq : D.toAffine.Equation u y)
    (hm : m * psi D u y 2 = 3*u^2 + 2*D.a₂*u + D.a₄ - D.a₁*y) :
    (u - D.toAffine.addX u u m) * psi D u y 2 ^ 2 = psi D u y 3 := by
  calc
    _ = (3*u + D.a₂) * psi D u y 2 ^ 2 - (m * psi D u y 2)^2 -
        D.a₁ * psi D u y 2 * (m * psi D u y 2) := by
      rw [WeierstrassCurve.Affine.addX]
      ring
    _ = _ := by
      rw [hm, psi_two_eq, psi, Nat.cast_ofNat, D.ψ_three, evalEval_C]
      simp only [WeierstrassCurve.Ψ₃, eval_add, eval_mul, eval_pow, eval_X, eval_C,
        eval_ofNat, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈]
      have h := (WeierstrassCurve.Affine.equation_iff u y).mp heq
      linear_combination (12*u + D.a₁^2 + 4*D.a₂) * h

private lemma pre_four (D : WeierstrassCurve F) (u y : F) :
    D.preΨ₄.eval u = (6*u^2 + D.b₂*u + D.b₄) * psi D u y 3 - (D.Ψ₂Sq.eval u)^2 := by
  rw [psi, Nat.cast_ofNat, D.ψ_three, evalEval_C]
  simp only [WeierstrassCurve.preΨ₄, WeierstrassCurve.Ψ₃, WeierstrassCurve.Ψ₂Sq,
    eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
  linear_combination u^2 * D.b_relation

theorem psi_four_tangent {D : WeierstrassCurve F} {u y m : F}
    (heq : D.toAffine.Equation u y)
    (hm : m * psi D u y 2 = 3*u^2 + 2*D.a₂*u + D.a₄ - D.a₁*y) :
    psi D (D.toAffine.addX u u m) (D.toAffine.addY u u y m) 2 * psi D u y 2 ^ 4 =
      psi D u y 4 := by
  have ht : (2*m + D.a₁) * psi D u y 2 = 6*u^2 + D.b₂*u + D.b₄ := by
    rw [psi_two_eq, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    rw [psi_two_eq] at hm
    linear_combination 2 * hm
  have ht2 : psi D (D.toAffine.addX u u m) (D.toAffine.addY u u y m) 2 =
      (2*m + D.a₁) * (u - D.toAffine.addX u u m) - psi D u y 2 := by
    rw [psi_two_eq, psi_two_eq, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    ring
  have hf : psi D u y 4 = D.preΨ₄.eval u * psi D u y 2 := by
    simp only [psi, Nat.cast_ofNat, D.ψ_four, D.ψ_two, evalEval_mul, evalEval_C]
  rw [ht2, hf, pre_four, ← ht, ← psi_three_tangent heq hm, ← psi_two_sq heq]
  ring

/-- Optional coordinate input. Here X,Y are the generic affine coordinates
of each nonzero index. Their values at index zero are never queried. This
input assumes the two-point x-identity, the tangent law and the normalized
doubling identity. It does not assume Ward or any higher multiplication law. -/
structure Coordinates (E : WeierstrassCurve R) (W : A → R) (e : A) (x : R)
    (ι : R →+* F) (X Y : A → F) : Prop where
  injective : Function.Injective ι
  zero : W 0 = 0
  odd : ∀ v, W (-v) = - W v
  one : W e = 1
  nonzero : ∀ v, v ≠ 0 → W v ≠ 0
  base : X e = ι x
  equation : ∀ v, v ≠ 0 → (E.map ι).toAffine.Equation (X v) (Y v)
  polar : ∀ v w, v ≠ 0 → w ≠ 0 →
    ι (W (v+w)) * ι (W (v-w)) =
      (X w - X v) * ι (W v)^2 * ι (W w)^2
  twice : ∀ v, v ≠ 0 →
    ι (W (2 • v)) = (2*Y v + (E.map ι).a₁ * X v + (E.map ι).a₃) * ι (W v)^4
  tangent : ∀ v, v ≠ 0 → ∃ m : F,
    m * (2*Y v + (E.map ι).a₁ * X v + (E.map ι).a₃) =
      3*(X v)^2 + 2*(E.map ι).a₂*X v + (E.map ι).a₄ - (E.map ι).a₁*Y v ∧
    X (2 • v) = (E.map ι).toAffine.addX (X v) (X v) m ∧
    Y (2 • v) = (E.map ι).toAffine.addY (X v) (X v) (Y v) m

variable {X Y : A → F}

/-- Ward follows from cancellation of the three generic x-differences,
also when one index is zero. -/
theorem Coordinates.law (h : Coordinates E W e x ι X Y) : NetLaw W e := by
  refine ⟨h.zero, h.odd, h.one, ?_⟩
  intro a b c
  by_cases ha : a = 0
  · subst a
    simp only [zero_add, add_zero, sub_zero, zero_sub, h.zero, h.odd]
    ring
  by_cases hb : b = 0
  · subst b
    simp only [zero_add, add_zero, sub_zero, zero_sub, h.zero, h.odd]
    ring
  by_cases hc : c = 0
  · subst c
    simp only [zero_add, add_zero, sub_zero, zero_sub, h.zero, h.odd]
    ring
  apply h.injective
  simp only [map_add, map_mul, map_pow, map_zero, h.polar a b ha hb,
    h.polar b c hb hc, h.polar c a hc ha]
  ring

/-- From generic x-coordinates and doubling to the hypothesis of
`Generic.witness`. The target after specialization need not be torsion-free. -/
theorem Coordinates.toGeneric [IsDomain F] [IsAddTorsionFree A]
    (h : Coordinates E W e x ι X Y) : Generic E W e x ι := by
  apply Generic.of_small h.injective h.law h.nonzero
  intro v hv
  have he : e ≠ 0 := by
    intro he
    have h' := congrArg ι h.one
    rw [he, h.zero, map_zero, map_one] at h'
    exact zero_ne_one h'
  have hv2 : 2 • v ≠ 0 := (nsmul_eq_zero_iff_right (by decide : 2 ≠ (0:ℕ))).not.mpr hv
  have hcoord := h.polar v e hv he
  rw [h.base, h.one, map_one, one_pow, mul_one] at hcoord
  refine ⟨X v, Y v, h.equation v hv, hcoord, ?_⟩
  obtain ⟨m, hm, hX, hY⟩ := h.tangent v hv
  rw [← psi_two_eq] at hm
  have hd := h.twice v hv
  rw [← psi_two_eq] at hd
  intro b hb hb'
  rcases (show b = 2 ∨ b = 3 ∨ b = 4 by omega) with rfl | rfl | rfl
  · exact hd
  · have hp := h.polar (2 • v) v hv2 hv
    rw [show 2 • v + v = 3 • v by abel, show 2 • v - v = v by abel] at hp
    apply mul_right_cancel₀ ((map_ne_zero_iff ι h.injective).mpr (h.nonzero v hv))
    rw [hp, hd, hX, ← psi_three_tangent (h.equation v hv) hm]
    ring
  · have hh := h.twice (2 • v) hv2
    rw [show 2 • (2 • v) = 4 • v by abel, ← psi_two_eq, hX, hY, hd] at hh
    rw [hh, ← psi_four_tangent (h.equation v hv) hm]
    ring

/-! ## Using the affine point group in general position -/

section AffineInput

open WeierstrassCurve.Affine

variable {K : Type*} [Field K] [DecidableEq K]

/-- A generic orbit in Mathlib's group of nonsingular affine points, with
the two sigma identities (polarization and normalized doubling). The
normalized indices need merely generate the index group. The hypothesis
that nonzero indices are affine is only required in general position. -/
structure Orbit (E : WeierstrassCurve R) (W : A → R) (e : A) (x : R)
    (τ : R →+* K) (P : A →+ (E.map τ).toAffine.Point) (X Y : A → K) : Prop where
  injective : Function.Injective τ
  zero : W 0 = 0
  odd : ∀ v, W (-v) = -W v
  one : W e = 1
  generate : AddSubgroup.closure {v | W v = 1} = ⊤
  base : X e = τ x
  affine : ∀ v, v ≠ 0 → ∃ h : (E.map τ).toAffine.Nonsingular (X v) (Y v),
    P v = Point.some (X v) (Y v) h
  polar : ∀ v w, v ≠ 0 → w ≠ 0 →
    τ (W (v+w)) * τ (W (v-w)) =
      (X w - X v) * τ (W v)^2 * τ (W w)^2
  twice : ∀ v, v ≠ 0 →
    τ (W (2 • v)) = (2*Y v + (E.map τ).a₁ * X v + (E.map τ).a₃) * τ (W v)^4

variable {τ : R →+* K} {P : A →+ (E.map τ).toAffine.Point} {X Y : A → K}

theorem Orbit.index_injective (h : Orbit E W e x τ P X Y) : Function.Injective P := by
  apply (injective_iff_map_eq_zero P).mpr
  intro v hz
  by_contra hv
  obtain ⟨hp, eq⟩ := h.affine v hv
  exact Point.some_ne_zero hp (eq.symm.trans hz)

theorem Orbit.tangent [IsAddTorsionFree A] (h : Orbit E W e x τ P X Y)
    (v : A) (hv : v ≠ 0) :
    let D := E.map τ
    let Z := 2*Y v + D.a₁ * X v + D.a₃
    Z ≠ 0 ∧ ∃ m : K,
      m * Z = 3*(X v)^2 + 2*D.a₂*X v + D.a₄ - D.a₁*Y v ∧
      X (2 • v) = D.toAffine.addX (X v) (X v) m ∧
      Y (2 • v) = D.toAffine.addY (X v) (X v) (Y v) m := by
  obtain ⟨hn, p₁⟩ := h.affine v hv
  have hv2 : 2 • v ≠ 0 := (nsmul_eq_zero_iff_right (by decide : 2 ≠ (0:ℕ))).not.mpr hv
  obtain ⟨hn₂, p₂⟩ := h.affine (2 • v) hv2
  have pd : P (2 • v) = P v + P v := by rw [two_nsmul, map_add]
  rw [p₁, p₂] at pd
  have hy : Y v ≠ (E.map τ).toAffine.negY (X v) (Y v) := by
    intro hy
    rw [Point.add_self_of_Y_eq hy] at pd
    exact Point.some_ne_zero hn₂ pd
  rw [Point.add_self_of_Y_ne hy] at pd
  have hd : 2*Y v + (E.map τ).a₁ * X v + (E.map τ).a₃ =
      Y v - (E.map τ).toAffine.negY (X v) (Y v) := by
    rw [negY]
    ring
  refine ⟨by rw [hd]; exact sub_ne_zero.mpr hy,
    (E.map τ).toAffine.slope (X v) (X v) (Y v) (Y v), ?_, Point.some.inj pd⟩
  rw [slope_of_Y_ne rfl hy, hd, div_mul_cancel₀ _ (sub_ne_zero.mpr hy)]

/-- Propagate nonvanishing on generators to every nonzero generic index.
The doubling case uses the tangent denominator, the other case the
two-point formula and the criterion for equal x-coordinates. -/
theorem Orbit.nonzero [IsAddTorsionFree A] (h : Orbit E W e x τ P X Y)
    (v : A) (hv : v ≠ 0) : W v ≠ 0 := by
  have mem : v ∈ AddSubgroup.closure {z | W z = 1} := by rw [h.generate]; exact trivial
  apply (map_ne_zero_iff τ h.injective).mp
  suffices u : v ≠ 0 → τ (W v) ≠ 0 from u hv
  refine AddSubgroup.closure_induction (p := fun z _ => z ≠ 0 → τ (W z) ≠ 0)
    ?_ ?_ ?_ ?_ mem
  · intro z hz _
    rw [show W z = 1 from hz, map_one]
    exact one_ne_zero
  · exact fun hz => (hz rfl).elim
  · intro a b _ _ ha hb hab
    by_cases ha0 : a = 0
    · subst a
      rw [zero_add] at hab ⊢
      exact hb hab
    by_cases hb0 : b = 0
    · subst b
      rw [add_zero] at hab ⊢
      exact ha hab
    by_cases heq : a = b
    · subst b
      rw [← two_nsmul, h.twice a ha0]
      exact mul_ne_zero (h.tangent a ha0).1 (pow_ne_zero 4 (ha ha0))
    have hX : X b ≠ X a := by
      obtain ⟨ha', pa⟩ := h.affine a ha0
      obtain ⟨hb', pb⟩ := h.affine b hb0
      intro hX
      have hx := (Point.X_eq_iff (h₁ := ha') (h₂ := hb')).mp hX.symm
      rw [← pa, ← pb] at hx
      rcases hx with h1 | h2
      · exact heq (h.index_injective h1)
      · rw [← map_neg] at h2
        exact hab (add_eq_zero_iff_eq_neg.mpr (h.index_injective h2))
    apply left_ne_zero_of_mul (b := τ (W (a-b)))
    rw [h.polar a b ha0 hb0]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hX) (pow_ne_zero 2 (ha ha0)))
      (pow_ne_zero 2 (hb hb0))
  · intro z _ hz hneg
    rw [h.odd, map_neg]
    exact neg_ne_zero.mpr (hz (neg_ne_zero.mp hneg))

theorem Orbit.coordinates [IsAddTorsionFree A] (h : Orbit E W e x τ P X Y) :
    Coordinates E W e x τ X Y where
  injective := h.injective
  zero := h.zero
  odd := h.odd
  one := h.one
  nonzero := h.nonzero
  base := h.base
  equation v hv := (h.affine v hv).choose.1
  polar := h.polar
  twice := h.twice
  tangent v hv := (h.tangent v hv).2

/-- Entry point from Mathlib's affine group to the regular-quotient proofs. -/
theorem Orbit.toGeneric [IsAddTorsionFree A] (h : Orbit E W e x τ P X Y) :
    Generic E W e x τ := h.coordinates.toGeneric

end AffineInput

#print axioms Orbit.tangent
#print axioms Orbit.nonzero
#print axioms Orbit.toGeneric
#print axioms Coordinates.law
#print axioms Coordinates.toGeneric
#print axioms psi_three_tangent
#print axioms psi_four_tangent
#print axioms Generic.of_small
#print axioms multiplication_from_small
#print axioms odd_degree_le
#print axioms odd_top_coeff
#print axioms psi_two
#print axioms eval_psi_odd
#print axioms form_at_infinity
#print axioms form_finite
#print axioms regular_at_zero
#print axioms regular_zero_index
#print axioms Generic.mul_odd
#print axioms Generic.composition
#print axioms Generic.specialized_composition
#print axioms Generic.extended_spec
#print axioms Generic.specialized_chain
#print axioms Generic.witness
#print axioms Generic.odd_support

end ECIdentity.Division

end
