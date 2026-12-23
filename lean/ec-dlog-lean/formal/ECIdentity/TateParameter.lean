import ECIdentity.TateAddition
import ECIdentity.TateChange

/-!
# Lifting the multiplicative parameter of a Tate abscissa

The tail has one more order of agreement than its unit argument. This
holds for every finite window, and hence coefficient by coefficient for
the assembled series. The cleared coordinate equation consequently has
the same linear correction as its nodal specialization. All arguments
are valid over arbitrary commutative rings.
-/

namespace ECIdentity.TateParameter

open Finset PowerSeries TateAddition TateChange
noncomputable section

variable {R : Type*} [CommRing R]

/-- Inverting units preserves congruences in every commutative ring. -/
lemma inv_difference {A : Type*} [CommRing A] {a : A} {U V : Aˣ}
    (h : a ∣ U.val - V.val) : a ∣ U⁻¹.val - V⁻¹.val := by
  have he : U⁻¹.val - V⁻¹.val = (U.val - V.val) * (-(U⁻¹.val * V⁻¹.val)) := by
    rw [mul_neg, sub_mul, ← mul_assoc, Units.mul_inv, one_mul,
      mul_left_comm V.val, Units.mul_inv, mul_one, neg_sub]
  rw [he]
  exact dvd_mul_of_dvd_left h _

/-- For k = 0 the summand is zero. For k > 0 its power of t is a
multiple of the series variable, independently of the window size M. -/
theorem finite_tail_gain {t : R⟦X⟧} (ht : constantCoeff t = 0)
    {U V : R⟦X⟧ˣ} {n : ℕ} (h : X^n ∣ U.val - V.val) (M : ℕ) :
    X^(n+1) ∣ tateTail M t U - tateTail M t V := by
  unfold tateTail
  rw [← sum_sub_distrib]
  refine dvd_sum fun a _ => ?_
  rw [← sum_sub_distrib]
  refine dvd_sum fun k _ => ?_
  cases k with
  | zero => simp
  | succ k =>
    have ht' : X ∣ t^((a+1)*(k+1)) :=
      (X_dvd_iff.mpr ht).trans (dvd_pow_self _ (Nat.mul_pos (Nat.succ_pos a) (Nat.succ_pos k)).ne')
    rw [← mul_sub, sub_sub_sub_cancel_right, add_sub_add_comm, pow_succ' _ n]
    exact mul_dvd_mul (dvd_mul_of_dvd_right ht' _)
      (dvd_add (h.trans (sub_dvd_pow_sub_pow _ _ _))
        ((inv_difference h).trans (sub_dvd_pow_sub_pow _ _ _)))

/-- This is the actual, assembled Tate tail, with no continuity assumption. -/
theorem tail_gain {t : R⟦X⟧} (ht : constantCoeff t = 0)
    {U V : R⟦X⟧ˣ} {n : ℕ} (h : X^n ∣ U.val - V.val) :
    X^(n+1) ∣ tailSeries t U - tailSeries t V := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [map_sub, tailSeries, tailSeries, assemble, assemble, coeff_mk, coeff_mk, ← map_sub]
  exact X_pow_dvd_iff.mp (finite_tail_gain ht h i) i hi

lemma tail_zero (t : R⟦X⟧) (U : R⟦X⟧ˣ) : constantCoeff (tailSeries t U) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, tailSeries, assemble, coeff_mk]
  simp [tateTail]

theorem tail_jet {t : R⟦X⟧} (ht : constantCoeff t = 0)
    {U V : R⟦X⟧ˣ} {n : ℕ} {c d : R} (h : Jet n U.val V.val c d) :
    Jet n (tailSeries t U) (tailSeries t V) 0 0 := by
  obtain ⟨q, hq, _⟩ := h.tail
  have hz := X_pow_dvd_iff.mp (tail_gain ht (U := U) (V := V) (n := n) ⟨q, hq⟩)
  apply Jet.of_coeff (tail_zero _ _) (tail_zero _ _)
  · intro k hk
    rw [← sub_eq_zero, ← map_sub]
    exact hz k (by omega)
  · rw [← map_sub]
    exact hz n (by omega)

def err (t Y : R⟦X⟧) (U : R⟦X⟧ˣ) : R⟦X⟧ :=
  nodalResidual U.val (Y - tailSeries t U)

theorem err_eq_zero (t Y : R⟦X⟧) (U : R⟦X⟧ˣ) :
    err t Y U = 0 ↔ IsSeriesX t U Y := by
  rw [err, nodalResidual, sub_eq_zero, eq_comm, IsSeriesX]

variable {t Y : R⟦X⟧} {c : Rˣ} {U V : R⟦X⟧ˣ} {n : ℕ}

/-- In the cleared equation the linear coefficient is a unit as soon as
1+c is a unit. The other denominator 1-c is forced to be a unit by hx. -/
theorem err_jet (ht : constantCoeff t = 0)
    (hx : (1-c.val)^2 * constantCoeff Y = c.val)
    {d : R} (h : Jet n U.val V.val c.val d) :
    Jet n (err t Y U) (err t Y V) 0 ((1 + 2*(1-c.val)*constantCoeff Y)*d) := by
  have hk := (Jet.fixed (x := Y) rfl).sub (tail_jet ht h)
  rw [sub_zero, sub_zero] at hk
  exact nodal_jet h hk hx

lemma err_zero (hx : (1-c.val)^2 * constantCoeff Y = c.val)
    (hU : constantCoeff U.val = c.val) (t : R⟦X⟧) :
    coeff 0 (err t Y U) = 0 := by
  rw [coeff_zero_eq_constantCoeff_apply, err, nodalResidual, map_sub, map_mul, map_pow,
    map_sub, hU, map_one, map_sub, tail_zero, sub_zero, hx, sub_self]

/-! ## Existence and uniqueness at finite and infinite precision -/

structure Good (t Y : R⟦X⟧) (c : Rˣ) (n : ℕ) (U : R⟦X⟧ˣ) : Prop where
  origin : constantCoeff U.val = c.val
  vanish : ∀ i ≤ n, coeff i (err t Y U) = 0

lemma unit_of_origin {F : R⟦X⟧} (h : constantCoeff F = c.val) :
    ∃ W : R⟦X⟧ˣ, W.val = F := by
  have hu : IsUnit F := isUnit_iff_constantCoeff.mpr (by rw [h]; exact c.isUnit)
  exact ⟨hu.unit, hu.unit_spec⟩

/-- A correction of the coefficient of degree n+1. Its multiplier is
the inverse of the nodal Jacobian, taken in the coefficient ring. -/
theorem lift_step (ht : constantCoeff t = 0)
    (hx : (1-c.val)^2 * constantCoeff Y = c.val) (hc : IsUnit (1+c.val))
    (hU : Good t Y c n U) :
    ∃ V : R⟦X⟧ˣ, Good t Y c (n+1) V ∧ X^(n+1) ∣ V.val - U.val := by
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp (nodal_jac_unit hx hc)
  let d := v * (-coeff (n+1) (err t Y U))
  have hd : (1 + 2*(1-c.val)*constantCoeff Y)*d = -coeff (n+1) (err t Y U) := by
    unfold d
    rw [← mul_assoc, hv, one_mul]
  have hF : constantCoeff (U.val + X^(n+1)*C d) = c.val := by simp [hU.origin]
  obtain ⟨V, hV⟩ := unit_of_origin hF
  have hj : Jet (n+1) V.val U.val c.val d :=
    ⟨hV ▸ hF, hU.origin, C d, by rw [hV, add_sub_cancel_left], constantCoeff_C _⟩
  have he := err_jet ht hx hj
  refine ⟨V, ⟨hj.left, ?_⟩, C d, by rw [hV, add_sub_cancel_left]⟩
  intro i hi
  rcases lt_or_eq_of_le hi with hi | rfl
  · exact (he.lower i hi).trans (hU.vanish i (by omega))
  · have htop := he.top
    rw [hd, sub_eq_iff_eq_add, neg_add_cancel] at htop
    exact htop

theorem finite_lift (ht : constantCoeff t = 0)
    (hx : (1-c.val)^2 * constantCoeff Y = c.val) (hc : IsUnit (1+c.val)) (m : ℕ) :
    ∃ U : R⟦X⟧ˣ, Good t Y c m U := by
  induction m with
  | zero =>
    obtain ⟨V, hV⟩ := unit_of_origin (constantCoeff_C c.val)
    have h : constantCoeff V.val = c.val := by rw [hV, constantCoeff_C]
    refine ⟨V, h, fun i hi => ?_⟩
    rw [Nat.eq_zero_of_le_zero hi]
    exact err_zero hx h _
  | succ m ih =>
    obtain ⟨V, hV⟩ := ih
    obtain ⟨W, hW, _⟩ := lift_step ht hx hc hV
    exact ⟨W, hW⟩

/-- Uniqueness holds at every common precision, with arbitrary tails. -/
theorem finite_unique (ht : constantCoeff t = 0)
    (hx : (1-c.val)^2 * constantCoeff Y = c.val) (hc : IsUnit (1+c.val))
    {m : ℕ} (hU : Good t Y c n U) (hV : Good t Y c m V)
    (k : ℕ) (hkn : k ≤ n) (hkm : k ≤ m) : coeff k U.val = coeff k V.val := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hj := Jet.of_coeff (n := k) hU.origin hV.origin
      (fun j hj => ih j hj (by omega) (by omega)) rfl
    have he := (err_jet ht hx hj).top
    apply sub_eq_zero.mp
    apply (nodal_jac_unit hx hc).mul_left_cancel
    rw [← he, hU.vanish k hkn, hV.vanish k hkm, sub_self, mul_zero]

theorem good_of_solution (hU : constantCoeff U.val = c.val) (h : IsSeriesX t U Y)
    (m : ℕ) : Good t Y c m U := by
  refine ⟨hU, fun i _ => ?_⟩
  rw [(err_eq_zero _ _ _).mpr h, map_zero]

/-- The unique unit lifting the chosen branch of the nodal coordinate.
The hypotheses impose no conditions on the higher coefficients of t or Y. -/
theorem exists_unique_parameter {t : R⟦X⟧} (ht : constantCoeff t = 0)
    (Y : R⟦X⟧) (c : Rˣ) (hx : (1-c.val)^2 * constantCoeff Y = c.val)
    (hc : IsUnit (1+c.val)) :
    ∃! U : R⟦X⟧ˣ, constantCoeff U.val = c.val ∧ IsSeriesX t U Y := by
  let W (m : ℕ) := Classical.choose (finite_lift ht hx hc m)
  have good (m : ℕ) : Good t Y c m (W m) := Classical.choose_spec (finite_lift ht hx hc m)
  let F := PowerSeries.mk fun m => coeff m (W m).val
  have hF : constantCoeff F = c.val := by
    rw [← coeff_zero_eq_constantCoeff_apply, show F = _ by rfl, coeff_mk,
      coeff_zero_eq_constantCoeff_apply]
    exact (good 0).origin
  obtain ⟨U, hU⟩ := unit_of_origin hF
  have hu : constantCoeff U.val = c.val := by rw [hU, hF]
  have same (i : ℕ) : coeff i U.val = coeff i (W i).val := by
    rw [hU]
    exact coeff_mk _ _
  refine ⟨U, ⟨hu, (err_eq_zero _ _ _).mp ?_⟩, ?_⟩
  · apply PowerSeries.ext
    intro m
    have hj := Jet.of_coeff (n := m+1) hu (good m).origin
      (fun i hi => (same i).trans (finite_unique ht hx hc (good i) (good m) i le_rfl
        (by omega))) rfl
    rw [map_zero]
    exact ((err_jet ht hx hj).lower m (Nat.lt_succ_self m)).trans ((good m).vanish m le_rfl)
  · rintro V ⟨hv, hy⟩
    apply Units.ext
    apply PowerSeries.ext
    intro i
    exact (finite_unique ht hx hc (good_of_solution hv hy i) (good i) i le_rfl le_rfl).trans
      (same i).symm

/-! ## Returning to the abscissa of the long Weierstrass family -/

theorem t_zero (a : Family R) : constantCoeff (parameters a .t) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  exact congrFun (parameters_base a) .t

theorem scale_one (a : Family R) : constantCoeff (scale_unit a).unit.val = 1 := by
  rw [IsUnit.unit_spec, ← coeff_zero_eq_constantCoeff_apply]
  exact congrFun (parameters_base a) .u

theorem offset_zero (a : Family R) : constantCoeff (parameters a .r) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  exact congrFun (parameters_base a) .r

/-- The normalized coordinate (x-r)/γ². -/
def normalizeX (a : Family R) (x : R⟦X⟧) : R⟦X⟧ :=
  (scale_unit a).unit⁻¹.val ^ 2 * (x - parameters a .r)

theorem normalizeX_eq (a : Family R) (x : R⟦X⟧) :
    x = (scale_unit a).unit.val ^ 2 * normalizeX a x + parameters a .r := by
  rw [normalizeX, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul, sub_add_cancel]

theorem normalizeX_constant (a : Family R) (x : R⟦X⟧) :
    constantCoeff (normalizeX a x) = constantCoeff x := by
  have h := congrArg constantCoeff (normalizeX_eq a x)
  rw [map_add, map_mul, map_pow, scale_one, offset_zero, one_pow, one_mul, add_zero] at h
  exact h.symm

theorem exists_unique_family (a : Family R) (x : R⟦X⟧) (c : Rˣ)
    (hx : (1-c.val)^2 * constantCoeff x = c.val) (hc : IsUnit (1+c.val)) :
    ∃! U : R⟦X⟧ˣ, constantCoeff U.val = c.val ∧
      IsSeriesX (parameters a .t) U (normalizeX a x) :=
  exists_unique_parameter (t_zero a) _ c (by rw [normalizeX_constant, hx]) hc

/-- The denominator needed for evaluation is automatically invertible. -/
theorem denominator_unit (ht : IsSeriesX t U Y) : IsUnit (1-U.val) :=
  nodal_unit ht

/-- The two inverse branches have identical abscissae, term by term. -/
theorem tail_inv (t : R⟦X⟧) (U : R⟦X⟧ˣ) : tailSeries t U⁻¹ = tailSeries t U := by
  apply PowerSeries.ext
  intro n
  rw [tailSeries, tailSeries, assemble, assemble, coeff_mk, coeff_mk]
  simp only [tateTail, inv_inv, add_comm]

theorem inverse_parameter (h : IsSeriesX t U Y) : IsSeriesX t U⁻¹ Y := by
  rw [IsSeriesX, tail_inv]
  calc
    _ = U⁻¹.val ^ 2 * ((1-U.val)^2 * (Y-tailSeries t U)) := by
      rw [← mul_assoc, ← mul_pow, mul_sub U⁻¹.val 1 U.val, mul_one, Units.inv_mul]
      ring
    _ = _ := by rw [h, pow_two, mul_assoc, Units.inv_mul, mul_one]

theorem inverse_origin (h : constantCoeff U.val = c.val) :
    constantCoeff U⁻¹.val = c⁻¹.val := by
  apply c.isUnit.mul_left_cancel
  rw [← h, ← map_mul, Units.mul_inv, map_one, h, Units.mul_inv]

/-! ## Unit tests for denominators of the two branches -/

lemma nodal_abscissa (h : IsSeriesX t U Y) :
    (1-constantCoeff U.val)^2 * constantCoeff Y = constantCoeff U.val := by
  unfold IsSeriesX at h
  have he := congrArg constantCoeff h
  rw [map_mul, map_pow, map_sub, map_one, map_sub, tail_zero, sub_zero] at he
  exact he

lemma nodal_pair {a b y z : R} (hy : (1-a)^2*y = a) (hz : (1-b)^2*z = b) :
    (1-a)^2 * (1-b)^2 * (y-z) = (a-b)*(1-a*b) := by
  calc
    _ = (1-b)^2*((1-a)^2*y) - (1-a)^2*((1-b)^2*z) := by ring
    _ = _ := by rw [hy, hz]; ring

/-- Distinct abscissae modulo every maximal ideal separate the parameters
and also rule out an inverse pair. -/
theorem pair_units {Z : R⟦X⟧} (hx : IsSeriesX t U Y) (hy : IsSeriesX t V Z)
    (h : IsUnit (Y-Z)) : IsUnit (U.val-V.val) ∧ IsUnit (1-U.val*V.val) := by
  have h₁ := nodal_abscissa hx
  have h₂ := nodal_abscissa hy
  have h₃ := isUnit_iff_constantCoeff.mp h
  rw [map_sub] at h₃
  have hp := (((nodal_unit h₁).pow 2).mul ((nodal_unit h₂).pow 2)).mul h₃
  rw [nodal_pair h₁ h₂] at hp
  rw [isUnit_iff_constantCoeff, isUnit_iff_constantCoeff, map_sub, map_sub, map_one, map_mul]
  exact ⟨isUnit_of_mul_isUnit_left hp, isUnit_of_mul_isUnit_right hp⟩

theorem normalizeX_sub_unit (a : Family R) {x y : R⟦X⟧} (h : IsUnit (x-y)) :
    IsUnit (normalizeX a x - normalizeX a y) := by
  rw [normalizeX, normalizeX, ← mul_sub, sub_sub_sub_cancel_right]
  exact (((scale_unit a).unit⁻¹).isUnit.pow 2).mul h

theorem inverse_separated (hx : IsSeriesX t U Y) (hc : IsUnit (1+constantCoeff U.val)) :
    IsUnit (U.val-U⁻¹.val) := by
  have h : IsUnit (1+U.val) := by
    rw [isUnit_iff_constantCoeff, map_add, map_one]
    exact hc
  have he : U.val-U⁻¹.val = (1-U.val)*(1+U.val)*(-U⁻¹.val) := by
    calc
      _ = U.val*(U.val*U⁻¹.val) - U⁻¹.val := by rw [Units.mul_inv, mul_one]
      _ = _ := by ring
  rw [he]
  exact ((denominator_unit hx).mul h).mul U⁻¹.isUnit.neg

#print axioms inv_difference
#print axioms finite_tail_gain
#print axioms tail_gain
#print axioms tail_jet
#print axioms err_jet
#print axioms lift_step
#print axioms finite_lift
#print axioms finite_unique
#print axioms exists_unique_parameter
#print axioms normalizeX_eq
#print axioms normalizeX_constant
#print axioms exists_unique_family
#print axioms denominator_unit
#print axioms tail_inv
#print axioms inverse_parameter
#print axioms inverse_origin
#print axioms pair_units
#print axioms normalizeX_sub_unit
#print axioms inverse_separated

end
end ECIdentity.TateParameter
