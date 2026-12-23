import ECIdentity.JetHeight
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Sigma.Order
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Universal Weierstrass coordinates and specialization of confluent determinants

We successively put one more point on the curve, passing to its coordinate
ring over the previous domain. Evaluation back at the old pair is available
on the polynomial ring before the new quadratic relation is imposed.
A polynomial reduced in the new ordinate has degree at most one there,
so vanishing after that quotient implies vanishing before it.

This yields an integral domain of characteristic zero, unique multilinear
representatives and a free basis over the subring without ordinate variables.
The common denominator D is nonzero. Over the localization at D we work
with the signed determinant formula as the definition of the value.
The specialization theorem permits arbitrary commutative target rings
where the image of D is a unit.

The last part identifies the actual coefficient mass and degree of the
squarefree expansion with the bounds proved in JetHeight.
-/

noncomputable section

namespace ECIdentity.JetSpecialize

open ECIdentity.JetHeight Finset Polynomial
open scoped Polynomial.Bivariate Classical

universe u

variable {ι : Type u} {A : Type*} [CommRing A]

section OnePoint

/-- Retain all old values as constants except for one fresh point,
whose coordinates are put in two new polynomial variables. -/
def liftVar (f : Ground ι →+* A) (i : ι) (v : Var ι) : A[X][Y] :=
  if v = .y i then Y else if v = .x i then C X else C (C (f (MvPolynomial.X v)))

def expandAt (f : Ground ι →+* A) (i : ι) : Ground ι →+* A[X][Y] :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) (liftVar f i)

theorem expandAt_X (f : Ground ι →+* A) (i : ι) (v : Var ι) :
    expandAt f i (MvPolynomial.X v) = liftVar f i v :=
  MvPolynomial.eval₂Hom_X' _ _ _

/-- Even when the old pair is off the curve, ordinary polynomial
evaluation of the expansion recovers the original homomorphism. -/
theorem retract (f : Ground ι →+* A) (i : ι) :
    (evalEvalRingHom (f (genericX i)) (f (genericY i))).comp (expandAt f i) = f := by
  refine MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) ?_
  intro v
  rw [RingHom.comp_apply, expandAt_X]
  by_cases hy : v = .y i
  · subst v
    simp [liftVar, genericY]
  by_cases hx : v = .x i
  · subst v
    simp [liftVar, genericX]
  simp [liftVar, hx, hy]

theorem lift_product_degree (f : Ground ι →+* A) (i : ι) (v : Exps ι) :
    (∏ a ∈ v.support, liftVar f i a ^ v a).natDegree ≤ v (.y i) := by
  refine (natDegree_prod_le _ _).trans ?_
  rw [sum_eq_single (.y i)]
  · refine natDegree_pow_le.trans ?_
    simp [liftVar]
    exact (Nat.mul_le_mul_left _ natDegree_X_le).trans (Nat.mul_one _).le
  · intro a _ ha
    refine Nat.eq_zero_of_le_zero (natDegree_pow_le.trans ?_)
    unfold liftVar
    rw [if_neg ha]
    split <;> simp
  · intro h
    rw [Finsupp.notMem_support_iff.mp h, pow_zero, natDegree_one]

theorem expandAt_degree (f : Ground ι →+* A) (i : ι) (p : Ground ι)
    (hp : Reduced p) : (expandAt f i p).natDegree ≤ 1 := by
  change (MvPolynomial.eval₂ (Int.castRingHom _) (liftVar f i) p).natDegree ≤ 1
  rw [MvPolynomial.eval₂_eq]
  refine natDegree_sum_le_of_forall_le _ _ fun v hv => ?_
  refine natDegree_mul_le.trans ?_
  rw [Int.coe_castRingHom, natDegree_intCast, zero_add]
  exact (lift_product_degree f i v).trans (hp v hv i)

abbrev nextCurve (f : Ground ι →+* A) := ((genericCurve ι).map f).toAffine

abbrev nextRing (f : Ground ι →+* A) := (nextCurve f).CoordinateRing

def extendAt (f : Ground ι →+* A) (i : ι) : Ground ι →+* nextRing f :=
  (AdjoinRoot.mk (nextCurve f).polynomial).comp (expandAt f i)

/-- Since the Weierstrass equation is monic of degree two in Y,
reducing the lifted polynomial cannot create a kernel element of Y-degree one. -/
theorem kernel_step [IsDomain A] (f : Ground ι →+* A) (i : ι) (p : Ground ι)
    (hp : Reduced p) (h : extendAt f i p = 0) : f p = 0 := by
  have hdiv : (nextCurve f).polynomial ∣ expandAt f i p := AdjoinRoot.mk_eq_zero.mp h
  have he : expandAt f i p = 0 := by
    by_contra hn
    have hle := (natDegree_le_of_dvd hdiv hn).trans (expandAt_degree f i p hp)
    rw [WeierstrassCurve.Affine.natDegree_polynomial] at hle
    omega
  exact (DFunLike.congr_fun (retract f i) p).symm.trans
    (by rw [RingHom.comp_apply, he, map_zero])

end OnePoint

section Tower

def equation (i : ι) : Ground ι := genericY i ^ 2 - replacement i

theorem expand_new (f : Ground ι →+* A) (i : ι) :
    expandAt f i (equation i) = (nextCurve f).polynomial := by
  simp [equation, replacement, N, L, genericX, genericY, genericCurve, nextCurve,
    WeierstrassCurve.Affine.polynomial, expandAt_X, liftVar]
  ring

theorem expand_old (f : Ground ι →+* A) {i j : ι} (h : j ≠ i) :
    expandAt f i (equation j) = C (C (f (equation j))) := by
  simp [equation, replacement, N, L, genericX, genericY, genericCurve, expandAt_X, liftVar, h]

theorem extend_new (f : Ground ι →+* A) (i : ι) : extendAt f i (equation i) = 0 := by
  rw [extendAt, RingHom.comp_apply, expand_new, AdjoinRoot.mk_self]

theorem extend_old (f : Ground ι →+* A) {i j : ι} (h : j ≠ i) (he : f (equation j) = 0) :
    extendAt f i (equation j) = 0 := by
  rw [extendAt, RingHom.comp_apply, expand_old f h, he, map_zero, map_zero, map_zero]

/-- At each step the coefficient domain is the previous coordinate
ring. The new coordinate pair is independent of all previous points. -/
theorem domain_witness (s : Finset ι) :
    ∃ (B : Type u) (_ : CommRing B) (_ : IsDomain B) (f : Ground ι →+* B),
      (∀ i ∈ s, f (equation i) = 0) ∧ ∀ p, Reduced p → f p = 0 → p = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Ground ι, inferInstance, inferInstance, RingHom.id _, by simp, fun _ _ h => h⟩
  | @insert i s hi ih =>
    obtain ⟨B, hB, hd, f, hs, hr⟩ := ih
    refine ⟨nextRing f, inferInstance, inferInstance, extendAt f i, ?_,
      fun p hp he => hr p hp (kernel_step f i p hp he)⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact extend_new f j
    · exact extend_old f (fun he => hi (he ▸ hj)) (hs j hj)

end Tower

section Quotient

abbrev Coord (ι : Type*) := Ground ι ⧸ relations ι

abbrev project (ι : Type*) : Ground ι →+* Coord ι := Ideal.Quotient.mk (relations ι)

theorem reduce_any (p : Ground ι) :
    ∃ q : Ground ι, Reduced q ∧ q-p ∈ relations ι := by
  have hp : Bound p (p.support.sup degWeight) (mass p) :=
    ⟨fun _ hv => le_sup hv, le_rfl⟩
  obtain ⟨q, hq, _, he⟩ := reduce_polynomial p _ _ hp
  exact ⟨q, hq, he⟩

theorem reduced_sub {p q : Ground ι} (hp : Reduced p) (hq : Reduced q) : Reduced (p-q) := by
  intro v hv
  rcases mem_union.mp (MvPolynomial.support_sub _ _ _ hv) with h | h
  · exact hp v h
  · exact hq v h

theorem reduced_constant (n : ℤ) : Reduced (MvPolynomial.C n : Ground ι) := by
  intro v hv i
  rw [MvPolynomial.support_C] at hv
  split at hv
  · simp at hv
  · rw [mem_singleton.mp hv]; simp

variable [Fintype ι]

/-- The tower map to a domain kills precisely the generated relations.
The converse inclusion uses the integral reduction theorem. -/
theorem exact_kernel (ι : Type u) [Fintype ι] :
    ∃ (B : Type u) (_ : CommRing B) (_ : IsDomain B) (f : Ground ι →+* B),
      relations ι = RingHom.ker f ∧ ∀ p, Reduced p → f p = 0 → p = 0 := by
  obtain ⟨B, hB, hd, f, he, hr⟩ := domain_witness (univ : Finset ι)
  have hle : relations ι ≤ RingHom.ker f := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact RingHom.mem_ker.mpr (he i (mem_univ i))
  refine ⟨B, hB, hd, f, le_antisymm hle ?_, hr⟩
  intro p hp
  obtain ⟨q, hq, hqp⟩ := reduce_any p
  have hf := RingHom.mem_ker.mp (hle hqp)
  rw [map_sub, sub_eq_zero, RingHom.mem_ker.mp hp] at hf
  rw [hr q hq hf, zero_sub] at hqp
  simpa using (relations ι).neg_mem hqp

theorem prime_relations (ι : Type u) [Fintype ι] : (relations ι).IsPrime := by
  obtain ⟨B, hB, hd, f, h, _⟩ := exact_kernel ι
  rw [h]
  exact RingHom.ker_isPrime f

theorem coordinate_domain (ι : Type u) [Fintype ι] : IsDomain (Coord ι) := by
  letI := prime_relations ι
  exact Ideal.Quotient.isDomain (relations ι)

theorem reduced_zero {p : Ground ι} (hp : Reduced p) (he : p ∈ relations ι) : p = 0 := by
  obtain ⟨B, hB, hd, f, h, hr⟩ := exact_kernel ι
  rw [h] at he
  exact hr p hp (RingHom.mem_ker.mp he)

theorem reduced_injective {p q : Ground ι} (hp : Reduced p) (hq : Reduced q)
    (he : project ι p = project ι q) : p = q :=
  sub_eq_zero.mp (reduced_zero (reduced_sub hp hq) (Ideal.Quotient.eq.mp he))

/-- Each quotient element has a unique representative of degree at
most one in every ordinate. -/
theorem unique_reduced (a : Coord ι) : ∃! p : Ground ι, Reduced p ∧ project ι p = a := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨q, hq, hqp⟩ := reduce_any p
  have he : project ι q = project ι p := Ideal.Quotient.eq.mpr hqp
  exact ⟨q, ⟨hq, he⟩, fun r h => reduced_injective h.1 hq (h.2.trans he.symm)⟩

theorem coordinate_charZero (ι : Type u) [Fintype ι] : CharZero (Coord ι) := by
  constructor
  intro m n he
  have h : project ι (MvPolynomial.C (m : ℤ)) = project ι (MvPolynomial.C (n : ℤ)) := by
    simpa only [map_natCast] using he
  exact Int.ofNat_inj.mp (MvPolynomial.C_injective _ _ (reduced_injective
    (reduced_constant m) (reduced_constant n) h))

/-- No nonzero integer annihilates a nonzero element of the coordinate ring. -/
theorem integer_regular {z : ℤ} (hz : z ≠ 0) (a : Coord ι) (h : (z : Coord ι)*a = 0) :
    a = 0 := by
  letI := coordinate_domain ι
  letI := coordinate_charZero ι
  exact (mul_eq_zero.mp h).resolve_left (Int.cast_ne_zero.mpr hz)

end Quotient

section Denominators

theorem reduced_small (p : Ground ι) (hm : mass p < 8^8) : Reduced p := by
  intro v hv i
  by_contra hi
  have hs : Finsupp.single (.y i) 2 ≤ v := Finsupp.single_le_iff.mpr (by omega)
  have ht := congrArg yWeight (tsub_add_cancel_of_le hs)
  rw [map_add, (weight_single_y i).1] at ht
  exact hm.not_ge ((eight_mono (by omega : 8 ≤ 4*yWeight v)).trans (lower_mass hv))

theorem polynomial_E_ne_zero (i : ι) :
    E (genericCurve ι) (genericX i) ≠ 0 := by
  let W : WeierstrassCurve ℤ := ⟨0,0,0,0,1⟩
  let x : ι → ℤ := fun _ => 0
  intro h
  have he := congrArg (ECIdentity.JetHeight.eval W x x) h
  rw [map_E, eval_curve, eval_x, map_zero] at he
  norm_num [E, L, N, W, x] at he

theorem polynomial_difference_ne_zero {i j : ι} (h : i ≠ j) :
    genericX j - genericX i ≠ 0 := by
  intro he
  have ht := MvPolynomial.X_injective (sub_eq_zero.mp he)
  exact h (Var.x.inj ht).symm

variable [Fintype ι]

theorem project_E_ne_zero (i : ι) :
    project ι (E (genericCurve ι) (genericX i)) ≠ 0 := by
  intro he
  exact polynomial_E_ne_zero i (reduced_zero (reduced_small _
    ((generic_E_bound i).size.trans_lt (by decide))) (Ideal.Quotient.eq_zero_iff_mem.mp he))

theorem project_difference_ne_zero {i j : ι} (h : i ≠ j) :
    project ι (genericX j - genericX i) ≠ 0 := by
  intro he
  have hm := ((generic_x_bound j).sub (generic_x_bound i)).size
  exact polynomial_difference_ne_zero h (reduced_zero
    (reduced_small _ (hm.trans_lt (by decide))) (Ideal.Quotient.eq_zero_iff_mem.mp he))

variable [LinearOrder ι]

def denominator (ι : Type*) [Fintype ι] [LinearOrder ι] : Coord ι :=
  project ι (D (genericCurve ι) genericX)

theorem denominator_ne_zero (ι : Type*) [Fintype ι] [LinearOrder ι] :
    denominator ι ≠ 0 := by
  letI := coordinate_domain ι
  simp only [denominator, D, pairProduct, pow_one, map_mul, map_prod]
  refine mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => project_E_ne_zero i)
    (prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j hj => ?_)
  exact project_difference_ne_zero (ne_of_lt (mem_filter.mp hj).2)

abbrev OpenRing (ι : Type*) [Fintype ι] [LinearOrder ι] :=
  Localization.Away (denominator ι)

theorem localization_injective (ι : Type*) [Fintype ι] [LinearOrder ι] :
    Function.Injective (algebraMap (Coord ι) (OpenRing ι)) := by
  letI := coordinate_domain ι
  exact IsLocalization.injective _
    (powers_le_nonZeroDivisors_of_noZeroDivisors (denominator_ne_zero ι))

theorem denominator_unit (ι : Type*) [Fintype ι] [LinearOrder ι] :
    IsUnit (algebraMap (Coord ι) (OpenRing ι) (denominator ι)) :=
  IsLocalization.Away.algebraMap_isUnit _

theorem unit_D_iff (W : WeierstrassCurve A) (x y : ι → A)
    (hpt : ∀ i, W.toAffine.Equation (x i) (y i)) :
    IsUnit (D W x) ↔
      (∀ i, IsUnit (Z W (x i) (y i))) ∧ (∀ i j, i < j → IsUnit (x j-x i)) := by
  simp only [D, pairProduct, pow_one, IsUnit.mul_iff, IsUnit.prod_univ_iff]
  constructor
  · rintro ⟨hE, hp⟩
    refine ⟨fun i => ?_, fun i j hij =>
      IsUnit.prod_iff.mp (hp i) j (mem_filter.mpr ⟨mem_univ _, hij⟩)⟩
    have h := hE i
    rw [← square_Z (hpt i), pow_two, IsUnit.mul_iff] at h
    exact h.1
  · rintro ⟨hz, hd⟩
    exact ⟨fun i => by rw [← square_Z (hpt i)]; exact (hz i).pow _,
      fun i => IsUnit.prod_iff.mpr fun j hj => hd i j (mem_filter.mp hj).2⟩

end Denominators

section Normalization

def familyMap (f : Coord ι →+* A) := f.comp (project ι)

def familyCurve (f : Coord ι →+* A) := (genericCurve ι).map (familyMap f)

def familyX (f : Coord ι →+* A) := familyMap f ∘ genericX

def familyY (f : Coord ι →+* A) := familyMap f ∘ genericY

theorem family_equation (f : Coord ι →+* A) (i : ι) :
    (familyCurve f).toAffine.Equation (familyX f i) (familyY f i) := by
  have h : familyMap f (genericY i ^ 2) = familyMap f (replacement i) :=
    congrArg f (quotient_square i)
  rw [root_iff, ← eq_sub_iff_add_eq]
  simpa only [familyCurve, familyX, familyY, Function.comp_apply, replacement,
    N, L, WeierstrassCurve.map, map_add, map_mul, map_pow, map_sub] using h

variable [Fintype ι] [LinearOrder ι]

def clearedClass (H : ℕ) (m : ι → ℕ) (pos : ι → Bool) (d : Rows m → ℕ) : Coord ι :=
  project ι (integralNet H m pos d)

/-- The input determinant equation, expressed on the specialization.
The local series must have the prescribed signed constant coefficients. -/
def Confluent (f : Coord ι →+* A) (m : ι → ℕ) (pos : ι → Bool) (d : Rows m → ℕ)
    (w : A) : Prop :=
  ∃ η : ι → PowerSeries A,
    (∀ i, PowerSeries.coeff 0 (η i) =
      ordinate (familyCurve f) (familyX f i) (familyY f i) (pos i)) ∧
    (∀ i, ((familyCurve f).map PowerSeries.C).toAffine.Equation
      (PowerSeries.C (familyX f i) + PowerSeries.X) (η i)) ∧
    w * pairProduct (familyX f) (pairExponent m pos) =
      prefactor m (familyCurve f) (familyX f) (familyY f) pos *
        (actual m (familyX f) η d).det

theorem family_D (f : Coord ι →+* A) :
    f (denominator ι) = D (familyCurve f) (familyX f) :=
  map_D (familyMap f) _ _

theorem confluent_exists (f : Coord ι →+* A) (hD : IsUnit (f (denominator ι)))
    (m : ι → ℕ) (pos : ι → Bool) (d : Rows m → ℕ) : ∃ w, Confluent f m pos d w := by
  rw [family_D, unit_D_iff _ _ _ (family_equation f)] at hD
  obtain ⟨η, h0, he, _⟩ := integralNet_of_units (∑ i, m i) m le_rfl
    (familyCurve f) (familyX f) (familyY f) pos d (family_equation f) hD.1 hD.2
  have hp : IsUnit (pairProduct (familyX f) (pairExponent m pos)) :=
    IsUnit.prod_iff.mpr fun i _ => IsUnit.prod_iff.mpr fun j hj =>
      (hD.2 i j (mem_filter.mp hj).2).pow _
  refine ⟨prefactor m (familyCurve f) (familyX f) (familyY f) pos *
    (actual m (familyX f) η d).det *
    Ring.inverse (pairProduct (familyX f) (pairExponent m pos)), η, h0, he, ?_⟩
  rw [mul_assoc, Ring.inverse_mul_cancel _ hp, mul_one]

theorem Confluent.cleared {f : Coord ι →+* A} {m : ι → ℕ} {pos : ι → Bool}
    {d : Rows m → ℕ} {w : A} (hw : Confluent f m pos d w) (H : ℕ) (hH : ∑ i, m i ≤ H) :
    f (clearedClass H m pos d) = (f (denominator ι))^(H^2) * w := by
  obtain ⟨η, h0, he, heq⟩ := hw
  rw [family_D]
  exact normalized_spec (familyMap f) H m hH (genericCurve ι) genericX genericY pos d η w h0 he heq

/-- The quotient formula is independent of every local choice on D≠0. -/
theorem confluent_unique (f : Coord ι →+* A) (hD : IsUnit (f (denominator ι)))
    (m : ι → ℕ) (pos : ι → Bool) (d : Rows m → ℕ) : ∃! w, Confluent f m pos d w := by
  obtain ⟨w, hw⟩ := confluent_exists f hD m pos d
  exact ⟨w, hw, fun z hz => (hD.pow ((∑ i, m i)^2)).mul_left_cancel
    ((hz.cleared _ le_rfl).symm.trans (hw.cleared _ le_rfl))⟩

/-- The canonical determinant value over the integral localization. -/
def openValue (m : ι → ℕ) (pos : ι → Bool) (d : Rows m → ℕ) : OpenRing ι :=
  Classical.choose (confluent_exists _ (denominator_unit ι) m pos d)

theorem openValue_spec (m : ι → ℕ) (pos : ι → Bool) (d : Rows m → ℕ) :
    Confluent (algebraMap (Coord ι) (OpenRing ι)) m pos d (openValue m pos d) :=
  Classical.choose_spec (confluent_exists _ (denominator_unit ι) m pos d)

theorem openValue_cleared (m : ι → ℕ) (pos : ι → Bool) (d : Rows m → ℕ)
    (H : ℕ) (hH : ∑ i, m i ≤ H) :
    algebraMap (Coord ι) (OpenRing ι) (clearedClass H m pos d) =
    algebraMap (Coord ι) (OpenRing ι) (denominator ι)^(H^2) * openValue m pos d :=
  (openValue_spec m pos d).cleared H hH

theorem independent_of_bound (m : ι → ℕ) (pos : ι → Bool) (d : Rows m → ℕ)
    (H J : ℕ) (hH : ∑ i, m i ≤ H) (hJ : ∑ i, m i ≤ J) :
    (denominator ι)^(J^2) * clearedClass H m pos d =
      (denominator ι)^(H^2) * clearedClass J m pos d := by
  apply localization_injective ι
  rw [map_mul, map_mul, map_pow, map_pow, openValue_cleared m pos d H hH,
    openValue_cleared m pos d J hJ, mul_left_comm]

/-- Even a specialization to a ring with zero divisors commutes with
the canonical determinant value whenever it factors through the localization. -/
theorem specialize_openValue (g : OpenRing ι →+* A)
    (m : ι → ℕ) (pos : ι → Bool) (d : Rows m → ℕ) :
    Confluent (g.comp (algebraMap (Coord ι) (OpenRing ι))) m pos d (g (openValue m pos d)) := by
  let f := g.comp (algebraMap (Coord ι) (OpenRing ι))
  have hu : IsUnit (f (denominator ι)) := (denominator_unit ι).map g
  obtain ⟨w, hw⟩ := confluent_exists f hu m pos d
  have he : g (openValue m pos d) = w := by
    apply (hu.pow ((∑ i, m i)^2)).mul_left_cancel
    rw [← hw.cleared _ le_rfl]
    simp only [f, RingHom.comp_apply, openValue_cleared m pos d _ le_rfl, map_mul, map_pow]
  rw [he]
  exact hw

end Normalization

section Direct

def atPoints (W : WeierstrassCurve A) (x y : ι → A)
    (hpt : ∀ i, W.toAffine.Equation (x i) (y i)) : Coord ι →+* A :=
  Ideal.Quotient.lift (relations ι) (ECIdentity.JetHeight.eval W x y)
    (fun _ hp => RingHom.mem_ker.mp (eval_relations W x y hpt hp))

theorem atPoints_mk (W : WeierstrassCurve A) (x y : ι → A)
    (hpt : ∀ i, W.toAffine.Equation (x i) (y i)) (p : Ground ι) :
    atPoints W x y hpt (project ι p) = ECIdentity.JetHeight.eval W x y p := rfl

variable [Fintype ι] [LinearOrder ι]

theorem atPoints_D (W : WeierstrassCurve A) (x y : ι → A)
    (hpt : ∀ i, W.toAffine.Equation (x i) (y i)) :
    atPoints W x y hpt (denominator ι) = D W x := by
  rw [denominator, atPoints_mk, map_D, eval_curve,
    show ECIdentity.JetHeight.eval W x y ∘ genericX = x from funext (eval_x W x y)]

def atOpenPoints (W : WeierstrassCurve A) (x y : ι → A)
    (hpt : ∀ i, W.toAffine.Equation (x i) (y i)) (hD : IsUnit (D W x)) :
    OpenRing ι →+* A :=
  IsLocalization.Away.lift (denominator ι) (g := atPoints W x y hpt) (by
    rw [atPoints_D]
    exact hD)

theorem atOpenPoints_mk (W : WeierstrassCurve A) (x y : ι → A)
    (hpt : ∀ i, W.toAffine.Equation (x i) (y i)) (hD : IsUnit (D W x)) (a : Coord ι) :
    atOpenPoints W x y hpt hD (algebraMap (Coord ι) (OpenRing ι) a) = atPoints W x y hpt a :=
  IsLocalization.Away.lift_eq _ _ _

/-- Direct specialization to an arbitrary base ring with D invertible.
One may use any family of local solutions with the chosen signs. -/
theorem evaluate_openValue (W : WeierstrassCurve A) (x y : ι → A)
    (hpt : ∀ i, W.toAffine.Equation (x i) (y i)) (hD : IsUnit (D W x))
    (m : ι → ℕ) (pos : ι → Bool) (d : Rows m → ℕ)
    (η : ι → PowerSeries A)
    (h0 : ∀ i, PowerSeries.coeff 0 (η i) = ordinate W (x i) (y i) (pos i))
    (he : ∀ i, (W.map PowerSeries.C).toAffine.Equation
      (PowerSeries.C (x i) + PowerSeries.X) (η i)) :
    atOpenPoints W x y hpt hD (openValue m pos d) =
      prefactor m W x y pos * (actual m x η d).det *
        Ring.inverse (pairProduct x (pairExponent m pos)) := by
  have hd := ((unit_D_iff W x y hpt).mp hD).2
  have hp : IsUnit (pairProduct x (pairExponent m pos)) :=
    IsUnit.prod_iff.mpr fun i _ => IsUnit.prod_iff.mpr fun j hj =>
      (hd i j (mem_filter.mp hj).2).pow _
  let w := prefactor m W x y pos * (actual m x η d).det *
    Ring.inverse (pairProduct x (pairExponent m pos))
  have hw : w * pairProduct x (pairExponent m pos) =
      prefactor m W x y pos * (actual m x η d).det := by
    unfold w
    rw [mul_assoc, Ring.inverse_mul_cancel _ hp, mul_one]
  have h := congrArg (atOpenPoints W x y hpt hD)
    (openValue_cleared m pos d (∑ i, m i) le_rfl)
  rw [map_mul, map_pow, atOpenPoints_mk, atOpenPoints_mk, atPoints_D,
      clearedClass, atPoints_mk, integralNet_spec _ _ le_rfl W x y pos d η w h0 he hw] at h
  exact (hD.pow _).mul_left_cancel h.symm

/-- The unique reduced polynomial representing D^(H^2) times the
canonical value. Its two explicit bounds hold on that same representative. -/
theorem unique_bounded_integral (H : ℕ) (m : ι → ℕ) (hH : ∑ i, m i ≤ H)
    (pos : ι → Bool) (d : Rows m → ℕ) (hd : ∀ j, d j ≤ ∑ i, m i) :
    ∃! p : Ground ι,
      Reduced p ∧
      Budget p (24*(Fintype.card ι)^2*H^2) (40*(Fintype.card ι)^2*H^2) ∧
      algebraMap (Coord ι) (OpenRing ι) (project ι p) =
        algebraMap (Coord ι) (OpenRing ι) (denominator ι)^(H^2) * openValue m pos d := by
  obtain ⟨p, hp, hB, hrel⟩ := reducedIntegralNet H m hH pos d hd
  have he : project ι p = clearedClass H m pos d := Ideal.Quotient.eq.mpr hrel
  have hn := (congrArg (algebraMap (Coord ι) (OpenRing ι)) he).trans
    (openValue_cleared m pos d H hH)
  exact ⟨p, ⟨hp, hB, hn⟩, fun q hq => reduced_injective hq.1 hp
    (localization_injective ι (hq.2.2.trans hn.symm))⟩

end Direct

section Coefficients

open scoped Pointwise

/-- The polynomial subring with no Y variables. -/
def scalars (ι : Type*) : Subring (Ground ι) where
  carrier := {p | ∀ v ∈ p.support, ∀ i, v (.y i) = 0}
  zero_mem' := by simp
  one_mem' := by
    intro v hv i
    rw [MvPolynomial.support_one, mem_singleton] at hv
    rw [hv]; rfl
  add_mem' := by
    intro a b ha hb v hv
    rcases mem_union.mp (MvPolynomial.support_add hv) with h | h
    · exact ha v h
    · exact hb v h
  neg_mem' := by
    intro a ha v hv
    rw [MvPolynomial.support_neg] at hv
    exact ha v hv
  mul_mem' := by
    intro a b ha hb v hv i
    obtain ⟨u, hu, w, hw, rfl⟩ := mem_add.mp (MvPolynomial.support_mul _ _ hv)
    rw [Finsupp.add_apply, ha u hu i, hb w hw i, add_zero]

def yExp (I : Finset ι) : Exps ι := ∑ i ∈ I, Finsupp.single (.y i) 1

theorem yExp_y (I : Finset ι) (j : ι) : yExp I (.y j) = if j ∈ I then 1 else 0 := by
  simp [yExp, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem yExp_other (I : Finset ι) {v : Var ι} (hv : ∀ j : ι, v ≠ .y j) :
    yExp I v = 0 := by
  simp only [yExp, Finsupp.finsetSum_apply]
  exact sum_eq_zero fun j _ => Finsupp.single_eq_of_ne (hv j)

def yMon (I : Finset ι) : Ground ι := MvPolynomial.monomial (yExp I) 1

theorem yMon_product (I : Finset ι) : yMon I = ∏ i ∈ I, genericY i := by
  induction I using Finset.induction_on with
  | empty => simp [yMon, yExp]
  | @insert i I hi ih =>
    rw [prod_insert hi, ← ih, mul_comm]
    simp only [yMon, yExp, sum_insert hi]
    rw [add_comm, MvPolynomial.monomial_add_single, pow_one]
    rfl

theorem scalar_action (a : scalars ι) (p : Ground ι) :
    a • project ι p = project ι ((a : Ground ι) * p) := by
  rw [map_mul]
  rfl

theorem shifted_support (a : scalars ι) (I : Finset ι) (v : Exps ι)
    (hv : v ∈ ((a : Ground ι) * yMon I).support) (i : ι) :
    v (.y i) = if i ∈ I then 1 else 0 := by
  obtain ⟨u, hu, w, hw, rfl⟩ := mem_add.mp (MvPolynomial.support_mul _ _ hv)
  have hw' : w = yExp I := mem_singleton.mp (MvPolynomial.support_monomial_subset hw)
  rw [Finsupp.add_apply, a.property u hu i, hw', zero_add, yExp_y]

theorem shifted_reduced (a : scalars ι) (I : Finset ι) :
    Reduced ((a : Ground ι) * yMon I) := by
  intro v hv i
  rw [shifted_support a I v hv i]
  split <;> decide

end Coefficients

section Free

theorem unique_shift (a b : scalars ι) (I J : Finset ι) {v : Exps ι}
    (hv : v ∈ ((a : Ground ι) * yMon I).support)
    (hw : v ∈ ((b : Ground ι) * yMon J).support) : I = J := by
  ext i
  have h := (shifted_support a I v hv i).symm.trans (shifted_support b J v hw i)
  by_cases hi : i ∈ I <;> by_cases hj : i ∈ J <;> simp_all

theorem yMon_ne_zero (I : Finset ι) : yMon I ≠ 0 := by
  intro h
  have hi := congrArg (fun p : Ground ι => p.coeff (yExp I)) h
  simp [yMon, MvPolynomial.coeff_monomial] at hi

variable [Fintype ι]

theorem split_monomial (v : Exps ι) (a : ℤ) (hv : ∀ i, v (.y i) ≤ 1) :
    ∃ (I : Finset ι) (c : scalars ι), MvPolynomial.monomial v a = (c : Ground ι) * yMon I := by
  let I := univ.filter fun i => v (.y i) = 1
  have hy (i) : yExp I (.y i) = v (.y i) := by
    rw [yExp_y]
    simp only [I, mem_filter, mem_univ, true_and]
    have := hv i
    split <;> omega
  have hle : yExp I ≤ v := by
    intro z
    by_cases hz : ∃ i, z = .y i
    · obtain ⟨i, rfl⟩ := hz
      exact (hy i).le
    · rw [yExp_other I (fun i he => hz ⟨i, he⟩)]
      exact Nat.zero_le _
  let r := v - yExp I
  have hr : r + yExp I = v := tsub_add_cancel_of_le hle
  have hmem : MvPolynomial.monomial r a ∈ scalars ι := by
    intro w hw i
    rw [mem_singleton.mp (MvPolynomial.support_monomial_subset hw)]
    have ht := DFunLike.congr_fun hr (.y i)
    rw [Finsupp.add_apply, hy] at ht
    omega
  refine ⟨I, ⟨_, hmem⟩, ?_⟩
  change _ = MvPolynomial.monomial r a * MvPolynomial.monomial (yExp I) 1
  rw [MvPolynomial.monomial_mul, hr, mul_one]

theorem coefficient_vanish (c : Finset ι → scalars ι)
    (h : ∑ I, (c I : Ground ι) * yMon I = 0) (I : Finset ι) : c I = 0 := by
  by_contra hn
  have hc : (c I : Ground ι) ≠ 0 := fun he => hn (Subtype.ext he)
  obtain ⟨v, hv⟩ := MvPolynomial.ne_zero_iff.mp (mul_ne_zero hc (yMon_ne_zero I))
  have ht := congrArg (fun p : Ground ι => p.coeff v) h
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero, sum_eq_single_of_mem I (mem_univ _)] at ht
  · exact hv ht
  · intro J _ hJ
    exact not_ne_iff.mp fun he => hJ (unique_shift _ _ _ _ (MvPolynomial.mem_support_iff.mpr he) (MvPolynomial.mem_support_iff.mpr hv))

def squarefree (I : Finset ι) := project ι (yMon I)

theorem independent : LinearIndependent (scalars ι) (squarefree (ι := ι)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  simp only [squarefree, scalar_action, ← map_sum] at hc
  exact coefficient_vanish c (reduced_zero (reduced_sum fun I _ => shifted_reduced (c I) I)
    (Ideal.Quotient.eq_zero_iff_mem.mp hc))

theorem spans :
    ⊤ ≤ Submodule.span (scalars ι) (Set.range (squarefree (ι := ι))) := by
  intro a _
  obtain ⟨p, ⟨hp, he⟩, _⟩ := unique_reduced a
  rw [← he, p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun v hv => ?_
  obtain ⟨I, c, hs⟩ := split_monomial v (p.coeff v) (hp v hv)
  rw [hs, ← scalar_action]
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨I, rfl⟩)

/-- An actual module basis, indexed by all subsets of the point set. -/
def coordinateBasis (ι : Type*) [Fintype ι] : Module.Basis (Finset ι) (scalars ι) (Coord ι) :=
  Module.Basis.mk independent spans

theorem coordinateBasis_apply (I : Finset ι) :
    coordinateBasis ι I = ∏ i ∈ I, project ι (genericY i) := by
  rw [coordinateBasis, Module.Basis.mk_apply, squarefree, yMon_product, map_prod]

end Free

section Mass

open scoped Pointwise

def absSum (p : Ground ι) := ∑ v ∈ p.support, (p.coeff v).natAbs

theorem weight_yExp (I : Finset ι) : yWeight (yExp I) = I.card := by
  simp [yWeight, yExp, map_sum, Finsupp.weight_single, yCount]

theorem degree_yExp (I : Finset ι) : degWeight (yExp I) = 2*I.card := by
  simp [degWeight, yExp, map_sum, Finsupp.weight_single, degreeWeight, yCount, mul_comm]

theorem weight_scalar (a : scalars ι) {v : Exps ι} (hv : v ∈ (a : Ground ι).support) :
    yWeight v = 0 := by
  rw [yWeight, Finsupp.weight_apply, Finsupp.sum]
  refine sum_eq_zero fun i _ => ?_
  cases i <;> simp [yCount, a.property v hv]

theorem shift_mass (a : scalars ι) (I : Finset ι) :
    mass ((a : Ground ι) * yMon I) = absSum (a : Ground ι) * 8^(4*I.card) := by
  have hsub : ((a : Ground ι) * yMon I).support ⊆
      (a : Ground ι).support.image (fun v => v + yExp I) := by
    intro v hv
    obtain ⟨u, hu, w, hw, rfl⟩ := mem_add.mp (MvPolynomial.support_mul _ _ hv)
    have he : w = yExp I := mem_singleton.mp (MvPolynomial.support_monomial_subset hw)
    exact mem_image.mpr ⟨u, hu, by rw [he]⟩
  rw [mass_superset _ hsub, sum_image (by intro u _ v _ huv; exact add_right_cancel huv),
    absSum, sum_mul]
  refine sum_congr rfl fun v hv => ?_
  rw [termMass, yMon, MvPolynomial.coeff_mul_monomial, mul_one, map_add,
    weight_scalar a hv, zero_add, weight_yExp]

variable [Fintype ι]

def assemble (c : Finset ι → scalars ι) : Ground ι :=
  ∑ I, (c I : Ground ι) * yMon I

theorem assemble_reduced (c : Finset ι → scalars ι) : Reduced (assemble c) :=
  reduced_sum fun I _ => shifted_reduced (c I) I

theorem assemble_coeff (c : Finset ι → scalars ι) (I : Finset ι) {v : Exps ι}
    (hv : v ∈ ((c I : Ground ι) * yMon I).support) :
    (assemble c).coeff v = ((c I : Ground ι) * yMon I).coeff v := by
  rw [assemble, MvPolynomial.coeff_sum]
  refine sum_eq_single_of_mem I (mem_univ _) ?_
  intro J _ hJ
  exact not_ne_iff.mp fun he => hJ (unique_shift _ _ _ _ (MvPolynomial.mem_support_iff.mpr he) hv)

/-- The monomial weight computes exactly the weighted sum over the
free basis of the absolute coefficient sums of the scalar polynomials. -/
theorem assemble_mass (c : Finset ι → scalars ι) :
    mass (assemble c) = ∑ I, absSum (c I : Ground ι) * 8^(4*I.card) := by
  let S (I : Finset ι) := ((c I : Ground ι) * yMon I).support
  have hd : (↑(univ : Finset (Finset ι)) : Set (Finset ι)).PairwiseDisjoint S := by
    intro I _ J _ hIJ
    exact disjoint_left.mpr fun _ hi hj => hIJ (unique_shift _ _ _ _ hi hj)
  have hsub : (assemble c).support ⊆ univ.biUnion S := MvPolynomial.support_sum
  rw [mass_superset _ hsub, sum_biUnion hd]
  refine sum_congr rfl fun I _ => ?_
  rw [← shift_mass, mass]
  exact sum_congr rfl fun _ hv => by rw [assemble_coeff c I hv]

theorem assemble_degree (c : Finset ι → scalars ι) {d n : ℕ} (h : Bound (assemble c) d n)
    (I : Finset ι) (v : Exps ι) (hv : v ∈ (c I : Ground ι).support) :
    degWeight v + 2*I.card ≤ d := by
  have hs : v + yExp I ∈ ((c I : Ground ι)*yMon I).support := by
    rw [MvPolynomial.mem_support_iff, yMon, MvPolynomial.coeff_mul_monomial, mul_one]
    exact MvPolynomial.mem_support_iff.mp hv
  have ha : v + yExp I ∈ (assemble c).support := by
    rw [MvPolynomial.mem_support_iff, assemble_coeff c I hs]
    exact MvPolynomial.mem_support_iff.mp hs
  rw [← degree_yExp, ← map_add]
  exact h.deg _ ha

theorem assemble_repr (a : Coord ι) :
    project ι (assemble ((coordinateBasis ι).repr a)) = a := by
  have h := (coordinateBasis ι).sum_repr a
  simp only [coordinateBasis, Module.Basis.mk_apply, squarefree, scalar_action, ← map_sum] at h
  exact h

end Mass

section Heights

variable [Fintype ι] [LinearOrder ι]

/-- An integer polynomial coefficient of the actual squarefree basis
expansion of D^(H^2) times the confluent value. -/
def freeCoefficient (H : ℕ) (m : ι → ℕ) (pos : ι → Bool) (d : Rows m → ℕ)
    (I : Finset ι) : Ground ι :=
  ((coordinateBasis ι).repr (clearedClass H m pos d) I : scalars ι)

theorem freeCoefficient_expansion (H : ℕ) (m : ι → ℕ) (pos : ι → Bool) (d : Rows m → ℕ) :
    (∑ I, project ι (freeCoefficient H m pos d I) * ∏ i ∈ I, project ι (genericY i)) =
      clearedClass H m pos d := by
  have h := assemble_repr (clearedClass H m pos d)
  simp only [assemble, yMon_product, map_sum, map_mul, map_prod] at h
  exact h

/-- The mass and degree estimates in the squarefree basis itself.
The termwise bound includes the degree contributed by Y_I. -/
theorem freeCoefficient_bounds (H : ℕ) (m : ι → ℕ) (hH : ∑ i, m i ≤ H)
    (pos : ι → Bool) (d : Rows m → ℕ) (hd : ∀ j, d j ≤ ∑ i, m i) :
    (∀ I, ∀ v ∈ (freeCoefficient H m pos d I).support,
      degWeight v + 2*I.card ≤ 24*(Fintype.card ι)^2*H^2) ∧
    (∑ I, absSum (freeCoefficient H m pos d I) * 8^(4*I.card)) ≤
      8^(40*(Fintype.card ι)^2*H^2) := by
  obtain ⟨p, hp, hB, hrel⟩ := reducedIntegralNet H m hH pos d hd
  have he : project ι p = clearedClass H m pos d := Ideal.Quotient.eq.mpr hrel
  let c := (coordinateBasis ι).repr (clearedClass H m pos d)
  have hpc : p = assemble c := reduced_injective hp (assemble_reduced c)
    (he.trans (assemble_repr _).symm)
  rw [hpc] at hB
  refine ⟨assemble_degree c hB, ?_⟩
  exact (assemble_mass c).symm.le.trans (Bound.size hB)

theorem freeCoefficient_totalDegree (H : ℕ) (m : ι → ℕ) (hH : ∑ i, m i ≤ H)
    (pos : ι → Bool) (d : Rows m → ℕ) (hd : ∀ j, d j ≤ ∑ i, m i) (I : Finset ι) :
    (freeCoefficient H m pos d I).totalDegree ≤ 24*(Fintype.card ι)^2*H^2 := by
  have h := (freeCoefficient_bounds H m hH pos d hd).1 I
  exact Bound.totalDegree (p := freeCoefficient H m pos d I)
    (n := mass (freeCoefficient H m pos d I))
    ⟨fun v hv => (Nat.le_add_right _ _).trans (h v hv), le_rfl⟩

/-- With the ordinary pole list, this simultaneously identifies the
localized net value and controls all free-basis coefficients. -/
theorem confluent_height (H : ℕ) (m : ι → ℕ) (hH : ∑ i, m i ≤ H) (pos : ι → Bool)
    (e : Rows m ≃ Fin (∑ i, m i)) :
    let d := poleList e
    let c := freeCoefficient H m pos d
    algebraMap (Coord ι) (OpenRing ι)
      (∑ I, project ι (c I) * ∏ i ∈ I, project ι (genericY i)) =
      algebraMap (Coord ι) (OpenRing ι) (denominator ι)^(H^2) * openValue m pos d ∧
    (∀ I, ∀ v ∈ (c I).support, degWeight v + 2*I.card ≤ 24*(Fintype.card ι)^2*H^2) ∧
    (∑ I, absSum (c I) * 8^(4*I.card)) ≤ 8^(40*(Fintype.card ι)^2*H^2) := by
  dsimp only
  rw [freeCoefficient_expansion]
  exact ⟨openValue_cleared m pos _ H hH,
    freeCoefficient_bounds H m hH pos _ (poleList_le e)⟩

end Heights

section Signed

def multiplicity (v : ι → ℤ) (i : ι) := (v i).natAbs

def branch (v : ι → ℤ) (i : ι) := decide (0 ≤ v i)

theorem signed_multiplicity (v : ι → ℤ) (i : ι) :
    sign (branch v i) * (multiplicity v i : ℤ) = v i := by
  by_cases h : 0 ≤ v i
  · simp [branch, sign, multiplicity, h, abs_of_nonneg h]
  · simp [branch, sign, multiplicity, h, abs_of_neg (lt_of_not_ge h)]

variable [Fintype ι] [LinearOrder ι]

/-- Lexicographic rows indexed first by the point and then by jet order. -/
def lexColumns (m : ι → ℕ) : Rows m ≃ Fin (∑ i, m i) :=
  (toLex : Rows m ≃ Lex (Rows m)).trans
    (Fintype.orderIsoFinOfCardEq (Lex (Rows m)) (by
      rw [← card_rows m]
      exact Fintype.card_congr ofLex)).symm.toEquiv

def signedOrders (v : ι → ℤ) : Rows (multiplicity v) → ℕ :=
  poleList (lexColumns (multiplicity v))

/-- For the zero vector the net value is zero, even though the
determinant of a matrix with no rows is one. -/
def signedValue (v : ι → ℤ) : OpenRing ι :=
  if v = 0 then 0 else openValue (multiplicity v) (branch v) (signedOrders v)

def signedCoefficient (H : ℕ) (v : ι → ℤ) (I : Finset ι) : Ground ι :=
  if v = 0 then 0 else freeCoefficient H (multiplicity v) (branch v) (signedOrders v) I

theorem signed_zero : signedValue (0 : ι → ℤ) = 0 := by simp [signedValue]

theorem signed_coefficient_scalar (H : ℕ) (v : ι → ℤ) (I : Finset ι) :
    signedCoefficient H v I ∈ scalars ι := by
  unfold signedCoefficient
  split
  · exact (scalars ι).zero_mem
  · exact ((coordinateBasis ι).repr (clearedClass H (multiplicity v) (branch v)
      (signedOrders v)) I).property

/-- The height statement for all signed index vectors, using the
confluent formula for nonzero indices and the separate zero convention. -/
theorem signed_height (H : ℕ) (v : ι → ℤ) (hH : ∑ i, (v i).natAbs ≤ H) :
    let c := signedCoefficient H v
    algebraMap (Coord ι) (OpenRing ι)
      (∑ I, project ι (c I) * ∏ i ∈ I, project ι (genericY i)) =
      algebraMap (Coord ι) (OpenRing ι) (denominator ι)^(H^2) * signedValue v ∧
    (∀ I, ∀ w ∈ (c I).support, degWeight w + 2*I.card ≤ 24*(Fintype.card ι)^2*H^2) ∧
    (∑ I, absSum (c I) * 8^(4*I.card)) ≤ 8^(40*(Fintype.card ι)^2*H^2) := by
  by_cases hv : v = 0
  · simp [hv, signedCoefficient, signedValue, absSum]
  simp only [signedCoefficient, signedValue, if_neg hv]
  exact confluent_height H (multiplicity v) hH (branch v) (lexColumns (multiplicity v))

theorem evaluate_signedValue (W : WeierstrassCurve A) (x y : ι → A)
    (hpt : ∀ i, W.toAffine.Equation (x i) (y i)) (hD : IsUnit (D W x))
    (v : ι → ℤ) (hv : v ≠ 0) (η : ι → PowerSeries A)
    (h0 : ∀ i, PowerSeries.coeff 0 (η i) = ordinate W (x i) (y i) (branch v i))
    (he : ∀ i, (W.map PowerSeries.C).toAffine.Equation
      (PowerSeries.C (x i) + PowerSeries.X) (η i)) :
    atOpenPoints W x y hpt hD (signedValue v) =
      prefactor (multiplicity v) W x y (branch v) *
        (actual (multiplicity v) x η (signedOrders v)).det *
        Ring.inverse (pairProduct x (pairExponent (multiplicity v) (branch v))) := by
  rw [signedValue, if_neg hv]
  exact evaluate_openValue W x y hpt hD _ _ _ η h0 he

end Signed

end ECIdentity.JetSpecialize

end

#print axioms ECIdentity.JetSpecialize.expandAt_X
#print axioms ECIdentity.JetSpecialize.retract
#print axioms ECIdentity.JetSpecialize.lift_product_degree
#print axioms ECIdentity.JetSpecialize.expandAt_degree
#print axioms ECIdentity.JetSpecialize.kernel_step
#print axioms ECIdentity.JetSpecialize.expand_new
#print axioms ECIdentity.JetSpecialize.expand_old
#print axioms ECIdentity.JetSpecialize.extend_new
#print axioms ECIdentity.JetSpecialize.extend_old
#print axioms ECIdentity.JetSpecialize.domain_witness
#print axioms ECIdentity.JetSpecialize.reduce_any
#print axioms ECIdentity.JetSpecialize.reduced_sub
#print axioms ECIdentity.JetSpecialize.reduced_constant
#print axioms ECIdentity.JetSpecialize.exact_kernel
#print axioms ECIdentity.JetSpecialize.prime_relations
#print axioms ECIdentity.JetSpecialize.coordinate_domain
#print axioms ECIdentity.JetSpecialize.reduced_zero
#print axioms ECIdentity.JetSpecialize.reduced_injective
#print axioms ECIdentity.JetSpecialize.unique_reduced
#print axioms ECIdentity.JetSpecialize.coordinate_charZero
#print axioms ECIdentity.JetSpecialize.integer_regular
#print axioms ECIdentity.JetSpecialize.reduced_small
#print axioms ECIdentity.JetSpecialize.polynomial_E_ne_zero
#print axioms ECIdentity.JetSpecialize.polynomial_difference_ne_zero
#print axioms ECIdentity.JetSpecialize.project_E_ne_zero
#print axioms ECIdentity.JetSpecialize.project_difference_ne_zero
#print axioms ECIdentity.JetSpecialize.denominator_ne_zero
#print axioms ECIdentity.JetSpecialize.localization_injective
#print axioms ECIdentity.JetSpecialize.denominator_unit
#print axioms ECIdentity.JetSpecialize.unit_D_iff
#print axioms ECIdentity.JetSpecialize.family_equation
#print axioms ECIdentity.JetSpecialize.family_D
#print axioms ECIdentity.JetSpecialize.confluent_exists
#print axioms ECIdentity.JetSpecialize.Confluent.cleared
#print axioms ECIdentity.JetSpecialize.confluent_unique
#print axioms ECIdentity.JetSpecialize.openValue_spec
#print axioms ECIdentity.JetSpecialize.openValue_cleared
#print axioms ECIdentity.JetSpecialize.independent_of_bound
#print axioms ECIdentity.JetSpecialize.specialize_openValue
#print axioms ECIdentity.JetSpecialize.atPoints_mk
#print axioms ECIdentity.JetSpecialize.atPoints_D
#print axioms ECIdentity.JetSpecialize.atOpenPoints_mk
#print axioms ECIdentity.JetSpecialize.evaluate_openValue
#print axioms ECIdentity.JetSpecialize.unique_bounded_integral
#print axioms ECIdentity.JetSpecialize.yExp_y
#print axioms ECIdentity.JetSpecialize.yExp_other
#print axioms ECIdentity.JetSpecialize.yMon_product
#print axioms ECIdentity.JetSpecialize.scalar_action
#print axioms ECIdentity.JetSpecialize.shifted_support
#print axioms ECIdentity.JetSpecialize.shifted_reduced
#print axioms ECIdentity.JetSpecialize.unique_shift
#print axioms ECIdentity.JetSpecialize.yMon_ne_zero
#print axioms ECIdentity.JetSpecialize.split_monomial
#print axioms ECIdentity.JetSpecialize.coefficient_vanish
#print axioms ECIdentity.JetSpecialize.independent
#print axioms ECIdentity.JetSpecialize.spans
#print axioms ECIdentity.JetSpecialize.coordinateBasis_apply
#print axioms ECIdentity.JetSpecialize.weight_yExp
#print axioms ECIdentity.JetSpecialize.degree_yExp
#print axioms ECIdentity.JetSpecialize.weight_scalar
#print axioms ECIdentity.JetSpecialize.shift_mass
#print axioms ECIdentity.JetSpecialize.assemble_reduced
#print axioms ECIdentity.JetSpecialize.assemble_coeff
#print axioms ECIdentity.JetSpecialize.assemble_mass
#print axioms ECIdentity.JetSpecialize.assemble_degree
#print axioms ECIdentity.JetSpecialize.assemble_repr
#print axioms ECIdentity.JetSpecialize.freeCoefficient_expansion
#print axioms ECIdentity.JetSpecialize.freeCoefficient_bounds
#print axioms ECIdentity.JetSpecialize.freeCoefficient_totalDegree
#print axioms ECIdentity.JetSpecialize.confluent_height
#print axioms ECIdentity.JetSpecialize.signed_multiplicity
#print axioms ECIdentity.JetSpecialize.signed_zero
#print axioms ECIdentity.JetSpecialize.signed_coefficient_scalar
#print axioms ECIdentity.JetSpecialize.signed_height
#print axioms ECIdentity.JetSpecialize.evaluate_signedValue
