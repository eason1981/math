import ECIdentity.Flatten

/-!
# Explicit exponents for the ordinary factors and regular quotients

The tag order is the order of `Joint.bases`. Every ordinary and quotient
factor uses the same list, with zero powers in unused positions.
-/

noncomputable section
namespace ECIdentity.ExplicitPowers

open Finset ECIdentity.Joint
open ECIdentity.Boxes (zp)
open ECIdentity.Scales (chooseTwo argument mixed thetaScale quotientScale)
open ECIdentity.Digits (Word IntAffine)
open ECIdentity.Duplication (degree)

variable {ι R : Type*} {B d h k a K : ℕ}

def T (s : Mode k) (p : Point B d h k) : ℕ :=
  (∑ i, degree (p.2.1 i)) + ∑ j, tExp (s j) (p.2.2 j)

def externalE (Q : Fin a → ℤ) : Tag ι a → ℤ :=
  Sum.elim (fun _ => 0)
    (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) Q)))

variable [Fintype ι] [LinearOrder ι]

def ordinaryE (v : ι → ℤ) (l : ℤ) : Tag ι a → ℤ :=
  Sum.elim (fun i : Fin 3 => if i.val = 0 then l else if i.val = 1 then Scales.D v - 1 else 0)
    (Sum.elim (fun i => chooseTwo (v i) + v i * l)
      (Sum.elim (fun i => -Scales.A v i)
        (Sum.elim (fun r => -Scales.B v r.1 r.2) (fun _ => 0))))

def quotientE (v : ι → ℤ) (b : ℕ) (m : Fin 4) (p : Triple) : Tag ι a → ℤ :=
  Sum.elim (fun i : Fin 3 => if i.val = 0 then signExp m p
    else if i.val = 1 then ((b:ℤ)^2 - 1) * Scales.D v else -1)
    (Sum.elim (fun i => chooseTwo ((b:ℤ) * v i) - chooseTwo (v i) + v i * argExp b m p)
      (Sum.elim (fun i => (1 - (b:ℤ)^2) * Scales.A v i)
        (Sum.elim (fun r => (1 - (b:ℤ)^2) * Scales.B v r.1 r.2) (fun _ => 0))))

def E (b : Fin k → ℕ) (v : Fin h → Word B d → ι → ℤ) (w : Fin k → Word B d → ι → ℤ)
    (Q : Fin a → Word B d → ℤ) (s : Mode k) (i : Tag ι a) (p : Point B d h k) : ℤ :=
  (∑ l, ordinaryE (v l p.1) (p.2.1 l) i) +
    (∑ j, quotientE (w j p.1) (b j) (s j) (p.2.2 j) i) +
    externalE (fun r => Q r p.1) i

/-- A degree certificate on the original structured box. Shifts may
be zero on all external tags. -/
def Fits (K : ℕ) (b : Fin k → ℕ) (v : Fin h → Word B d → ι → ℤ)
    (w : Fin k → Word B d → ι → ℤ) (Q : Fin a → Word B d → ℤ)
    (J : Tag ι a → ℕ) (D : ℕ) : Prop :=
  ∀ s (u : Word B d) l, ∀ p ∈ jointBox K h b s (Digits.box u l),
    (∀ i, -(J i : ℤ) ≤ E b v w Q s i p) ∧
      (T s p : ℤ) + ∑ i, (E b v w Q s i p + 2 * (J i : ℤ)) ≤ (D : ℤ)

/-- The last summand is the external weight alone. -/
@[simp] theorem E_external (b : Fin k → ℕ) (v : Fin h → Word B d → ι → ℤ)
    (w : Fin k → Word B d → ι → ℤ) (Q : Fin a → Word B d → ℤ)
    (s : Mode k) (i : Fin a) (p : Point B d h k) :
    E b v w Q s (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) p = Q i p.1 := by
  simp [E, ordinaryE, quotientE, externalE]

section Products

variable [CommRing R]

theorem ordinary_prod (A : Bases R ι a) (v : ι → ℤ) (l : ℤ) :
    ∏ i, bases A i ^ ordinaryE v l i =
      thetaScale v A.g A.U A.x A.y * ((-1 : Rˣ)^l * (argument v A.U)^l) := by
  simp only [bases, ordinaryE, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.prod_prod_type]
  simp [Fin.prod_univ_succ]
  simp only [thetaScale, argument, mixed, zpow_add, zpow_mul, prod_mul_distrib,
    prod_zpow, mul_inv]
  simp only [mul_assoc, mul_left_comm, mul_comm]

theorem quotient_prod (A : Bases R ι a) (v : ι → ℤ) (b : ℕ) (m : Fin 4) (p : Triple) :
    ∏ i, bases A i ^ quotientE v b m p i =
      quotientScale b v A.g A.U A.x A.y * (A.lam⁻¹ *
        ((-1 : Rˣ)^signExp m p * (argument v A.U)^argExp b m p)) := by
  simp only [bases, quotientE, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.prod_prod_type]
  simp [Fin.prod_univ_succ]
  have hx (x : Rˣ) (e : ℤ) :
      x ^ ((1-(b:ℤ)^2) * e) = (x^e)^(1-(b:ℤ)^2) := zpow_mul' _ _ _
  simp only [hx]
  simp only [quotientScale, argument, mixed, zpow_add, zpow_mul, prod_mul_distrib,
    prod_zpow, mul_zpow]
  simp only [mul_assoc, mul_left_comm, mul_comm]

omit [LinearOrder ι] in
theorem external_prod (A : Bases R ι a) (Q : Fin a → ℤ) :
    ∏ i, bases A i ^ externalE Q i = ∏ i, A.c i ^ Q i := by
  simp [bases, externalE, Fintype.prod_sum_type]

end Products

section Combination
variable [CommRing R]

def mon (A : Bases R ι a) (e : Tag ι a → ℤ) : R :=
  ∏ i, zp (bases A i) (e i)

omit [LinearOrder ι] in
lemma mon_prod (A : Bases R ι a) (e : Tag ι a → ℤ) :
    mon A e = ↑(∏ i, bases A i ^ e i) :=
  (map_prod (Units.coeHom R) (fun i => bases A i ^ e i) univ).symm

omit [LinearOrder ι] in
lemma mon_add (A : Bases R ι a) (e f : Tag ι a → ℤ) :
    mon A (fun i => e i + f i) = mon A e * mon A f := by
  simp only [mon, Boxes.zp_add, prod_mul_distrib]

omit [LinearOrder ι] in
lemma mon_sum {α : Type*} [Fintype α] (A : Bases R ι a) (e : α → Tag ι a → ℤ) :
    mon A (fun i => ∑ j, e j i) = ∏ j, mon A (e j) := by
  simp only [mon_prod, ← Scales.pow_sum]
  rw [prod_comm]
  exact map_prod (Units.coeHom R) (fun j => ∏ i, bases A i ^ e j i) univ

theorem ordinary_eq (t : R) (A : Bases R ι a) (v : ι → ℤ) (l : ℤ) :
    ordinaryTerm t A v l = t^degree l * mon A (ordinaryE v l) := by
  rw [mon_prod, ordinary_prod]
  simp only [ordinaryTerm, zp, Units.val_mul]
  ring

theorem quotient_eq (t : R) (A : Bases R ι a) (v : ι → ℤ) (b : ℕ)
    (m : Fin 4) (p : Triple) :
    quotientTerm t A b v m p = t^tExp m p * mon A (quotientE v b m p) := by
  rw [mon_prod, quotient_prod]
  simp only [quotientTerm, tripleTerm, zp, Units.val_mul]
  ring

omit [LinearOrder ι] in
theorem external_eq (A : Bases R ι a) (Q : Fin a → ℤ) :
    external A Q = mon A (externalE Q) := by
  rw [mon_prod, external_prod]
  exact (map_prod (Units.coeHom R) (fun i => A.c i ^ Q i) univ).symm

end Combination

/-- The explicit exponent arrays evaluate the same structured summand,
including repeated units and terms with vanishing theta factors. -/
theorem joint_eq [CommRing R] (t : R) (A : Bases R ι a) (b : Fin k → ℕ)
    (v : Fin h → Word B d → ι → ℤ) (w : Fin k → Word B d → ι → ℤ)
    (Q : Fin a → Word B d → ℤ) (s : Mode k) (p : Point B d h k) :
    jointTerm t A b v w Q s p =
      t^T s p * ∏ i, zp (bases A i) (E b v w Q s i p) := by
  change _ = t^T s p * mon A (fun i => E b v w Q s i p)
  simp only [jointTerm, T, E, ordinary_eq, quotient_eq, external_eq, prod_mul_distrib,
    prod_pow_eq_pow_sum, pow_add, mon_add, mon_sum]
  ring

/-! ## Integer-valued quadratic certificates in all coordinates -/

omit [LinearOrder ι] [Fintype ι] in
theorem T_poly (s : Mode k) :
    Poly jointVec 2 (fun p : Point B d h k => (T s p : ℤ)) := by
  simp only [T, Nat.cast_add, Nat.cast_sum]
  refine Poly.add ?_ ?_
  · refine Poly.sum (p:=fun (l : Fin h) (p : Point B d h k) =>
      (degree (p.2.1 l) : ℤ)) ?_
    exact fun l => (ordinary_affine l).thetaDegree
  · refine Poly.sum (p:=fun (j : Fin k) (p : Point B d h k) =>
      (tExp (s j) (p.2.2 j) : ℤ)) ?_
    exact fun j => t_quadratic (s j) j

theorem ordinaryE_poly {v : Word B d → ι → ℤ} (hv : ∀ r, IntAffine (fun z => v z r))
    (l : Fin h) (i : Tag ι a) :
    Poly jointVec 2 (fun p : Point B d h k => ordinaryE (v p.1) (p.2.1 l) i) := by
  let V (p : Point B d h k) := v p.1
  have hV : ∀ i, Poly jointVec 1 (fun p => V p i) := fun i => joint_affine (hv i)
  rcases i with i | i | i | ⟨i,j⟩ | i
  · simp only [ordinaryE, Sum.elim_inl]
    split_ifs
    · exact (ordinary_affine l).mono (by decide : 1 ≤ 2)
    · exact (D_quadratic hV).sub (Poly.const 1)
    · exact Poly.const 0
  · exact (hV i).choose.add ((hV i).mul (ordinary_affine l))
  · exact (A_quadratic hV i).neg
  · exact (B_quadratic_pair hV i j).neg
  · exact Poly.const 0

theorem quotientE_poly {w : Word B d → ι → ℤ} (hw : ∀ r, IntAffine (fun z => w z r))
    (b : ℕ) (m : Fin 4) (j : Fin k) (i : Tag ι a) :
    Poly jointVec 2 (fun p : Point B d h k => quotientE (w p.1) b m (p.2.2 j) i) := by
  let V (p : Point B d h k) := w p.1
  have hV : ∀ i, Poly jointVec 1 (fun p => V p i) := fun i => joint_affine (hw i)
  rcases i with i | i | i | ⟨i,r⟩ | i
  · simp only [quotientE, Sum.elim_inl]
    split_ifs
    · exact (sign_affine m j).mono (by decide : 1 ≤ 2)
    · exact (D_quadratic hV).const_mul ((b:ℤ)^2-1)
    · exact Poly.const (-1)
  · exact (((hV i).const_mul b).choose.sub (hV i).choose).add
      ((hV i).mul (arg_affine b m j))
  · exact (A_quadratic hV i).const_mul (1-(b:ℤ)^2)
  · exact (B_quadratic_pair hV i r).const_mul (1-(b:ℤ)^2)
  · exact Poly.const 0

omit [Fintype ι] [LinearOrder ι] in
theorem externalE_poly {Q : Fin a → Word B d → ℤ} (hQ : ∀ i, Poly digitsVec 2 (Q i))
    (i : Tag ι a) :
    Poly jointVec 2 (fun p : Point B d h k => externalE (fun r => Q r p.1) i) := by
  rcases i with i | i | i | i | i
  · exact Poly.const 0
  · exact Poly.const 0
  · exact Poly.const 0
  · exact Poly.const 0
  · exact lift_digits (hQ i)

variable {v : Fin h → Word B d → ι → ℤ} {w : Fin k → Word B d → ι → ℤ}
variable {Q : Fin a → Word B d → ℤ}

theorem E_poly (b : Fin k → ℕ)
    (hv : ∀ l r, IntAffine (fun z => v l z r))
    (hw : ∀ j r, IntAffine (fun z => w j z r))
    (hQ : ∀ i, Poly digitsVec 2 (Q i))
    (s : Mode k) (i : Tag ι a) :
    Poly jointVec 2 (E b v w Q s i) := by
  unfold E
  refine Poly.add (Poly.add ?_ ?_) ?_
  · refine Poly.sum (p:=fun (l : Fin h) (p : Point B d h k) =>
      ordinaryE (v l p.1) (p.2.1 l) i) ?_
    exact fun l => ordinaryE_poly (v:=v l) (hv l) l i
  · refine Poly.sum (p:=fun (j : Fin k) (p : Point B d h k) =>
      quotientE (w j p.1) (b j) (s j) (p.2.2 j) i) ?_
    exact fun j => quotientE_poly (w:=w j) (hw j) (b j) (s j) j i
  · exact externalE_poly hQ i

/-! ## Flattening with the specified exponents -/

universe ν

/-- Choose extensions to the entire integer lattice. On every
structured point their values are fixed by the formulas above, even
outside the truncation boxes. No choice depends on a coefficient ring. -/
theorem explicit_family (K : ℕ) (b : Fin k → ℕ)
    (hv : ∀ l r, IntAffine (fun z => v l z r))
    (hw : ∀ j r, IntAffine (fun z => w j z r))
    (hQ : ∀ i, Poly digitsVec 2 (Q i)) :
    ∃ F : Flatten.Family.{ν} K b v w Q,
      (∀ s (p : Point B d h k), F.T s (jointVec p) = (T s p : ℤ)) ∧
      (∀ s i p, F.E s i (jointVec p) = E b v w Q s i p) := by
  choose n hn ent using fun s : Mode k =>
    (T_poly (B:=B) (d:=d) (h:=h) s).extend
  choose e he ene using fun s i => (E_poly b hv hw hQ s i).extend
  refine ⟨⟨n,e,hn,he,?_,?_⟩,ent,ene⟩
  · intro s u l z hz
    obtain ⟨p,_,rfl⟩ := flat_preimage K b s u l z hz
    rw [ent]
    exact Int.natCast_nonneg _
  · intro S _ t ht A hl u l
    rw [Flatten.weighted, joint_expansion ht A hl, Flatten.signedSum]
    refine sum_congr rfl fun s _ => ?_
    rw [← flat_sum K b s u l
      (fun z => t^(n s z).toNat * ∏ i, zp (bases A i) (e s i z))]
    refine sum_congr rfl fun p _ => ?_
    simp only [ent, ene, Int.toNat_natCast, joint_eq]

/-- The total power condition on structured points implies the ordinary
polynomial degree bound for one concrete family of flat boxes. -/
theorem family_of_fits (b : Fin k → ℕ)
    (hv : ∀ l r, IntAffine (fun z => v l z r))
    (hw : ∀ j r, IntAffine (fun z => w j z r))
    (hQ : ∀ i, Poly digitsVec 2 (Q i))
    {J : Tag ι a → ℕ} {D : ℕ} (hb : Fits K b v w Q J D) :
    ∃ F : Flatten.Family.{ν} K b v w Q, F.Bound J D := by
  obtain ⟨F,ht,he⟩ := explicit_family.{ν} K b hv hw hQ
  refine ⟨F,?_⟩
  intro s u l z hz
  obtain ⟨p,hp,rfl⟩ := flat_preimage K b s u l z hz
  simp only [Flatten.Family.total, ht, he]
  exact hb s u l p hp

/-! ## Exact shifts and representatives -/

variable {b : Fin k → ℕ} {J : Tag ι a → ℕ} {D : ℕ}

/-- Explicit final powers in the slot order of `Flatten.entries`. The
parameter is never shifted. The two copies of each unit carry E+J and
J, respectively. -/
def shiftedE (b : Fin k → ℕ) (v : Fin h → Word B d → ι → ℤ)
    (w : Fin k → Word B d → ι → ℤ) (Q : Fin a → Word B d → ℤ)
    (J : Tag ι a → ℕ) (s : Mode k) :
    Flatten.Slot (Tag ι a) → Point B d h k → ℤ :=
  Sum.elim (fun _ p => (T s p : ℤ))
    (Sum.elim (fun i p => E b v w Q s i p + (J i : ℤ)) (fun i _ => (J i : ℤ)))

theorem shiftedE_poly (b : Fin k → ℕ)
    (hv : ∀ l r, IntAffine (fun z => v l z r))
    (hw : ∀ j r, IntAffine (fun z => w j z r))
    (hQ : ∀ i, Poly digitsVec 2 (Q i))
    (J : Tag ι a → ℕ) (s : Mode k) (i : Flatten.Slot (Tag ι a)) :
    Poly jointVec 2 (shiftedE b v w Q J s i) := by
  rcases i with i | i | i
  · exact T_poly s
  · exact (E_poly b hv hw hQ s i).add (Poly.const _)
  · exact Poly.const _

theorem shiftedE_total {s : Mode k} {p : Point B d h k}
    (hj : ∀ i, -(J i : ℤ) ≤ E b v w Q s i p) :
    ((∑ i, (shiftedE b v w Q J s i p).toNat : ℕ) : ℤ) =
      (T s p : ℤ) + ∑ i, (E b v w Q s i p + 2 * (J i : ℤ)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
  simp only [shiftedE, Sum.elim_inl, Sum.elim_inr,
    Int.toNat_natCast, Nat.cast_add, Nat.cast_sum, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun i _ => by have := hj i; omega

theorem Fits.powers (hb : Fits K b v w Q J D)
    (s : Mode k) {u : Word B d} {l : Fin d} {p : Point B d h k}
    (hp : p ∈ jointBox K h b s (Digits.box u l)) :
    (∀ i, 0 ≤ shiftedE b v w Q J s i p) ∧
    ∑ i, (shiftedE b v w Q J s i p).toNat ≤ D := by
  obtain ⟨hj,hd⟩ := hb s u l p hp
  constructor
  · rintro (i | i | i)
    · exact Int.natCast_nonneg _
    · change 0 ≤ E b v w Q s i p + (J i : ℤ)
      have := hj i
      omega
    · exact Int.natCast_nonneg _
  · have := shiftedE_total hj
    omega

theorem shiftedE_eval [CommRing R] (t : R) (A : Bases R ι a) {s : Mode k}
    {p : Point B d h k} (hj : ∀ i, -(J i : ℤ) ≤ E b v w Q s i p) :
    ∏ i, Flatten.entries t (bases A) i ^ (shiftedE b v w Q J s i p).toNat =
      jointTerm t A b v w Q s p := by
  rw [joint_eq, shift_product (bases A) (fun i => E b v w Q s i p) J hj]
  simp only [Flatten.entries, shiftedE, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.prod_unique, Int.toNat_natCast]

open ECIdentity.Flatten (Jet entries rep)
open ECIdentity.Uniqueness (cut)

section Representatives

variable {L : Type*} [CommRing L]

/-- Ordinary polynomial on the structured box. No quotient reduction
is performed on the products of the degree-K representatives. -/
def ordinaryBox (t : Jet L K) (A : Bases (Jet L K) ι a) (b : Fin k → ℕ)
    (v : Fin h → Word B d → ι → ℤ) (w : Fin k → Word B d → ι → ℤ)
    (Q : Fin a → Word B d → ℤ) (J : Tag ι a → ℕ) (s : Mode k)
    (u : Word B d) (l : Fin d) : Polynomial L :=
  ∑ p ∈ jointBox K h b s (Digits.box u l),
    ∏ i, rep (entries t (bases A) i) ^ (shiftedE b v w Q J s i p).toNat

theorem Fits.degree (hb : Fits K b v w Q J D) (t : Jet L K) (A : Bases (Jet L K) ι a)
    (s : Mode k) (u : Word B d) (l : Fin d) :
    (ordinaryBox t A b v w Q J s u l).natDegree ≤ K*D :=
  Branches.ordinary_degree K D (jointBox K h b s (Digits.box u l)) univ
    (fun i => Flatten.seriesLift (entries t (bases A) i))
    (fun p i => (shiftedE b v w Q J s i p).toNat) (fun _ hp => (hb.powers s hp).2)

theorem Fits.cut_box (hb : Fits K b v w Q J D) (t : Jet L K) (A : Bases (Jet L K) ι a)
    (s : Mode k) (u : Word B d) (l : Fin d) :
    cut L K (ordinaryBox t A b v w Q J s u l : PowerSeries L) =
      ∑ p ∈ jointBox K h b s (Digits.box u l), jointTerm t A b v w Q s p := by
  rw [ordinaryBox, ← Polynomial.coeToPowerSeries.ringHom_apply]
  simp only [map_sum, map_prod, map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Flatten.cut_rep]
  exact sum_congr rfl fun p hp => shiftedE_eval t A (hb s u l p hp).1

/-- Summing all choices and then reducing agrees with the original
weighted sum. No lower bound on the field size is required for this
identity. -/
theorem Fits.cut_sum (hb : Fits K b v w Q J D) {t : Jet L K}
    (ht : t^(K+1) = 0) (A : Bases (Jet L K) ι a)
    (hl : A.lam.val = Boxes.jacobi K t) (u : Word B d) (l : Fin d) :
    cut L K (∑ s, (ordinaryBox t A b v w Q J s u l : PowerSeries L)) =
      Flatten.weighted ht A b v w Q u l := by
  rw [map_sum, Flatten.weighted, joint_expansion ht A hl]
  exact sum_congr rfl fun s _ => hb.cut_box t A s u l

end Representatives

/-- The lattice polynomials give exactly these ordinary representatives
on every structured point. Their extension outside the boxes does not
affect interpolation. -/
theorem explicit_polynomials (b : Fin k → ℕ)
    (hv : ∀ l r, IntAffine (fun z => v l z r))
    (hw : ∀ j r, IntAffine (fun z => w j z r))
    (hQ : ∀ i, Poly digitsVec 2 (Q i)) (J : Tag ι a → ℕ) :
    ∃ P : Mode k → Flatten.Slot (Tag ι a) → (Axis d h k → ℤ) → ℤ,
      (∀ s i, Poly id 2 (P s i)) ∧
      (∀ s i p, P s i (jointVec p) = shiftedE b v w Q J s i p) ∧
      ∀ {L : Type ν} [CommRing L] {K : ℕ} (t : Jet L K) (A : Bases (Jet L K) ι a)
        (s : Mode k) (u : Word B d) (l : Fin d),
        Flatten.ordinaryPoly (flatBox K h b s u l) (entries t (bases A)) (P s) =
          ordinaryBox t A b v w Q J s u l := by
  choose P hP he using fun s i => (shiftedE_poly b hv hw hQ J s i).extend
  refine ⟨P,hP,he,?_⟩
  intro L _ K t A s u l
  rw [Flatten.ordinaryPoly, ordinaryBox, ← flat_sum K b s u l
    (fun z => ∏ i, rep (entries t (bases A) i) ^ (P s i z).toNat)]
  exact sum_congr rfl fun p _ => prod_congr rfl fun i _ => by rw [he]

section Plans

variable {𝕜 : Type ν} [Field 𝕜] [Fintype 𝕜] [DecidableEq 𝕜] {t : Jet 𝕜 K}

/-- A concrete exponent bound suffices for ordinary interpolation of
each radix box independently. -/
theorem Fits.box_plan (hb : Fits K b v w Q J D)
    (hv : ∀ l r, IntAffine (fun z => v l z r))
    (hw : ∀ j r, IntAffine (fun z => w j z r))
    (hQ : ∀ i, Poly digitsVec 2 (Q i))
    (hcard : K*D + K*(1+2*Fintype.card (Tag ι a)) < Fintype.card 𝕜)
    (hn : t ≠ 0) (ht : t^(K+1) = 0) (A : Bases (Jet 𝕜 K) ι a)
    (hl : A.lam.val = Boxes.jacobi K t) (u : Word B d) (l : Fin d) :
    Flatten.Plan (Flatten.Slot (Tag ι a)) (fun s => flatBox K h b s u l) D
      (Flatten.weighted ht A b v w Q u l) := by
  obtain ⟨F,hF⟩ := family_of_fits.{ν} b hv hw hQ hb
  exact F.box_plan hF hcard hn ht A hl u l

/-- The very same budget and the same good nodes work for all the
radix boxes and all four-way mode choices in a full prefix. -/
theorem Fits.prefix_plan (hb : Fits K b v w Q J D)
    (hv : ∀ l r, IntAffine (fun z => v l z r))
    (hw : ∀ j r, IntAffine (fun z => w j z r))
    (hQ : ∀ i, Poly digitsVec 2 (Q i))
    (hcard : K*D + K*(1+2*Fintype.card (Tag ι a)) < Fintype.card 𝕜)
    (hn : t ≠ 0) (ht : t^(K+1) = 0) (A : Bases (Jet 𝕜 K) ι a)
    (hl : A.lam.val = Boxes.jacobi K t) (u : Word B d) :
    Flatten.Plan (Flatten.Slot (Tag ι a)) (Flatten.prefixBoxes K h b u) D
      (∑ l, Flatten.weighted ht A b v w Q u l) := by
  obtain ⟨F,hF⟩ := family_of_fits.{ν} b hv hw hQ hb
  exact F.prefix_plan hF hcard hn ht A hl u

end Plans

section Recovery

variable {𝕜 : Type*} [Field 𝕜] [DecidableEq 𝕜] {t : Jet 𝕜 K}

/-- A direct version for prescribed scalar data. The summands seen at
a node contain precisely the shifted exponents above. No relation is
assumed for scalar evaluations of independently lifted inverses. -/
theorem Fits.recover_sum (hb : Fits K b v w Q J D)
    (ht : t^(K+1) = 0) (A : Bases (Jet 𝕜 K) ι a)
    (hl : A.lam.val = Boxes.jacobi K t) (u : Word B d) (l : Fin d)
    (nodes : Finset 𝕜) (hc : K*D < nodes.card) (r : Mode k → 𝕜 → 𝕜)
    (hr : ∀ s x, x ∈ nodes → r s x =
      ∑ p ∈ jointBox K h b s (Digits.box u l),
        ∏ i, (rep (entries t (bases A) i)).eval x ^ (shiftedE b v w Q J s i p).toNat) :
    cut 𝕜 K (Flatten.reconstructed nodes r) = Flatten.weighted ht A b v w Q u l := by
  have hi (s : Mode k) :
      ordinaryBox t A b v w Q J s u l = Lagrange.interpolate nodes id (r s) := by
    refine Lagrange.eq_interpolate_of_eval_eq (r s) (Set.injOn_id _) ?_ ?_
    · refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
      rw [Nat.cast_lt]
      exact lt_of_le_of_lt (hb.degree t A s u l) hc
    · intro x hx
      simp only [ordinaryBox, Polynomial.eval_finsetSum, Polynomial.eval_prod,
        Polynomial.eval_pow, id_eq, hr s x hx]
  rw [← hb.cut_sum ht A hl u l, Flatten.reconstructed]
  simp_rw [hi]

end Recovery

#print axioms E_external
#print axioms ordinary_prod
#print axioms quotient_prod
#print axioms external_prod
#print axioms mon_prod
#print axioms mon_add
#print axioms mon_sum
#print axioms ordinary_eq
#print axioms quotient_eq
#print axioms external_eq
#print axioms joint_eq
#print axioms T_poly
#print axioms ordinaryE_poly
#print axioms quotientE_poly
#print axioms externalE_poly
#print axioms E_poly
#print axioms explicit_family
#print axioms family_of_fits
#print axioms shiftedE_poly
#print axioms shiftedE_total
#print axioms Fits.powers
#print axioms shiftedE_eval
#print axioms Fits.degree
#print axioms Fits.cut_box
#print axioms Fits.cut_sum
#print axioms explicit_polynomials
#print axioms Fits.box_plan
#print axioms Fits.prefix_plan
#print axioms Fits.recover_sum

end ECIdentity.ExplicitPowers
end
