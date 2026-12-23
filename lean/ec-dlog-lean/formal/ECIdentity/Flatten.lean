import ECIdentity.Joint
import ECIdentity.Branches
import ECIdentity.TateAddition

/-!
# From joint integer boxes to ordinary interpolation and jet recovery

The coefficient ring of a jet is an actual quotient by the first omitted
power of the variable. An evaluation at a nonzero scalar is applied only
to the unique low-degree polynomial representative of each base. Signed
unit exponents are shifted before the ordinary polynomial is formed.

`uniform_flat` chooses integral quadratic exponents simultaneously over
all coefficient rings. `joint_plan` supplies one finite field threshold
for all branches and prefix boxes. `series_recovery` derives the final
truncation for regular theta ratios, given correct scalar values at the
selected nodes. The finite maximum used for existence of a threshold
is not a running time bound. Explicit bounds can instead be supplied to
`Family.prefix_plan` or `plan_of_bounds`.
-/

noncomputable section
namespace ECIdentity.Flatten

open Finset Polynomial ECIdentity.Joint ECIdentity.Branches ECIdentity.Uniqueness
open PowerSeries (trunc)

variable {L σ β : Type*} {K : ℕ}

/-! ## Canonical finite representatives -/

abbrev Jet (L : Type*) [CommRing L] (K : ℕ) :=
  PowerSeries L ⧸ Ideal.span ({(PowerSeries.X : PowerSeries L)^(K+1)} : Set (PowerSeries L))

section Representatives
variable [CommRing L]

theorem cut_iff_trunc (K : ℕ) (f g : PowerSeries L) :
    cut L K f = cut L K g ↔ trunc (K+1) f = trunc (K+1) g := by
  rw [TateAddition.cut_eq_iff]
  constructor
  · intro h
    ext i
    rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc]
    split
    · exact h i (by assumption)
    · rfl
  · intro h i hi
    have e := congrArg (fun P : L[X] => P.coeff i) h
    rwa [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, if_pos hi, if_pos hi] at e

/-- A lift is chosen only to use the power series truncation library.
The resulting polynomial is independent of the lift. -/
def seriesLift (z : Jet L K) : PowerSeries L :=
  Classical.choose (show ∃ f, cut L K f = z from Ideal.Quotient.mk_surjective z)

@[simp] lemma lift_eq (z : Jet L K) : cut L K (seriesLift z) = z :=
  Classical.choose_spec (show ∃ f, cut L K f = z from Ideal.Quotient.mk_surjective z)

def rep (z : Jet L K) : L[X] := trunc (K+1) (seriesLift z)

theorem rep_eq_trunc {z : Jet L K} (f : PowerSeries L) (hf : cut L K f = z) :
    rep z = trunc (K+1) f :=
  (cut_iff_trunc K _ _).mp ((lift_eq z).trans hf.symm)

theorem rep_degree (z : Jet L K) : (rep z).natDegree ≤ K :=
  Nat.lt_succ_iff.mp (PowerSeries.natDegree_trunc_lt _ _)

@[simp] theorem cut_rep (z : Jet L K) : cut L K (rep z : PowerSeries L) = z := by
  calc
    _ = cut L K (seriesLift z) := by
      rw [cut_iff_trunc, rep, PowerSeries.trunc_trunc_of_le _ le_rfl]
    _ = _ := lift_eq z

theorem rep_unique (z : Jet L K) (p : L[X]) (hd : p.natDegree ≤ K)
    (he : cut L K (p : PowerSeries L) = z) : rep z = p := by
  rw [rep_eq_trunc _ he, PowerSeries.trunc_coe_eq_self (Nat.lt_succ_of_le hd)]

lemma rep_nonzero {z : Jet L K} (hz : z ≠ 0) : rep z ≠ 0 := by
  intro h
  have h' := cut_rep z
  rw [h] at h'
  exact hz (by simpa using h'.symm)

lemma nontrivial_jet [Nontrivial L] (K : ℕ) : Nontrivial (Jet L K) := by
  apply nontrivial_of_ne (cut L K 1) (cut L K 0)
  intro h
  have h₀ := (TateAddition.cut_eq_iff K _ _).mp h 0 (by omega)
  simp at h₀

/-- In the Tate family the coefficient of degree one is minus one.
Only its nonvanishing is used to obtain interpolation nodes. -/
lemma cut_parameter_ne_zero (t : PowerSeries L) (hK : 1 ≤ K)
    (h₁ : PowerSeries.coeff 1 t ≠ 0) : cut L K t ≠ 0 := by
  intro h
  rw [← map_zero (cut L K)] at h
  have he := (TateAddition.cut_eq_iff K _ _).mp h 1 (by omega)
  exact h₁ (by rw [he, map_zero])

/-- Multiplication by the common clearing factor takes place after the
box sums are reconstructed. -/
theorem trunc_with_factor (K : ℕ) (f g d : PowerSeries L) (v : Jet L K)
    (hf : cut L K f = v) (hg : cut L K g = cut L K d * v) :
    trunc (K+1) (d*f) = trunc (K+1) g := by
  rw [← cut_iff_trunc, map_mul, hf, hg]

end Representatives

/-! ## Ordinary interpolation for a single box -/

section Ordinary
variable [CommRing L] [Fintype β]

def values (u : β → Jet L K) (x : L) (i : β) := (rep (u i)).eval x

def Node (box : Finset (σ → ℤ)) (b : β → L) (p : β → (σ → ℤ) → ℤ) : L :=
  ∑ z ∈ box, ∏ i, b i ^ (p i z).toNat

def ordinaryPoly (box : Finset (σ → ℤ)) (u : β → Jet L K)
    (p : β → (σ → ℤ) → ℤ) : L[X] :=
  ∑ z ∈ box, ∏ i, (rep (u i)) ^ (p i z).toNat

theorem eval_ordinary (box : Finset (σ → ℤ)) (u : β → Jet L K)
    (p : β → (σ → ℤ) → ℤ) (x : L) :
    (ordinaryPoly box u p).eval x = Node box (values u x) p := by
  simp only [ordinaryPoly, Node, values, eval_finsetSum, eval_prod, eval_pow]

theorem degree_ordinary (box : Finset (σ → ℤ)) (u : β → Jet L K)
    (p : β → (σ → ℤ) → ℤ) (D : ℕ)
    (bound : ∀ z ∈ box, ∑ i, (p i z).toNat ≤ D) :
    (ordinaryPoly box u p).natDegree ≤ K*D :=
  ordinary_degree K D box univ (fun i => seriesLift (u i))
    (fun z i => (p i z).toNat) bound

theorem cut_ordinary (box : Finset (σ → ℤ)) (u : β → Jet L K)
    (p : β → (σ → ℤ) → ℤ) :
    cut L K (ordinaryPoly box u p : PowerSeries L) =
      ∑ z ∈ box, ∏ i, (u i)^(p i z).toNat := by
  rw [ordinaryPoly, ← Polynomial.coeToPowerSeries.ringHom_apply]
  simp only [map_sum, map_prod, map_pow, Polynomial.coeToPowerSeries.ringHom_apply, cut_rep]

end Ordinary

section Interpolation
variable [Field L] [DecidableEq L] [Fintype β]

/-- A single shared set of nodes suffices for every choice of exponents
with the same budget, since the avoidance condition depends only on u. -/
theorem good_nodes [Fintype L] (u : β → Jet L K) (D : ℕ)
    (hu : ∀ i, u i ≠ 0)
    (hcard : K*D + K*Fintype.card β < Fintype.card L) :
    ∃ nodes : Finset L, nodes.card = K*D+1 ∧ ∀ x ∈ nodes, ∀ i, values u x i ≠ 0 := by
  obtain ⟨nodes,hn,hg⟩ := enough_good_nodes K D univ
    (fun i => seriesLift (u i)) (fun i _ => rep_nonzero (hu i)) (by simpa using hcard)
  exact ⟨nodes,hn,fun x hx i => hg x hx i (mem_univ i)⟩

theorem interpolate_ordinary (box : Finset (σ → ℤ)) (u : β → Jet L K)
    (p : β → (σ → ℤ) → ℤ) (D : ℕ)
    (bound : ∀ z ∈ box, ∑ i, (p i z).toNat ≤ D)
    (nodes : Finset L) (hcard : K*D < nodes.card) (r : L → L)
    (hr : ∀ x ∈ nodes, r x = Node box (values u x) p) :
    Lagrange.interpolate nodes id r = ordinaryPoly box u p := by
  symm
  refine Lagrange.eq_interpolate_of_eval_eq r (Set.injOn_id _) ?_ ?_
  · refine lt_of_le_of_lt degree_le_natDegree ?_
    rw [Nat.cast_lt]
    exact lt_of_le_of_lt (degree_ordinary box u p D bound) hcard
  · intro x hx
    exact (eval_ordinary box u p x).trans (hr x hx).symm

/-- Node values are for the ordinary representatives. Only the output of
Lagrange interpolation is mapped to the quotient. -/
theorem recover_jet (box : Finset (σ → ℤ)) (u : β → Jet L K)
    (p : β → (σ → ℤ) → ℤ) (D : ℕ)
    (bound : ∀ z ∈ box, ∑ i, (p i z).toNat ≤ D)
    (nodes : Finset L) (hcard : K*D < nodes.card) (r : L → L)
    (hr : ∀ x ∈ nodes, r x = Node box (values u x) p) :
    cut L K (Lagrange.interpolate nodes id r : PowerSeries L) =
      ∑ z ∈ box, ∏ i, (u i)^(p i z).toNat := by
  have h := interpolate_then_truncate K D box univ (fun i => seriesLift (u i))
    (fun z i => (p i z).toNat) bound nodes hcard r hr
  rw [← cut_iff_trunc] at h
  simpa only [map_sum, map_prod, map_pow, lift_eq] using h

end Interpolation

/-! ## Simultaneous reconstruction for a finite family of modes -/

variable {μ ρ : Type*}

section Plans
variable [Field L] [DecidableEq L] [Fintype μ]

def reconstructed (nodes : Finset L) (r : μ → L → L) : PowerSeries L :=
  ∑ s, (Lagrange.interpolate nodes id (r s) : PowerSeries L)

/-- Data visible to a node evaluation theorem. A single list of bases
and a single set of nodes work for all modes. No answer is assumed for
any node in the definition. -/
def Plan (β : Type*) [Fintype β] (box : μ → Finset (σ → ℤ)) (D : ℕ)
    (answer : Jet L K) : Prop :=
  ∃ (u : β → Jet L K) (p : μ → β → (σ → ℤ) → ℤ) (nodes : Finset L),
    nodes.card = K*D+1 ∧
    (∀ x ∈ nodes, ∀ i, values u x i ≠ 0) ∧
    (∀ s i, Poly id 2 (p s i)) ∧
    (∀ s i z, z ∈ box s → 0 ≤ p s i z) ∧
    (∀ s z, z ∈ box s → ∑ i, (p s i z).toNat ≤ D) ∧
    (∀ s, (ordinaryPoly (box s) u (p s)).natDegree ≤ K*D) ∧
    ∀ r : μ → L → L,
      (∀ s x, x ∈ nodes → r s x = Node (box s) (values u x) (p s)) →
        cut L K (reconstructed nodes r) = answer

end Plans

/-! ## Shifting the unit powers before ordinary evaluation -/

/-- One parameter, all units, then all their inverses. Inverses are
taken in the jet ring before taking representatives. -/
abbrev Slot (ρ : Type*) := Unit ⊕ ρ ⊕ ρ

def entries {R : Type*} [CommRing R] (t : R) (u : ρ → Rˣ) : Slot ρ → R :=
  Sum.elim (fun _ => t) (Sum.elim (fun i => (u i : R)) (fun i => (↑(u i)⁻¹ : R)))

def powers (T : (σ → ℤ) → ℤ) (E : ρ → (σ → ℤ) → ℤ) (J : ρ → ℕ) :
    Slot ρ → (σ → ℤ) → ℤ :=
  Sum.elim (fun _ => T)
    (Sum.elim (fun i z => E i z + (J i : ℤ)) (fun i _ => (J i : ℤ)))

lemma entries_nonzero {R : Type*} [CommRing R] [Nontrivial R] {t : R}
    (ht : t ≠ 0) (u : ρ → Rˣ) (i : Slot ρ) : entries t u i ≠ 0 := by
  rcases i with i | i | i
  · exact ht
  · exact (u i).ne_zero
  · exact (u i)⁻¹.ne_zero

lemma powers_poly {T : (σ → ℤ) → ℤ} {E : ρ → (σ → ℤ) → ℤ} (J : ρ → ℕ)
    (hT : Poly id 2 T) (hE : ∀ i, Poly id 2 (E i)) (i : Slot ρ) :
    Poly id 2 (powers T E J i) := by
  rcases i with i | i | i
  · exact hT
  · exact (hE i).add (Poly.const _)
  · exact Poly.const _

lemma powers_nonneg {T : (σ → ℤ) → ℤ} {E : ρ → (σ → ℤ) → ℤ}
    {J : ρ → ℕ} {z : σ → ℤ} (hT : 0 ≤ T z) (hE : ∀ i, -(J i : ℤ) ≤ E i z)
    (i : Slot ρ) : 0 ≤ powers T E J i z := by
  rcases i with i | i | i
  · exact hT
  · change 0 ≤ E i z + (J i : ℤ)
    have := hE i
    omega
  · exact Int.natCast_nonneg (J i)

section Shift
variable [Fintype ρ]

lemma card_slots (ρ : Type*) [Fintype ρ] :
    Fintype.card (Slot ρ) = 1 + 2 * Fintype.card ρ := by
  simp only [Slot, Fintype.card_sum, Fintype.card_unit, two_mul]

/-- Each signed base contributes at most 2J powers of the chosen
representative and J powers of the representative of the inverse. -/
def budget (N : ℕ) (J : ρ → ℕ) := N + 3 * ∑ i, J i

theorem powers_bound {T : (σ → ℤ) → ℤ} {E : ρ → (σ → ℤ) → ℤ}
    {N : ℕ} {J : ρ → ℕ} {z : σ → ℤ}
    (hT : T z ≤ (N : ℤ)) (hE : ∀ i, |E i z| ≤ (J i : ℤ)) :
    ∑ i, (powers T E J i z).toNat ≤ budget N J := by
  have hs : (∑ i, (E i z + (J i : ℤ)).toNat) ≤ ∑ i, 2 * J i := by
    refine sum_le_sum fun i _ => ?_
    have := (abs_le.mp (hE i)).2
    omega
  rw [← Finset.mul_sum] at hs
  simp only [powers, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_unique, Int.toNat_natCast, budget]
  omega

/-- This identity is asserted in the jet ring and is never used to
cancel two independently truncated polynomials at a scalar node. -/
theorem prod_shift {R : Type*} [CommRing R] (t : R) (u : ρ → Rˣ)
    (T : (σ → ℤ) → ℤ) (E : ρ → (σ → ℤ) → ℤ)
    {J : ρ → ℕ} {z : σ → ℤ} (hE : ∀ i, -(J i : ℤ) ≤ E i z) :
    ∏ i, entries t u i ^ (powers T E J i z).toNat =
      t^(T z).toNat * ∏ i, Boxes.zp (u i) (E i z) := by
  rw [shift_product u (fun i => E i z) J hE]
  simp only [entries, powers, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.prod_unique, Int.toNat_natCast]

end Shift

section Signed
variable [Fintype ρ]

/-- A smaller total bound may be supplied, for example when the
external weights are already nonnegative and do not need a shift. -/
lemma powers_total {T : (σ → ℤ) → ℤ} {E : ρ → (σ → ℤ) → ℤ}
    {J : ρ → ℕ} {z : σ → ℤ} (hT : 0 ≤ T z) (hE : ∀ i, -(J i : ℤ) ≤ E i z) :
    ((∑ i, (powers T E J i z).toNat : ℕ) : ℤ) =
      T z + ∑ i, (E i z + 2 * (J i : ℤ)) := by
  simp only [powers, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_unique, Int.toNat_natCast, Nat.cast_add, Int.toNat_of_nonneg hT,
    Nat.cast_sum, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun i _ => by have := hE i; omega

def signedSum {R : Type*} [CommRing R] [Fintype μ] (box : μ → Finset (σ → ℤ))
    (t : R) (u : ρ → Rˣ) (T : μ → (σ → ℤ) → ℤ) (E : μ → ρ → (σ → ℤ) → ℤ) : R :=
  ∑ s, ∑ z ∈ box s, t^(T s z).toNat * ∏ i, Boxes.zp (u i) (E s i z)

end Signed

section Construction
variable [Field L] [Fintype L] [DecidableEq L] [Fintype μ]

theorem plan_of_unsigned [Fintype β] (box : μ → Finset (σ → ℤ))
    (u : β → Jet L K) (p : μ → β → (σ → ℤ) → ℤ) (D : ℕ) (answer : Jet L K)
    (hu : ∀ i, u i ≠ 0) (hp : ∀ s i, Poly id 2 (p s i))
    (hn : ∀ s i z, z ∈ box s → 0 ≤ p s i z)
    (hd : ∀ s z, z ∈ box s → ∑ i, (p s i z).toNat ≤ D)
    (he : answer = ∑ s, ∑ z ∈ box s, ∏ i, (u i)^(p s i z).toNat)
    (hcard : K*D + K*Fintype.card β < Fintype.card L) :
    Plan β box D answer := by
  obtain ⟨nodes,hc,hg⟩ := good_nodes u D hu hcard
  refine ⟨u,p,nodes,hc,hg,hp,hn,hd,fun s => degree_ordinary _ _ _ D (hd s),?_⟩
  intro r hr
  rw [reconstructed, map_sum, he]
  exact sum_congr rfl fun s _ =>
    recover_jet _ _ _ D (hd s) nodes (by omega) (r s) (hr s)

variable [Fintype ρ]

/-- One interpolation for each mode. Only the node values of the
unreduced polynomials enter the reconstruction. -/
theorem plan_of_signed (box : μ → Finset (σ → ℤ)) {t : Jet L K} (ht : t ≠ 0)
    (u : ρ → (Jet L K)ˣ) (T : μ → (σ → ℤ) → ℤ) (E : μ → ρ → (σ → ℤ) → ℤ)
    (J : ρ → ℕ) (D : ℕ) (hT : ∀ s, Poly id 2 (T s)) (hE : ∀ s i, Poly id 2 (E s i))
    (hn : ∀ s z, z ∈ box s → 0 ≤ T s z)
    (hJ : ∀ s i z, z ∈ box s → -(J i : ℤ) ≤ E s i z)
    (hd : ∀ s z, z ∈ box s → ∑ i, (powers (T s) (E s) J i z).toNat ≤ D)
    (hcard : K*D + K*(1+2*Fintype.card ρ) < Fintype.card L) :
    Plan (Slot ρ) box D (signedSum box t u T E) := by
  letI := nontrivial_jet (L:=L) K
  refine plan_of_unsigned box (entries t u) (fun s => powers (T s) (E s) J) D _
    (entries_nonzero ht u) (fun s => powers_poly J (hT s) (hE s)) ?_ hd ?_ ?_
  · intro s i z hz
    exact powers_nonneg (hn s z hz) (fun j => hJ s j z hz) i
  · unfold signedSum
    exact sum_congr rfl fun s _ => sum_congr rfl fun z hz =>
      (prod_shift t u (T s) (E s) (fun i => hJ s i z hz)).symm
  · rwa [card_slots]

theorem plan_of_bounds (box : μ → Finset (σ → ℤ)) {t : Jet L K} (ht : t ≠ 0)
    (u : ρ → (Jet L K)ˣ) (T : μ → (σ → ℤ) → ℤ) (E : μ → ρ → (σ → ℤ) → ℤ)
    (N : ℕ) (J : ρ → ℕ) (hT : ∀ s, Poly id 2 (T s)) (hE : ∀ s i, Poly id 2 (E s i))
    (hn : ∀ s z, z ∈ box s → 0 ≤ T s z)
    (hN : ∀ s z, z ∈ box s → T s z ≤ (N : ℤ))
    (hJ : ∀ s i z, z ∈ box s → |E s i z| ≤ (J i : ℤ))
    (hcard : K*budget N J + K*(1+2*Fintype.card ρ) < Fintype.card L) :
    Plan (Slot ρ) box (budget N J) (signedSum box t u T E) :=
  plan_of_signed box ht u T E J _ hT hE hn
    (fun s i z hz => (abs_le.mp (hJ s i z hz)).1)
    (fun s z hz => powers_bound (hN s z hz) (fun i => hJ s i z hz)) hcard

end Construction

/-! ## Naturality and uniformity in the coefficient ring -/

open ECIdentity.TateAddition (unitMap zp_map unitMap_val argument_map scale_map jacobi_map)
open ECIdentity.Scales (quotientScale quotient_eq)
open ECIdentity.Digits (Word IntAffine)

variable {ι : Type*} {a h k d B : ℕ}

section Naturality

variable {R S : Type*} [CommRing R] [CommRing S]

def mapBases (f : R →+* S) (A : Bases R ι a) : Bases S ι a where
  g := unitMap f A.g
  lam := unitMap f A.lam
  U := unitMap f ∘ A.U
  x := unitMap f ∘ A.x
  y i := unitMap f ∘ A.y i
  c := unitMap f ∘ A.c

lemma unitMap_neg_one (f : R →+* S) : unitMap f (-1 : Rˣ) = (-1 : Sˣ) := by
  ext
  simp [unitMap]

lemma map_base (f : R →+* S) (A : Bases R ι a) (i : Tag ι a) :
    unitMap f (bases A i) = bases (mapBases f A) i := by
  rcases i with i | i | i | i | i
  · simp only [bases, Sum.elim_inl, apply_ite (unitMap f), mapBases, unitMap_neg_one]
  all_goals rfl

variable [Fintype ι] [LinearOrder ι]

lemma map_jointTerm (f : R →+* S) (t : R) (A : Bases R ι a) (b : Fin k → ℕ)
    (v : Fin h → Word B d → ι → ℤ) (w : Fin k → Word B d → ι → ℤ)
    (Q : Fin a → Word B d → ℤ) (s : Mode k) (p : Point B d h k) :
    f (jointTerm t A b v w Q s p) =
      jointTerm (f t) (mapBases f A) b v w Q s p := by
  simp only [jointTerm, ordinaryTerm, quotientTerm, tripleTerm, external,
    map_mul, map_prod, map_pow, zp_map, ← unitMap_val, quotient_eq, map_inv,
    unitMap_neg_one, argument_map, scale_map, mapBases, Function.comp_apply]

end Naturality

/-- The exact weighted expression in one radix box and one vertical
coordinate branch. The common clearing factor is left outside. -/
def weighted {R : Type*} [CommRing R] [Fintype ι] [LinearOrder ι]
    {t : R} (ht : t^(K+1) = 0) (A : Bases R ι a) (b : Fin k → ℕ)
    (v : Fin h → Word B d → ι → ℤ) (w : Fin k → Word B d → ι → ℤ)
    (Q : Fin a → Word B d → ℤ) (u : Word B d) (l : Fin d) : R :=
  ∑ z ∈ Digits.box u l, (∏ i, ordinary K t A (v i z)) *
    (∏ j, quotient ht A (b j) (w j z)) * external A (fun r => Q r z)

theorem map_weighted {R S : Type*} [CommRing R] [CommRing S] [Fintype ι] [LinearOrder ι]
    (f : R →+* S) {t : R} (ht : t^(K+1) = 0) (A : Bases R ι a)
    (hl : A.lam.val = Boxes.jacobi K t) (b : Fin k → ℕ)
    (v : Fin h → Word B d → ι → ℤ) (w : Fin k → Word B d → ι → ℤ)
    (Q : Fin a → Word B d → ℤ) (u : Word B d) (l : Fin d) :
    f (weighted ht A b v w Q u l) =
      weighted (show (f t)^(K+1) = 0 by rw [← map_pow, ht, map_zero])
        (mapBases f A) b v w Q u l := by
  have hm : (mapBases f A).lam.val = Boxes.jacobi K (f t) := by
    change f A.lam.val = _
    rw [hl,jacobi_map]
  rw [weighted, weighted, joint_expansion ht A hl, joint_expansion _ _ hm]
  simp only [map_sum, map_jointTerm]

lemma map_signedSum {R S : Type*} [CommRing R] [CommRing S] [Fintype ι] [Fintype μ]
    (f : R →+* S) (box : μ → Finset (σ → ℤ)) (t : R) (A : Bases R ι a)
    (T : μ → (σ → ℤ) → ℤ) (E : μ → Tag ι a → (σ → ℤ) → ℤ) :
    f (signedSum box t (bases A) T E) =
      signedSum box (f t) (bases (mapBases f A)) T E := by
  simp only [signedSum, map_sum, map_mul, map_pow, map_prod, zp_map, map_base]

/-- All permissible coefficient data at a fixed order. The ring is
allowed to vary. The product over these data will ensure that the box
exponents are chosen before any auxiliary field or branch is fixed. -/
structure Sample (ι : Type*) (a K : ℕ) where
  carrier : Type*
  [ring : CommRing carrier]
  t : carrier
  ht : t^(K+1) = 0
  A : Bases carrier ι a
  hl : A.lam.val = Boxes.jacobi K t

attribute [local instance] Sample.ring

namespace Sample

abbrev Total (ι : Type*) (a K : ℕ) := (c : Sample ι a K) → c.carrier

def project (c : Sample ι a K) : Total ι a K →+* c.carrier :=
  Pi.evalRingHom (fun c : Sample ι a K => c.carrier) c

def pack (u : (c : Sample ι a K) → c.carrierˣ) : (Total ι a K)ˣ where
  val c := (u c).val
  inv c := (u c).inv
  val_inv := funext fun c => (u c).val_inv
  inv_val := funext fun c => (u c).inv_val

def allBases (ι : Type*) (a K : ℕ) : Bases (Total ι a K) ι a where
  g := pack (fun c => c.A.g)
  lam := pack (fun c => c.A.lam)
  U i := pack (fun c => c.A.U i)
  x i := pack (fun c => c.A.x i)
  y i j := pack (fun c => c.A.y i j)
  c i := pack (fun c => c.A.c i)

lemma project_bases (c : Sample ι a K) :
    mapBases (project c) (allBases ι a K) = c.A := rfl

def parameter (ι : Type*) (a K : ℕ) : Total ι a K := fun c => c.t

lemma parameter_nil (ι : Type*) (a K : ℕ) : (parameter ι a K)^(K+1) = 0 := by
  funext c
  exact c.ht

lemma all_lam (ι : Type*) (a K : ℕ) :
    (allBases ι a K).lam.val = Boxes.jacobi K (parameter ι a K) := by
  funext c
  change c.A.lam.val = project c (Boxes.jacobi K (parameter ι a K))
  rw [jacobi_map]
  exact c.hl

end Sample

universe ν

section Uniform

variable [Fintype ι] [LinearOrder ι]
variable {v : Fin h → Word B d → ι → ℤ} {w : Fin k → Word B d → ι → ℤ}
variable {Q : Fin a → Word B d → ℤ} {b : Fin k → ℕ}

/-- The same polynomials apply to all the coefficient data, including
after changing the coefficient field or the vertical coordinate branch. -/
structure Family (K : ℕ) (b : Fin k → ℕ)
    (v : Fin h → Word B d → ι → ℤ) (w : Fin k → Word B d → ι → ℤ)
    (Q : Fin a → Word B d → ℤ) where
  T : Mode k → (Axis d h k → ℤ) → ℤ
  E : Mode k → Tag ι a → (Axis d h k → ℤ) → ℤ
  tpoly : ∀ s, Poly id 2 (T s)
  epoly : ∀ s i, Poly id 2 (E s i)
  tnonneg : ∀ s (u : Word B d) l, ∀ z ∈ flatBox K h b s u l, 0 ≤ T s z
  eval : ∀ {R : Type ν} [CommRing R] {t : R} (ht : t^(K+1) = 0)
    (A : Bases R ι a), A.lam.val = Boxes.jacobi K t → ∀ (u : Word B d) (l : Fin d),
      weighted ht A b v w Q u l =
        signedSum (fun s => flatBox K h b s u l) t (bases A) T E

/-- Apply the joint theorem just once, in a product of rings. Projection
gives the claimed formulas in every component. In particular there is
no dependence of the degree bound on a subsequently chosen field. -/
theorem uniform_flat (K : ℕ) (b : Fin k → ℕ)
    (hv : ∀ i r, IntAffine (fun z => v i z r))
    (hw : ∀ j r, IntAffine (fun z => w j z r))
    (hQ : ∀ i, Poly digitsVec 2 (Q i)) :
    Nonempty (Family.{ν} K b v w Q) := by
  obtain ⟨T,E,hT,hE,hn,he⟩ := flat_quadratic (Sample.parameter_nil.{_,ν} ι a K)
    (Sample.allBases ι a K) (Sample.all_lam ι a K) b hv hw hQ
  refine ⟨⟨T,E,hT,hE,hn,?_⟩⟩
  intro R _ t ht A hl u l
  let c : Sample ι a K := Sample.mk R t ht A hl
  have hc : weighted (Sample.parameter_nil.{_,ν} ι a K) (Sample.allBases ι a K)
      b v w Q u l = signedSum (fun s => flatBox K h b s u l)
        (Sample.parameter ι a K) (bases (Sample.allBases ι a K)) T E := he u l
  have eq := congrArg (Sample.project c) hc
  rw [map_weighted _ _ _ (Sample.all_lam ι a K), map_signedSum, Sample.project_bases] at eq
  exact eq

end Uniform

/-! ## Uniform finite budgets -/

section Bounds

/-- Maximum taken over actual boxes, with empty boxes contributing
zero. This is a mathematical bound, with no algorithmic time claim. -/
def upper {α : Type*} [Fintype μ] (box : μ → Finset α) (f : μ → α → ℤ) : ℕ :=
  univ.sup fun m => (box m).sup fun z => (f m z).toNat

lemma upper_le_iff {α : Type*} [Fintype μ] (box : μ → Finset α) (f : μ → α → ℤ) (D : ℕ) :
    upper box f ≤ D ↔ ∀ m z, z ∈ box m → f m z ≤ (D : ℤ) := by
  simp [upper, Finset.sup_le_iff]

lemma le_upper {α : Type*} [Fintype μ] (box : μ → Finset α) (f : μ → α → ℤ)
    (m : μ) (z : α) (hz : z ∈ box m) : f m z ≤ (upper box f : ℤ) :=
  (upper_le_iff box f _).mp le_rfl m z hz

def allBoxes (B d K h : ℕ) (b : Fin k → ℕ) (m : Mode k × Word B d × Fin d) :=
  flatBox K h b m.1 m.2.1 m.2.2

namespace Family

variable [Fintype ι] [LinearOrder ι]
variable {v : Fin h → Word B d → ι → ℤ} {w : Fin k → Word B d → ι → ℤ}
variable {Q : Fin a → Word B d → ℤ} {b : Fin k → ℕ}
variable (F : Family.{ν} K b v w Q)

/-- A common shift sufficient for every prefix, mode, field and branch.
A nonnegative external weight automatically has shift zero. -/
def shift (i : Tag ι a) : ℕ :=
  upper (allBoxes B d K h b) fun m z => - F.E m.1 i z

def total (J : Tag ι a → ℕ) (s : Mode k) (z : Axis d h k → ℤ) : ℤ :=
  F.T s z + ∑ i, (F.E s i z + 2 * (J i : ℤ))

def cost (J : Tag ι a → ℕ) : ℕ :=
  upper (allBoxes B d K h b) fun m => F.total J m.1

/-- A paper bound can be substituted here without using the finite
maximum. The second condition concerns the sum of all shifted powers. -/
def Bound (J : Tag ι a → ℕ) (D : ℕ) : Prop :=
  ∀ s (u : Word B d) l, ∀ z ∈ flatBox K h b s u l,
    (∀ i, -(J i : ℤ) ≤ F.E s i z) ∧ F.total J s z ≤ (D : ℤ)

lemma canonical_bound : F.Bound F.shift (F.cost F.shift) := by
  intro s u l z hz
  constructor
  · intro i
    have he := le_upper (allBoxes B d K h b) (fun m z => - F.E m.1 i z) (s,u,l) z hz
    change - F.E s i z ≤ (F.shift i : ℤ) at he
    omega
  · exact le_upper (allBoxes B d K h b) (fun m => F.total F.shift m.1) (s,u,l) z hz

/-- Minimality is only among constant nonnegative shifts of this fixed
list of exponents. It does not bound the cost of computing a shift. -/
lemma minimal_bound {J : Tag ι a → ℕ} {D : ℕ} (hb : F.Bound J D) :
    F.shift ≤ J ∧ F.cost F.shift ≤ D := by
  have hs : F.shift ≤ J := by
    intro i
    rw [shift, upper_le_iff]
    rintro ⟨s,u,l⟩ z hz
    have := (hb s u l z hz).1 i
    dsimp only
    omega
  refine ⟨hs,?_⟩
  rw [cost, upper_le_iff]
  rintro ⟨s,u,l⟩ z hz
  refine le_trans ?_ (hb s u l z hz).2
  unfold total
  exact add_le_add_right (sum_le_sum fun i _ => by have : F.shift i ≤ J i := hs i; dsimp only; omega) _

lemma shifted_bound {J : Tag ι a → ℕ} {D : ℕ} (hb : F.Bound J D)
    (s : Mode k) (u : Word B d) (l : Fin d) (z : Axis d h k → ℤ)
    (hz : z ∈ flatBox K h b s u l) :
    ∑ i, (powers (F.T s) (F.E s) J i z).toNat ≤ D := by
  obtain ⟨hj,hd⟩ := hb s u l z hz
  have he := powers_total (F.tnonneg s u l z hz) hj
  unfold total at hd
  omega

end Family

end Bounds

/-! ## One branch of the weighted prefix -/

abbrev prefixBoxes (K h : ℕ) (b : Fin k → ℕ) (u : Word B d)
    (m : Fin d × Mode k) := flatBox K h b m.2 u m.1

lemma prefix_box_count (d k : ℕ) : Fintype.card (Fin d × Mode k) = d * 4^k := by
  rw [Fintype.card_prod, Fintype.card_fin, mode_count]

lemma slot_count (ι : Type*) [Fintype ι] (a : ℕ) :
    Fintype.card (Slot (Tag ι a)) = 1 + 2*(3 + 2*Fintype.card ι + Fintype.card ι ^ 2 + a) := by
  rw [card_slots, base_count]

section Weighted

variable [Fintype ι] [LinearOrder ι]
variable {v : Fin h → Word B d → ι → ℤ} {w : Fin k → Word B d → ι → ℤ}
variable {Q : Fin a → Word B d → ℤ} {b : Fin k → ℕ}

section Specialize

variable {𝕜 : Type ν} [Field 𝕜] [Fintype 𝕜] [DecidableEq 𝕜]
variable (F : Family.{ν} K b v w Q) {J : Tag ι a → ℕ} {D : ℕ}
variable {t : Jet 𝕜 K}

theorem Family.box_plan (hb : F.Bound J D)
    (hcard : K*D + K*(1+2*Fintype.card (Tag ι a)) < Fintype.card 𝕜)
    (hn : t ≠ 0) (ht : t^(K+1) = 0) (A : Bases (Jet 𝕜 K) ι a)
    (hl : A.lam.val = Boxes.jacobi K t) (u : Word B d) (l : Fin d) :
    Plan (Slot (Tag ι a)) (fun s => flatBox K h b s u l) D (weighted ht A b v w Q u l) := by
  rw [F.eval ht A hl u l]
  exact plan_of_signed _ hn (bases A) F.T F.E J D F.tpoly F.epoly
    (fun s => F.tnonneg s u l) (fun s i z hz => (hb s u l z hz).1 i)
    (fun s => F.shifted_bound hb s u l) hcard

/-- One plan for the entire prefix, including the empty radix boxes.
There are d times 4^k modes, with one common degree budget. -/
theorem Family.prefix_plan (hb : F.Bound J D)
    (hcard : K*D + K*(1+2*Fintype.card (Tag ι a)) < Fintype.card 𝕜)
    (hn : t ≠ 0) (ht : t^(K+1) = 0) (A : Bases (Jet 𝕜 K) ι a)
    (hl : A.lam.val = Boxes.jacobi K t) (u : Word B d) :
    Plan (Slot (Tag ι a)) (prefixBoxes K h b u) D (∑ l, weighted ht A b v w Q u l) := by
  have he : (∑ l, weighted ht A b v w Q u l) =
      signedSum (prefixBoxes K h b u) t (bases A)
        (fun m => F.T m.2) (fun m => F.E m.2) := by
    simp only [F.eval ht A hl, signedSum, Fintype.sum_prod_type, prefixBoxes]
  rw [he]
  exact plan_of_signed _ hn (bases A) _ _ J D
    (fun m => F.tpoly m.2) (fun m => F.epoly m.2)
    (fun m => F.tnonneg m.2 u m.1) (fun m i z hz => (hb m.2 u m.1 z hz).1 i)
    (fun m => F.shifted_bound hb m.2 u m.1) hcard

end Specialize

/-- The budget is chosen for the integer data alone. In particular all
subsequent auxiliary fields can be required to exceed one threshold. -/
theorem joint_plan (K : ℕ) (b : Fin k → ℕ)
    (hv : ∀ i r, IntAffine (fun z => v i z r))
    (hw : ∀ j r, IntAffine (fun z => w j z r))
    (hQ : ∀ i, Poly digitsVec 2 (Q i)) :
    ∃ D : ℕ, ∀ {𝕜 : Type ν} [Field 𝕜] [Fintype 𝕜] [DecidableEq 𝕜],
      K*D + K*(1+2*Fintype.card (Tag ι a)) < Fintype.card 𝕜 →
      ∀ {t : Jet 𝕜 K}, t ≠ 0 → ∀ (ht : t^(K+1) = 0) (A : Bases (Jet 𝕜 K) ι a),
      A.lam.val = Boxes.jacobi K t → ∀ u : Word B d,
        (∀ l, Plan (Slot (Tag ι a)) (fun s => flatBox K h b s u l) D
          (weighted ht A b v w Q u l)) ∧
        Plan (Slot (Tag ι a)) (prefixBoxes K h b u) D (∑ l, weighted ht A b v w Q u l) := by
  obtain ⟨F⟩ := uniform_flat.{ν} K b hv hw hQ
  refine ⟨F.cost F.shift, ?_⟩
  intro 𝕜 _ _ _ hc t hn ht A hl u
  exact ⟨F.box_plan F.canonical_bound hc hn ht A hl u,
    F.prefix_plan F.canonical_bound hc hn ht A hl u⟩

end Weighted

/-! ## Branches specified by formal power series

The right side of the interpolation identity can also be given directly
as a power series. The denominator used for a regular theta quotient
has constant coefficient one, even at a root of the removed factor.
-/

section Series

open ECIdentity.TateAddition (assemble cut_assemble ext_cuts thetaSeries cut_theta
  lambdaSeries cut_lambda seriesNet cut_net)
open ECIdentity.Boxes (geomTheta normalized normalized_iff)
open ECIdentity.Scales (argument)

variable {R : Type*} [CommRing R] {t : PowerSeries R}

def geomSeries (t : PowerSeries R) (z : (PowerSeries R)ˣ) (b : ℕ) : PowerSeries R :=
  assemble (fun n => geomTheta n t z b)

lemma geom_map {S : Type*} [CommRing S] (f : R →+* S) (K : ℕ) (t : R) (z : Rˣ) (b : ℕ) :
    f (geomTheta K t z b) = geomTheta K (f t) (unitMap f z) b := by
  simp only [geomTheta, Boxes.block, Boxes.A, map_sum, map_mul, map_pow, map_neg, map_one, zp_map]

theorem cut_geom (ht : t.constantCoeff = 0) (z : (PowerSeries R)ˣ) (b K : ℕ) :
    cut R K (geomSeries t z b) = geomTheta K (cut R K t) (unitMap (cut R K) z) b := by
  rw [geomSeries, cut_assemble, geom_map]
  intro n m h
  rw [geom_map, geom_map]
  symm
  unfold geomTheta
  apply sum_subset (range_mono (by omega))
  intro j _ hj
  rw [mem_range] at hj
  rw [Boxes.A_vanish (cut_nilpotent t ht n) (by omega : n < j), zero_mul]

lemma geom_constant (t : PowerSeries R) (z : (PowerSeries R)ˣ) :
    (geomSeries t z 1).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, geomSeries, assemble, PowerSeries.coeff_mk]
  simp [geomTheta, Boxes.block, Boxes.A_zero, Boxes.zp]

def ratio (t : PowerSeries R) (z : (PowerSeries R)ˣ) (b : ℕ) :=
  geomSeries t z b * Ring.inverse (geomSeries t z 1)

theorem ratio_iff (t : PowerSeries R) (z : (PowerSeries R)ˣ) (b : ℕ) (y : PowerSeries R) :
    y = ratio t z b ↔ y * geomSeries t z 1 = geomSeries t z b := by
  have hu : IsUnit (geomSeries t z 1) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [geom_constant]; exact isUnit_one)
  have he : ratio t z b * geomSeries t z 1 = geomSeries t z b := by
    rw [ratio, mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]
  exact ⟨fun h => h.symm ▸ he, fun h => hu.mul_right_cancel (h.trans he.symm)⟩

theorem cut_ratio (ht : t.constantCoeff = 0) (z : (PowerSeries R)ˣ) (b K : ℕ) :
    cut R K (ratio t z b) = normalized (cut_nilpotent t ht K) (unitMap (cut R K) z) b := by
  have he := congrArg (cut R K) ((ratio_iff t z b _).mp rfl)
  rw [map_mul, cut_geom ht, cut_geom ht] at he
  exact (normalized_iff _ _ _ _).mpr he

theorem ratio_at_one (ht : t.constantCoeff = 0) (b : ℕ) :
    ratio t 1 b = (b : PowerSeries R) := by
  apply ext_cuts
  intro n
  rw [cut_ratio ht, map_one, Boxes.normalized_at_one, map_natCast]

theorem ratio_mul_theta (ht : t.constantCoeff = 0) (z : (PowerSeries R)ˣ) (b : ℕ) :
    ratio t z b * thetaSeries t z = thetaSeries t (z^b) := by
  apply ext_cuts
  intro n
  rw [map_mul, cut_ratio ht, cut_theta ht, cut_theta ht, map_pow,
    TateAddition.th, TateAddition.th, Boxes.normalized_mul_theta]
  simp only [Boxes.theta, Boxes.zp, Nat.cast_one, one_mul, zpow_mul, zpow_natCast]


variable [Fintype ι] [LinearOrder ι]

def quotientSeries (t : PowerSeries R) (A : Bases (PowerSeries R) ι a)
    (b : ℕ) (v : ι → ℤ) : PowerSeries R :=
  (quotientScale b v A.g A.U A.x A.y).val * ratio t (argument v A.U) b

def weightedSeries (t : PowerSeries R) (A : Bases (PowerSeries R) ι a)
    (b : Fin k → ℕ) (v : Fin h → Word B d → ι → ℤ) (w : Fin k → Word B d → ι → ℤ)
    (Q : Fin a → Word B d → ℤ) (u : Word B d) (l : Fin d) : PowerSeries R :=
  ∑ z ∈ Digits.box u l, (∏ i, seriesNet t A.g A.U A.x A.y (v i z)) *
    (∏ j, quotientSeries t A (b j) (w j z)) * external A (fun r => Q r z)

omit [Fintype ι] [LinearOrder ι] in
lemma cut_lam (ht : t.constantCoeff = 0) (A : Bases (PowerSeries R) ι a)
    (hl : A.lam.val = lambdaSeries t) (K : ℕ) :
    (mapBases (cut R K) A).lam.val = Boxes.jacobi K (cut R K t) := by
  change cut R K A.lam.val = _
  rw [hl, cut_lambda ht]

theorem cut_ordinarySeries (ht : t.constantCoeff = 0) (A : Bases (PowerSeries R) ι a)
    (v : ι → ℤ) (K : ℕ) :
    cut R K (seriesNet t A.g A.U A.x A.y v) =
      ordinary K (cut R K t) (mapBases (cut R K) A) v :=
  congrFun (cut_net ht A.g A.U A.x A.y K) v

theorem cut_quotientSeries (ht : t.constantCoeff = 0) (A : Bases (PowerSeries R) ι a)
    (b : ℕ) (v : ι → ℤ) (K : ℕ) :
    cut R K (quotientSeries t A b v) =
      quotient (cut_nilpotent t ht K) (mapBases (cut R K) A) b v := by
  simp only [quotientSeries, quotient, map_mul, ← unitMap_val, cut_ratio ht,
    argument_map, quotient_eq, map_inv, scale_map, mapBases]

/-- No assumption on the theta denominator or on the value of the
argument at order zero is needed. -/
theorem cut_weightedSeries (ht : t.constantCoeff = 0) (A : Bases (PowerSeries R) ι a)
    (b : Fin k → ℕ) (v : Fin h → Word B d → ι → ℤ) (w : Fin k → Word B d → ι → ℤ)
    (Q : Fin a → Word B d → ℤ) (u : Word B d) (l : Fin d) (K : ℕ) :
    cut R K (weightedSeries t A b v w Q u l) =
      weighted (cut_nilpotent t ht K) (mapBases (cut R K) A) b v w Q u l := by
  rw [weightedSeries, map_sum, weighted]
  refine sum_congr rfl fun z _ => ?_
  rw [map_mul, map_mul, map_prod, map_prod]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · exact prod_congr rfl fun i _ => cut_ordinarySeries ht A (v i z) K
  · exact prod_congr rfl fun j _ => cut_quotientSeries ht A (b j) (w j z) K
  · simp only [external, map_prod, zp_map, mapBases, Function.comp_apply]

end Series

section Final

variable [Fintype ι] [LinearOrder ι]
variable {v : Fin h → Word B d → ι → ℤ} {w : Fin k → Word B d → ι → ℤ}
variable {Q : Fin a → Word B d → ℤ}

/-- The original formal series need not carry a precomputed Jacobi
factor. This factor can be filled in when the bases are projected. -/
theorem series_plan (hK : 1 ≤ K) (b : Fin k → ℕ)
    (hv : ∀ i r, IntAffine (fun z => v i z r))
    (hw : ∀ j r, IntAffine (fun z => w j z r))
    (hQ : ∀ i, Poly digitsVec 2 (Q i)) :
    ∃ D : ℕ, ∀ {𝕜 : Type ν} [Field 𝕜] [Fintype 𝕜] [DecidableEq 𝕜],
      K*D + K*(1+2*Fintype.card (Tag ι a)) < Fintype.card 𝕜 →
      ∀ {t : PowerSeries 𝕜}, t.constantCoeff = 0 → PowerSeries.coeff 1 t ≠ 0 →
      ∀ (A : Bases (PowerSeries 𝕜) ι a) (u : Word B d),
        Plan (Slot (Tag ι a)) (prefixBoxes K h b u) D
          (cut 𝕜 K (∑ l, weightedSeries t A b v w Q u l)) := by
  obtain ⟨D,hD⟩ := joint_plan.{ν} K b hv hw hQ
  refine ⟨D, ?_⟩
  intro 𝕜 _ _ _ hc t ht hn A u
  let hnils := cut_nilpotent t ht K
  let A' : Bases (Jet 𝕜 K) ι a :=
    { mapBases (cut 𝕜 K) A with lam := (Boxes.jacobi_unit hnils).unit }
  simp only [map_sum, cut_weightedSeries ht]
  exact (hD hc (cut_parameter_ne_zero t hK hn) hnils A' rfl u).2

/-- From the formal branch on the left of the box expansion all the way
to a truncation after interpolation. The common clearing series c is
multiplied back after the box values have been added. -/
theorem series_recovery (hK : 1 ≤ K) (b : Fin k → ℕ)
    (hv : ∀ i r, IntAffine (fun z => v i z r))
    (hw : ∀ j r, IntAffine (fun z => w j z r))
    (hQ : ∀ i, Poly digitsVec 2 (Q i)) :
    ∃ D : ℕ, ∀ {𝕜 : Type ν} [Field 𝕜] [Fintype 𝕜] [DecidableEq 𝕜],
      K*D + K*(1+2*Fintype.card (Tag ι a)) < Fintype.card 𝕜 →
      ∀ {t : PowerSeries 𝕜}, t.constantCoeff = 0 → PowerSeries.coeff 1 t ≠ 0 →
      ∀ (A : Bases (PowerSeries 𝕜) ι a) (u : Word B d),
      ∃ (U : Slot (Tag ι a) → Jet 𝕜 K)
        (P : Fin d × Mode k → Slot (Tag ι a) → (Axis d h k → ℤ) → ℤ)
        (nodes : Finset 𝕜),
        nodes.card = K*D+1 ∧
        (∀ x ∈ nodes, ∀ i, values U x i ≠ 0) ∧
        (∀ m i, Poly id 2 (P m i)) ∧
        (∀ m i z, z ∈ prefixBoxes K h b u m → 0 ≤ P m i z) ∧
        (∀ m z, z ∈ prefixBoxes K h b u m → ∑ i, (P m i z).toNat ≤ D) ∧
        (∀ m, (ordinaryPoly (prefixBoxes K h b u m) U (P m)).natDegree ≤ K*D) ∧
        ∀ r : Fin d × Mode k → 𝕜 → 𝕜,
          (∀ m x, x ∈ nodes → r m x = Node (prefixBoxes K h b u m) (values U x) (P m)) →
          (∀ m, Lagrange.interpolate nodes id (r m) =
            ordinaryPoly (prefixBoxes K h b u m) U (P m)) ∧
          ∀ c : PowerSeries 𝕜, trunc (K+1) (c * reconstructed nodes r) =
            trunc (K+1) (c * ∑ l, weightedSeries t A b v w Q u l) := by
  obtain ⟨D,hD⟩ := series_plan.{ν} hK b hv hw hQ
  refine ⟨D,?_⟩
  intro 𝕜 _ _ _ hc t ht hn A u
  obtain ⟨U,P,nodes,hc',hg,hp,hz,hd,hdeg,he⟩ := hD hc ht hn A u
  refine ⟨U,P,nodes,hc',hg,hp,hz,hd,hdeg,?_⟩
  intro r hr
  refine ⟨fun m => interpolate_ordinary _ _ _ D (hd m) nodes (by omega) _ (hr m),?_⟩
  intro c
  rw [← cut_iff_trunc, map_mul, map_mul, he r hr]

end Final

#print axioms cut_iff_trunc
#print axioms lift_eq
#print axioms rep_eq_trunc
#print axioms rep_degree
#print axioms cut_rep
#print axioms rep_unique
#print axioms rep_nonzero
#print axioms nontrivial_jet
#print axioms cut_parameter_ne_zero
#print axioms trunc_with_factor
#print axioms eval_ordinary
#print axioms degree_ordinary
#print axioms cut_ordinary
#print axioms good_nodes
#print axioms interpolate_ordinary
#print axioms recover_jet
#print axioms entries_nonzero
#print axioms powers_poly
#print axioms powers_nonneg
#print axioms card_slots
#print axioms powers_bound
#print axioms prod_shift
#print axioms powers_total
#print axioms plan_of_unsigned
#print axioms plan_of_signed
#print axioms plan_of_bounds
#print axioms unitMap_neg_one
#print axioms map_base
#print axioms map_jointTerm
#print axioms map_weighted
#print axioms map_signedSum
#print axioms Sample.project_bases
#print axioms Sample.parameter_nil
#print axioms Sample.all_lam
#print axioms uniform_flat
#print axioms upper_le_iff
#print axioms le_upper
#print axioms Family.canonical_bound
#print axioms Family.minimal_bound
#print axioms Family.shifted_bound
#print axioms prefix_box_count
#print axioms slot_count
#print axioms Family.box_plan
#print axioms Family.prefix_plan
#print axioms joint_plan
#print axioms geom_map
#print axioms cut_geom
#print axioms geom_constant
#print axioms ratio_iff
#print axioms cut_ratio
#print axioms ratio_at_one
#print axioms ratio_mul_theta
#print axioms cut_lam
#print axioms cut_ordinarySeries
#print axioms cut_quotientSeries
#print axioms cut_weightedSeries
#print axioms series_plan
#print axioms series_recovery

end ECIdentity.Flatten
end
