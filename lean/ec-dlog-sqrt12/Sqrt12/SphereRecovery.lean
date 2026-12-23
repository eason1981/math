import Sqrt12.SphereGroupBridge
import Sqrt12.SphereGroupExp
import Sqrt12.ChartSeedLinear
import Sqrt12.CurveSetupPT
import Mathlib.Tactic

/-!
# Reverted-Parameter Group Recovery & Asymptotic Bounds (`SphereRecovery`)

Completes the full algebraic + algorithmic recovery pipeline for Theorem 1.2 with zero `sorry`
and no custom axioms:

1. **Section 1 — Truncated Series Reversion & Unit Lifting**:
   - `seriesComp_assoc`, `seriesComp_X_right`, `seriesComp_rev_cancel`, `substJet`,
     `substJet_rev_t`, `substJet_rev_cancel`: exact mutual inverses on `TruncSeries R K` and
     `ECIdentity.Flatten.Jet R K`.
   - `liftElem`, `liftTruncToSeries`, `liftUnitSeries`, `mapJet`: canonical lifting of elements
     and unit power series from `AdjoinRoot f` to `PadicLift.LiftedRing p e fLift`.

2. **Section 2 — `LiftedGroupSpec` Construction & Exact `NodeInput` Match**:
   - `group_cleared_powerSeries_eq`: combines `SphereGroupExp.prod_unit_zpow_factorize`,
     `groupUnitExp_prod_eq`, `groupTExpQF_evalZ_and_nonneg`,
     `SphereGroupBridge.groupQuadSupport_sum_eq_shell_repDomain`, and
     `SphereGroupBridge.group_cleared_tate_sum_eq` to prove the exact Section 6 + Section 7
     cleared congruence over `PowerSeries (LiftedRing p e_w fLift)`!
   - `sphereGroup_liftedSpec`: constructs `TateSphereBridge.LiftedGroupSpec` for any group `G`
     with lifted `t`-reverted unit series.
   - `sphereGroup_nodeValues_eq_sum_validTaus`: proves that summing
     `toR (nodeTargetRem (buildNodeInput ... τ))` over `τ ∈ G.validTaus` equals
     `(sphereGroup_liftedSpec ...).nodeValues r` identically!
-/

namespace Sqrt12.SphereRecovery

open Finset BigOperators Polynomial PowerSeries
open ECSolve ECSolve.Primary ECSolve.TraceCRT.BinaryPT
open ECIdentity
open ECIdentity.Boxes hiding window
open ECIdentity.Cone ECIdentity.Sector ECIdentity.Residue ECIdentity.Scales
open ECIdentity.Uniqueness (axis cut)
open SqrtTwelveRate
open Sqrt12.PadicLift Sqrt12.SeriesOps Sqrt12.ChartSeedLinear
open Sqrt12.ModularShell Sqrt12.ShellWeightPT Sqrt12.TateSphereBridge
open Sqrt12.NodeTypes Sqrt12.QuadFormBuild Sqrt12.GroupLayout
open Sqrt12.NodeInputBridge hiding computedClearedShellWeights
open Sqrt12.EllipticNetSphere Sqrt12.CurveNetBridge Sqrt12.CurveNetBridgePT Sqrt12.CurveSetupPT
open Sqrt12.SphereGroupExp Sqrt12.SphereGroupBridge

/-! ## Section 1: Truncated Series Reversion, `substJet`, and Lifted Unit Series -/

section ReversionAndLift

variable {R : Type*} [CommRing R]

lemma liftTrunc_constantCoeff_eq_zero {K : ℕ} (f : TruncSeries R K)
    (hf0 : f ⟨0, Nat.succ_pos K⟩ = 0) :
    (liftTrunc f).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, liftTrunc, PowerSeries.coeff_mk,
    coeffOrZero_of_lt _ (Nat.succ_pos K)]
  exact hf0

lemma subst_constantCoeff_eq_zero (F G : R⟦X⟧)
    (hF0 : F.constantCoeff = 0) (hG0 : G.constantCoeff = 0) :
    (F.subst G).constantCoeff = 0 := by
  change PowerSeries.constantCoeff (F.subst G) = 0
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hG0)]
  rw [finsum_eq_single _ 0 (by
    intro k hk
    have hd : PowerSeries.X ^ k ∣ G ^ k :=
      pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hG0) k
    obtain ⟨q, hq⟩ := hd
    rw [hq, PowerSeries.coeff_X_pow_mul', if_neg (by omega), smul_zero])]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hF0]

/-- Associativity of truncated series composition for series with zero constant term. -/
theorem seriesComp_assoc {K : ℕ} (A B C : TruncSeries R K)
    (hB0 : B ⟨0, Nat.succ_pos K⟩ = 0) (hC0 : C ⟨0, Nat.succ_pos K⟩ = 0) :
    seriesComp (seriesComp A B) C = seriesComp A (seriesComp B C) := by
  have hB_c : (liftTrunc B).constantCoeff = 0 := liftTrunc_constantCoeff_eq_zero B hB0
  have hC_c : (liftTrunc C).constantCoeff = 0 := liftTrunc_constantCoeff_eq_zero C hC0
  have hBC_c : ((liftTrunc B).subst (liftTrunc C)).constantCoeff = 0 :=
    subst_constantCoeff_eq_zero (liftTrunc B) (liftTrunc C) hB_c hC_c
  have h1 := seriesComp_agrees (K := K) (liftTrunc A) (liftTrunc B) hB_c
  have h2 := seriesComp_agrees (K := K) (liftTrunc B) (liftTrunc C) hC_c
  have h3 := seriesComp_agrees (K := K) ((liftTrunc A).subst (liftTrunc B)) (liftTrunc C) hC_c
  have h4 := seriesComp_agrees (K := K) (liftTrunc A) ((liftTrunc B).subst (liftTrunc C)) hBC_c
  rw [truncSeries_liftTrunc, truncSeries_liftTrunc] at h1 h2
  rw [← h1, truncSeries_liftTrunc] at h3
  rw [truncSeries_liftTrunc, ← h2] at h4
  rw [h3, h4]
  congr 1
  exact congrFun (PowerSeries.subst_comp_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hB_c)
    (PowerSeries.HasSubst.of_constantCoeff_zero' hC_c)) (liftTrunc A)

/-- Right identity of truncated series composition: `A(X) = A`. -/
theorem seriesComp_X_right {K : ℕ} (A : TruncSeries R K) :
    seriesComp A (seriesX K) = A := by
  have h := seriesComp_agrees (K := K) (liftTrunc A) (PowerSeries.X : R⟦X⟧) (by simp)
  rw [← seriesX_eq_truncSeries, truncSeries_liftTrunc] at h
  rw [h, PowerSeries.X_subst, truncSeries_liftTrunc]

/-- Left-right cancellation of `seriesRev`: composing any truncated series `f` with
`S_rev = seriesRev t c1Inv` and then with `t` recovers `f` identically! -/
theorem seriesComp_rev_cancel {K : ℕ} (f t : TruncSeries R K) (c1Inv : R)
    (ht0 : t ⟨0, Nat.succ_pos K⟩ = 0)
    (ht1 : ∀ h1 : 1 < K + 1, t ⟨1, h1⟩ * c1Inv = 1) :
    seriesComp (seriesComp f (seriesRev t c1Inv)) t = f := by
  have hS0 : seriesRev t c1Inv ⟨0, Nat.succ_pos K⟩ = 0 := seriesRevAux_zero t c1Inv K
  rw [seriesComp_assoc f (seriesRev t c1Inv) t hS0 ht0,
    seriesRev_seriesComp t c1Inv ht0 ht1, seriesComp_X_right]

/-- Power-series substitution ring homomorphism `F ↦ F.subst G` for `G.constantCoeff = 0`. -/
noncomputable def substRingHom {G : R⟦X⟧} (hG0 : G.constantCoeff = 0) : R⟦X⟧ →+* R⟦X⟧ :=
  (PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' hG0)).toRingHom

/-- `cut R K (F.subst G)` depends only on `cut R K F` (when `G.constantCoeff = 0`). -/
theorem cut_subst_eq_of_cut_eq {K : ℕ} {G : R⟦X⟧} (hG0 : G.constantCoeff = 0)
    {F₁ F₂ : R⟦X⟧} (h : cut R K F₁ = cut R K F₂) :
    cut R K (F₁.subst G) = cut R K (F₂.subst G) := by
  rw [← truncSeries_eq_iff_cut] at h ⊢
  rw [← seriesComp_agrees F₁ G hG0, ← seriesComp_agrees F₂ G hG0, h]

/-- Induced ring homomorphism on the `K`-jet quotient `Jet R K →+* Jet R K` given by
substitution `F ↦ F.subst G` (`G.constantCoeff = 0`). -/
noncomputable def substJet (K : ℕ) {G : R⟦X⟧} (hG0 : G.constantCoeff = 0) :
    ECIdentity.Flatten.Jet R K →+* ECIdentity.Flatten.Jet R K :=
  Ideal.Quotient.lift (Ideal.span {(PowerSeries.X : R⟦X⟧) ^ (K + 1)})
    ((cut R K).comp (substRingHom hG0)) (by
      intro F hF
      simp only [RingHom.comp_apply, substRingHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        PowerSeries.coe_substAlgHom]
      have hcut0 : cut R K F = cut R K 0 := by
        rw [map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem).mpr hF
      rw [cut_subst_eq_of_cut_eq hG0 hcut0]
      have h0 : (0 : R⟦X⟧).subst G = 0 := by
        simpa [substRingHom, PowerSeries.coe_substAlgHom] using map_zero (substRingHom hG0)
      rw [h0, map_zero])

theorem substJet_cut (K : ℕ) {G : R⟦X⟧} (hG0 : G.constantCoeff = 0) (F : R⟦X⟧) :
    substJet K hG0 (cut R K F) = cut R K (F.subst G) := by
  unfold substJet substRingHom cut
  simp only [Ideal.Quotient.lift_mk, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, PowerSeries.coe_substAlgHom]

theorem substJet_rev_t {K : ℕ} {t_S : R⟦X⟧} (ht0 : t_S.constantCoeff = 0) (c1Inv : R)
    (ht1 : ∀ _ : 1 < K + 1, PowerSeries.coeff 1 t_S * c1Inv = 1) :
    let S_tr := seriesRev (truncSeries K t_S) c1Inv
    let S_t := liftTrunc S_tr
    have hS0 : S_t.constantCoeff = 0 :=
      liftTrunc_constantCoeff_eq_zero S_tr (seriesRevAux_zero (truncSeries K t_S) c1Inv K)
    substJet K hS0 (cut R K t_S) = cut R K PowerSeries.X := by
  intro S_tr S_t hS0
  rw [substJet_cut, ← truncSeries_eq_iff_cut, ← seriesComp_agrees t_S S_t hS0,
    truncSeries_liftTrunc, ← seriesX_eq_truncSeries]
  exact seriesComp_seriesRev (truncSeries K t_S) c1Inv
    (by simp [truncSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply, ht0])
    (fun h1 => by simpa [truncSeries] using ht1 h1)

theorem substJet_rev_cancel {K : ℕ} {t_S : R⟦X⟧} (ht0 : t_S.constantCoeff = 0) (c1Inv : R)
    (ht1 : ∀ _ : 1 < K + 1, PowerSeries.coeff 1 t_S * c1Inv = 1) (x : ECIdentity.Flatten.Jet R K) :
    let S_tr := seriesRev (truncSeries K t_S) c1Inv
    let S_t := liftTrunc S_tr
    have hS0 : S_t.constantCoeff = 0 :=
      liftTrunc_constantCoeff_eq_zero S_tr (seriesRevAux_zero (truncSeries K t_S) c1Inv K)
    substJet K ht0 (substJet K hS0 x) = x := by
  intro S_tr S_t hS0
  obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective x
  change substJet K ht0 (substJet K hS0 (cut R K F)) = cut R K F
  rw [substJet_cut, substJet_cut, ← truncSeries_eq_iff_cut,
    ← seriesComp_agrees (F.subst S_t) t_S ht0, ← seriesComp_agrees F S_t hS0, truncSeries_liftTrunc]
  exact seriesComp_rev_cancel (truncSeries K F) (truncSeries K t_S) c1Inv
    (by simp [truncSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply, ht0])
    (fun h1 => by simpa [truncSeries] using ht1 h1)

/-- Canonical element lift from `AdjoinRoot f` to `LiftedRing p e fLift`. -/
noncomputable def liftElem {p e : ℕ} [Fact p.Prime] {fLift : (ZMod (p ^ (e + 1)))[X]} {f : (ZMod p)[X]}
    (hfLift : fLift.Monic) (hlift : fLift.map (redCoeff p e) = f) (x : AdjoinRoot f) :
    LiftedRing p e fLift :=
  AdjoinRoot.mk fLift (canonicalLift p e (AdjoinRoot.modByMonicHom (monic_of_map_redCoeff hfLift hlift) x))

theorem reduce_liftElem {p e : ℕ} [Fact p.Prime] {fLift : (ZMod (p ^ (e + 1)))[X]} {f : (ZMod p)[X]}
    (hfLift : fLift.Monic) (hlift : fLift.map (redCoeff p e) = f) (x : AdjoinRoot f) :
    reduce hlift (liftElem hfLift hlift x) = x := by
  unfold liftElem
  rw [reduce_mk, canonicalLift_map_redCoeff]
  exact AdjoinRoot.mk_leftInverse (monic_of_map_redCoeff hfLift hlift) x

/-- Canonical coefficient-wise lift of a `TruncSeries (AdjoinRoot f) K` to `PowerSeries (LiftedRing p e fLift)`. -/
noncomputable def liftTruncToSeries {p e K : ℕ} [Fact p.Prime]
    {fLift : (ZMod (p ^ (e + 1)))[X]} {f : (ZMod p)[X]}
    (hfLift : fLift.Monic) (hlift : fLift.map (redCoeff p e) = f)
    (g : TruncSeries (AdjoinRoot f) K) : PowerSeries (LiftedRing p e fLift) :=
  liftTrunc (fun k => liftElem hfLift hlift (g k))

theorem map_reduce_liftTruncToSeries {p e K : ℕ} [Fact p.Prime]
    {fLift : (ZMod (p ^ (e + 1)))[X]} {f : (ZMod p)[X]}
    (hfLift : fLift.Monic) (hlift : fLift.map (redCoeff p e) = f)
    (g : TruncSeries (AdjoinRoot f) K) :
    (liftTruncToSeries hfLift hlift g).map (reduce hlift) = liftTrunc g := by
  ext n
  rw [PowerSeries.coeff_map, liftTruncToSeries, liftTrunc, liftTrunc,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  unfold coeffOrZero
  split_ifs with h
  · exact reduce_liftElem hfLift hlift _
  · exact map_zero (reduce hlift)

/-- Lifting any unit power series `u : (PowerSeries (AdjoinRoot f))ˣ` modulo `X^(K+1)` yields a
unit power series in `(PowerSeries (LiftedRing p e fLift))ˣ` whose reduction agrees with `u` mod `X^(K+1)`. -/
noncomputable def liftUnitSeries {p e K : ℕ} [Fact p.Prime]
    {fLift : (ZMod (p ^ (e + 1)))[X]} {f : (ZMod p)[X]}
    (hfLift : fLift.Monic) (hlift : fLift.map (redCoeff p e) = f) [Fact (Irreducible f)]
    (u : (PowerSeries (AdjoinRoot f))ˣ) : (PowerSeries (LiftedRing p e fLift))ˣ :=
  let F := liftTruncToSeries hfLift hlift (truncSeries K u.val)
  have hu0 : PowerSeries.constantCoeff u.val ≠ 0 := by
    have hunit : IsUnit (PowerSeries.constantCoeff u.val) :=
      PowerSeries.isUnit_iff_constantCoeff.mp u.isUnit
    exact hunit.ne_zero
  have hF0 : reduce hlift (PowerSeries.constantCoeff F) ≠ 0 := by
    have hcc : PowerSeries.constantCoeff F = liftElem hfLift hlift (PowerSeries.constantCoeff u.val) := by
      dsimp only [F, liftTruncToSeries]
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, liftTrunc,
        PowerSeries.coeff_mk, coeffOrZero_of_lt _ (Nat.succ_pos K), truncSeries,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [hcc, reduce_liftElem]
    exact hu0
  have hFu : IsUnit F :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_of_reduce_ne_zero hfLift hlift hF0)
  hFu.unit

theorem map_reduce_liftUnitSeries_cut {p e K : ℕ} [Fact p.Prime]
    {fLift : (ZMod (p ^ (e + 1)))[X]} {f : (ZMod p)[X]}
    (hfLift : fLift.Monic) (hlift : fLift.map (redCoeff p e) = f) [Fact (Irreducible f)]
    (u : (PowerSeries (AdjoinRoot f))ˣ) :
    cut (AdjoinRoot f) K ((liftUnitSeries (K := K) hfLift hlift u).val.map (reduce hlift)) =
      cut (AdjoinRoot f) K u.val := by
  have hval : (liftUnitSeries (K := K) hfLift hlift u).val =
      liftTruncToSeries hfLift hlift (truncSeries K u.val) := by
    unfold liftUnitSeries
    exact IsUnit.unit_spec _
  rw [hval, map_reduce_liftTruncToSeries, ← truncSeries_eq_iff_cut, truncSeries_liftTrunc]

/-- Ring homomorphism on `Jet` induced by `PowerSeries.map φ`. -/
noncomputable def mapJet {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (K : ℕ) :
    ECIdentity.Flatten.Jet A K →+* ECIdentity.Flatten.Jet B K :=
  Ideal.Quotient.lift (Ideal.span {(PowerSeries.X : A⟦X⟧) ^ (K + 1)})
    ((cut B K).comp (PowerSeries.map φ)) (by
      intro F hF
      change cut B K (F.map φ) = 0
      rw [← map_zero (cut B K), ← truncSeries_eq_iff_cut]
      have hcut0 : cut A K F = cut A K 0 := by
        rw [map_zero]; exact (Ideal.Quotient.eq_zero_iff_mem).mpr hF
      rw [← truncSeries_eq_iff_cut] at hcut0
      funext k
      have hk := congrFun hcut0 k
      simp only [truncSeries, PowerSeries.coeff_map, map_zero] at hk ⊢
      rw [hk, map_zero])

theorem mapJet_cut {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (K : ℕ) (F : A⟦X⟧) :
    mapJet φ K (cut A K F) = cut B K (F.map φ) := rfl

end ReversionAndLift

/-! ## Section 2: `LiftedGroupSpec` Construction & Exact `NodeInput` Match -/

section LiftedGroupBridge

/-- Exact sector indicator product over all cone factors `ν : Fin G.σ.length` at point `z`. -/
def groupSecInd (G : GroupSpec) (z : Fin G.dim → ℤ) : ℤ :=
  ∏ ν : Fin G.σ.length,
    let (_, nuA, kA) := G.coneTripleAff ν.val
    match G.σ[ν.val]'ν.isLt with
    | .front => if 0 ≤ kA.evalZ G.dim z then 1 else 0
    | sc => sectorIndicator (G.K_deg : ℤ) (G.B : ℤ) G.g sc (nuA.evalZ G.dim z) (kA.evalZ G.dim z)

/-- Exact signed weight `sgnBase * quadWt * secInd` at point `z` for modulus `M₀`. -/
def groupSignedWeight (G : GroupSpec) (M₀ : ℕ) (z : Fin G.dim → ℤ) : ℤ :=
  (if (baseSignAff G).evalZ G.dim z % 2 = 0 then (1 : ℤ) else -1) *
    ((G.quadTables M₀).map fun t => t.weightAt (t.qForm.evalZ G.dim z)).prod *
    groupSecInd G z

/-- Active domain `dom` of points in `targetBox G.dim C` with nonzero sector indicator. -/
noncomputable def groupActiveDom (G : GroupSpec) (M₀ : ℕ) : Finset (Fin G.dim → ℤ) :=
  (targetBox G.dim (G.boundC M₀)).filter fun z => groupSecInd G z ≠ 0

/-- Universal-basis unit series `V_r(t)` obtained by folding `groupUnitList` against `quadBasisCoeffs`. -/
noncomputable def groupBasisUnits {R : Type*} [CommRing R] {s : ℕ}
    (G : GroupSpec)
    (ordVecs : Fin G.h₀ → Fin s → AffForm)
    (quotVecs : Fin G.σ.length → ℕ × (Fin s → AffForm))
    (g_u lam_u : Rˣ) (U_u Ax_u bx_u : Fin s → Rˣ) (Ay_u by_u : Fin s → Fin s → Rˣ) :
    Fin (univBasisQF G.dim).length → Rˣ :=
  let Xr_u : Fin s → Rˣ := fun i => bx_u i * (Ax_u i)⁻¹
  let Yr_u : Fin s → Fin s → Rˣ := fun i j => by_u i j * (Ay_u i j)⁻¹
  let terms := List.zip (groupUnitList g_u lam_u U_u Xr_u Yr_u) (groupUnitExpQFs G ordVecs quotVecs)
  fun r => (terms.map fun t => t.1 ^ (quadBasisCoeffs G.dim t.2).getD r.val 0).prod

/-- Canonical lifted power series `H_can : PowerSeries R` for one group `(G, ordF, quotF)` with
formal indeterminate `t = PowerSeries.X`. -/
noncomputable def groupCanonicalSeries {R : Type*} [CommRing R] {s : ℕ}
    (G : GroupSpec) (U V : ℕ)
    (ordF : Fin G.h₀ → (Fin G.k₀ → ℤ) → (Fin s → ℤ))
    (quotF : Fin G.σ.length → (Fin G.k₀ → ℤ) → (Fin s → ℤ))
    (g_u lam_u : (PowerSeries R)ˣ) (U_u Ax_u bx_u : Fin s → (PowerSeries R)ˣ)
    (Ay_u by_u : Fin s → Fin s → (PowerSeries R)ˣ) : PowerSeries R :=
  ∑ x ∈ ECIdentity.Shell.shell G.k₀ (G.J_sh : ℤ),
    (∏ μ : Fin G.h₀,
      let v := ordF μ x
      ((thetaScale v g_u U_u Ax_u Ay_u * mixed v bx_u by_u : (PowerSeries R)ˣ) : PowerSeries R) *
      ∑ l ∈ spanIdx G.K_deg,
        zp (-1 : (PowerSeries R)ˣ) l * PowerSeries.X ^ ECIdentity.Duplication.degree l *
          zp (argument v U_u) l) *
    (∏ ν : Fin G.σ.length,
      let b := G.b_cone.getD ν.val 1
      let v := quotF ν x
      ((quotientScale (b : ℤ) v g_u U_u Ax_u Ay_u * mixed v bx_u by_u ^ ((b : ℤ) ^ 2 - 1) *
        lam_u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) *
      ∑ l ∈ spanIdx U, ∑ nv ∈ window U, ∑ w ∈ window V,
        sectorTerm G.K_deg (G.B : ℤ) G.g (G.σ[ν.val]'ν.isLt) PowerSeries.X (argument v U_u)
          b l nv (w - (b : ℤ) * l))

lemma baseSignAff_evalZ_eq (G : GroupSpec) (z : Fin G.dim → ℤ) :
    (baseSignAff G).evalZ G.dim z =
      (∑ μ : Fin G.h₀, (G.coordAff μ.val).evalZ G.dim z) +
      (∑ ν : Fin G.σ.length,
        ((G.coneTripleAff ν.val).1.evalZ G.dim z + (G.coneTripleAff ν.val).2.1.evalZ G.dim z)) := by
  unfold baseSignAff
  have hfold_ord : ∀ (l : List ℕ) (init : AffForm),
      (l.foldl (fun acc μ => affAdd G.dim acc (G.coordAff μ)) init).evalZ G.dim z =
        init.evalZ G.dim z + (l.map fun μ => (G.coordAff μ).evalZ G.dim z).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a rest ih =>
      intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, affAdd_evalZ]; ring
  have hfold_cone : ∀ (l : List (Fin G.σ.length)) (init : AffForm),
      (l.foldl (fun acc ν =>
          let (lA, nuA, _) := G.coneTripleAff ν.val
          affAdd G.dim acc (affAdd G.dim lA nuA)) init).evalZ G.dim z =
        init.evalZ G.dim z + (l.map fun ν =>
          (G.coneTripleAff ν.val).1.evalZ G.dim z + (G.coneTripleAff ν.val).2.1.evalZ G.dim z).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a rest ih =>
      intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, affAdd_evalZ]; ring
  rw [hfold_cone, hfold_ord, affZero_evalZ, zero_add]
  congr 1
  rw [Fin.sum_univ_def, ← List.map_coe_finRange_eq_range]
  simp only [List.map_map, Function.comp_def]

lemma zp_neg_one_eq_ite {R : Type*} [CommRing R] (n : ℤ) :
    zp (-1 : Rˣ) n = (Int.cast (if n % 2 = 0 then (1 : ℤ) else -1) : R) := by
  have hmod : n = 2 * (n / 2) + n % 2 := (Int.mul_ediv_add_emod n 2).symm
  have hrem : n % 2 = 0 ∨ n % 2 = 1 := by omega
  have hsq : (-1 : Rˣ) ^ (2 : ℤ) = 1 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
    apply Units.ext; simp
  rcases hrem with h0 | h1
  · rw [if_pos h0, Int.cast_one]
    have h2 : n = 2 * (n / 2) := by omega
    rw [h2, zp, zpow_mul, hsq, one_zpow, Units.val_one]
  · rw [if_neg (by omega), Int.cast_neg, Int.cast_one]
    rw [hmod, h1, zp_add]
    have h2 : zp (-1 : Rˣ) (2 * (n / 2)) = 1 := by
      rw [zp, zpow_mul, hsq, one_zpow, Units.val_one]
    have h1' : zp (-1 : Rˣ) 1 = -1 := by simp [zp]
    rw [h2, h1', one_mul]

lemma zp_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (u : Aˣ) (n : ℤ) :
    φ (zp u n) = zp (Units.map φ.toMonoidHom u) n := by
  unfold zp
  have h1 : φ (u ^ n : Aˣ).val = ((Units.map φ.toMonoidHom (u ^ n)) : Bˣ).val := rfl
  rw [h1, map_zpow]

lemma prod_zp_eq_zp_sum {R ι : Type*} [CommRing R] (s : Finset ι) (u : Rˣ) (f : ι → ℤ) :
    (∏ i ∈ s, zp u (f i)) = zp u (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zp]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zp_add]

/-- Helper: product of universal-basis unit powers in ANY `CommRing S` matches `groupUnitExp_prod_eq`! -/
lemma groupBasisUnits_prod_val {S : Type*} [CommRing S] {s : ℕ}
    (G : GroupSpec)
    (ordVecs : Fin G.h₀ → Fin s → AffForm)
    (quotVecs : Fin G.σ.length → ℕ × (Fin s → AffForm))
    (g_u lam_u : Sˣ) (U_u Ax_u bx_u : Fin s → Sˣ) (Ay_u by_u : Fin s → Fin s → Sˣ)
    (z : Fin G.dim → ℤ) :
    (∏ r : Fin (univBasisQF G.dim).length,
      ((groupBasisUnits G ordVecs quotVecs g_u lam_u U_u Ax_u bx_u Ay_u by_u r ^
        ((univBasisQF G.dim)[r.val]'r.isLt).evalZ G.dim z : Sˣ) : S)) =
    (∏ μ : Fin G.h₀,
      let v : Fin s → ℤ := fun i => (ordVecs μ i).evalZ G.dim z
      let l := (G.coordAff μ.val).evalZ G.dim z
      ((thetaScale v g_u U_u Ax_u Ay_u * mixed v bx_u by_u : Sˣ) : S) *
        zp (argument v U_u) l) *
    (∏ ν : Fin G.σ.length,
      let b : ℤ := ((quotVecs ν).1 : ℤ)
      let v : Fin s → ℤ := fun i => ((quotVecs ν).2 i).evalZ G.dim z
      let argE := b * (G.coneTripleAff ν.val).1.evalZ G.dim z + (G.coneTripleAff ν.val).2.2.evalZ G.dim z
      ((quotientScale b v g_u U_u Ax_u Ay_u * mixed v bx_u by_u ^ (b ^ 2 - 1) * lam_u⁻¹ : Sˣ) : S) *
        zp (argument v U_u) argE) := by
  let Xr_u : Fin s → Sˣ := fun i => bx_u i * (Ax_u i)⁻¹
  let Yr_u : Fin s → Fin s → Sˣ := fun i j => by_u i j * (Ay_u i j)⁻¹
  let terms := List.zip (groupUnitList g_u lam_u U_u Xr_u Yr_u) (groupUnitExpQFs G ordVecs quotVecs)
  have hfac : (∏ r : Fin (univBasisQF G.dim).length,
      groupBasisUnits G ordVecs quotVecs g_u lam_u U_u Ax_u bx_u Ay_u by_u r ^
        ((univBasisQF G.dim)[r.val]'r.isLt).evalZ G.dim z) =
      (terms.map fun t => t.1 ^ t.2.evalZ G.dim z).prod :=
    (prod_unit_zpow_factorize terms z).symm
  have hgue := groupUnitExp_prod_eq G ordVecs quotVecs g_u lam_u U_u Ax_u bx_u Ay_u by_u z
  have hval := congrArg (Units.coeHom S) (hfac.trans hgue)
  rw [map_prod, map_mul, map_prod, map_prod] at hval
  refine hval.trans (congrArg₂ (· * ·) ?_ ?_)
  · refine Finset.prod_congr rfl fun μ _ => ?_
    dsimp only; exact Units.val_mul _ _
  · refine Finset.prod_congr rfl fun ν _ => ?_
    dsimp only; exact Units.val_mul _ _

set_option maxHeartbeats 1200000 in
/-- **Master Cleared Power-Series Congruence (`group_cleared_powerSeries_eq`)**:
Over `PowerSeries (LiftedRing p e_w fLift)`, the universal-basis factored sum over
`groupActiveDom G (p^(e_w+1))` agrees on every coefficient `d ≤ G.K_deg` with
`D_w * groupCanonicalSeries`! -/
theorem group_cleared_powerSeries_eq {p e_w s : ℕ} {fLift : (ZMod (p ^ (e_w + 1)))[X]}
    (G : GroupSpec) (hg : 1 ≤ G.g) (hA : 1 ≤ G.A) (hA_even : Even G.A) (hK : 0 < G.K_deg)
    (hb_pos : ∀ ν : Fin G.σ.length, 0 < G.b_cone.getD ν.val 1)
    (hb_le : ∀ ν : Fin G.σ.length, (G.b_cone.getD ν.val 1) ^ 2 ≤ G.K_deg)
    (hV_top : sphereVTop G.A G.g G.K_deg G.numCoords ≤ G.V_top)
    {U V : ℕ} (hU : G.K_deg < tri (U + 1))
    (hV : ∀ ν : Fin G.σ.length, G.b_cone.getD ν.val 1 * (U + 1) + G.K_deg + 1 ≤ V)
    (ordVecs : Fin G.h₀ → Fin s → AffForm)
    (quotVecs : Fin G.σ.length → ℕ × (Fin s → AffForm))
    (ordF : Fin G.h₀ → (Fin G.k₀ → ℤ) → (Fin s → ℤ))
    (quotF : Fin G.σ.length → (Fin G.k₀ → ℤ) → (Fin s → ℤ))
    (hordF : ∀ μ z i, (ordVecs μ i).evalZ G.dim z = ordF μ (fun k => z ⟨k.val, G.sphereVar_lt k.isLt⟩) i)
    (hquotF_b : ∀ ν, (quotVecs ν).1 = G.b_cone.getD ν.val 1)
    (hquotF_v : ∀ ν z i, ((quotVecs ν).2 i).evalZ G.dim z = quotF ν (fun k => z ⟨k.val, G.sphereVar_lt k.isLt⟩) i)
    (g_u lam_u : (PowerSeries (LiftedRing p e_w fLift))ˣ)
    (U_u Ax_u bx_u : Fin s → (PowerSeries (LiftedRing p e_w fLift))ˣ)
    (Ay_u by_u : Fin s → Fin s → (PowerSeries (LiftedRing p e_w fLift))ˣ) :
    let R := LiftedRing p e_w fLift
    let M₀ := p ^ (e_w + 1)
    let D_w := (computedClearedShellWeights G.A (groupActive G)).totalDen (2 * G.g) 0
    let V_b := groupBasisUnits G ordVecs quotVecs g_u lam_u U_u Ax_u bx_u Ay_u by_u
    let H_can := groupCanonicalSeries G U V ordF quotF g_u lam_u U_u Ax_u bx_u Ay_u by_u
    ∀ d ≤ G.K_deg,
      PowerSeries.coeff d
        (∑ z ∈ groupActiveDom G M₀,
          (groupSignedWeight G M₀ z : PowerSeries R) *
          PowerSeries.X ^ ((groupTExpQF G).evalZ G.dim z).toNat *
          ∏ r : Fin (univBasisQF G.dim).length,
            ((V_b r ^ ((univBasisQF G.dim)[r.val]'r.isLt).evalZ G.dim z : (PowerSeries R)ˣ) :
              PowerSeries R)) =
      (D_w : R) * PowerSeries.coeff d H_can := by
  intro R M₀ D_w V_b H_can d hd
  let S := groupActive G
  let M := fun j => shellCutoff G.A (S j).card
  let W := computedClearedShellWeights G.A S
  let L := quadratic 0 S M
  -- Define the `PowerSeries R`-valued integrand `G_ser x y` (with odd-front guard)
  let G_ser (x : Fin G.k₀ → ℤ) (y : Fin G.numCoords → ℤ) : PowerSeries R :=
    if ∀ c : Fin G.numCoords, (G.coords[c.val]'c.isLt).isFrontL = true → Odd (y c) then
      (∏ μ : Fin G.h₀,
        let v := ordF μ x
        let l := y ⟨μ.val, ordCoord_lt G μ.isLt⟩
        ((thetaScale v g_u U_u Ax_u Ay_u * mixed v bx_u by_u : (PowerSeries R)ˣ) : PowerSeries R) *
        (zp (-1 : (PowerSeries R)ˣ) l * PowerSeries.X ^ ECIdentity.Duplication.degree l *
          zp (argument v U_u) l)) *
      (∏ ν : Fin G.σ.length,
        let b := G.b_cone.getD ν.val 1
        let v := quotF ν x
        let (l, nv, k) := coneTripleOfY G y ν
        let ind : ℤ :=
          match G.σ[ν.val]'ν.isLt with
          | .front => if 0 ≤ k then 1 else 0
          | sc => sectorIndicator (G.K_deg : ℤ) (G.B : ℤ) G.g sc nv k
        ((quotientScale (b : ℤ) v g_u U_u Ax_u Ay_u * mixed v bx_u by_u ^ ((b : ℤ) ^ 2 - 1) *
          lam_u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) *
        ((Int.cast ind : PowerSeries R) * zp (-1 : (PowerSeries R)ˣ) (l + nv) *
          PowerSeries.X ^ coneDegree l nv k * zp (argument v U_u) ((b : ℤ) * l + k)))
    else 0
  -- Step 1: On `targetBox G.dim (G.boundC M₀)`, the summand with `wt_z` matches `groupActiveDom`!
  have hpoint : ∀ z : Fin G.dim → ℤ,
      (if groupSecInd G z ≠ 0 then
        (groupSignedWeight G M₀ z : PowerSeries R) *
        PowerSeries.X ^ ((groupTExpQF G).evalZ G.dim z).toNat *
        ∏ r : Fin (univBasisQF G.dim).length,
          ((V_b r ^ ((univBasisQF G.dim)[r.val]'r.isLt).evalZ G.dim z : (PowerSeries R)ˣ) : PowerSeries R)
      else 0) =
      ((((G.quadTables M₀).map fun t => t.weightAt (t.qForm.evalZ G.dim z)).prod : ℤ) : PowerSeries R) *
        G_ser (fun k => z ⟨k.val, G.sphereVar_lt k.isLt⟩) (fun c => (G.coordAff c.val).evalZ G.dim z) := by
    intro z
    have hodd_all : ∀ c : Fin G.numCoords, (G.coords[c.val]'c.isLt).isFrontL = true →
        Odd ((G.coordAff c.val).evalZ G.dim z) :=
      fun c hf => groupPointToShellRep_front_odd G hA_even hg z c hf
    have htri_eq : ∀ ν : Fin G.σ.length,
        coneTripleOfY G (fun c => (G.coordAff c.val).evalZ G.dim z) ν =
          ((G.coneTripleAff ν.val).1.evalZ G.dim z,
           (G.coneTripleAff ν.val).2.1.evalZ G.dim z,
           (G.coneTripleAff ν.val).2.2.evalZ G.dim z) :=
      fun ν => coneTripleOfY_eq_coneTripleAff G hA_even hg z ν
    by_cases hsec : groupSecInd G z = 0
    · rw [if_neg (not_not.mpr hsec)]
      symm
      have hG0 : G_ser (fun k => z ⟨k.val, G.sphereVar_lt k.isLt⟩)
          (fun c => (G.coordAff c.val).evalZ G.dim z) = 0 := by
        dsimp only [G_ser]
        rw [if_pos hodd_all]
        have hex0 : ∃ ν : Fin G.σ.length,
            (let (_, nv, k) := coneTripleOfY G (fun c => (G.coordAff c.val).evalZ G.dim z) ν
             match G.σ[ν.val]'ν.isLt with
             | .front => if 0 ≤ k then (1 : ℤ) else 0
             | sc => sectorIndicator (G.K_deg : ℤ) (G.B : ℤ) G.g sc nv k) = 0 := by
          unfold groupSecInd at hsec
          obtain ⟨ν, _, hν0⟩ := Finset.prod_eq_zero_iff.mp hsec
          exact ⟨ν, by rw [htri_eq ν]; exact hν0⟩
        obtain ⟨ν0, hν0⟩ := hex0
        rw [Finset.prod_eq_zero (Finset.mem_univ ν0) (by
          dsimp only at hν0 ⊢
          rw [hν0, Int.cast_zero, zero_mul, zero_mul, zero_mul, mul_zero]), mul_zero]
      rw [hG0, mul_zero]
    · rw [if_pos hsec]
      -- Simplify `V_b` product via `prod_unit_zpow_factorize` and `groupUnitExp_prod_eq`!
      have hVb_prod :
          (∏ r : Fin (univBasisQF G.dim).length,
            ((V_b r ^ ((univBasisQF G.dim)[r.val]'r.isLt).evalZ G.dim z : (PowerSeries R)ˣ) : PowerSeries R)) =
          (∏ μ : Fin G.h₀,
            let v := ordF μ (fun k => z ⟨k.val, G.sphereVar_lt k.isLt⟩)
            let l := (G.coordAff μ.val).evalZ G.dim z
            ((thetaScale v g_u U_u Ax_u Ay_u * mixed v bx_u by_u : (PowerSeries R)ˣ) : PowerSeries R) *
              zp (argument v U_u) l) *
          (∏ ν : Fin G.σ.length,
            let b := G.b_cone.getD ν.val 1
            let v := quotF ν (fun k => z ⟨k.val, G.sphereVar_lt k.isLt⟩)
            let argE := (b : ℤ) * (G.coneTripleAff ν.val).1.evalZ G.dim z +
              (G.coneTripleAff ν.val).2.2.evalZ G.dim z
            ((quotientScale (b : ℤ) v g_u U_u Ax_u Ay_u * mixed v bx_u by_u ^ ((b : ℤ) ^ 2 - 1) *
              lam_u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) *
              zp (argument v U_u) argE) := by
        rw [groupBasisUnits_prod_val G ordVecs quotVecs g_u lam_u U_u Ax_u bx_u Ay_u by_u z]
        refine congrArg₂ (· * ·) ?_ ?_
        · refine Finset.prod_congr rfl fun μ _ => ?_
          have hv : (fun i => (ordVecs μ i).evalZ G.dim z) =
              ordF μ (fun k => z ⟨k.val, G.sphereVar_lt k.isLt⟩) := funext fun i => hordF μ z i
          dsimp only; rw [hv]
        · refine Finset.prod_congr rfl fun ν _ => ?_
          have hv : (fun i => ((quotVecs ν).2 i).evalZ G.dim z) =
              quotF ν (fun k => z ⟨k.val, G.sphereVar_lt k.isLt⟩) := funext fun i => hquotF_v ν z i
          dsimp only; rw [hv, hquotF_b ν]
      -- Simplify `X^E(z)` via `groupTExpQF_evalZ_and_nonneg`!
      have htExp := (groupTExpQF_evalZ_and_nonneg G hK z).2 hsec
      have hX_pow : (PowerSeries.X : PowerSeries R) ^ ((groupTExpQF G).evalZ G.dim z).toNat =
          (∏ μ : Fin G.h₀, (PowerSeries.X : PowerSeries R) ^
              ECIdentity.Duplication.degree ((G.coordAff μ.val).evalZ G.dim z)) *
          (∏ ν : Fin G.σ.length, (PowerSeries.X : PowerSeries R) ^
              coneDegree ((G.coneTripleAff ν.val).1.evalZ G.dim z)
                ((G.coneTripleAff ν.val).2.1.evalZ G.dim z)
                ((G.coneTripleAff ν.val).2.2.evalZ G.dim z)) := by
        rw [htExp.2, pow_add, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
      -- Simplify `sgnBase` via `baseSignAff_evalZ_eq` and `zp_neg_one_eq_ite`!
      have hsgn : (Int.cast (if (baseSignAff G).evalZ G.dim z % 2 = 0 then (1 : ℤ) else -1) : PowerSeries R) =
          (∏ μ : Fin G.h₀, zp (-1 : (PowerSeries R)ˣ) ((G.coordAff μ.val).evalZ G.dim z)) *
          (∏ ν : Fin G.σ.length, zp (-1 : (PowerSeries R)ˣ)
            ((G.coneTripleAff ν.val).1.evalZ G.dim z + (G.coneTripleAff ν.val).2.1.evalZ G.dim z)) := by
        rw [← zp_neg_one_eq_ite, baseSignAff_evalZ_eq, zp_add,
          prod_zp_eq_zp_sum, prod_zp_eq_zp_sum]
      -- Simplify `secInd` product cast!
      have hsec_cast : (groupSecInd G z : PowerSeries R) =
          ∏ ν : Fin G.σ.length,
            (Int.cast (match G.σ[ν.val]'ν.isLt with
              | .front => if 0 ≤ (G.coneTripleAff ν.val).2.2.evalZ G.dim z then (1 : ℤ) else 0
              | sc => sectorIndicator (G.K_deg : ℤ) (G.B : ℤ) G.g sc
                  ((G.coneTripleAff ν.val).2.1.evalZ G.dim z)
                  ((G.coneTripleAff ν.val).2.2.evalZ G.dim z)) : PowerSeries R) := by
        unfold groupSecInd; rw [Int.cast_prod]
      -- Combine everything on LHS and match RHS!
      unfold groupSignedWeight
      rw [Int.cast_mul, Int.cast_mul, hsgn, hsec_cast, hX_pow, hVb_prod]
      dsimp only [G_ser]
      rw [if_pos hodd_all]
      simp_rw [htri_eq]
      simp only [Finset.prod_mul_distrib]
      ring
  -- Step 2: Rewrite LHS via `targetBox`, then apply `groupQuadSupport_sum_eq_shell_repDomain` at coeff `d`!
  have hlhs_box :
      PowerSeries.coeff d
        (∑ z ∈ groupActiveDom G M₀,
          (groupSignedWeight G M₀ z : PowerSeries R) *
          PowerSeries.X ^ ((groupTExpQF G).evalZ G.dim z).toNat *
          ∏ r : Fin (univBasisQF G.dim).length,
            ((V_b r ^ ((univBasisQF G.dim)[r.val]'r.isLt).evalZ G.dim z : (PowerSeries R)ˣ) : PowerSeries R)) =
      ∑ z ∈ targetBox G.dim (G.boundC M₀),
        ((((G.quadTables M₀).map fun t => t.weightAt (t.qForm.evalZ G.dim z)).prod : ℤ) : R) *
        PowerSeries.coeff d
          (G_ser (fun k => z ⟨k.val, G.sphereVar_lt k.isLt⟩) (fun c => (G.coordAff c.val).evalZ G.dim z)) := by
    unfold groupActiveDom
    rw [Finset.sum_filter, map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hpoint z]
    have hcoeff_int : ∀ (c : ℤ) (F : PowerSeries R),
        PowerSeries.coeff d ((c : PowerSeries R) * F) = (c : R) * PowerSeries.coeff d F := fun c F => by
      rw [← map_intCast (PowerSeries.C (R := R)) c, PowerSeries.coeff_C_mul]
    exact hcoeff_int _ _
  rw [hlhs_box]
  have hF_even : ∀ x y, (∃ c : Fin G.numCoords, (G.coords[c.val]'c.isLt).isFrontL = true ∧ ¬ Odd (y c)) →
      PowerSeries.coeff d (G_ser x y) = 0 := by
    intro x y ⟨c, hf, hnot⟩
    have hG0 : G_ser x y = 0 := by
      dsimp only [G_ser]
      rw [if_neg (fun h => hnot (h c hf))]
    rw [hG0, map_zero]
  rw [groupQuadSupport_sum_eq_shell_repDomain G hg hA_even (fun x y => PowerSeries.coeff d (G_ser x y)) hF_even]
  -- Step 3: Pull `PowerSeries.coeff d` outside and apply `group_cleared_tate_sum_eq` in `Jet R G.K_deg`!
  rw [show PowerSeries.coeff d H_can =
        ∑ x ∈ ECIdentity.Shell.shell G.k₀ (G.J_sh : ℤ),
          PowerSeries.coeff d
            ((∏ μ : Fin G.h₀,
                let v := ordF μ x
                ((thetaScale v g_u U_u Ax_u Ay_u * mixed v bx_u by_u : (PowerSeries R)ˣ) : PowerSeries R) *
                ∑ l ∈ spanIdx G.K_deg,
                  zp (-1 : (PowerSeries R)ˣ) l * PowerSeries.X ^ ECIdentity.Duplication.degree l *
                    zp (argument v U_u) l) *
             (∏ ν : Fin G.σ.length,
                let b := G.b_cone.getD ν.val 1
                let v := quotF ν x
                ((quotientScale (b : ℤ) v g_u U_u Ax_u Ay_u * mixed v bx_u by_u ^ ((b : ℤ) ^ 2 - 1) *
                  lam_u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) *
                ∑ l ∈ spanIdx U, ∑ nv ∈ window U, ∑ w ∈ window V,
                  sectorTerm G.K_deg (G.B : ℤ) G.g (G.σ[ν.val]'ν.isLt) PowerSeries.X (argument v U_u)
                    b l nv (w - (b : ℤ) * l))) from by unfold H_can groupCanonicalSeries; rw [map_sum]]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  -- Show equality of `PowerSeries.coeff d` by proving equality after `cut R G.K_deg`!
  have hcut_eq :
      cut R G.K_deg
        (∑ pz ∈ repDomain S M (2 * G.g) 0 G.V_top,
          PowerSeries.C (W.pathWeight (R := R) 0 pz.1) *
            G_ser x (L.assemble G.B (G.A : ℤ) 0 pz.1 pz.2)) =
      cut R G.K_deg
        (PowerSeries.C (D_w : R) *
          ((∏ μ : Fin G.h₀,
              let v := ordF μ x
              ((thetaScale v g_u U_u Ax_u Ay_u * mixed v bx_u by_u : (PowerSeries R)ˣ) : PowerSeries R) *
              ∑ l ∈ spanIdx G.K_deg,
                zp (-1 : (PowerSeries R)ˣ) l * PowerSeries.X ^ ECIdentity.Duplication.degree l *
                  zp (argument v U_u) l) *
           (∏ ν : Fin G.σ.length,
              let b := G.b_cone.getD ν.val 1
              let v := quotF ν x
              ((quotientScale (b : ℤ) v g_u U_u Ax_u Ay_u * mixed v bx_u by_u ^ ((b : ℤ) ^ 2 - 1) *
                lam_u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) *
              ∑ l ∈ spanIdx U, ∑ nv ∈ window U, ∑ w ∈ window V,
                sectorTerm G.K_deg (G.B : ℤ) G.g (G.σ[ν.val]'ν.isLt) PowerSeries.X (argument v U_u)
                  b l nv (w - (b : ℤ) * l)))) := by
    let tJ : ECIdentity.Flatten.Jet R G.K_deg := cut R G.K_deg PowerSeries.X
    have htJ : tJ ^ (G.K_deg + 1) = 0 :=
      ECIdentity.Uniqueness.cut_nilpotent PowerSeries.X (by simp) G.K_deg
    let cHom : (PowerSeries R)ˣ →* (ECIdentity.Flatten.Jet R G.K_deg)ˣ :=
      Units.map (cut R G.K_deg).toMonoidHom
    let scaleJ : ECIdentity.Flatten.Jet R G.K_deg :=
      cut R G.K_deg
        ((∏ μ : Fin G.h₀,
            let v := ordF μ x
            ((thetaScale v g_u U_u Ax_u Ay_u * mixed v bx_u by_u : (PowerSeries R)ˣ) : PowerSeries R)) *
         (∏ ν : Fin G.σ.length,
            let b := G.b_cone.getD ν.val 1
            let v := quotF ν x
            ((quotientScale (b : ℤ) v g_u U_u Ax_u Ay_u * mixed v bx_u by_u ^ ((b : ℤ) ^ 2 - 1) *
              lam_u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R)))
    have h62 := group_cleared_tate_sum_eq (R := ECIdentity.Flatten.Jet R G.K_deg)
      G hg hA hK hb_pos hb_le hV_top htJ
      (fun μ => cHom (argument (ordF μ x) U_u))
      (fun ν => cHom (argument (quotF ν x) U_u)) hU hV
    have hpw_cast : ∀ pz : (Fin (2 * G.g) → Digit (Fin G.numCoords)) × (Fin G.numCoords → ℤ),
        cut R G.K_deg (PowerSeries.C (W.pathWeight (R := R) 0 pz.1)) =
          W.pathWeight (R := ECIdentity.Flatten.Jet R G.K_deg) 0 pz.1 := fun pz => by
      unfold ClearedShellWeights.pathWeight
      rw [map_prod, map_prod]
      refine Finset.prod_congr rfl fun t _ => by
        rw [map_intCast, map_intCast]
    have hDw_cast : cut R G.K_deg (PowerSeries.C (D_w : R)) =
        (W.totalDen (2 * G.g) 0 : ECIdentity.Flatten.Jet R G.K_deg) := by
      dsimp only [D_w, W, S]
      rw [map_natCast, map_natCast]
    have hG_cut : ∀ y : Fin G.numCoords → ℤ,
        cut R G.K_deg (G_ser x y) =
          scaleJ *
            (if ∀ c : Fin G.numCoords, (G.coords[c.val]'c.isLt).isFrontL = true → Odd (y c) then
              (∏ μ : Fin G.h₀,
                let l := y ⟨μ.val, ordCoord_lt G μ.isLt⟩
                zp (-1 : (ECIdentity.Flatten.Jet R G.K_deg)ˣ) l *
                  tJ ^ ECIdentity.Duplication.degree l *
                  zp (cHom (argument (ordF μ x) U_u)) l) *
              (∏ ν : Fin G.σ.length,
                let (l, nv, k) := coneTripleOfY G y ν
                let b := G.b_cone.getD ν.val 1
                let ind : ℤ :=
                  match G.σ[ν.val]'ν.isLt with
                  | .front => if 0 ≤ k then 1 else 0
                  | sc => sectorIndicator (G.K_deg : ℤ) (G.B : ℤ) G.g sc nv k
                (Int.cast ind : ECIdentity.Flatten.Jet R G.K_deg) *
                  zp (-1 : (ECIdentity.Flatten.Jet R G.K_deg)ˣ) (l + nv) *
                  tJ ^ coneDegree l nv k *
                  zp (cHom (argument (quotF ν x) U_u)) ((b : ℤ) * l + k))
            else 0) := by
      intro y
      dsimp only [G_ser, scaleJ]
      split_ifs with hodd
      · simp only [Finset.prod_mul_distrib, map_mul, map_prod, map_pow]
        have hzp1 : ∀ n : ℤ, cut R G.K_deg (zp (-1 : (PowerSeries R)ˣ) n) =
            zp (-1 : (ECIdentity.Flatten.Jet R G.K_deg)ˣ) n := fun n => by
          rw [zp_map]
          have hm1 : Units.map (cut R G.K_deg).toMonoidHom (-1 : (PowerSeries R)ˣ) = -1 := by
            apply Units.ext; change (cut R G.K_deg) (-1) = -1; exact map_neg _ 1 |>.trans (by rw [map_one])
          rw [hm1]
        have hcut_int : ∀ a : ℤ, cut R G.K_deg (a : PowerSeries R) = (a : ECIdentity.Flatten.Jet R G.K_deg) :=
          fun a => map_intCast (cut R G.K_deg) a
        simp only [hzp1, zp_map, hcut_int]
        dsimp only [tJ, cHom]
        ring
      · rw [map_zero, mul_zero]
    rw [map_sum]
    have hlhs_step :
        (∑ pz ∈ repDomain S M (2 * G.g) 0 G.V_top,
          cut R G.K_deg (PowerSeries.C (W.pathWeight (R := R) 0 pz.1) *
            G_ser x (L.assemble G.B (G.A : ℤ) 0 pz.1 pz.2))) =
        scaleJ *
          (∑ pz ∈ repDomain S M (2 * G.g) 0 G.V_top,
            W.pathWeight (R := ECIdentity.Flatten.Jet R G.K_deg) 0 pz.1 *
              (if ∀ c : Fin G.numCoords, (G.coords[c.val]'c.isLt).isFrontL = true →
                  Odd (L.assemble G.B (G.A : ℤ) 0 pz.1 pz.2 c) then
                (∏ μ : Fin G.h₀,
                  let l := L.assemble G.B (G.A : ℤ) 0 pz.1 pz.2 ⟨μ.val, ordCoord_lt G μ.isLt⟩
                  zp (-1 : (ECIdentity.Flatten.Jet R G.K_deg)ˣ) l *
                    tJ ^ ECIdentity.Duplication.degree l *
                    zp (cHom (argument (ordF μ x) U_u)) l) *
                (∏ ν : Fin G.σ.length,
                  let (l, nv, k) := coneTripleOfY G (L.assemble G.B (G.A : ℤ) 0 pz.1 pz.2) ν
                  let b := G.b_cone.getD ν.val 1
                  let ind : ℤ :=
                    match G.σ[ν.val]'ν.isLt with
                    | .front => if 0 ≤ k then 1 else 0
                    | sc => sectorIndicator (G.K_deg : ℤ) (G.B : ℤ) G.g sc nv k
                  (Int.cast ind : ECIdentity.Flatten.Jet R G.K_deg) *
                    zp (-1 : (ECIdentity.Flatten.Jet R G.K_deg)ˣ) (l + nv) *
                    tJ ^ coneDegree l nv k *
                    zp (cHom (argument (quotF ν x) U_u)) ((b : ℤ) * l + k))
              else 0)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun pz _ => ?_
      rw [map_mul, hpw_cast, hG_cut]
      ring
    rw [hlhs_step, map_mul, hDw_cast]
    have hrhs_cut :
        cut R G.K_deg
          ((∏ μ : Fin G.h₀,
              let v := ordF μ x
              ((thetaScale v g_u U_u Ax_u Ay_u * mixed v bx_u by_u : (PowerSeries R)ˣ) : PowerSeries R) *
              ∑ l ∈ spanIdx G.K_deg,
                zp (-1 : (PowerSeries R)ˣ) l * PowerSeries.X ^ ECIdentity.Duplication.degree l *
                  zp (argument v U_u) l) *
           (∏ ν : Fin G.σ.length,
              let b := G.b_cone.getD ν.val 1
              let v := quotF ν x
              ((quotientScale (b : ℤ) v g_u U_u Ax_u Ay_u * mixed v bx_u by_u ^ ((b : ℤ) ^ 2 - 1) *
                lam_u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) *
              ∑ l ∈ spanIdx U, ∑ nv ∈ window U, ∑ w ∈ window V,
                sectorTerm G.K_deg (G.B : ℤ) G.g (G.σ[ν.val]'ν.isLt) PowerSeries.X (argument v U_u)
                  b l nv (w - (b : ℤ) * l))) =
        scaleJ *
          ((∏ μ : Fin G.h₀, ∑ l ∈ spanIdx G.K_deg,
              zp (-1 : (ECIdentity.Flatten.Jet R G.K_deg)ˣ) l *
                tJ ^ ECIdentity.Duplication.degree l *
                zp (cHom (argument (ordF μ x) U_u)) l) *
           (∏ ν : Fin G.σ.length, ∑ l ∈ spanIdx U, ∑ nv ∈ window U, ∑ w ∈ window V,
              sectorTerm G.K_deg (G.B : ℤ) G.g (G.σ[ν.val]'ν.isLt) tJ
                (cHom (argument (quotF ν x) U_u)) (G.b_cone.getD ν.val 1) l nv
                (w - (G.b_cone.getD ν.val 1 : ℤ) * l))) := by
      dsimp only [scaleJ]
      simp only [Finset.prod_mul_distrib, map_mul, map_prod, map_sum, map_pow]
      have hzp1 : ∀ n : ℤ, cut R G.K_deg (zp (-1 : (PowerSeries R)ˣ) n) =
          zp (-1 : (ECIdentity.Flatten.Jet R G.K_deg)ˣ) n := fun n => by
        rw [zp_map]
        have hm1 : Units.map (cut R G.K_deg).toMonoidHom (-1 : (PowerSeries R)ˣ) = -1 := by
          apply Units.ext; change (cut R G.K_deg) (-1) = -1; exact (map_neg _ 1).trans (by rw [map_one])
        rw [hm1]
      have hcut_int : ∀ a : ℤ, cut R G.K_deg (a : PowerSeries R) = (a : ECIdentity.Flatten.Jet R G.K_deg) :=
        fun a => map_intCast (cut R G.K_deg) a
      have hsec_map : ∀ (sc : SectorChoice G.g) (z_u : (PowerSeries R)ˣ) (b : ℕ) (l nv k : ℤ),
          cut R G.K_deg (sectorTerm G.K_deg (G.B : ℤ) G.g sc PowerSeries.X z_u b l nv k) =
            sectorTerm G.K_deg (G.B : ℤ) G.g sc tJ (cHom z_u) b l nv k := by
        intro sc z_u b l nv k
        unfold sectorTerm
        simp only [map_mul, map_pow, hcut_int, hzp1, zp_map]
        rfl
      simp_rw [hsec_map, hzp1, zp_map]
      dsimp only [tJ, cHom]
      ring
    rw [hrhs_cut]
    exact (congrArg (scaleJ * ·) h62).trans (by ring)
  have hcoeff_eq := (ECIdentity.TateAddition.cut_eq_iff G.K_deg _ _).mp hcut_eq d (Nat.lt_succ_of_le hd)
  simpa only [map_sum, PowerSeries.coeff_C_mul] using hcoeff_eq

/-- Construct a complete `TateSphereBridge.LiftedGroupSpec` for any group `G` from
`group_cleared_powerSeries_eq`! -/
noncomputable def sphereGroup_liftedSpec {p m e_w s N E_max : ℕ}
    [Fact p.Prime] {f : (ZMod p)[X]} (hdeg : f.natDegree = m) [Fact (Irreducible f)]
    {fLift : (ZMod (p ^ (e_w + 1)))[X]} (hfLift : fLift.Monic) (hlift : fLift.map (redCoeff p e_w) = f)
    (G : GroupSpec) (hg : 1 ≤ G.g) (hA : 1 ≤ G.A) (hA_even : Even G.A) (hK : 0 < G.K_deg)
    (hb_pos : ∀ ν : Fin G.σ.length, 0 < G.b_cone.getD ν.val 1)
    (hb_le : ∀ ν : Fin G.σ.length, (G.b_cone.getD ν.val 1) ^ 2 ≤ G.K_deg)
    (hV_top : sphereVTop G.A G.g G.K_deg G.numCoords ≤ G.V_top)
    {D' : ℕ} (hDw : (computedClearedShellWeights G.A (groupActive G)).totalDen (2 * G.g) 0 = p ^ e_w * D')
    (hD' : ¬ p ∣ D')
    (lam : Fin N → LiftedRing p e_w fLift)
    (hlam_inj : Function.Injective (fun i => reduce hlift (lam i)))
    {U V : ℕ} (hU : G.K_deg < tri (U + 1))
    (hV : ∀ ν : Fin G.σ.length, G.b_cone.getD ν.val 1 * (U + 1) + G.K_deg + 1 ≤ V)
    (ordVecs : Fin G.h₀ → Fin s → AffForm)
    (quotVecs : Fin G.σ.length → ℕ × (Fin s → AffForm))
    (ordF : Fin G.h₀ → (Fin G.k₀ → ℤ) → (Fin s → ℤ))
    (quotF : Fin G.σ.length → (Fin G.k₀ → ℤ) → (Fin s → ℤ))
    (hordF : ∀ μ z i, (ordVecs μ i).evalZ G.dim z = ordF μ (fun k => z ⟨k.val, G.sphereVar_lt k.isLt⟩) i)
    (hquotF_b : ∀ ν, (quotVecs ν).1 = G.b_cone.getD ν.val 1)
    (hquotF_v : ∀ ν z i, ((quotVecs ν).2 i).evalZ G.dim z = quotF ν (fun k => z ⟨k.val, G.sphereVar_lt k.isLt⟩) i)
    (g_u lam_u : (PowerSeries (LiftedRing p e_w fLift))ˣ)
    (U_u Ax_u bx_u : Fin s → (PowerSeries (LiftedRing p e_w fLift))ˣ)
    (Ay_u by_u : Fin s → Fin s → (PowerSeries (LiftedRing p e_w fLift))ˣ)
    (hE_max : ∀ z ∈ groupActiveDom G (p ^ (e_w + 1)), ((groupTExpQF G).evalZ G.dim z).toNat ≤ E_max)
    (hN : E_max + 3 * G.K_deg * (univBasisQF G.dim).length * ((max (G.boundC (p ^ (e_w + 1))) 1) ^ 2 + 1) < N) :
    LiftedGroupSpec hdeg G.K_deg
      ((groupCanonicalSeries G U V ordF quotF g_u lam_u U_u Ax_u bx_u Ay_u by_u).map (reduce hlift)) where
  e := e_w
  D_w := (computedClearedShellWeights G.A (groupActive G)).totalDen (2 * G.g) 0
  D' := D'
  hDw := hDw
  hD' := hD'
  fLift := fLift
  hfLift := hfLift
  hlift := hlift
  N := N
  lam := lam
  hlam_inj := hlam_inj
  α := Fin G.dim → ℤ
  dom := groupActiveDom G (p ^ (e_w + 1))
  r₀ := (univBasisQF G.dim).length
  E_max := E_max
  J₀ := (max (G.boundC (p ^ (e_w + 1))) 1) ^ 2 + 1
  V := groupBasisUnits G ordVecs quotVecs g_u lam_u U_u Ax_u bx_u Ay_u by_u
  a := fun _ => 1
  wt := groupSignedWeight G (p ^ (e_w + 1))
  E := fun z => ((groupTExpQF G).evalZ G.dim z).toNat
  P := fun z r => ((univBasisQF G.dim)[r.val]'r.isLt).evalZ G.dim z
  hE := hE_max
  hP_lo := fun z hz r => by
    have hz_box : ∀ i : Fin G.dim, |z i| ≤ (G.boundC (p ^ (e_w + 1)) : ℤ) :=
      (mem_targetBox_iff G.dim (G.boundC (p ^ (e_w + 1))) z).mp (Finset.mem_filter.mp hz).1
    have hbd := univBasisQF_abs_le G.dim (G.boundC (p ^ (e_w + 1))) hz_box (List.getElem_mem r.isLt)
    have hlo := neg_le_of_abs_le hbd
    push_cast at hlo ⊢; linarith
  hP_hi := fun z hz r => by
    have hz_box : ∀ i : Fin G.dim, |z i| ≤ (G.boundC (p ^ (e_w + 1)) : ℤ) :=
      (mem_targetBox_iff G.dim (G.boundC (p ^ (e_w + 1))) z).mp (Finset.mem_filter.mp hz).1
    have hbd := univBasisQF_abs_le G.dim (G.boundC (p ^ (e_w + 1))) hz_box (List.getElem_mem r.isLt)
    have hhi := le_of_abs_le hbd
    push_cast at hhi ⊢; linarith
  hN := hN
  H_can := groupCanonicalSeries G U V ordF quotF g_u lam_u U_u Ax_u bx_u Ay_u by_u
  hred_target := fun d _ => (PowerSeries.coeff_map (reduce hlift) d _).symm
  hcleared := fun d hd => by
    simpa only [one_mul] using
      group_cleared_powerSeries_eq G hg hA hA_even hK hb_pos hb_le hV_top hU hV
        ordVecs quotVecs ordF quotF hordF hquotF_b hquotF_v g_u lam_u U_u Ax_u bx_u Ay_u by_u d hd

/-- **Exact Node-Value Match (`sphereGroup_nodeValues_eq_sum_validTaus`)**:
For any lifted unit node `lam_r : (LiftedRing p e_w fLift)ˣ`, summing
`toR (nodeTargetRem (buildNodeInput G p e_w m fRem constPoly basePairs τ))` over `τ ∈ G.validTaus`
(where `constPoly` represents `1` and `basePairs` folds `lam_r^{c_{E,t}}` into `(U_t(lam_r), U'_t(lam_r))`)
equals `LiftedGroupSpec.nodeValues r` **IDENTICALLY** in `LiftedRing p e_w fLift`! -/
theorem sphereGroup_nodeValues_eq_sum_validTaus
    {p m e_w s : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    {fRem : List ℕ} (hf_len : fRem.length = m) (hf_lt : ∀ x ∈ fRem, x < p ^ (e_w + 1))
    (G : GroupSpec) (hg : 1 ≤ G.g) (hK : 0 < G.K_deg)
    (ordVecs : Fin G.h₀ → Fin s → AffForm)
    (quotVecs : Fin G.σ.length → ℕ × (Fin s → AffForm))
    (g_u lam_u : (PowerSeries (LiftedRing p e_w (fLiftPoly (p ^ (e_w + 1)) fRem)))ˣ)
    (U_u Ax_u bx_u : Fin s → (PowerSeries (LiftedRing p e_w (fLiftPoly (p ^ (e_w + 1)) fRem)))ˣ)
    (Ay_u by_u : Fin s → Fin s → (PowerSeries (LiftedRing p e_w (fLiftPoly (p ^ (e_w + 1)) fRem)))ˣ)
    (lam_r : (LiftedRing p e_w (fLiftPoly (p ^ (e_w + 1)) fRem))ˣ)
    {constPoly : List ℕ} (hc_len : constPoly.length ≤ m) (hc_lt : ∀ c ∈ constPoly, c < p ^ (e_w + 1))
    (hc_one : AdjoinRoot.mk (fLiftPoly (p ^ (e_w + 1)) fRem) (listToPolyZMod (p ^ (e_w + 1)) constPoly) = 1)
    (basePairs : List (List ℕ × List ℕ × QuadFormData))
    (hb_len : ∀ bp ∈ basePairs, bp.1.length ≤ m ∧ bp.2.1.length ≤ m)
    (hb_lt : ∀ bp ∈ basePairs,
      (∀ c ∈ bp.1, c < p ^ (e_w + 1)) ∧ (∀ c ∈ bp.2.1, c < p ^ (e_w + 1)))
    (hbp_len : basePairs.length = (univBasisQF G.dim).length)
    (hbp_spec : ∀ r : Fin (univBasisQF G.dim).length,
      let fLift := fLiftPoly (p ^ (e_w + 1)) fRem
      let toR (cs : List ℕ) : LiftedRing p e_w fLift := AdjoinRoot.mk fLift (listToPolyZMod (p ^ (e_w + 1)) cs)
      let V_b := groupBasisUnits G ordVecs quotVecs g_u lam_u U_u Ax_u bx_u Ay_u by_u
      let U_p : (LiftedRing p e_w fLift)[X] := PowerSeries.trunc (G.K_deg + 1) (V_b r).val
      let U'_p : (LiftedRing p e_w fLift)[X] := PowerSeries.trunc (G.K_deg + 1) ((V_b r)⁻¹).val
      let cE : ℤ := (quadBasisCoeffs G.dim (groupTExpQF G)).getD r.val 0
      let bp := basePairs[r.val]'(by omega)
      bp.2.2 = (univBasisQF G.dim)[r.val]'r.isLt ∧
      toR bp.1 = U_p.eval lam_r.val * (lam_r ^ cE : (LiftedRing p e_w fLift)ˣ).val ∧
      toR bp.2.1 = U'_p.eval lam_r.val * (lam_r ^ (-cE) : (LiftedRing p e_w fLift)ˣ).val) :
    let M₀ := p ^ (e_w + 1)
    let fLift := fLiftPoly M₀ fRem
    let toR (cs : List ℕ) : LiftedRing p e_w fLift := AdjoinRoot.mk fLift (listToPolyZMod M₀ cs)
    let V_b := groupBasisUnits G ordVecs quotVecs g_u lam_u U_u Ax_u bx_u Ay_u by_u
    let U_p : Fin (univBasisQF G.dim).length → (LiftedRing p e_w fLift)[X] :=
      fun r => PowerSeries.trunc (G.K_deg + 1) (V_b r).val
    let U'_p : Fin (univBasisQF G.dim).length → (LiftedRing p e_w fLift)[X] :=
      fun r => PowerSeries.trunc (G.K_deg + 1) ((V_b r)⁻¹).val
    let J₀ : ℕ := (max (G.boundC M₀) 1) ^ 2 + 1
    (∑ τ ∈ G.validTaus, toR (nodeTargetRem (buildNodeInput G p e_w m fRem constPoly basePairs τ))) =
      (shiftedGroupPoly (groupActiveDom G M₀) U_p U'_p J₀
        (groupSignedWeight G M₀)
        (fun z => ((groupTExpQF G).evalZ G.dim z).toNat)
        (fun z r => ((univBasisQF G.dim)[r.val]'r.isLt).evalZ G.dim z)).eval lam_r.val := by
  intro M₀ fLift toR V_b U_p U'_p J₀
  have hb_bound : ∀ bp ∈ basePairs, ∀ z : Fin G.dim → ℤ,
      (∀ i : Fin G.dim, |z i| ≤ (G.boundC M₀ : ℤ)) →
      |bp.2.2.evalZ G.dim z| ≤ ((max (G.boundC M₀) 1 : ℕ) : ℤ) ^ 2 := by
    intro bp hbp z hz
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hbp
    have hidx' : idx < (univBasisQF G.dim).length := by omega
    rw [(hbp_spec ⟨idx, hidx'⟩).1]
    exact univBasisQF_abs_le G.dim (G.boundC M₀) hz (List.getElem_mem hidx')
  rw [buildNodeInput_sum_eq_lifted G hg hp hm hf_len hf_lt hc_len hc_lt hb_len hb_lt hb_bound]
  rw [shiftedGroupPoly_eval]
  unfold groupActiveDom
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hz_box : ∀ i : Fin G.dim, |z i| ≤ (G.boundC M₀ : ℤ) :=
    (mem_targetBox_iff G.dim (G.boundC M₀) z).mp hz
  by_cases hsec : groupSecInd G z = 0
  · rw [if_neg (not_not.mpr hsec)]
    change (((if (baseSignAff G).evalZ G.dim z % 2 = 0 then (1 : ℤ) else -1) *
      ((G.quadTables M₀).map fun t => t.weightAt (t.qForm.evalZ G.dim z)).prod *
      groupSecInd G z : ℤ) : LiftedRing p e_w fLift) * _ = 0
    rw [hsec, mul_zero, Int.cast_zero, zero_mul]
  · rw [if_pos hsec]
    change (groupSignedWeight G M₀ z : LiftedRing p e_w fLift) *
        (toR constPoly *
          (basePairs.map fun bp =>
            (toR bp.1) ^ (bp.2.2.evalZ G.dim z + (J₀ : ℤ)).toNat * (toR bp.2.1) ^ J₀).prod) = _
    have hc1 : toR constPoly = 1 := hc_one
    rw [hc1, one_mul, mul_assoc]
    congr 1
    -- Rewrite `basePairs.map ...` as `∏ r : Fin (univBasisQF G.dim).length, ...`
    have hlist_prod :
        (basePairs.map fun bp =>
          (toR bp.1) ^ (bp.2.2.evalZ G.dim z + (J₀ : ℤ)).toNat * (toR bp.2.1) ^ J₀).prod =
        ∏ r : Fin (univBasisQF G.dim).length,
          ((U_p r).eval lam_r.val * (lam_r ^ ((quadBasisCoeffs G.dim (groupTExpQF G)).getD r.val 0) :
              (LiftedRing p e_w fLift)ˣ).val) ^
            (((univBasisQF G.dim)[r.val]'r.isLt).evalZ G.dim z + (J₀ : ℤ)).toNat *
          ((U'_p r).eval lam_r.val * (lam_r ^ (-((quadBasisCoeffs G.dim (groupTExpQF G)).getD r.val 0)) :
              (LiftedRing p e_w fLift)ˣ).val) ^ J₀ := by
      rw [Fin.prod_univ_def]
      congr 1
      apply List.ext_getElem
      · simp [hbp_len]
      · intro i h1 h2
        simp only [List.length_map, List.length_finRange] at h1 h2
        simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
        have hsp := hbp_spec ⟨i, h2⟩
        dsimp only at hsp
        have h1' : toR basePairs[i].1 = (U_p ⟨i, h2⟩).eval lam_r.val *
            (lam_r ^ ((quadBasisCoeffs G.dim (groupTExpQF G)).getD i 0) :
              (LiftedRing p e_w fLift)ˣ).val := hsp.2.1
        have h2' : toR basePairs[i].2.1 = (U'_p ⟨i, h2⟩).eval lam_r.val *
            (lam_r ^ (-((quadBasisCoeffs G.dim (groupTExpQF G)).getD i 0)) :
              (LiftedRing p e_w fLift)ˣ).val := hsp.2.2
        change toR basePairs[i].1 ^ (basePairs[i].2.2.evalZ G.dim z + (J₀ : ℤ)).toNat * toR basePairs[i].2.1 ^ J₀ =
          ((U_p ⟨i, h2⟩).eval lam_r.val * (lam_r ^ ((quadBasisCoeffs G.dim (groupTExpQF G)).getD i 0) :
              (LiftedRing p e_w fLift)ˣ).val) ^
            (((univBasisQF G.dim)[i]'h2).evalZ G.dim z + (J₀ : ℤ)).toNat *
          ((U'_p ⟨i, h2⟩).eval lam_r.val * (lam_r ^ (-((quadBasisCoeffs G.dim (groupTExpQF G)).getD i 0)) :
              (LiftedRing p e_w fLift)ˣ).val) ^ J₀
        rw [hsp.1, h1', h2']
    rw [hlist_prod]
    have hP_ge : ∀ r : Fin (univBasisQF G.dim).length,
        -(J₀ : ℤ) ≤ ((univBasisQF G.dim)[r.val]'r.isLt).evalZ G.dim z := by
      intro r
      have hbd := univBasisQF_abs_le G.dim (G.boundC M₀) hz_box (List.getElem_mem r.isLt)
      have hlo := neg_le_of_abs_le hbd
      dsimp only [J₀]; push_cast at hlo ⊢; linarith
    have hE_eq : (∑ r : Fin (univBasisQF G.dim).length,
        (quadBasisCoeffs G.dim (groupTExpQF G)).getD r.val 0 *
          ((univBasisQF G.dim)[r.val]'r.isLt).evalZ G.dim z) =
        (groupTExpQF G).evalZ G.dim z :=
      (quad_evalZ_eq_sum_univBasis G.dim (groupTExpQF G) z).symm
    have hE_nn : 0 ≤ ∑ r : Fin (univBasisQF G.dim).length,
        (quadBasisCoeffs G.dim (groupTExpQF G)).getD r.val 0 *
          ((univBasisQF G.dim)[r.val]'r.isLt).evalZ G.dim z := by
      rw [hE_eq]
      exact ((groupTExpQF_evalZ_and_nonneg G hK z).2 hsec).1
    have hsh := shifted_node_eval_eq_shiftedGroupPoly lam_r U_p U'_p
      (fun r => (quadBasisCoeffs G.dim (groupTExpQF G)).getD r.val 0)
      (fun r => ((univBasisQF G.dim)[r.val]'r.isLt).evalZ G.dim z)
      hP_ge hE_nn
    rw [hE_eq] at hsh
    exact hsh

end LiftedGroupBridge

/-! ## Section 3: End-to-End Reverted Sphere Recovery (`sphereStep_branch_reverted_eq` & `sphereQuery_reverted_recovery`) -/

section SphereQueryRecovery

/-- Product collapse for `sphereStepOrdVecs` indexing `Fin (1 + 2 * rList.length)`:
index `0` is `fTop`, and pairs `(1 + 2*r, 1 + 2*r + 1)` give `∏ q ∈ rList.toFinset, (fOrd q)^2`! -/
lemma prod_ord_sphereStep {M : Type*} [CommMonoid M] (rList : List ℕ) (hnd : rList.Nodup)
    (fTop : M) (fOrd : ℕ → M) :
    (∏ μ : Fin (1 + 2 * rList.length),
      if μ.val = 0 then fTop else fOrd (rList.getD ((μ.val - 1) / 2) 0)) =
    fTop * ∏ q ∈ rList.toFinset, (fOrd q) ^ 2 := by
  have h1 : (∏ μ : Fin (1 + 2 * rList.length),
      if μ.val = 0 then fTop else fOrd (rList.getD ((μ.val - 1) / 2) 0)) =
      fTop * ∏ k : Fin (2 * rList.length), fOrd (rList.getD (k.val / 2) 0) := by
    have hsucc := Fin.prod_univ_succ (n := 2 * rList.length)
      (f := fun μ : Fin (2 * rList.length + 1) =>
        if μ.val = 0 then fTop else fOrd (rList.getD ((μ.val - 1) / 2) 0))
    have hcast : 1 + 2 * rList.length = 2 * rList.length + 1 := by omega
    have hcomp := Equiv.prod_comp (finCongr hcast)
      (fun μ : Fin (2 * rList.length + 1) =>
        if μ.val = 0 then fTop else fOrd (rList.getD ((μ.val - 1) / 2) 0))
    simp only [finCongr_apply, Fin.val_cast] at hcomp
    rw [hcomp, hsucc]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, Nat.add_sub_cancel]
  rw [h1]
  congr 1
  have hpair : ∀ n : ℕ, ∀ g : ℕ → M,
      (∏ k : Fin (2 * n), g (k.val / 2)) = ∏ r : Fin n, (g r.val) ^ 2 := by
    intro n g
    induction n with
    | zero => simp
    | succ n ih =>
      have h2n : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      have hcomp := Equiv.prod_comp (finCongr h2n) (fun k : Fin ((2 * n + 1) + 1) => g (k.val / 2))
      simp only [finCongr_apply, Fin.val_cast] at hcomp
      rw [hcomp, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, show (2 * n + 1) / 2 = n by omega,
        show (2 * n) / 2 = n by omega, sq, mul_assoc, ih]
  rw [hpair rList.length (fun r => fOrd (rList.getD r 0))]
  have hfin : (∏ q ∈ rList.toFinset, fOrd q ^ 2) = (rList.map (fun q => fOrd q ^ 2)).prod :=
    List.prod_toFinset (fun q => fOrd q ^ 2) hnd
  rw [hfin, Fin.prod_univ_def]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_finRange] at h1 h2
    simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, List.getD_eq_getElem _ _ h2]

/-- Product collapse for `sphereStepQuotVecs` indexing `Fin (h_j + 1)`:
index `0` is `f0`, and indices `1 + r` (`r < h_j`) give `∏ r ∈ range h_j, fRest r`! -/
lemma prod_quot_sphereStep {M : Type*} [CommMonoid M] (h_j : ℕ) (f0 : M) (fRest : ℕ → M) :
    (∏ ν : Fin (h_j + 1), if ν.val = 0 then f0 else fRest (ν.val - 1)) =
    f0 * ∏ r ∈ Finset.range h_j, fRest r := by
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, Nat.add_sub_cancel]
  rw [Fin.prod_univ_eq_prod_range]

/-- `b_col.J v` equals `ECIdentity.Scales.mixed v b_col.x b_col.y` identically! -/
lemma pullback_J_eq_mixed {A ι K : Type*} [AddCommGroup A] [Field K] [Fintype ι] [LinearOrder ι]
    {W : A → K} {t_col : ι → A} (b_col : Pullback.Bases W t_col) (v : ι → ℤ) :
    (b_col.J v : K) = (ECIdentity.Scales.mixed v b_col.x b_col.y : Kˣ).val := rfl

lemma mixed_map_units {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι] [LinearOrder ι]
    (φ : R →+* S) (v : ι → ℤ) (x : ι → Rˣ) (y : ι → ι → Rˣ) :
    Units.map φ.toMonoidHom (ECIdentity.Scales.mixed v x y) =
      ECIdentity.Scales.mixed v (fun i => Units.map φ.toMonoidHom (x i))
        (fun i j => Units.map φ.toMonoidHom (y i j)) := by
  unfold ECIdentity.Scales.mixed
  simp only [map_mul, map_prod, map_zpow]

lemma argument_map_units {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι]
    (φ : R →+* S) (v : ι → ℤ) (U : ι → Rˣ) :
    Units.map φ.toMonoidHom (ECIdentity.Scales.argument v U) =
      ECIdentity.Scales.argument v (fun i => Units.map φ.toMonoidHom (U i)) := by
  unfold ECIdentity.Scales.argument
  simp only [map_prod, map_zpow]

lemma thetaScale_map_units {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι] [LinearOrder ι]
    (φ : R →+* S) (v : ι → ℤ) (g : Rˣ) (U x : ι → Rˣ) (y : ι → ι → Rˣ) :
    Units.map φ.toMonoidHom (ECIdentity.Scales.thetaScale v g U x y) =
      ECIdentity.Scales.thetaScale v (Units.map φ.toMonoidHom g)
        (fun i => Units.map φ.toMonoidHom (U i))
        (fun i => Units.map φ.toMonoidHom (x i))
        (fun i j => Units.map φ.toMonoidHom (y i j)) := by
  unfold ECIdentity.Scales.thetaScale
  simp only [map_mul, map_prod, map_zpow, map_inv, mixed_map_units]

lemma quotientScale_map_units {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι] [LinearOrder ι]
    (φ : R →+* S) (b : ℤ) (v : ι → ℤ) (g : Rˣ) (U x : ι → Rˣ) (y : ι → ι → Rˣ) :
    Units.map φ.toMonoidHom (ECIdentity.Scales.quotientScale b v g U x y) =
      ECIdentity.Scales.quotientScale b v (Units.map φ.toMonoidHom g)
        (fun i => Units.map φ.toMonoidHom (U i))
        (fun i => Units.map φ.toMonoidHom (x i))
        (fun i j => Units.map φ.toMonoidHom (y i j)) := by
  unfold ECIdentity.Scales.quotientScale
  simp only [map_mul, map_prod, map_zpow, mixed_map_units]

set_option maxHeartbeats 1600000 in
/-- **Single-Branch Reverted Recovery Theorem (`sphereStep_branch_reverted_eq`)**:
For any sphere chain step `j`, branch `ε`, and lifted `t`-reverted unit series
`(g_L, lam_L, U_L, Ax_L, Ay_L, bx_L, by_L)` whose reductions mod `X^(K_deg + 1)` match the
`S_t`-reverted Tate path bases and constant `b_col` units:
summing the recovered group polynomials `recPoly σ = trunc (K_deg + 1) ((H_can σ).map (reduce hlift))`
over all slope choices `σ : Fin (h_j + 1) → SectorChoice g` and composing back with `t_S(S)` via
`seriesComp` recovers `cut K K_deg (∑ x ∈ shell, (stepSummand T.frame ...).2 ε)` **IDENTICALLY**! -/
theorem sphereStep_branch_reverted_eq
    {p e_w a d g A B Y M k₀ J_sh K_deg V_top U V : ℕ}
    [Fact p.Prime] {f : (ZMod p)[X]} [Fact (Irreducible f)]
    {fLift : (ZMod (p ^ (e_w + 1)))[X]} (hfLift : fLift.Monic) (hlift : fLift.map (redCoeff p e_w) = f)
    (hB_eq : B = A ^ 2 + 1) (hY : 1 < Y) (hY_odd : Odd Y) (hK : 0 < K_deg)
    (hU : K_deg < tri (U + 1))
    (hV_Y : Y * (U + 1) + K_deg + 1 ≤ V)
    (F : ECSolve.Frame (Fin 2 → ℤ) (AdjoinRoot f))
    (sh : Fin (sphereCols a d g) → ℕ) (center : ℤ) (isLog : Bool)
    (b_col : Pullback.Bases F.W
      (ECIdentity.Digits.shift (rawCol B Y (e1Cols a d g) d) ⟨0, sphereCols_pos a d g⟩ sh))
    (T : Family.Data (Fin (sphereCols a d g)) (AdjoinRoot f))
    (j : Fin (oddSteps Y d 0 M).length) (ε : Fin (sphereCols a d g) → Bool)
    (c1Inv : AdjoinRoot f)
    (ht1 : ∀ _ : 1 < K_deg + 1, PowerSeries.coeff 1 ((T.path ε).main (T.seed ε)).t * c1Inv = 1)
    (recPoly : (Fin (((oddSteps Y d 0 M)[j.val]'j.isLt).2 + 1) → SectorChoice g) → (AdjoinRoot f)[X])
    (hrecPoly : ∀ σ : Fin (((oddSteps Y d 0 M)[j.val]'j.isLt).2 + 1) → SectorChoice g,
      let P := T.path ε
      let hs := T.seed ε
      let t_S := (P.main hs).t
      let S_t := liftTrunc (seriesRev (truncSeries K_deg t_S) c1Inv)
      have hS0 : S_t.constantCoeff = 0 :=
        liftTrunc_constantCoeff_eq_zero _ (seriesRevAux_zero (truncSeries K_deg t_S) c1Inv K_deg)
      let revU := Units.map (substRingHom hS0).toMonoidHom
      let cU := Units.map (PowerSeries.C (R := AdjoinRoot f)).toMonoidHom
      let pb := ECSolve.Expand.pathBases P hs (fun i : Fin 0 => i.elim0)
      let g_L := liftUnitSeries (K := K_deg) hfLift hlift (revU pb.g)
      let lam_L := liftUnitSeries (K := K_deg) hfLift hlift (revU pb.lam)
      let U_L := fun i => liftUnitSeries (K := K_deg) hfLift hlift (revU (pb.U i))
      let Ax_L := fun i => liftUnitSeries (K := K_deg) hfLift hlift (revU (pb.x i))
      let Ay_L := fun i₁ i₂ => liftUnitSeries (K := K_deg) hfLift hlift (revU (pb.y i₁ i₂))
      let bx_L := fun i => liftUnitSeries (K := K_deg) hfLift hlift (cU (b_col.x i))
      let by_L := fun i₁ i₂ => liftUnitSeries (K := K_deg) hfLift hlift (cU (b_col.y i₁ i₂))
      let G := sphereGroupSpec d g A Y M k₀ J_sh K_deg V_top j (List.ofFn σ)
      let A_end := oddChainEndpoints Y d M
      let rList := sphereRestList Y d M j.val
      let v_ord (q : ℕ) (x : Fin k₀ → ℤ) := sphereOrdVec a d g B Y k₀ sh center isLog (A_end q) 1 x
      let ordF (μ : Fin G.h₀) (x : Fin k₀ → ℤ) :=
        if μ.val = 0 then v_ord (j.val + 1) x + v_ord j.val x
        else v_ord (rList.getD ((μ.val - 1) / 2) 0) x
      let v_q (r : ℕ) (x : Fin k₀ → ℤ) :=
        if hr : r < d then sphereQuotVec a d g B k₀ sh center isLog ⟨r, hr⟩ x else 0
      let quotF (ν : Fin G.σ.length) (x : Fin k₀ → ℤ) :=
        if ν.val = 0 then v_q ((oddSteps Y d 0 M)[j.val]'j.isLt).2 x
        else v_q (ν.val - 1) x
      recPoly σ = PowerSeries.trunc (K_deg + 1)
        ((groupCanonicalSeries G U V ordF quotF g_L lam_L U_L Ax_L bx_L Ay_L by_L).map (reduce hlift))) :
    let K := AdjoinRoot f
    let P := T.path ε
    let hs := T.seed ε
    let t_S := (P.main hs).t
    let A_end := oddChainEndpoints Y d M
    cut K K_deg
      (liftTrunc (seriesComp (polyToTrunc K_deg (∑ σ, recPoly σ)) (truncSeries K_deg t_S))) =
    cut K K_deg
      (∑ x ∈ ECIdentity.Shell.shell k₀ (J_sh : ℤ),
        let v_ord (q : ℕ) := sphereOrdVec a d g B Y k₀ sh center isLog (A_end q) 1 x
        let v_top := v_ord (j.val + 1) + v_ord j.val
        let v_q (r : ℕ) := if hr : r < d then sphereQuotVec a d g B k₀ sh center isLog ⟨r, hr⟩ x else 0
        let extS := sphereExtScalar b_col Y d M j v_ord v_top v_q
        (stepSummand T.frame Y d M j v_ord v_top v_q (T.vars.C extS)).2 ε) := by
  intro K P hs t_S A_end
  let step := (oddSteps Y d 0 M)[j.val]'j.isLt
  let c_j := step.1
  let h_j := step.2
  have hstep_props := oddSteps_props hY d 0 M (List.getElem_mem j.isLt)
  have hc_pos : 0 < c_j := hstep_props.2.1
  have hc_lt : c_j < Y := hstep_props.2.2.1
  have hY_pos : 0 < Y := by omega
  have ht0 : t_S.constantCoeff = 0 := (P.main hs).ht
  set S_tr := seriesRev (truncSeries K_deg t_S) c1Inv
  set S_t := liftTrunc S_tr
  have hS0 : S_t.constantCoeff = 0 :=
    liftTrunc_constantCoeff_eq_zero S_tr (seriesRevAux_zero (truncSeries K_deg t_S) c1Inv K_deg)
  -- Step 1: Express LHS via `substJet K_deg ht0` and reduce via `substJet_rev_cancel`!
  have hlhs_sub :
      cut K K_deg (liftTrunc (seriesComp (polyToTrunc K_deg (∑ σ, recPoly σ)) (truncSeries K_deg t_S))) =
        substJet K_deg ht0 (cut K K_deg ((∑ σ, recPoly σ : K[X]) : K⟦X⟧)) := by
    rw [substJet_cut, ← truncSeries_eq_iff_cut, truncSeries_liftTrunc,
      ← seriesComp_agrees ((∑ σ, recPoly σ : K[X]) : K⟦X⟧) t_S ht0, truncSeries_coe_poly]
  rw [hlhs_sub]
  suffices hrev :
      cut K K_deg ((∑ σ, recPoly σ : K[X]) : K⟦X⟧) =
        substJet K_deg hS0 (cut K K_deg
          (∑ x ∈ ECIdentity.Shell.shell k₀ (J_sh : ℤ),
            let v_ord (q : ℕ) := sphereOrdVec a d g B Y k₀ sh center isLog (A_end q) 1 x
            let v_top := v_ord (j.val + 1) + v_ord j.val
            let v_q (r : ℕ) := if hr : r < d then sphereQuotVec a d g B k₀ sh center isLog ⟨r, hr⟩ x else 0
            let extS := sphereExtScalar b_col Y d M j v_ord v_top v_q
            (stepSummand T.frame Y d M j v_ord v_top v_q (T.vars.C extS)).2 ε)) by
    rw [hrev]
    exact substJet_rev_cancel ht0 c1Inv ht1 _
  -- Step 2: Set up reverted units in `Jet K K_deg` and show lifted units reduce to them!
  let revU := Units.map (substRingHom hS0).toMonoidHom
  let cU := Units.map (PowerSeries.C (R := K)).toMonoidHom
  let pb := ECSolve.Expand.pathBases P hs (fun i : Fin 0 => i.elim0)
  let g_L := liftUnitSeries (K := K_deg) hfLift hlift (revU pb.g)
  let lam_L := liftUnitSeries (K := K_deg) hfLift hlift (revU pb.lam)
  let U_L := fun i => liftUnitSeries (K := K_deg) hfLift hlift (revU (pb.U i))
  let Ax_L := fun i => liftUnitSeries (K := K_deg) hfLift hlift (revU (pb.x i))
  let Ay_L := fun i₁ i₂ => liftUnitSeries (K := K_deg) hfLift hlift (revU (pb.y i₁ i₂))
  let bx_L := fun i => liftUnitSeries (K := K_deg) hfLift hlift (cU (b_col.x i))
  let by_L := fun i₁ i₂ => liftUnitSeries (K := K_deg) hfLift hlift (cU (b_col.y i₁ i₂))
  let redJ : (PowerSeries (LiftedRing p e_w fLift))ˣ →* (ECIdentity.Flatten.Jet K K_deg)ˣ :=
    Units.map ((cut K K_deg).comp (PowerSeries.map (reduce hlift))).toMonoidHom
  let cJ : (PowerSeries K)ˣ →* (ECIdentity.Flatten.Jet K K_deg)ˣ :=
    Units.map (cut K K_deg).toMonoidHom
  let subJ : (ECIdentity.Flatten.Jet K K_deg)ˣ →* (ECIdentity.Flatten.Jet K K_deg)ˣ :=
    Units.map (substJet K_deg hS0).toMonoidHom
  have hlift_red : ∀ u : (PowerSeries K)ˣ,
      redJ (liftUnitSeries (K := K_deg) hfLift hlift u) = cJ u := fun u => by
    apply Units.ext
    change cut K K_deg ((liftUnitSeries (K := K_deg) hfLift hlift u).val.map (reduce hlift)) =
      cut K K_deg u.val
    exact map_reduce_liftUnitSeries_cut hfLift hlift u
  have hrev_cJ : ∀ u : (PowerSeries K)ˣ, cJ (revU u) = subJ (cJ u) := fun u => by
    apply Units.ext
    change cut K K_deg ((PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' hS0)) u.val) =
      substJet K_deg hS0 (cut K K_deg u.val)
    rw [PowerSeries.coe_substAlgHom]
    exact (substJet_cut K_deg hS0 u.val).symm
  have hcU_subJ : ∀ u : Kˣ, cJ (cU u) = subJ (cJ (cU u)) := fun u => by
    apply Units.ext
    change cut K K_deg (PowerSeries.C u.val) = substJet K_deg hS0 (cut K K_deg (PowerSeries.C u.val))
    rw [substJet_cut]
    have hC_sub : (PowerSeries.C u.val).subst S_t = PowerSeries.C u.val := by
      simpa [substRingHom, PowerSeries.coe_substAlgHom, K] using
        AlgHom.commutes (PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' hS0)) u.val
    rw [hC_sub]
  -- Define `Jet`-level target bases `A_tJ = mapBases (substJet K_deg hS0) A_S`
  let tJ : ECIdentity.Flatten.Jet K K_deg := cut K K_deg PowerSeries.X
  have htJ : tJ ^ (K_deg + 1) = 0 :=
    ECIdentity.Uniqueness.cut_nilpotent PowerSeries.X (by simp) K_deg
  have ht_rev : substJet K_deg hS0 (cut K K_deg t_S) = tJ :=
    substJet_rev_t ht0 c1Inv ht1
  let A_S := ECIdentity.Flatten.mapBases (cut K K_deg) pb
  let g_tJ := subJ A_S.g
  let lam_tJ := subJ A_S.lam
  let U_tJ := fun i => subJ (A_S.U i)
  let Ax_tJ := fun i => subJ (A_S.x i)
  let Ay_tJ := fun i₁ i₂ => subJ (A_S.y i₁ i₂)
  let bx_tJ := fun i => cJ (cU (b_col.x i))
  let by_tJ := fun i₁ i₂ => cJ (cU (b_col.y i₁ i₂))
  have hg_red : redJ g_L = g_tJ := (hlift_red _).trans (hrev_cJ _)
  have hlam_red : redJ lam_L = lam_tJ := (hlift_red _).trans (hrev_cJ _)
  have hU_red : ∀ i, redJ (U_L i) = U_tJ i := fun i => (hlift_red _).trans (hrev_cJ _)
  have hAx_red : ∀ i, redJ (Ax_L i) = Ax_tJ i := fun i => (hlift_red _).trans (hrev_cJ _)
  have hAy_red : ∀ i₁ i₂, redJ (Ay_L i₁ i₂) = Ay_tJ i₁ i₂ := fun i₁ i₂ => (hlift_red _).trans (hrev_cJ _)
  have hbx_red : ∀ i, redJ (bx_L i) = bx_tJ i := fun i => hlift_red _
  have hby_red : ∀ i₁ i₂, redJ (by_L i₁ i₂) = by_tJ i₁ i₂ := fun i₁ i₂ => hlift_red _
  -- Step 3: Simplify `lam_tJ.val = jacobi K_deg tJ`!
  have hlam_jac : lam_tJ.val = ECIdentity.Boxes.jacobi K_deg tJ := by
    have hlamS : A_S.lam.val = ECIdentity.Boxes.jacobi K_deg (cut K K_deg t_S) :=
      ECIdentity.Flatten.cut_lam ht0 pb (P.main hs).lam_eq K_deg
    change substJet K_deg hS0 A_S.lam.val = ECIdentity.Boxes.jacobi K_deg tJ
    rw [hlamS]
    unfold ECIdentity.Boxes.jacobi ECIdentity.Boxes.A
    simp only [map_sum, map_mul, map_add, map_pow, map_neg, map_one, map_ofNat, map_natCast, ht_rev]
  -- Step 4: Expand LHS `∑ σ, cut K K_deg (rec σ)` and match `∑ x ∈ shell` term by term!
  have htrunc_cut : ∀ F : K⟦X⟧, cut K K_deg ((PowerSeries.trunc (K_deg + 1) F : K[X]) : K⟦X⟧) = cut K K_deg F :=
    fun F => by
      rw [← truncSeries_eq_iff_cut]
      funext ⟨k, hk⟩
      simp [truncSeries, PowerSeries.coeff_trunc, hk]
  rw [show ((∑ σ, recPoly σ : K[X]) : K⟦X⟧) = ∑ σ, ((recPoly σ : K[X]) : K⟦X⟧) from
    map_sum Polynomial.coeToPowerSeries.ringHom _ _, map_sum, map_sum, map_sum]
  have hrec_cut : ∀ σ : Fin (h_j + 1) → SectorChoice g,
      let rList := sphereRestList Y d M j.val
      let v_ord (q : ℕ) (x : Fin k₀ → ℤ) := sphereOrdVec a d g B Y k₀ sh center isLog (A_end q) 1 x
      let v_q (r : ℕ) (x : Fin k₀ → ℤ) :=
        if hr : r < d then sphereQuotVec a d g B k₀ sh center isLog ⟨r, hr⟩ x else 0
      cut K K_deg ((recPoly σ : K[X]) : K⟦X⟧) =
        ∑ x ∈ ECIdentity.Shell.shell k₀ (J_sh : ℤ),
          ((∏ μ : Fin (1 + 2 * rList.length),
              let v := if μ.val = 0 then v_ord (j.val + 1) x + v_ord j.val x
                else v_ord (rList.getD ((μ.val - 1) / 2) 0) x
              ((thetaScale v g_tJ U_tJ Ax_tJ Ay_tJ * mixed v bx_tJ by_tJ : (ECIdentity.Flatten.Jet K K_deg)ˣ) :
                ECIdentity.Flatten.Jet K K_deg) *
              ∑ l ∈ spanIdx K_deg,
                zp (-1 : (ECIdentity.Flatten.Jet K K_deg)ˣ) l * tJ ^ ECIdentity.Duplication.degree l *
                  zp (argument v U_tJ) l) *
           (∏ ν : Fin (h_j + 1),
              let b := if ν.val = 0 then c_j else Y
              let v := if ν.val = 0 then v_q h_j x else v_q (ν.val - 1) x
              ((quotientScale (b : ℤ) v g_tJ U_tJ Ax_tJ Ay_tJ * mixed v bx_tJ by_tJ ^ ((b : ℤ) ^ 2 - 1) *
                lam_tJ⁻¹ : (ECIdentity.Flatten.Jet K K_deg)ˣ) : ECIdentity.Flatten.Jet K K_deg) *
              ∑ l ∈ spanIdx U, ∑ nv ∈ window U, ∑ w ∈ window V,
                sectorTerm K_deg (B : ℤ) g (σ ν) tJ (argument v U_tJ) b l nv (w - (b : ℤ) * l))) := by
    intro σ rList v_ord v_q
    rw [hrecPoly σ, htrunc_cut]
    set G := sphereGroupSpec d g A Y M k₀ J_sh K_deg V_top j (List.ofFn σ)
    have hσ_len : G.σ.length = h_j + 1 := List.length_ofFn
    have hB_G : G.B = B := hB_eq.symm
    let φ : PowerSeries (LiftedRing p e_w fLift) →+* ECIdentity.Flatten.Jet K K_deg :=
      (cut K K_deg).comp (PowerSeries.map (reduce hlift))
    have hφ_X : φ PowerSeries.X = tJ := by
      change cut K K_deg (PowerSeries.X.map (reduce hlift)) = cut K K_deg PowerSeries.X
      rw [PowerSeries.map_X]
    have hφ_zp1 : ∀ n : ℤ, φ (zp (-1 : (PowerSeries (LiftedRing p e_w fLift))ˣ) n) =
        zp (-1 : (ECIdentity.Flatten.Jet K K_deg)ˣ) n := fun n => by
      rw [zp_map]
      have hm1 : Units.map φ.toMonoidHom (-1 : (PowerSeries (LiftedRing p e_w fLift))ˣ) = -1 := by
        apply Units.ext; change φ (-1) = -1; exact (map_neg φ 1).trans (by rw [map_one])
      rw [hm1]
    have hφ_int : ∀ a : ℤ, φ (a : PowerSeries (LiftedRing p e_w fLift)) = (a : ECIdentity.Flatten.Jet K K_deg) :=
      fun a => map_intCast φ a
    have hφ_sec : ∀ (sc : SectorChoice g) (z_u : (PowerSeries (LiftedRing p e_w fLift))ˣ) (b : ℕ) (l nv k : ℤ),
        φ (sectorTerm K_deg (G.B : ℤ) g sc PowerSeries.X z_u b l nv k) =
          sectorTerm K_deg (B : ℤ) g sc tJ (redJ z_u) b l nv k := by
      intro sc z_u b l nv k
      unfold sectorTerm
      rw [hB_G]
      simp only [map_mul, map_pow, hφ_int, hφ_zp1, hφ_X, zp_map]
      rfl
    change φ (groupCanonicalSeries G U V _ _ g_L lam_L U_L Ax_L bx_L Ay_L by_L) = _
    unfold groupCanonicalSeries
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, map_prod, map_prod]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.prod_congr rfl fun μ _ => ?_
      dsimp only
      rw [map_mul, map_sum]
      refine congrArg₂ (· * ·) ?_ ?_
      · change ((redJ (thetaScale _ g_L U_L Ax_L Ay_L * mixed _ bx_L by_L)) : ECIdentity.Flatten.Jet K K_deg) = _
        rw [map_mul, thetaScale_map_units]
        erw [mixed_map_units]
        rw [hg_red,
          show (fun i => Units.map φ.toMonoidHom (U_L i)) = U_tJ from funext hU_red,
          show (fun i => Units.map φ.toMonoidHom (Ax_L i)) = Ax_tJ from funext hAx_red,
          show (fun i₁ i₂ => Units.map φ.toMonoidHom (Ay_L i₁ i₂)) = Ay_tJ from funext fun i₁ => funext (hAy_red i₁),
          show (fun i => Units.map φ.toMonoidHom (bx_L i)) = bx_tJ from funext hbx_red,
          show (fun i₁ i₂ => Units.map φ.toMonoidHom (by_L i₁ i₂)) = by_tJ from funext fun i₁ => funext (hby_red i₁)]
        rfl
      · refine Finset.sum_congr rfl fun l _ => ?_
        simp only [map_mul, map_pow, hφ_zp1, hφ_X, zp_map]
        have harg : ∀ v, Units.map φ.toMonoidHom (argument v U_L) = argument v U_tJ := fun v => by
          rw [argument_map_units]; congr 1; funext i; exact hU_red i
        rw [harg]
    · rw [← Equiv.prod_comp (finCongr hσ_len.symm)]
      refine Finset.prod_congr rfl fun ν _ => ?_
      have hb_eq : G.b_cone.getD (finCongr hσ_len.symm ν).val 1 = if ν.val = 0 then c_j else Y := by
        simp only [finCongr_apply, Fin.val_cast]
        dsimp only [G, sphereGroupSpec]
        rcases ν with ⟨ν, hν⟩
        cases ν with
        | zero => simp [c_j, step]
        | succ k =>
          have hk : k < h_j := by omega
          change (c_j :: List.replicate h_j Y).getD (k + 1) 1 = Y
          rw [List.getD_cons_succ, List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_replicate]
      have hσ_eq : G.σ[(finCongr hσ_len.symm ν).val]'(finCongr hσ_len.symm ν).isLt = σ ν := by
        simp only [G, sphereGroupSpec, List.getElem_ofFn]
        exact congrArg σ (Fin.ext rfl)
      have hq_eq : (if (finCongr hσ_len.symm ν).val = 0 then v_q h_j x else v_q ((finCongr hσ_len.symm ν).val - 1) x) =
          (if ν.val = 0 then v_q h_j x else v_q (ν.val - 1) x) := by
        simp only [finCongr_apply, Fin.val_cast]
      dsimp only
      rw [map_mul]
      refine congrArg₂ (· * ·) ?_ ?_
      · change ((redJ (quotientScale _ _ g_L U_L Ax_L Ay_L * mixed _ bx_L by_L ^ _ * lam_L⁻¹)) :
            ECIdentity.Flatten.Jet K K_deg) = _
        rw [hb_eq, hq_eq, map_mul, map_mul, quotientScale_map_units, map_zpow]
        erw [mixed_map_units]
        rw [map_inv,
          hg_red, hlam_red,
          show (fun i => Units.map φ.toMonoidHom (U_L i)) = U_tJ from funext hU_red,
          show (fun i => Units.map φ.toMonoidHom (Ax_L i)) = Ax_tJ from funext hAx_red,
          show (fun i₁ i₂ => Units.map φ.toMonoidHom (Ay_L i₁ i₂)) = Ay_tJ from funext fun i₁ => funext (hAy_red i₁),
          show (fun i => Units.map φ.toMonoidHom (bx_L i)) = bx_tJ from funext hbx_red,
          show (fun i₁ i₂ => Units.map φ.toMonoidHom (by_L i₁ i₂)) = by_tJ from funext fun i₁ => funext (hby_red i₁)]
        rfl
      · simp_rw [map_sum]
        refine Finset.sum_congr rfl fun l _ =>
          Finset.sum_congr rfl fun nv _ =>
            Finset.sum_congr rfl fun w _ => ?_
        have harg : ∀ v, redJ (argument v U_L) = argument v U_tJ := fun v => by
          rw [argument_map_units]; congr 1; funext i; exact hU_red i
        rw [hb_eq, hσ_eq]
        exact (hφ_sec (σ ν) _ _ _ _ _).trans (by rw [harg]; simp only [finCongr_apply, Fin.val_cast]; rfl)
  rw [Finset.sum_congr rfl (fun σ _ => hrec_cut σ), Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  -- Step 5: Factor `∑ σ` across `∏ ν : Fin (h_j + 1)`, sum sectors via `sum_sectorTerm_eq_cone`,
  -- and match `substJet K_deg hS0 (sphereStep_branch_tate ...)`!
  set rList := sphereRestList Y d M j.val
  let v_ord (q : ℕ) := sphereOrdVec a d g B Y k₀ sh center isLog (A_end q) 1 x
  let v_top := v_ord (j.val + 1) + v_ord j.val
  let v_q (r : ℕ) := if hr : r < d then sphereQuotVec a d g B k₀ sh center isLog ⟨r, hr⟩ x else 0
  let ordFactor :=
    ∏ μ : Fin (1 + 2 * rList.length),
      let v := if μ.val = 0 then v_top else v_ord (rList.getD ((μ.val - 1) / 2) 0)
      ((thetaScale v g_tJ U_tJ Ax_tJ Ay_tJ * mixed v bx_tJ by_tJ : (ECIdentity.Flatten.Jet K K_deg)ˣ) :
        ECIdentity.Flatten.Jet K K_deg) *
      ∑ l ∈ spanIdx K_deg,
        zp (-1 : (ECIdentity.Flatten.Jet K K_deg)ˣ) l * tJ ^ ECIdentity.Duplication.degree l *
          zp (argument v U_tJ) l
  rw [← Finset.mul_sum]
  -- Factor `∑ σ : Fin (h_j + 1) → SectorChoice g, ∏ ν, ...` using `Fintype.prod_sum`!
  have hsum_σ :
      (∑ σ : Fin (h_j + 1) → SectorChoice g,
        ∏ ν : Fin (h_j + 1),
          let b := if ν.val = 0 then c_j else Y
          let v := if ν.val = 0 then v_q h_j else v_q (ν.val - 1)
          ((quotientScale (b : ℤ) v g_tJ U_tJ Ax_tJ Ay_tJ * mixed v bx_tJ by_tJ ^ ((b : ℤ) ^ 2 - 1) *
            lam_tJ⁻¹ : (ECIdentity.Flatten.Jet K K_deg)ˣ) : ECIdentity.Flatten.Jet K K_deg) *
          ∑ l ∈ spanIdx U, ∑ nv ∈ window U, ∑ w ∈ window V,
            sectorTerm K_deg (B : ℤ) g (σ ν) tJ (argument v U_tJ) b l nv (w - (b : ℤ) * l)) =
      ∏ ν : Fin (h_j + 1),
        let b := if ν.val = 0 then c_j else Y
        let v := if ν.val = 0 then v_q h_j else v_q (ν.val - 1)
        ((mixed v bx_tJ by_tJ ^ ((b : ℤ) ^ 2 - 1) : (ECIdentity.Flatten.Jet K K_deg)ˣ) :
            ECIdentity.Flatten.Jet K K_deg) *
          ((quotientScale (b : ℤ) v g_tJ U_tJ Ax_tJ Ay_tJ : (ECIdentity.Flatten.Jet K K_deg)ˣ).val *
            ECIdentity.Boxes.normalized htJ (argument v U_tJ) b) := by
    let fν : Fin (h_j + 1) → SectorChoice g → ECIdentity.Flatten.Jet K K_deg := fun ν sc =>
      let b := if ν.val = 0 then c_j else Y
      let v := if ν.val = 0 then v_q h_j else v_q (ν.val - 1)
      ((quotientScale (b : ℤ) v g_tJ U_tJ Ax_tJ Ay_tJ * mixed v bx_tJ by_tJ ^ ((b : ℤ) ^ 2 - 1) *
        lam_tJ⁻¹ : (ECIdentity.Flatten.Jet K K_deg)ˣ) : ECIdentity.Flatten.Jet K K_deg) *
      ∑ l ∈ spanIdx U, ∑ nv ∈ window U, ∑ w ∈ window V,
        sectorTerm K_deg (B : ℤ) g sc tJ (argument v U_tJ) b l nv (w - (b : ℤ) * l)
    change (∑ σ : Fin (h_j + 1) → SectorChoice g, ∏ ν : Fin (h_j + 1), fν ν (σ ν)) = _
    rw [← Fintype.prod_sum]
    refine Finset.prod_congr rfl fun ν _ => ?_
    dsimp only [fν]
    rw [← Finset.mul_sum]
    set b := if ν.val = 0 then c_j else Y
    set v := if ν.val = 0 then v_q h_j else v_q (ν.val - 1)
    have hb_pos : 0 < b := by dsimp only [b]; split_ifs <;> omega
    have hVb : b * (U + 1) + K_deg + 1 ≤ V := by
      have hble : b ≤ Y := by dsimp only [b]; split_ifs <;> omega
      have := Nat.mul_le_mul_right (U + 1) hble
      omega
    rw [sum_sectorTerm_eq_cone hK htJ hU hb_pos hVb (B : ℤ) g (argument v U_tJ)]
    have hjac : (∏ n ∈ Finset.range K_deg, (1 - tJ ^ (n + 1)) ^ 3) = lam_tJ.val := by
      rw [Finset.prod_pow, ← ECIdentity.Boxes.jacobi_product htJ, ← hlam_jac]
    rw [hjac]
    have hinv : (lam_tJ⁻¹ : (ECIdentity.Flatten.Jet K K_deg)ˣ).val * lam_tJ.val = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    simp only [Units.val_mul]
    calc ((quotientScale (b : ℤ) v g_tJ U_tJ Ax_tJ Ay_tJ).val *
            (mixed v bx_tJ by_tJ ^ ((b : ℤ) ^ 2 - 1)).val * (lam_tJ⁻¹).val) *
          (ECIdentity.Boxes.normalized htJ (argument v U_tJ) b * lam_tJ.val)
        = (mixed v bx_tJ by_tJ ^ ((b : ℤ) ^ 2 - 1)).val *
          ((quotientScale (b : ℤ) v g_tJ U_tJ Ax_tJ Ay_tJ).val *
            ECIdentity.Boxes.normalized htJ (argument v U_tJ) b) *
          ((lam_tJ⁻¹).val * lam_tJ.val) := by ring
      _ = _ := by rw [hinv, mul_one]
  rw [hsum_σ]
  -- Expand RHS via `sphereStep_branch_tate` mapped through `substJet K_deg hS0`!
  rw [sphereStep_branch_tate T Y d M hY hY_odd j v_ord v_top v_q
    (sphereExtScalar b_col Y d M j v_ord v_top v_q) K_deg ε]
  -- Helper: `substJet K_deg hS0` on `ECIdentity.Joint.ordinary` and `ECIdentity.Joint.quotient`!
  have hord_sub : ∀ v : Fin (sphereCols a d g) → ℤ,
      substJet K_deg hS0 (ECIdentity.Joint.ordinary K_deg (cut K K_deg t_S) A_S v) =
        (thetaScale v g_tJ U_tJ Ax_tJ Ay_tJ).val *
          ∑ l ∈ spanIdx K_deg,
            zp (-1 : (ECIdentity.Flatten.Jet K K_deg)ˣ) l * tJ ^ ECIdentity.Duplication.degree l *
              zp (argument v U_tJ) l := by
    intro v
    rw [ECIdentity.Joint.ordinary_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold ECIdentity.Joint.ordinaryTerm
    simp only [map_mul, map_pow, ht_rev, zp_map]
    have hm1 : Units.map (substJet K_deg hS0).toMonoidHom (-1 : (ECIdentity.Flatten.Jet K K_deg)ˣ) = -1 := by
      apply Units.ext; change substJet K_deg hS0 (-1) = -1; exact (map_neg _ 1).trans (by rw [map_one])
    have hth : substJet K_deg hS0 (thetaScale v A_S.g A_S.U A_S.x A_S.y).val =
        (thetaScale v g_tJ U_tJ Ax_tJ Ay_tJ).val := by
      change (subJ (thetaScale v A_S.g A_S.U A_S.x A_S.y)).val = _
      rw [thetaScale_map_units]
    have harg : subJ (argument v A_S.U) = argument v U_tJ := argument_map_units _ v A_S.U
    rw [hm1, hth, harg]
  have hquot_sub : ∀ (b : ℕ) (v : Fin (sphereCols a d g) → ℤ),
      substJet K_deg hS0
        (ECIdentity.Joint.quotient (ECIdentity.Uniqueness.cut_nilpotent t_S ht0 K_deg) A_S b v) =
      (quotientScale (b : ℤ) v g_tJ U_tJ Ax_tJ Ay_tJ).val *
        ECIdentity.Boxes.normalized htJ (argument v U_tJ) b := by
    intro b v
    unfold ECIdentity.Joint.quotient
    rw [map_mul]
    refine congrArg₂ (· * ·) ?_ ?_
    · change (subJ (quotientScale (b : ℤ) v A_S.g A_S.U A_S.x A_S.y)).val = _
      rw [quotientScale_map_units]
    · have harg : subJ (argument v A_S.U) = argument v U_tJ := argument_map_units _ v A_S.U
      have ht_rev' : substJet K_deg hS0 (cut (AdjoinRoot f) K_deg t_S) = tJ := ht_rev
      rw [← harg]
      -- `normalized` maps directly under any ring hom sending `t_S ↦ tJ`!
      unfold ECIdentity.Boxes.normalized ECIdentity.Boxes.fourBoxes ECIdentity.Boxes.rectSum
        ECIdentity.Boxes.tailBox ECIdentity.Boxes.jacobi ECIdentity.Boxes.B ECIdentity.Boxes.K
        ECIdentity.Boxes.A
      simp only [map_add, map_sub, map_sum, map_mul, map_pow, map_neg, map_one, map_ofNat,
        map_natCast, apply_ite, ht_rev', zp_map]
      rfl
  -- Collapse `ordFactor` via `prod_ord_sphereStep` and quotient product via `prod_quot_sphereStep`!
  have hord_col : ordFactor =
      ((mixed v_top bx_tJ by_tJ).val *
        ∏ q ∈ ECIdentity.Telescope.rest (oddSteps Y d 0 M).length j.val, (mixed (v_ord q) bx_tJ by_tJ).val ^ 2) *
      (substJet K_deg hS0 (ECIdentity.Joint.ordinary K_deg (cut K K_deg t_S) A_S v_top) *
        ∏ q ∈ ECIdentity.Telescope.rest (oddSteps Y d 0 M).length j.val,
          (substJet K_deg hS0 (ECIdentity.Joint.ordinary K_deg (cut K K_deg t_S) A_S (v_ord q))) ^ 2) := by
    have hsplit : ordFactor =
        (∏ μ : Fin (1 + 2 * rList.length),
          let v := if μ.val = 0 then v_top else v_ord (rList.getD ((μ.val - 1) / 2) 0)
          (mixed v bx_tJ by_tJ).val) *
        (∏ μ : Fin (1 + 2 * rList.length),
          let v := if μ.val = 0 then v_top else v_ord (rList.getD ((μ.val - 1) / 2) 0)
          substJet K_deg hS0 (ECIdentity.Joint.ordinary K_deg (cut K K_deg t_S) A_S v)) := by
      dsimp only [ordFactor]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun μ _ => ?_
      rw [Units.val_mul, hord_sub]
      ring
    rw [hsplit]
    have h1 := prod_ord_sphereStep rList (sphereRestList_nodup Y d M j.val)
      (mixed v_top bx_tJ by_tJ).val (fun q => (mixed (v_ord q) bx_tJ by_tJ).val)
    have h2 := prod_ord_sphereStep rList (sphereRestList_nodup Y d M j.val)
      (substJet K_deg hS0 (ECIdentity.Joint.ordinary K_deg (cut K K_deg t_S) A_S v_top))
      (fun q => substJet K_deg hS0 (ECIdentity.Joint.ordinary K_deg (cut K K_deg t_S) A_S (v_ord q)))
    rw [sphereRestList_toFinset] at h1 h2
    have h1' : (∏ μ : Fin (1 + 2 * rList.length),
        (mixed (if μ.val = 0 then v_top else v_ord (rList.getD ((μ.val - 1) / 2) 0)) bx_tJ by_tJ).val) =
        (mixed v_top bx_tJ by_tJ).val *
          ∏ q ∈ ECIdentity.Telescope.rest (oddSteps Y d 0 M).length j.val, (mixed (v_ord q) bx_tJ by_tJ).val ^ 2 := by
      convert h1 using 2 with μ; split_ifs <;> rfl
    have h2' : (∏ μ : Fin (1 + 2 * rList.length),
        substJet K_deg hS0 (ECIdentity.Joint.ordinary K_deg (cut K K_deg t_S) A_S
          (if μ.val = 0 then v_top else v_ord (rList.getD ((μ.val - 1) / 2) 0)))) =
        substJet K_deg hS0 (ECIdentity.Joint.ordinary K_deg (cut K K_deg t_S) A_S v_top) *
          ∏ q ∈ ECIdentity.Telescope.rest (oddSteps Y d 0 M).length j.val,
            substJet K_deg hS0 (ECIdentity.Joint.ordinary K_deg (cut K K_deg t_S) A_S (v_ord q)) ^ 2 := by
      convert h2 using 2 with μ; split_ifs <;> rfl
    rw [h1', h2']
  have hquot_col :
      (∏ ν : Fin (h_j + 1),
        let b := if ν.val = 0 then c_j else Y
        let v := if ν.val = 0 then v_q h_j else v_q (ν.val - 1)
        ((mixed v bx_tJ by_tJ ^ ((b : ℤ) ^ 2 - 1) : (ECIdentity.Flatten.Jet K K_deg)ˣ) :
            ECIdentity.Flatten.Jet K K_deg) *
          ((quotientScale (b : ℤ) v g_tJ U_tJ Ax_tJ Ay_tJ : (ECIdentity.Flatten.Jet K K_deg)ˣ).val *
            ECIdentity.Boxes.normalized htJ (argument v U_tJ) b)) =
      ((mixed (v_q h_j) bx_tJ by_tJ).val ^ (c_j ^ 2 - 1) *
        ∏ r ∈ Finset.range h_j, (mixed (v_q r) bx_tJ by_tJ).val ^ (Y ^ 2 - 1)) *
      (substJet K_deg hS0 (ECIdentity.Joint.quotient (ECIdentity.Uniqueness.cut_nilpotent t_S ht0 K_deg) A_S c_j (v_q h_j)) *
        ∏ r ∈ Finset.range h_j,
          substJet K_deg hS0 (ECIdentity.Joint.quotient (ECIdentity.Uniqueness.cut_nilpotent t_S ht0 K_deg) A_S Y (v_q r))) := by
    rw [Finset.prod_mul_distrib]
    refine congrArg₂ (· * ·) ?_ ?_
    · have hpow_nat : ∀ (u : (ECIdentity.Flatten.Jet K K_deg)ˣ) (b : ℕ), 1 ≤ b →
          (u ^ ((b : ℤ) ^ 2 - 1)).val = u.val ^ (b ^ 2 - 1) := by
        intro u b hb
        have h1 : (b : ℤ) ^ 2 - 1 = ((b ^ 2 - 1 : ℕ) : ℤ) := by
          have : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b (by omega)
          rw [Nat.cast_sub this, Nat.cast_pow, Nat.cast_one]
        rw [h1, zpow_natCast, Units.val_pow_eq_pow_val]
      have h1 := prod_quot_sphereStep h_j
        ((mixed (v_q h_j) bx_tJ by_tJ).val ^ (c_j ^ 2 - 1))
        (fun r => (mixed (v_q r) bx_tJ by_tJ).val ^ (Y ^ 2 - 1))
      rw [← h1]
      refine Finset.prod_congr rfl fun ν _ => ?_
      split_ifs with h0
      · exact hpow_nat _ c_j hc_pos
      · exact hpow_nat _ Y hY_pos
    · have h2 := prod_quot_sphereStep h_j
        (substJet K_deg hS0 (ECIdentity.Joint.quotient (ECIdentity.Uniqueness.cut_nilpotent t_S ht0 K_deg) A_S c_j (v_q h_j)))
        (fun r => substJet K_deg hS0 (ECIdentity.Joint.quotient (ECIdentity.Uniqueness.cut_nilpotent t_S ht0 K_deg) A_S Y (v_q r)))
      rw [← h2]
      refine Finset.prod_congr rfl fun ν _ => ?_
      split_ifs with h0
      · exact (hquot_sub c_j (v_q h_j)).symm
      · exact (hquot_sub Y (v_q (ν.val - 1))).symm
  -- Match `sphereExtScalar` cast into `Jet K K_deg`!
  have hext_eq :
      substJet K_deg hS0 (cut K K_deg (PowerSeries.C (sphereExtScalar b_col Y d M j v_ord v_top v_q))) =
      ((mixed v_top bx_tJ by_tJ).val *
        ∏ q ∈ ECIdentity.Telescope.rest (oddSteps Y d 0 M).length j.val, (mixed (v_ord q) bx_tJ by_tJ).val ^ 2) *
      ((mixed (v_q h_j) bx_tJ by_tJ).val ^ (c_j ^ 2 - 1) *
        ∏ r ∈ Finset.range h_j, (mixed (v_q r) bx_tJ by_tJ).val ^ (Y ^ 2 - 1)) := by
    have hC_sub : ∀ c : K, substJet K_deg hS0 (cut K K_deg (PowerSeries.C c)) = cut K K_deg (PowerSeries.C c) := by
      intro c
      rw [substJet_cut]
      have : (PowerSeries.C c).subst S_t = PowerSeries.C c := by
        simpa [substRingHom, PowerSeries.coe_substAlgHom, K] using
          AlgHom.commutes (PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' hS0)) c
      rw [this]
    have hJ_eq : ∀ v : Fin (sphereCols a d g) → ℤ,
        cut K K_deg (PowerSeries.C (b_col.J v : K)) = (mixed v bx_tJ by_tJ).val := by
      intro v
      erw [pullback_J_eq_mixed]
      change ((cJ (cU (mixed v b_col.x b_col.y))).val) = (mixed v bx_tJ by_tJ).val
      congr 1
      erw [mixed_map_units, mixed_map_units]
      rfl
    rw [hC_sub]
    unfold sphereExtScalar
    simp only [map_mul, map_prod, map_pow, hJ_eq]
    ring
  change ordFactor * _ = _
  rw [hord_col, hquot_col]
  simp only [map_mul, map_prod, map_pow]
  rw [hext_eq]
  ring

end SphereQueryRecovery

/-! ## Section 4: Asymptotic `overhead` Bounds for `SphereGroupSpec` -/

section AsymptoticBounds

open Sqrt12.PTKit

/-- `sphereVTop (A n) (g n) K_deg numCoords + 1 ≤ overhead (2 * C_K + 60) n` for all `n ≥ 4`! -/
theorem sphereVTop_le_overhead {C_K : ℝ} (hCK : 0 ≤ C_K) {n K_deg numCoords : ℕ}
    (hn : 4 ≤ n) (hK : (K_deg : ℝ) ≤ overhead C_K n * (Y n : ℝ) ^ 2)
    (hnc : numCoords ≤ 15 * d n) :
    ((sphereVTop (SqrtTwelveRate.A n) (g n) K_deg numCoords + 1 : ℕ) : ℝ) ≤ overhead (2 * C_K + 60) n := by
  have hn1 : 1 < n := by omega
  have hsq2 : (2 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn
  have hB5 : 5 ≤ B n := B_ge_five hn1
  have hB_le : (B n : ℝ) ≤ (2 : ℝ) ^ (√(n : ℝ) + 3) := B_le_overhead hn1
  have hB_ov : (B n : ℝ) ≤ overhead 3 n := by
    calc (B n : ℝ) ≤ (2 : ℝ) ^ (√(n : ℝ) + 3) := hB_le
      _ ≤ overhead 3 n := by
          unfold overhead; apply Real.rpow_le_rpow_of_exponent_le (by norm_num); linarith
  have hY_eq : (SqrtTwelveRate.A n ^ 2 + 1) ^ g n = Y n := rfl
  have hY_pos : 0 < Y n := pow_pos (by omega) _
  have hqK_le : ((K_deg / (Y n * Y n) + 1 : ℕ) : ℝ) ≤ overhead C_K n + 1 := by
    have hdiv : (K_deg / (Y n * Y n) : ℕ) * (Y n * Y n) ≤ K_deg := Nat.div_mul_le_self _ _
    have hdiv_r : ((K_deg / (Y n * Y n) : ℕ) : ℝ) * (Y n : ℝ) ^ 2 ≤ (K_deg : ℝ) := by
      have : ((K_deg / (Y n * Y n) * (Y n * Y n) : ℕ) : ℝ) ≤ (K_deg : ℝ) := by exact_mod_cast hdiv
      push_cast at this; linarith
    have hY2_pos : (0 : ℝ) < (Y n : ℝ) ^ 2 := by positivity
    have hle : ((K_deg / (Y n * Y n) : ℕ) : ℝ) ≤ overhead C_K n := by
      nlinarith
    push_cast; linarith
  have hH_le : (shellCutoff (SqrtTwelveRate.A n) numCoords : ℝ) ≤ overhead 18 n :=
    shellCutoff_le_overhead hn hnc
  have hA1 : 1 ≤ SqrtTwelveRate.A n := by
    have : 5 ≤ (SqrtTwelveRate.A n) ^ 2 + 1 := hB5
    nlinarith
  -- Bound `perCoord`:
  set qK := K_deg / (Y n * Y n) + 1
  set H_max := shellCutoff (SqrtTwelveRate.A n) numCoords
  set perCoord := max (2 * qK + 4 * Nat.sqrt qK + 6) (B n) +
    ((1 + SqrtTwelveRate.A n) * Nat.sqrt (2 * H_max)) / (SqrtTwelveRate.A n) ^ 2 + 4
  have hsqrt_qK : (Nat.sqrt qK : ℝ) ≤ (qK : ℝ) := by exact_mod_cast Nat.sqrt_le_self qK
  have h1_ov : (1 : ℝ) ≤ overhead C_K n := one_le_overhead hCK
  have hterm1 : ((2 * qK + 4 * Nat.sqrt qK + 6 : ℕ) : ℝ) ≤ 18 * overhead C_K n := by
    push_cast; linarith
  have hterm1_ov : ((max (2 * qK + 4 * Nat.sqrt qK + 6) (B n) : ℕ) : ℝ) ≤ overhead (C_K + 8) n := by
    rw [Nat.cast_max]
    refine max_le ?_ ?_
    · have h18 : (18 : ℝ) ≤ overhead 8 n := by
        have h2 := two_le_overhead (C := 1) (n := n) le_rfl (by omega)
        have hpow := overhead_pow 1 n 5
        have : (2 : ℝ) ^ 5 ≤ (overhead 1 n) ^ 5 := pow_le_pow_left₀ (by norm_num) h2 5
        norm_num at this hpow
        exact (by linarith : (18 : ℝ) ≤ overhead 5 n).trans (overhead_mono (by norm_num))
      calc ((2 * qK + 4 * Nat.sqrt qK + 6 : ℕ) : ℝ) ≤ 18 * overhead C_K n := hterm1
        _ ≤ overhead 8 n * overhead C_K n := mul_le_mul_of_nonneg_right h18 (overhead_pos _ _).le
        _ = overhead (C_K + 8) n := by rw [overhead_mul]; ring_nf
    · exact hB_ov.trans (overhead_mono (by linarith))
  have hterm2 : ((((1 + SqrtTwelveRate.A n) * Nat.sqrt (2 * H_max)) / (SqrtTwelveRate.A n) ^ 2 : ℕ) : ℝ) ≤ 4 * overhead 18 n := by
    have hdiv_le : ((1 + SqrtTwelveRate.A n) * Nat.sqrt (2 * H_max)) / (SqrtTwelveRate.A n) ^ 2 ≤ 2 * (2 * H_max) := by
      have h1 : 1 + SqrtTwelveRate.A n ≤ 2 * (SqrtTwelveRate.A n) ^ 2 := by nlinarith
      have h2 : (1 + SqrtTwelveRate.A n) * Nat.sqrt (2 * H_max) ≤ (SqrtTwelveRate.A n) ^ 2 * (2 * (2 * H_max)) := by
        have hs : Nat.sqrt (2 * H_max) ≤ 2 * H_max := Nat.sqrt_le_self _
        nlinarith
      exact Nat.div_le_of_le_mul h2
    have hcast : ((((1 + SqrtTwelveRate.A n) * Nat.sqrt (2 * H_max)) / (SqrtTwelveRate.A n) ^ 2 : ℕ) : ℝ) ≤ 4 * (H_max : ℝ) := by
      have : ((((1 + SqrtTwelveRate.A n) * Nat.sqrt (2 * H_max)) / (SqrtTwelveRate.A n) ^ 2 : ℕ) : ℝ) ≤ ((2 * (2 * H_max) : ℕ) : ℝ) := by
        exact_mod_cast hdiv_le
      push_cast at this; linarith
    linarith
  have hper_ov : (perCoord : ℝ) ≤ overhead (C_K + 25) n := by
    have h10 : (10 : ℝ) ≤ overhead 7 n := by
      have h2 := two_le_overhead (C := 1) (n := n) le_rfl (by omega)
      have hpow := overhead_pow 1 n 4
      have : (2 : ℝ) ^ 4 ≤ (overhead 1 n) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
      norm_num at this hpow
      exact (by linarith : (10 : ℝ) ≤ overhead 4 n).trans (overhead_mono (by norm_num))
    have h4 : (4 : ℝ) ≤ 4 * overhead (C_K + 18) n := by
      have := one_le_overhead (n := n) (show 0 ≤ C_K + 18 by linarith); linarith
    have ha : ((max (2 * qK + 4 * Nat.sqrt qK + 6) (B n) : ℕ) : ℝ) ≤ overhead (C_K + 18) n :=
      hterm1_ov.trans (overhead_mono (by linarith))
    have hb : ((((1 + SqrtTwelveRate.A n) * Nat.sqrt (2 * H_max)) / (SqrtTwelveRate.A n) ^ 2 : ℕ) : ℝ) ≤ 4 * overhead (C_K + 18) n :=
      hterm2.trans (mul_le_mul_of_nonneg_left (overhead_mono (by linarith)) (by norm_num))
    have hsum : (perCoord : ℝ) ≤ 10 * overhead (C_K + 18) n := by
      dsimp only [perCoord]
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
      linarith
    calc (perCoord : ℝ) ≤ 10 * overhead (C_K + 18) n := hsum
      _ ≤ overhead 7 n * overhead (C_K + 18) n := mul_le_mul_of_nonneg_right h10 (overhead_pos _ _).le
      _ = overhead (C_K + 25) n := by rw [overhead_mul]; ring_nf
  have hnc_ov : (numCoords : ℝ) ≤ overhead 9 n := by
    have hd4 : (d n : ℝ) ≤ 4 * √(n : ℝ) := d_le_four_sqrt hn
    have hnc_r : (numCoords : ℝ) ≤ 60 * √(n : ℝ) := by
      have : (numCoords : ℝ) ≤ 15 * (d n : ℝ) := by exact_mod_cast hnc
      linarith
    have h60 : (60 : ℝ) ≤ overhead 6 n := by
      have h2 := two_le_overhead (C := 1) (n := n) le_rfl (by omega)
      have hpow := overhead_pow 1 n 6
      have : (2 : ℝ) ^ 6 ≤ (overhead 1 n) ^ 6 := pow_le_pow_left₀ (by norm_num) h2 6
      norm_num at this hpow; linarith
    have hsq_ov : √(n : ℝ) ≤ overhead 3 n := by
      have h1 : √(n : ℝ) ≤ (n : ℝ) := by
        have : (1 : ℝ) ≤ √(n : ℝ) := by linarith
        nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n)]
      have h2 : √(n : ℝ) ≤ Real.exp (3 * √(n : ℝ) * Real.log 2) := by
        have hl : (1 : ℝ) / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
        have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 3 * √(n : ℝ) * Real.log 2 by positivity)
        have : (3 / 2 : ℝ) * √(n : ℝ) ≤ 3 * √(n : ℝ) * Real.log 2 := by nlinarith
        nlinarith [sq_nonneg (3 * √(n : ℝ) * Real.log 2)]
      calc √(n : ℝ) ≤ Real.exp (3 * √(n : ℝ) * Real.log 2) := h2
        _ = overhead 3 n := by
            unfold overhead
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2)]
    calc (numCoords : ℝ) ≤ 60 * √(n : ℝ) := hnc_r
      _ ≤ overhead 6 n * overhead 3 n := mul_le_mul h60 hsq_ov (Real.sqrt_nonneg _) (overhead_pos _ _).le
      _ = overhead 9 n := by rw [overhead_mul]; norm_num
  have hprod : (numCoords : ℝ) * (perCoord : ℝ) ^ 2 ≤ overhead (2 * C_K + 59) n := by
    have hsq : (perCoord : ℝ) ^ 2 ≤ overhead (2 * C_K + 50) n := by
      calc (perCoord : ℝ) ^ 2 ≤ (overhead (C_K + 25) n) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hper_ov 2
        _ = overhead (2 * C_K + 50) n := by rw [overhead_pow]; congr 1; ring
    calc (numCoords : ℝ) * (perCoord : ℝ) ^ 2
        ≤ overhead 9 n * overhead (2 * C_K + 50) n :=
          mul_le_mul hnc_ov hsq (sq_nonneg _) (overhead_pos _ _).le
      _ = overhead (2 * C_K + 59) n := by rw [overhead_mul]; congr 1; ring
  have h2_ov : (2 : ℝ) ≤ overhead 1 n := two_le_overhead le_rfl (by omega)
  have h1_ov' : (1 : ℝ) ≤ overhead (2 * C_K + 59) n := one_le_overhead (by linarith)
  change ((numCoords * perCoord ^ 2 + 1 : ℕ) : ℝ) ≤ overhead (2 * C_K + 60) n
  push_cast
  calc (numCoords : ℝ) * (perCoord : ℝ) ^ 2 + 1
      ≤ 2 * overhead (2 * C_K + 59) n := by linarith
    _ ≤ overhead 1 n * overhead (2 * C_K + 59) n :=
        mul_le_mul_of_nonneg_right h2_ov (overhead_pos _ _).le
    _ = overhead (2 * C_K + 60) n := by rw [overhead_mul]; congr 1; ring

/-- Cleared shell weight denominator bit-length bound:
`Nat.clog 2 (D_w + 1) ≤ overhead 50 n` for all `n ≥ 4` when `G.numCoords ≤ 15 * d n`! -/
theorem sphereGroup_Dw_clog_le_overhead {n : ℕ} (hn : 4 ≤ n) (G : GroupSpec)
    (hg_eq : G.g = g n) (hA_eq : G.A = A n) (hnc : G.numCoords ≤ 15 * d n) :
    let D_w := (computedClearedShellWeights G.A (groupActive G)).totalDen (2 * G.g) 0
    (Nat.clog 2 (D_w + 1) : ℝ) ≤ overhead 50 n := by
  intro D_w
  have hn1 : 1 < n := by omega
  have hsq2 : (2 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; exact_mod_cast hn
  -- Each layer `t < 2 * G.g` has `den t ≤ 2 ^ weightDetBits H_max (15 * d n)`.
  set H_max := shellCutoff (A n) (15 * d n)
  have hH_ov : (H_max : ℝ) ≤ overhead 18 n := shellCutoff_le_overhead hn le_rfl
  have hden_le : ∀ t : Fin (2 * G.g),
      (computedClearedShellWeights G.A (groupActive G)).den (0 + t.val) ≤
        2 ^ weightDetBits H_max (15 * d n) := by
    intro t
    have hcard : (groupActive G (0 + t.val)).card ≤ 15 * d n := by
      calc (groupActive G (0 + t.val)).card
          ≤ Fintype.card (Fin G.numCoords) := Finset.card_le_univ _
        _ = G.numCoords := Fintype.card_fin _
        _ ≤ 15 * d n := hnc
    have hH_t : shellCutoff G.A (groupActive G (0 + t.val)).card ≤ H_max := by
      rw [hA_eq]; unfold H_max shellCutoff
      exact Nat.div_le_div_right (Nat.mul_le_mul_right _ hcard)
    have hbd := computeShellWeights_den_bound G.A (groupActive G (0 + t.val)).card
    refine hbd.trans (Nat.pow_le_pow_right (by decide : 0 < 2) ?_)
    unfold weightDetBits stageEntryBits
    have hsq_mono : Nat.sqrt (shellCutoff G.A (groupActive G (0 + t.val)).card) ≤ Nat.sqrt H_max :=
      Nat.sqrt_le_sqrt hH_t
    have hsz_mono : (2 * Nat.sqrt (shellCutoff G.A (groupActive G (0 + t.val)).card) + 1).size ≤
        (2 * Nat.sqrt H_max + 1).size := Nat.size_le_size (by omega)
    have hst_mono : 2 * (groupActive G (0 + t.val)).card *
        (2 * Nat.sqrt (shellCutoff G.A (groupActive G (0 + t.val)).card) + 1).size ≤
        2 * (15 * d n) * (2 * Nat.sqrt H_max + 1).size :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hcard) hsz_mono
    exact Nat.mul_le_mul (by omega) (by omega)
  have hDw_le : D_w ≤ 2 ^ (2 * g n * weightDetBits H_max (15 * d n)) := by
    have h1 : D_w ≤ ∏ _t : Fin (2 * G.g), 2 ^ weightDetBits H_max (15 * d n) :=
      Finset.prod_le_prod' fun t _ => hden_le t
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm, hg_eq] at h1
    exact h1
  have hclog_le : Nat.clog 2 (D_w + 1) ≤ 2 * g n * weightDetBits H_max (15 * d n) + 1 := by
    apply Nat.clog_le_of_le_pow
    have hpos : 1 ≤ 2 ^ (2 * g n * weightDetBits H_max (15 * d n)) := Nat.one_le_two_pow
    rw [pow_succ']
    omega
  -- Bound `weightDetBits H_max (15 * d n) ≤ overhead 46 n` and `2 * g n ≤ overhead 3 n`!
  have hH_ge1 : (1 : ℝ) ≤ overhead 18 n := one_le_overhead (by norm_num)
  have hsz_le : ((2 * Nat.sqrt H_max + 1).size : ℝ) ≤ 2 * (H_max : ℝ) + 1 := by
    have h1 : (2 * Nat.sqrt H_max + 1).size ≤ 2 * Nat.sqrt H_max + 1 :=
      Nat.size_le.mpr Nat.lt_two_pow_self
    have h2 : Nat.sqrt H_max ≤ H_max := Nat.sqrt_le_self _
    have : (2 * Nat.sqrt H_max + 1).size ≤ 2 * H_max + 1 := by omega
    exact_mod_cast this
  have hd_le : (d n : ℝ) ≤ 4 * √(n : ℝ) := d_le_four_sqrt hn
  have hsqn_le : √(n : ℝ) ≤ overhead 4 n := by
    have h1 : √(n : ℝ) ≤ (n : ℝ) := by
      have : (1 : ℝ) ≤ √(n : ℝ) := by linarith
      nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n)]
    exact h1.trans (nat_le_overhead_four (by omega))
  have h1089_6 : (1089 : ℝ) ≤ overhead 6 n := by
    have h2 : (2 : ℝ) ^ (12 : ℝ) ≤ (2 : ℝ) ^ (6 * √(n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    unfold overhead
    norm_num at h2
    linarith
  have hdet_46 : (weightDetBits H_max (15 * d n) : ℝ) ≤ overhead 46 n := by
    have hst : (stageEntryBits H_max (15 * d n) : ℝ) ≤ 120 * √(n : ℝ) * (2 * (H_max : ℝ) + 1) := by
      unfold stageEntryBits
      have h1 : 2 * (15 * (d n : ℝ)) ≤ 120 * √(n : ℝ) := by linarith
      push_cast
      exact mul_le_mul h1 hsz_le (Nat.cast_nonneg _) (by positivity)
    have hst_ov : (stageEntryBits H_max (15 * d n) : ℝ) ≤ 360 * overhead 22 n := by
      have h1 : 2 * (H_max : ℝ) + 1 ≤ 3 * overhead 18 n := by linarith
      calc (stageEntryBits H_max (15 * d n) : ℝ)
          ≤ (120 * √(n : ℝ)) * (2 * (H_max : ℝ) + 1) := hst
        _ ≤ (120 * overhead 4 n) * (3 * overhead 18 n) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsqn_le (by norm_num)) h1 (by positivity)
              (mul_nonneg (by norm_num) (overhead_pos _ _).le)
        _ = 360 * (overhead 4 n * overhead 18 n) := by ring
        _ = 360 * overhead 22 n := by rw [overhead_mul]; norm_num
    have hH2 : ((H_max + 2 : ℕ) : ℝ) ≤ 3 * overhead 18 n := by push_cast; linarith
    have hsum : ((H_max + 2 + stageEntryBits H_max (15 * d n) : ℕ) : ℝ) ≤ 363 * overhead 22 n := by
      have h1 : ((H_max + 2 : ℕ) : ℝ) ≤ 3 * overhead 22 n :=
        hH2.trans (mul_le_mul_of_nonneg_left (overhead_mono (by norm_num)) (by norm_num))
      push_cast at h1 ⊢; linarith
    unfold weightDetBits
    have hmul : ((H_max + 2 + stageEntryBits H_max (15 * d n)) * (H_max + 2) : ℝ) ≤
        (363 * overhead 22 n) * (3 * overhead 18 n) := by
      have hsum' : (H_max : ℝ) + 2 + (stageEntryBits H_max (15 * d n) : ℝ) ≤ 363 * overhead 22 n := by
        simpa [Nat.cast_add] using hsum
      have hH2' : (H_max : ℝ) + 2 ≤ 3 * overhead 18 n := by simpa [Nat.cast_add] using hH2
      exact mul_le_mul hsum' hH2' (by positivity) (mul_nonneg (by norm_num) (overhead_pos _ _).le)
    push_cast
    calc ((H_max : ℝ) + 2 + (stageEntryBits H_max (15 * d n) : ℝ)) * ((H_max : ℝ) + 2)
        ≤ (363 * overhead 22 n) * (3 * overhead 18 n) := hmul
      _ = 1089 * (overhead 22 n * overhead 18 n) := by ring
      _ ≤ overhead 6 n * overhead 40 n := by
          rw [overhead_mul]; norm_num
          exact mul_le_mul_of_nonneg_right h1089_6 (overhead_pos _ _).le
      _ = overhead 46 n := by rw [overhead_mul]; norm_num
  have hg_3 : (2 * g n : ℝ) ≤ overhead 3 n := by
    have h1 : (g n : ℝ) ≤ (a n : ℝ) + 1 := by
      have hd1 : (1 : ℝ) ≤ (d n : ℝ) := by exact_mod_cast tuning.dim_pos hn1
      have hglt : (g n : ℝ) < (a n : ℝ) / (d n : ℝ) + 1 := by
        unfold g; exact Nat.ceil_lt_add_one (by positivity)
      have hdiv : (a n : ℝ) / (d n : ℝ) ≤ (a n : ℝ) := div_le_self (Nat.cast_nonneg _) hd1
      linarith
    have ha := a_le_two_sqrt hn1
    have h6 : (2 * g n : ℝ) ≤ 6 * √(n : ℝ) := by linarith
    have hexp : 6 * √(n : ℝ) ≤ Real.exp (3 * √(n : ℝ) * Real.log 2) := by
      have hl : (0.69 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 3 * √(n : ℝ) * Real.log 2 by positivity)
      have h1 : (2 : ℝ) * √(n : ℝ) ≤ 3 * √(n : ℝ) * Real.log 2 := by nlinarith
      have h2 : (2 * √(n : ℝ)) ^ 2 ≤ (3 * √(n : ℝ) * Real.log 2) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (√(n : ℝ) - 2)]
    calc (2 * g n : ℝ) ≤ 6 * √(n : ℝ) := h6
      _ ≤ Real.exp (3 * √(n : ℝ) * Real.log 2) := hexp
      _ = overhead 3 n := by
          unfold overhead
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2)]
  have hclog_r : (Nat.clog 2 (D_w + 1) : ℝ) ≤ (2 * g n : ℝ) * (weightDetBits H_max (15 * d n) : ℝ) + 1 := by
    have : (Nat.clog 2 (D_w + 1) : ℝ) ≤ ((2 * g n * weightDetBits H_max (15 * d n) + 1 : ℕ) : ℝ) := by
      exact_mod_cast hclog_le
    push_cast at this; linarith
  have h2_ov : (2 : ℝ) ≤ overhead 1 n := two_le_overhead le_rfl (by omega)
  have h1_49 : (1 : ℝ) ≤ overhead 49 n := one_le_overhead (by norm_num)
  have hprod_le : (2 * g n : ℝ) * (weightDetBits H_max (15 * d n) : ℝ) ≤ overhead 3 n * overhead 46 n :=
    mul_le_mul hg_3 hdet_46 (Nat.cast_nonneg _) (overhead_pos _ _).le
  calc (Nat.clog 2 (D_w + 1) : ℝ)
      ≤ (2 * g n : ℝ) * (weightDetBits H_max (15 * d n) : ℝ) + 1 := hclog_r
    _ ≤ overhead 3 n * overhead 46 n + 1 := by linarith
    _ = overhead 49 n + 1 := by rw [overhead_mul]; norm_num
    _ ≤ 2 * overhead 49 n := by linarith
    _ ≤ overhead 1 n * overhead 49 n := mul_le_mul_of_nonneg_right h2_ov (overhead_pos _ _).le
    _ = overhead 50 n := by rw [overhead_mul]; norm_num

end AsymptoticBounds

end Sqrt12.SphereRecovery

#print axioms Sqrt12.SphereRecovery.seriesComp_rev_cancel
#print axioms Sqrt12.SphereRecovery.substJet_rev_cancel
#print axioms Sqrt12.SphereRecovery.group_cleared_powerSeries_eq
#print axioms Sqrt12.SphereRecovery.sphereGroup_liftedSpec
#print axioms Sqrt12.SphereRecovery.sphereGroup_nodeValues_eq_sum_validTaus
#print axioms Sqrt12.SphereRecovery.sphereStep_branch_reverted_eq
#print axioms Sqrt12.SphereRecovery.sphereVTop_le_overhead
#print axioms Sqrt12.SphereRecovery.sphereGroup_Dw_clog_le_overhead
