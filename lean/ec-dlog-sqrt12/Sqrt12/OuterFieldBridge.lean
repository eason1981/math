import Sqrt12.OuterNodeBuildPT
import Sqrt12.OuterArrayVM
import Mathlib.Tactic

/-!
# Finite-Field Presentation Isomorphism, `Family.Data` Transport, & Query Recovery (`OuterFieldBridge`)

Bridges `ECSolve.Primary.Presentation.K` (`BinaryCircle.VectorField.E B.modulus.cs B.degree`)
to `AdjoinRoot (ctxPoly B.p (fRemOfPres B))` used by `ArrayScanVM`, `ChartLiftVM`, `OuterArrayVM`,
`DenomMemoVM`, `SphereRecovery`, and `InnerMachine`:

1. **`fRemOfPres`, `presEquiv`, `elemToRingElem`:**
   - `fRemOfPres B = (B.modulus.cs.take B.degree).map (fun c => (-c).val)`
   - `ctxPoly B.p (fRemOfPres B) = BinaryTwo.Synthetic.poly B.modulus.cs`
   - `presEquiv B : B.K ≃+* AdjoinRoot (ctxPoly B.p (fRemOfPres B))`
   - `evalElem (ctxPoly B.p (fRemOfPres B)) (elemToRingElem B x) = presEquiv B x`
   - `P_fRemOfPres`, `P_elemToRingElem` in `BinaryPT.P`.
2. **Ring-Equivalence Transport (`mapFrame`, `mapBases`, `mapFamily`, `mapFamily_positions`):**
   - Transports `ECSolve.Frame`, `ECIdentity.Pullback.Bases`, `ECSolve.Family.Data`, and
     `Family.Data.Positions` across any field isomorphism `φ : K₁ ≃+* K₂`.
   - Proves `map_stepSummand` and `map_sphereExtScalar`.
3. **Linear-Seed Sphere Family (`buildSphereFamilyLinear`, `bigSphereFamily`):**
   - Exact twin of `CurveSetupPT.buildSphereFamily` using `ChartSeedLinear.sphereSeedsLinear`,
     certifying `T.Positions` AND `PowerSeries.coeff 1 ((T.path ε).main (T.seed ε)).t ≠ 0`!
4. **Master Single-Query Algebraic Recovery (`outer_query_recovery_eq`):**
   - Connects `recSum ε` → `seriesComp t_S` → `D₀.2 ε ^ e₀` → `jetWeight ε` → `.rep.eval 1 ≠ 0`
     directly to `ECIdentity.Shell.sumAt (chainWeight (C.frame hz₂) Y d M u) (B : ℤ) k₀ center H_sh ≠ 0`!
-/

namespace Sqrt12.OuterFieldBridge

open Finset BigOperators Polynomial
open ECSolve ECSolve.Primary ECSolve.Height ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT
open ECIdentity ECIdentity.Pullback ECIdentity.Sector ECIdentity.Rate ECIdentity.Telescope ECIdentity.Uniqueness
open SqrtTwelveRate
open Sqrt12.PTKit Sqrt12.ParamsPT Sqrt12.ArrayScanVM Sqrt12.ChartSeedLinear Sqrt12.CurveSetupPT
open Sqrt12.BranchPrepPT Sqrt12.EllipticNetSphere Sqrt12.SeriesOps
open Sqrt12.CurveNetBridge Sqrt12.CurveNetBridgePT Sqrt12.ExplicitDenom
open Sqrt12.NodeTypes Sqrt12.GroupLayout Sqrt12.TateSphereBridge Sqrt12.PadicLift
open Sqrt12.SphereRecovery Sqrt12.OuterParams Sqrt12.OuterBudgets Sqrt12.OuterPrepPT
open Sqrt12.OuterGroupPT Sqrt12.OuterNodeBuildPT

/-! ## Section 1: Presentation Modulus `fRemOfPres` & Ring Isomorphism `presEquiv` -/

section FieldIso

/-- Monic remainder list `fRem` of length `B.degree` with entries `< B.p` such that
`ctxPoly B.p (fRemOfPres B) = BinaryTwo.Synthetic.poly B.modulus.cs`! -/
def fRemOfPres (B : Presentation) : List ℕ :=
  (B.modulus.cs.take B.degree).map fun c => (-c).val

theorem fRemOfPres_length (B : Presentation) : (fRemOfPres B).length = B.degree := by
  simp [fRemOfPres, B.modulus.length]

theorem fRemOfPres_lt (B : Presentation) : ∀ x ∈ fRemOfPres B, x < B.p := by
  intro x hx
  simp only [fRemOfPres, List.mem_map] at hx
  obtain ⟨c, _, rfl⟩ := hx
  exact ZMod.val_lt (-c)

theorem fRemOfPres_lt_pow (B : Presentation) (e : ℕ) : ∀ x ∈ fRemOfPres B, x < B.p ^ (e + 1) :=
  fun x hx => (fRemOfPres_lt B x hx).trans_le (Nat.le_self_pow (by omega) B.p)

theorem rModP_fRemOfPres (B : Presentation) : rModP B.p (fRemOfPres B) = fRemOfPres B := by
  unfold rModP
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map]
  exact Nat.mod_eq_of_lt (fRemOfPres_lt B _ (List.getElem_mem h2))

private lemma listToPolyZMod_eq_evalPoly (M₀ : ℕ) (cs : List ℕ) :
    NodeTypes.listToPolyZMod M₀ cs = ArrayScanVM.evalPoly M₀ cs := by
  ext k
  rw [ArrayScanVM.coeff_evalPoly]
  unfold NodeTypes.listToPolyZMod
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k < cs.length
  · rw [dif_pos hk, Finset.sum_eq_single k]
    · simp [List.getElem?_eq_getElem hk]
    · intro b _ hne; simp [Polynomial.coeff_monomial, hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
  · rw [dif_neg hk, Finset.sum_eq_zero]
    intro b hb
    have hlt : b < cs.length := Finset.mem_range.mp hb
    have hne : b ≠ k := by omega
    simp [Polynomial.coeff_monomial, hne]

theorem fLiftPoly_eq_ctxPoly (M₀ : ℕ) (fRem : List ℕ) :
    NodeTypes.fLiftPoly M₀ fRem = ArrayScanVM.ctxPoly M₀ fRem := by
  unfold NodeTypes.fLiftPoly ArrayScanVM.ctxPoly
  rw [listToPolyZMod_eq_evalPoly]

theorem ctxPoly_fRemOfPres_eq (B : Presentation) :
    ArrayScanVM.ctxPoly B.p (fRemOfPres B) = BinaryTwo.Synthetic.poly B.modulus.cs := by
  have hlen : B.modulus.cs.length = B.degree + 1 := B.modulus.length
  have hdeg : (BinaryTwo.Synthetic.poly B.modulus.cs).natDegree = B.degree := B.modulus.degree
  have hmon : (BinaryTwo.Synthetic.poly B.modulus.cs).Monic := B.modulus.monic
  ext k
  rw [ArrayScanVM.ctxPoly, fRemOfPres_length, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    ArrayScanVM.coeff_evalPoly, BinaryTwo.Synthetic.coeff_poly]
  by_cases hk : k < B.degree
  · have hlt_len : k < (fRemOfPres B).length := by rw [fRemOfPres_length]; exact hk
    have hlt_cs : k < B.modulus.cs.length := by omega
    rw [if_neg (by omega), dif_pos hlt_len, zero_sub, List.getElem?_eq_getElem hlt_cs, Option.getD_some]
    simp only [fRemOfPres, List.getElem_map, List.getElem_take, ZMod.natCast_val, ZMod.cast_id', id_eq, neg_neg]
  · have hnot : ¬ (k < (fRemOfPres B).length) := by rw [fRemOfPres_length]; exact hk
    rw [dif_neg hnot, sub_zero]
    by_cases heq : k = B.degree
    · subst heq
      rw [if_pos rfl]
      have hlead := hmon.leadingCoeff
      rw [Polynomial.leadingCoeff, hdeg, BinaryTwo.Synthetic.coeff_poly] at hlead
      exact hlead.symm
    · rw [if_neg heq]
      rw [List.getElem?_eq_none (by omega), Option.getD_none]

instance fRemOfPres_irreducible (B : Presentation) :
    Fact (Irreducible (ArrayScanVM.ctxPoly B.p (fRemOfPres B))) :=
  ⟨by rw [ctxPoly_fRemOfPres_eq]; exact B.modulus.irreducible⟩

private noncomputable def adjoinRootCast {p : ℕ} {f₁ f₂ : (ZMod p)[X]} (h : f₁ = f₂) :
    AdjoinRoot f₁ ≃+* AdjoinRoot f₂ := by
  subst h; exact RingEquiv.refl _

/-- Canonical field isomorphism `B.K ≃+* AdjoinRoot (ctxPoly B.p (fRemOfPres B))`. -/
noncomputable def presEquiv (B : Presentation) :
    B.K ≃+* AdjoinRoot (ArrayScanVM.ctxPoly B.p (fRemOfPres B)) :=
  (BinaryCircle.VectorField.equivalence B.modulus.cs B.degree).toRingEquiv.trans
    (adjoinRootCast (ctxPoly_fRemOfPres_eq B).symm)

/-- Explicit `RingElem` representation (length `B.degree`, entries `< B.p`) of `x : B.K`. -/
def elemToRingElem (B : Presentation) (x : B.K) : RingElem :=
  List.ofFn fun i : Fin B.degree => (x.coeffs i).val

theorem elemToRingElem_length (B : Presentation) (x : B.K) :
    (elemToRingElem B x).length = B.degree := by
  simp [elemToRingElem]

theorem elemToRingElem_lt (B : Presentation) (x : B.K) :
    ∀ c ∈ elemToRingElem B x, c < B.p := by
  intro c hc
  simp only [elemToRingElem, List.mem_ofFn] at hc
  obtain ⟨i, rfl⟩ := hc
  exact ZMod.val_lt _

theorem elemToRingElem_lt_pow (B : Presentation) (e : ℕ) (x : B.K) :
    ∀ c ∈ elemToRingElem B x, c < B.p ^ (e + 1) :=
  fun c hc => (elemToRingElem_lt B x c hc).trans_le (Nat.le_self_pow (by omega) B.p)

private lemma evalPoly_elemToRingElem (B : Presentation) (x : B.K) :
    ArrayScanVM.evalPoly B.p (elemToRingElem B x) = BinaryCircle.VectorField.repr x := by
  ext k
  rw [ArrayScanVM.coeff_evalPoly, BinaryCircle.VectorField.repr_coeff]
  by_cases hk : k < B.degree
  · have hk' : k < (elemToRingElem B x).length := by rw [elemToRingElem_length]; exact hk
    rw [dif_pos hk', dif_pos hk]
    simp only [elemToRingElem, List.getElem_ofFn, ZMod.natCast_val, ZMod.cast_id', id_eq]
  · have hk' : ¬ (k < (elemToRingElem B x).length) := by rw [elemToRingElem_length]; exact hk
    rw [dif_neg hk', dif_neg hk]

theorem evalElem_elemToRingElem (B : Presentation) (x : B.K) :
    ArrayScanVM.evalElem (ArrayScanVM.ctxPoly B.p (fRemOfPres B)) (elemToRingElem B x) =
      presEquiv B x := by
  have heq : ArrayScanVM.ctxPoly B.p (fRemOfPres B) = BinaryTwo.Synthetic.poly B.modulus.cs :=
    ctxPoly_fRemOfPres_eq B
  have hrepr := evalPoly_elemToRingElem B x
  unfold ArrayScanVM.evalElem presEquiv
  rw [hrepr]
  change AdjoinRoot.mk (ArrayScanVM.ctxPoly B.p (fRemOfPres B)) (BinaryCircle.VectorField.repr x) =
    (adjoinRootCast heq.symm)
      (AdjoinRoot.mk (BinaryTwo.Synthetic.poly B.modulus.cs) (BinaryCircle.VectorField.repr x))
  generalize BinaryCircle.VectorField.repr x = Q
  generalize ArrayScanVM.ctxPoly B.p (fRemOfPres B) = f₁ at heq ⊢
  subst heq
  rfl

/-- `BinaryPT.P` computability of `fRemOfPres B`. -/
theorem P_fRemOfPres {I : Type} {X : I → Tree} {B : I → Presentation} (hB : P X B) :
    P X (fun i => fRemOfPres (B i)) := by
  have hcs := InputBits.modulus hB
  have hd := InputBits.degree hB
  have hp := InputBits.prime hB
  have htake : P X (fun i => (B i).modulus.cs.take (B i).degree) := hcs.take hd
  refine htake.map (f := fun _ c => (-c).val) fun {_ _ σ} hσ c _ hc => ?_
  have hc_val : P _ (fun j => (c j).val) := P.of_raw hc.raw
  have hp' := hp.pull hσ
  have hneg : P _ (fun j => if (c j).val = 0 then 0 else (B (σ j)).p - (c j).val) :=
    (hc_val.eq (P.const _ 0)).ite (P.const _ 0) (hp'.nsub hc_val)
  exact hneg.congr fun j => by
    haveI : NeZero (B (σ j)).p := ⟨(B (σ j)).prime_p.ne_zero⟩
    by_cases h0 : (c j).val = 0
    · rw [if_pos h0]
      have hc0 : c j = 0 := by apply ZMod.val_injective; simpa using h0
      simp [hc0]
    · rw [if_neg h0]
      have hne : c j ≠ 0 := fun h => h0 (by simp [h])
      dsimp only
      rw [ZMod.neg_val, if_neg hne]

/-- `BinaryPT.P` computability of `elemToRingElem B x`. -/
theorem P_elemToRingElem {I : Type} {X : I → Tree} {B : I → Presentation}
    {x : ∀ i, (B i).K} (hx : P X x) :
    P X (fun i => elemToRingElem (B i) (x i)) := by
  have hcoeffs : P X (fun i => List.ofFn (x i).coeffs) := P.of_raw hx.raw
  exact (hcoeffs.map (f := fun _ c => c.val) fun {_ _ _} _ _ _ hc => P.of_raw hc.raw).congr fun i => by
    unfold elemToRingElem; rw [List.map_ofFn]; rfl

end FieldIso

/-! ## Section 2: Ring-Equivalence Transport of `Frame`, `Pullback.Bases`, & `Family.Data` -/

section RingTransport

variable {K₁ K₂ : Type*} [Field K₁] [Field K₂]

/-- Transport an elliptic-net `Frame A K₁` along a field isomorphism `φ : K₁ ≃+* K₂`. -/
def mapFrame {A : Type*} [AddCommGroup A] (F : ECSolve.Frame A K₁) (φ : K₁ ≃+* K₂) :
    ECSolve.Frame A K₂ where
  W v := φ (F.W v)
  e := F.e
  a := φ F.a
  r := φ F.r
  s := φ F.s
  ha := by intro h; exact F.ha (φ.injective (h.trans (map_zero φ).symm))
  hs := by intro h; exact F.hs (φ.injective (h.trans (map_zero φ).symm))
  law u v w z := by
    have h := congrArg φ (F.law u v w z)
    simpa [map_add, map_sub, map_mul, map_zero] using h
  origin := by rw [F.origin, map_zero]
  odd v := by rw [F.odd, map_neg]
  one := by rw [F.one, map_one]
  two := by rw [F.two]
  three := by rw [F.three, map_mul, map_pow]
  four := by rw [F.four, map_mul, map_sub, map_mul, map_pow]

theorem mapFrame_X {A : Type*} [AddCommGroup A] (F : ECSolve.Frame A K₁) (φ : K₁ ≃+* K₂) (v : A) :
    (mapFrame F φ).X v = φ (F.X v) := by
  simp [ECSolve.Frame.X, mapFrame, map_neg, map_mul]

theorem mapFrame_Y {A : Type*} [AddCommGroup A] (F : ECSolve.Frame A K₁) (φ : K₁ ≃+* K₂) (v : A) :
    (mapFrame F φ).Y v = φ (F.Y v) := by
  simp [ECSolve.Frame.Y, mapFrame, map_mul, map_pow]

theorem mapFrame_mark {A : Type*} [AddCommGroup A] {F : ECSolve.Frame A K₁} (φ : K₁ ≃+* K₂)
    {d : A} {x y : K₁} (h : F.Mark d x y) :
    (mapFrame F φ).Mark d (φ x) (φ y) :=
  ⟨by change φ (F.W d) = 1; rw [h.1, map_one],
   by change φ (F.W (d + F.e)) = 1; rw [h.2.1, map_one],
   by rw [mapFrame_X, h.2.2.1],
   by rw [mapFrame_Y, h.2.2.2, map_mul]; rfl⟩

/-- Transport `Pullback.Bases` along a field isomorphism `φ : K₁ ≃+* K₂`. -/
def mapBases {ι D : Type*} [LinearOrder ι] [AddCommGroup D] {W : D → K₁} {t : ι → D}
    (b : Pullback.Bases W t) (φ : K₁ ≃+* K₂) :
    Pullback.Bases (fun v => φ (W v)) t where
  x i := Units.map φ.toMonoidHom (b.x i)
  y i j := Units.map φ.toMonoidHom (b.y i j)
  single i := by simp [b.single i]
  pair i j hij := by simp [b.pair i j hij]

theorem map_nodalX (φ : K₁ ≃+* K₂) (x : K₁) :
    ECIdentity.NodalDet.nodalX (φ x) = φ (ECIdentity.NodalDet.nodalX x) := by
  unfold ECIdentity.NodalDet.nodalX
  simp [map_div₀, map_sub, map_pow, map_one]

theorem map_seed (φ : K₁ ≃+* K₂) {x : K₁} (h : ECSolve.Chart.Seed x) :
    ECSolve.Chart.Seed (φ x) where
  live h0 := h.live (φ.injective (h0.trans (map_zero φ).symm))
  unit h0 := h.unit (φ.injective (by simpa [map_sub, map_one] using h0))
  second h0 := h.second (φ.injective (by simpa [map_add, map_one] using h0))
  third h0 := h.third (φ.injective (by simpa [map_add, map_pow, map_one] using h0))

theorem map_seeds {ι : Type*} (φ : K₁ ≃+* K₂) {z : ι → K₁} {o : ι} (h : ECSolve.Chart.Seeds z o) :
    ECSolve.Chart.Seeds (fun i => φ (z i)) o where
  anchor := map_seed φ h.anchor
  live i h0 := h.live i (φ.injective (h0.trans (map_zero φ).symm))
  unit i h0 := h.unit i (φ.injective (by simpa [map_sub, map_one] using h0))
  neg i h0 := h.neg i (φ.injective (by simpa [map_add, map_one] using h0))
  sep i j hij h0 := h.sep i j hij (φ.injective (by rw [← map_nodalX, ← map_nodalX]; exact h0))

/-- Transport `ECSolve.Family.Data ι K₁` along a field isomorphism `φ : K₁ ≃+* K₂`. -/
def mapFamily {ι : Type*} [LinearOrder ι] (T : ECSolve.Family.Data ι K₁) (φ : K₁ ≃+* K₂) :
    ECSolve.Family.Data ι K₂ where
  o := T.o
  F := mapFrame T.F φ
  x i := φ (T.x i)
  y i := φ (T.y i)
  z i := φ (T.z i)
  anchor := T.anchor
  x0 := by rw [T.x0, map_zero]
  mark hi := mapFrame_mark φ (T.mark hi)
  seeds := map_seeds φ T.seeds

theorem mapFamily_positions {ι : Type*} [LinearOrder ι] {T : ECSolve.Family.Data ι K₁}
    (φ : K₁ ≃+* K₂) (H : T.Positions) : (mapFamily T φ).Positions := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact H.distinct (φ.injective hij)
  · intro i j hij
    change φ (T.F.W (Uniqueness.axis i + Uniqueness.axis j)) = 1
    rw [H.pair i j hij, map_one]
  · intro v
    rcases H.escape v with h | h
    · exact Or.inl fun h0 => h (φ.injective (h0.trans (map_zero φ).symm))
    · exact Or.inr fun h0 => h (φ.injective (h0.trans (map_zero φ).symm))
  · intro v
    rcases H.escape₂ v with h | h
    · exact Or.inl fun h0 => h (φ.injective (h0.trans (map_zero φ).symm))
    · exact Or.inr fun h0 => h (φ.injective (h0.trans (map_zero φ).symm))

theorem map_stepSummand {s : ℕ} (F : ECSolve.Frame (Fin s → ℤ) K₁) (φ : K₁ ≃+* K₂)
    (Y d M : ℕ) (j : Fin (oddSteps Y d 0 M).length)
    (v_ord : ℕ → Fin s → ℤ) (v_top : Fin s → ℤ) (v_q : ℕ → Fin s → ℤ) (extS : K₁) :
    φ (stepSummand F Y d M j v_ord v_top v_q extS) =
      stepSummand (mapFrame F φ) Y d M j v_ord v_top v_q (φ extS) := by
  unfold stepSummand
  dsimp only
  simp only [map_mul, map_prod, map_pow]
  have hreg : ∀ b v, φ (ECIdentity.Division.regular F.curve F.W F.e 0 b v) =
      ECIdentity.Division.regular (mapFrame F φ).curve (mapFrame F φ).W (mapFrame F φ).e 0 b v := by
    intro b v
    have h := ECIdentity.Division.map_regular F.curve F.W F.e 0 b v φ.toRingHom
    have hmap : WeierstrassCurve.map F.curve φ.toRingHom = (mapFrame F φ).curve := by
      simp [ECSolve.Frame.curve, mapFrame, WeierstrassCurve.map]
    erw [hmap, map_zero] at h
    exact h
  simp only [hreg]
  rfl

theorem map_sphereExtScalar {s : ℕ} {W : (Fin 2 → ℤ) → K₁} {t : Fin s → Fin 2 → ℤ}
    (b_col : Pullback.Bases W t) (φ : K₁ ≃+* K₂)
    (Y d M : ℕ) (j : Fin (oddSteps Y d 0 M).length)
    (v_ord : ℕ → Fin s → ℤ) (v_top : Fin s → ℤ) (v_q : ℕ → Fin s → ℤ) :
    φ (sphereExtScalar b_col Y d M j v_ord v_top v_q) =
      sphereExtScalar (mapBases b_col φ) Y d M j v_ord v_top v_q := by
  have hJ : ∀ v : Fin s → ℤ, φ ((b_col.J v : K₁)) = ((mapBases b_col φ).J v : K₂) := by
    intro v
    have hunit : Units.map φ.toMonoidHom (b_col.J v) = (mapBases b_col φ).J v := by
      unfold Pullback.Bases.J Scales.mixed mapBases
      simp only [map_mul, map_prod, map_zpow]
    rw [← hunit]
    rfl
  unfold sphereExtScalar
  dsimp only
  simp only [map_mul, map_prod, map_pow, hJ]

end RingTransport

/-! ## Section 3: Linear-Seed Sphere Family & Master Query Recovery Theorem -/

section QueryRecovery

/-- Build the certified `Family.Data (Fin s) B_pres.K` using `sphereSeedsLinear` so BOTH
`T.Positions` AND `dtPoly C.a C.r C.s (T.z T.o) ≠ 0` (hence `coeff 1 t_S ≠ 0`) hold! -/
noncomputable def buildSphereFamilyLinear {B_pres : Presentation}
    (C : Chart.Input B_pres.K) {z₂ : Fin 2 → B_pres.K} (hz₂ : Chart.Seeds z₂ 0)
    (h : C.curve.Δ ≠ 0) (hl : Long C.P)
    (a d g B Y : ℕ) (hord : 12 * sphereCols a d g + 6 < addOrderOf C.P)
    (hq : 2 * sphereCols a d g + 12 ≤ B_pres.q) :
    Family.Data (Fin (sphereCols a d g)) B_pres.K :=
  let s := sphereCols a d g
  let o : Fin s := ⟨0, sphereCols_pos a d g⟩
  let sh := sphereShifts C a d g B Y
  let t_col := ECIdentity.Digits.shift (rawCol B Y (e1Cols a d g) d) o sh
  let sep := (sphereShifts_spec C hz₂ h hl a d g B Y hord).2.2
  let hker := (C.frame hz₂).kernel (C.regular hz₂ h) (C.spans hz₂) hl
  let b_col := Columns.bases (C.frame hz₂) (C.π hz₂ h hl) hker sep
  have hr : t_col o = (C.frame hz₂).e := by
    have h0 : sh o = 0 := (sphereShifts_spec C hz₂ h hl a d g B Y hord).1
    dsimp only [t_col, ECIdentity.Digits.shift]
    rw [h0, zero_smul, add_zero]
    simp only [o, rawCol, e1Cols_pos, ↓reduceIte, pow_zero, one_zsmul]
    exact (C.first_axis hz₂).symm
  { o := o
    F := Columns.frame (C.frame hz₂) b_col hr
    x := fun i => (C.frame hz₂).x (t_col i)
    y := fun i => (C.frame hz₂).y (t_col i)
    z := sphereSeedsLinear B_pres C.a C.r C.s s
    anchor := Columns.e_eq (C.frame hz₂) b_col hr
    x0 := by rw [hr]; exact Columns.anchor_x (C.frame hz₂)
    mark := fun hi => Columns.mark (C.frame hz₂) b_col hr hi
    seeds := (sphereSeedsLinear_ok B_pres C.a C.r C.s (sphereCols_pos a d g) hq).1 }

private lemma buildSphereFamilyLinear_F_eq {B_pres : Presentation}
    (C : Chart.Input B_pres.K) {z₂ : Fin 2 → B_pres.K} (hz₂ : Chart.Seeds z₂ 0)
    (h : C.curve.Δ ≠ 0) (hl : Long C.P)
    (a d g B Y : ℕ) (hord : 12 * sphereCols a d g + 6 < addOrderOf C.P)
    (hq : 2 * sphereCols a d g + 12 ≤ B_pres.q) :
    (buildSphereFamilyLinear C hz₂ h hl a d g B Y hord hq).F =
      (buildSphereFamily C hz₂ h hl a d g B Y hord (by omega)).F := rfl

theorem buildSphereFamilyLinear_positions {B_pres : Presentation}
    (C : Chart.Input B_pres.K) {z₂ : Fin 2 → B_pres.K} (hz₂ : Chart.Seeds z₂ 0)
    (h : C.curve.Δ ≠ 0) (hl : Long C.P)
    (a d g B Y : ℕ) (hord : 12 * sphereCols a d g + 6 < addOrderOf C.P)
    (hq : 2 * sphereCols a d g + 12 ≤ B_pres.q) :
    (buildSphereFamilyLinear C hz₂ h hl a d g B Y hord hq).Positions := by
  have h1 := buildSphereFamily_positions C hz₂ h hl a d g B Y hord (by omega)
  exact ⟨h1.1, h1.2, h1.3, h1.4⟩

theorem buildSphereFamilyLinear_t_coeff_one_ne_zero {B_pres : Presentation}
    (C : Chart.Input B_pres.K) {z₂ : Fin 2 → B_pres.K} (hz₂ : Chart.Seeds z₂ 0)
    (h : C.curve.Δ ≠ 0) (hl : Long C.P)
    (a d g B Y : ℕ) (hord : 12 * sphereCols a d g + 6 < addOrderOf C.P)
    (hq : 2 * sphereCols a d g + 12 ≤ B_pres.q)
    (ε : Fin (sphereCols a d g) → Bool) :
    let T := mapFamily (buildSphereFamilyLinear C hz₂ h hl a d g B Y hord hq) (presEquiv B_pres)
    PowerSeries.coeff 1 ((T.path ε).main (T.seed ε)).t ≠ 0 := by
  intro T
  have hdt0 := (sphereSeedsLinear_ok B_pres C.a C.r C.s (sphereCols_pos a d g) hq).2
  have ha : T.F.a = presEquiv B_pres C.a := rfl
  have hr_eq : T.F.r = presEquiv B_pres C.r := rfl
  have hs_eq : T.F.s = presEquiv B_pres C.s := rfl
  have hzo : T.branch ε T.o = presEquiv B_pres (sphereSeedsLinear B_pres C.a C.r C.s (sphereCols a d g) ⟨0, sphereCols_pos a d g⟩) := by
    rw [T.branch_anchor]; rfl
  have hdt : dtPoly T.F.a T.F.r T.F.s (T.branch ε T.o) ≠ 0 := by
    rw [ha, hr_eq, hs_eq, hzo]
    have hmap : dtPoly (presEquiv B_pres C.a) (presEquiv B_pres C.r) (presEquiv B_pres C.s)
        (presEquiv B_pres (sphereSeedsLinear B_pres C.a C.r C.s (sphereCols a d g) ⟨0, sphereCols_pos a d g⟩)) =
        presEquiv B_pres (dtPoly C.a C.r C.s (sphereSeedsLinear B_pres C.a C.r C.s (sphereCols a d g) ⟨0, sphereCols_pos a d g⟩)) := by
      unfold dtPoly
      simp [map_add, map_sub, map_mul, map_pow, map_ofNat]
    rw [hmap]
    intro h0
    exact hdt0 ((presEquiv B_pres).injective (h0.trans (map_zero _).symm))
  exact chart_t_coeff_one_ne_zero (T.path ε) (T.seed ε) T.F.a T.F.r T.F.s rfl rfl rfl hdt

/-! ### Helper Bundled Accessors for `BigInput` -/

theorem bigInput_hord (D : BigInput) :
    let n := ECIdentity.Rate.bits D.val.val.q
    let s := sphereCols (aComp n) (dComp n) (gComp n)
    12 * s + 6 < addOrderOf (bigChartInput D).P := by
  intro n s
  have hspec := outerQ0_spec D.val.property
  have hnone := smallOrderAndLog_none D.val.property D.property
  have hready := (hnone.2.1.route (Primary.projected D.val.val).2 (Primary.projected D.val.val).1.Q).ready
  have hCP : addOrderOf (bigChartInput D).P = addOrderOf (Primary.projected D.val.val).1.P :=
    hready.order
  rw [hCP]
  have hn1 : 1 < n := by have := hspec.2.1; omega
  have h12 : 12 * sphereCols (SqrtTwelveRate.a n) (SqrtTwelveRate.d n) (SqrtTwelveRate.g n) + 6 <
      addOrderOf (Primary.projected D.val.val).1.P := hnone.2.2.2.1
  dsimp only [s]
  rw [aComp_eq, dComp_eq hn1, gComp_eq hn1]
  exact h12

theorem bigInput_hq (D : BigInput) :
    let n := ECIdentity.Rate.bits D.val.val.q
    let s := sphereCols (aComp n) (dComp n) (gComp n)
    2 * s + 12 ≤ (Primary.projected D.val.val).1.presentation.q := by
  intro n s
  have hspec := outerQ0_spec D.val.property
  have hn1 : 1 < n := by have := hspec.2.1; omega
  have hqeq : (Primary.projected D.val.val).1.presentation.q = D.val.val.q :=
    Primary.oddInput_q D.val.val
  rw [hqeq]
  dsimp only [s]
  rw [aComp_eq, dComp_eq hn1, gComp_eq hn1]
  exact hspec.2.2.2.1

/-- Canonical transported `Family.Data` over `AdjoinRoot (ctxPoly p (fRemOfPres B_pres))` for `D : BigInput`. -/
noncomputable def bigSphereFamily (D : BigInput)
    {z₂ : Fin 2 → (Primary.projected D.val.val).1.K} (hz₂ : Chart.Seeds z₂ 0) :
    let V := (Primary.projected D.val.val).1
    let n := ECIdentity.Rate.bits D.val.val.q
    Family.Data (Fin (sphereCols (aComp n) (dComp n) (gComp n)))
      (AdjoinRoot (ArrayScanVM.ctxPoly V.presentation.p (fRemOfPres V.presentation))) :=
  let V := (Primary.projected D.val.val).1
  let M := (Primary.projected D.val.val).2
  let n := ECIdentity.Rate.bits D.val.val.q
  let hnone := smallOrderAndLog_none D.val.property D.property
  let hready := (hnone.2.1.route M V.Q).ready
  mapFamily (buildSphereFamilyLinear (bigChartInput D) hz₂ (hready.smooth V.smooth) hready.base_long
    (aComp n) (dComp n) (gComp n) (BComp n) (YComp n) (bigInput_hord D) (bigInput_hq D))
    (presEquiv V.presentation)

/-- Canonical transported column bases `b_col` over `AdjoinRoot (ctxPoly p (fRemOfPres B_pres))`. -/
noncomputable def bigSphereBases (D : BigInput)
    {z₂ : Fin 2 → (Primary.projected D.val.val).1.K} (hz₂ : Chart.Seeds z₂ 0) :
    let V := (Primary.projected D.val.val).1
    let n := ECIdentity.Rate.bits D.val.val.q
    let a := aComp n; let d := dComp n; let g := gComp n; let B := BComp n; let Y := YComp n
    let C := bigChartInput D
    let sh := sphereShifts C a d g B Y
    let o : Fin (sphereCols a d g) := ⟨0, sphereCols_pos a d g⟩
    Pullback.Bases (fun v => presEquiv V.presentation ((C.frame hz₂).W v))
      (ECIdentity.Digits.shift (rawCol B Y (e1Cols a d g) d) o sh) :=
  let V := (Primary.projected D.val.val).1
  let M := (Primary.projected D.val.val).2
  let n := ECIdentity.Rate.bits D.val.val.q
  let a := aComp n; let d := dComp n; let g := gComp n; let B := BComp n; let Y := YComp n
  let C := bigChartInput D
  let hnone := smallOrderAndLog_none D.val.property D.property
  let hready := (hnone.2.1.route M V.Q).ready
  let sep := (sphereShifts_spec C hz₂ (hready.smooth V.smooth) hready.base_long a d g B Y (bigInput_hord D)).2.2
  let hker := (C.frame hz₂).kernel (C.regular hz₂ (hready.smooth V.smooth)) (C.spans hz₂) hready.base_long
  mapBases (Columns.bases (C.frame hz₂) (C.π hz₂ (hready.smooth V.smooth) hready.base_long) hker sep)
    (presEquiv V.presentation)

private lemma fst_stepSummand {K : Type*} [Field K] {s : ℕ} (T : Family.Data (Fin s) K)
    (Y d M : ℕ) (j : Fin (oddSteps Y d 0 M).length)
    (v_ord : ℕ → Fin s → ℤ) (v_top : Fin s → ℤ) (v_q : ℕ → Fin s → ℤ) (extS : K) :
    (stepSummand T.frame Y d M j v_ord v_top v_q (T.vars.C extS)).1 =
      stepSummand T.F Y d M j v_ord v_top v_q extS := by
  let π₁ : Project.Ring (Fin s) K →+* K := RingHom.fst K ((Fin s → Bool) → PowerSeries K)
  change π₁ (stepSummand T.frame Y d M j v_ord v_top v_q (T.vars.C extS)) = _
  unfold stepSummand
  dsimp only
  simp only [map_mul, map_prod, map_pow]
  have hreg : ∀ b v, π₁ (ECIdentity.Division.regular T.frame.curve T.frame.W T.frame.e 0 b v) =
      ECIdentity.Division.regular T.F.curve T.F.W T.F.e 0 b v := fun b v => by
    have h := ECIdentity.Division.map_regular T.frame.curve T.frame.W T.frame.e 0 b v π₁
    have hmap : WeierstrassCurve.map T.frame.curve π₁ = T.F.curve := by
      simp [ECSolve.Frame.curve, WeierstrassCurve.map, π₁, Family.Data.frame, Family.mix]
    have hW : (⇑π₁ ∘ T.frame.W) = T.F.W := by funext w; rfl
    have he : T.frame.e = T.F.e := T.anchor.symm
    erw [hmap, hW, map_zero] at h
    exact h.trans (by rw [he])
  simp only [hreg]
  rfl

private lemma rep_finset_sum {L : Type*} [Field L] {K_deg : ℕ} {ι : Type*}
    (S : Finset ι) (f : ι → ECIdentity.Flatten.Jet L K_deg) :
    ECIdentity.Flatten.rep (∑ i ∈ S, f i) = ∑ i ∈ S, ECIdentity.Flatten.rep (f i) := by
  apply ECIdentity.Flatten.rep_unique
  · exact Polynomial.natDegree_sum_le_of_forall_le S _ fun i _ => ECIdentity.Flatten.rep_degree (f i)
  · change cut L K_deg (Polynomial.coeToPowerSeries.ringHom (∑ i ∈ S, ECIdentity.Flatten.rep (f i))) = _
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact ECIdentity.Flatten.cut_rep (f i)

private lemma jet_sum_recovery_iff {K₀ K : Type*} [Field K₀] [Field K] (φ : K₀ ≃+* K)
    {s K_deg e₀ J : ℕ} (T : Family.Data (Fin s) K)
    (D₀ : Project.Ring (Fin s) K) (hD0_ne : D₀.1 ≠ 0)
    (U_br : Fin s → Bool → ECIdentity.Flatten.Jet K K_deg)
    (I_br : Fin s → ECIdentity.Flatten.Jet K K_deg)
    (f_j : Fin J → Project.Ring (Fin s) K)
    (hRec_j : ∀ j : Fin J,
      (ECIdentity.Flatten.rep (∑ ε : Fin s → Bool,
        Project.jetWeight K_deg T.y₀ U_br I_br ε * (cut K K_deg ((D₀.2 ε) ^ e₀ * (f_j j).2 ε)))).eval 1 /
        (D₀.1 ^ e₀) = (f_j j).1)
    (g_ε : (Fin s → Bool) → ECIdentity.Flatten.Jet K K_deg)
    (hg_ε : ∀ ε : Fin s → Bool, g_ε ε = ∑ j : Fin J, cut K K_deg ((f_j j).2 ε))
    (target : K₀)
    (htarget : ∑ j : Fin J, (f_j j).1 = φ target) :
    (ECIdentity.Flatten.rep (∑ ε : Fin s → Bool,
      Project.jetWeight K_deg T.y₀ U_br I_br ε * (cut K K_deg ((D₀.2 ε) ^ e₀) * g_ε ε))).eval 1 ≠ 0 ↔
      target ≠ 0 := by
  have hjet_sum :
      (∑ ε : Fin s → Bool,
        Project.jetWeight K_deg T.y₀ U_br I_br ε * (cut K K_deg ((D₀.2 ε) ^ e₀) * g_ε ε)) =
      ∑ j : Fin J, ∑ ε : Fin s → Bool,
        Project.jetWeight K_deg T.y₀ U_br I_br ε * (cut K K_deg ((D₀.2 ε) ^ e₀ * (f_j j).2 ε)) := by
    have hstep : ∀ ε : Fin s → Bool,
        Project.jetWeight K_deg T.y₀ U_br I_br ε * (cut K K_deg ((D₀.2 ε) ^ e₀) * g_ε ε) =
        ∑ j : Fin J,
          Project.jetWeight K_deg T.y₀ U_br I_br ε * (cut K K_deg ((D₀.2 ε) ^ e₀ * (f_j j).2 ε)) := fun ε => by
      rw [hg_ε ε, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← map_mul (cut K K_deg)]
    rw [Finset.sum_congr rfl fun ε _ => hstep ε, Finset.sum_comm]
  have htotal :
      (ECIdentity.Flatten.rep (∑ ε : Fin s → Bool,
        Project.jetWeight K_deg T.y₀ U_br I_br ε * (cut K K_deg ((D₀.2 ε) ^ e₀) * g_ε ε))).eval 1 /
        (D₀.1 ^ e₀) = φ target := by
    rw [hjet_sum, rep_finset_sum, Polynomial.eval_finsetSum, Finset.sum_div]
    rw [Finset.sum_congr rfl fun j _ => hRec_j j, htarget]
  constructor
  · intro hne h0
    have hzero : (ECIdentity.Flatten.rep (∑ ε : Fin s → Bool,
        Project.jetWeight K_deg T.y₀ U_br I_br ε * (cut K K_deg ((D₀.2 ε) ^ e₀) * g_ε ε))).eval 1 /
        (D₀.1 ^ e₀) = 0 := by
      rw [htotal, h0, map_zero]
    exact hne ((div_eq_zero_iff.mp hzero).resolve_right (pow_ne_zero e₀ hD0_ne))
  · intro hne h0
    have hzero : φ target = 0 := by rw [← htotal, h0, zero_div]
    exact hne (φ.injective (hzero.trans (map_zero φ).symm))

private lemma outerKDeg_eq_cleared {n : ℕ} (hn : 1 < n) :
    (denomDegree (sphereCols (aComp n) (dComp n) (gComp n)) + 1) * outerE0 n = outerKDeg n := by
  have hB5 : 5 ≤ BComp n := by rw [BComp_eq hn]; exact B_ge_five hn
  have ha1 : 1 ≤ aComp n := by rw [aComp_eq]; exact a_ge_one hn
  have hd1 : 0 < dComp n := by
    have hcl_pos : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) hn
    change 0 < ceilSqrtDiv (12 * n) (Nat.clog 2 n)
    rw [ceilSqrtDiv_eq_natCeil hcl_pos]
    exact Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hg1 : 1 ≤ gComp n := by
    change 1 ≤ ceilDiv (aComp n) (dComp n)
    unfold ceilDiv; exact Nat.div_pos (by omega) hd1
  have hY5 : 5 ≤ YComp n := by
    change 5 ≤ (BComp n) ^ (gComp n)
    exact le_trans hB5 (Nat.le_self_pow (by omega) _)
  have hHC1 : 1 ≤ outerHC n := outerHC_ge_one n
  have hY2 : 25 ≤ (YComp n) ^ 2 := by nlinarith
  have he0_ge : (YComp n) ^ 2 + 1 ≤ outerE0 n := by
    unfold outerE0; dsimp only
    have h1 : 4 ≤ (outerHC n + 1) ^ 2 := by nlinarith
    have h2 : 32 * ((YComp n) ^ 2 - 1) ≤ 8 * (outerHC n + 1) ^ 2 * ((dComp n + 1) * ((YComp n) ^ 2 - 1)) := by
      calc 32 * ((YComp n) ^ 2 - 1)
          = 8 * 4 * (1 * ((YComp n) ^ 2 - 1)) := by ring
        _ ≤ 8 * (outerHC n + 1) ^ 2 * ((dComp n + 1) * ((YComp n) ^ 2 - 1)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 8 h1) (Nat.mul_le_mul_right _ (by omega))
    omega
  unfold outerKDeg; dsimp only
  rw [max_eq_right]
  exact le_trans he0_ge (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

private lemma recover_cast_K {K : Type*} [Field K] {s K₁ K₂ e₁ e₂ : ℕ}
    (hK : K₁ = K₂) (he : e₁ = e₂)
    (T : Family.Data (Fin s) K) (D₀ f : Project.Ring (Fin s) K)
    (h : ∀ (U : Fin s → Bool → ECIdentity.Flatten.Jet K K₁)
           (I : Fin s → ECIdentity.Flatten.Jet K K₁),
           (∀ i b, U i b = cut K K₁ (T.Y i b)) →
           (∀ i, (U i true - U i false) * I i = 1) →
           (ECIdentity.Flatten.rep (∑ ε : Fin s → Bool,
             Project.jetWeight K₁ T.y₀ U I ε * (cut K K₁ ((D₀.2 ε) ^ e₁ * f.2 ε)))).eval 1 / (D₀.1 ^ e₁) = f.1)
    (U : Fin s → Bool → ECIdentity.Flatten.Jet K K₂)
    (I : Fin s → ECIdentity.Flatten.Jet K K₂)
    (hU : ∀ i b, U i b = cut K K₂ (T.Y i b))
    (hI : ∀ i, (U i true - U i false) * I i = 1) :
    (ECIdentity.Flatten.rep (∑ ε : Fin s → Bool,
      Project.jetWeight K₂ T.y₀ U I ε * (cut K K₂ ((D₀.2 ε) ^ e₂ * f.2 ε)))).eval 1 / (D₀.1 ^ e₂) = f.1 := by
  subst hK; subst he
  exact h U I hU hI

private theorem outer_query_recovery_abstract
    {B_pres : Presentation}
    (C : Chart.Input B_pres.K) {z₂ : Fin 2 → B_pres.K} (hz₂ : Chart.Seeds z₂ 0)
    (hΔ : C.curve.Δ ≠ 0) (hlong : Long C.P)
    {K : Type*} [Field K] (φ : B_pres.K ≃+* K)
    (a d g B Y M K_deg e₀ H_W H_C : ℕ)
    (hB_pos : 0 < B) (hY_def : Y = B ^ g) (hY_gt1 : 1 < Y) (hY_odd : Odd Y)
    (hM_pos : 0 < M) (hM_odd : Odd M) (hM_lt : M < Y ^ d)
    (hord : 12 * sphereCols a d g + 6 < addOrderOf C.P)
    (hq : 2 * sphereCols a d g + 12 ≤ B_pres.q)
    (hHW : 1 ≤ H_W) (hHC : 1 ≤ H_C)
    (he0_eq : 8 * (H_C + 1) ^ 2 * ((d + 1) * (Y ^ 2 - 1)) + 8 * H_W ^ 2 * (4 * d + 1) = e₀)
    (hK_eq : (denomDegree (sphereCols a d g) + 1) *
      (8 * (H_C + 1) ^ 2 * ((d + 1) * (Y ^ 2 - 1)) + 8 * H_W ^ 2 * (4 * d + 1)) = K_deg)
    (isLog : Bool) (k₀ : ℕ) (center : ℤ) (H_sh : ℤ)
    (hk₀ : k₀ ≤ a) (hcenter : center.natAbs < B ^ (2 * a + 4))
    (hP_kill : M • (C.frame hz₂).base = 0)
    (hQ_kill : M • (C.frame hz₂).hom (C.regular hz₂ hΔ) (C.spans hz₂) hlong
      (if isLog then Chart.Input.second else 0) = 0)
    (hb_ord : ∀ x ∈ ECIdentity.Shell.shell k₀ H_sh, ∀ q i,
      (sphereOrdVec a d g B Y k₀ (sphereShifts C a d g B Y) center isLog (oddChainEndpoints Y d M q) 1 x i).natAbs ≤ H_W)
    (hb_top : ∀ j : Fin (oddSteps Y d 0 M).length, ∀ x ∈ ECIdentity.Shell.shell k₀ H_sh, ∀ i,
      ((sphereOrdVec a d g B Y k₀ (sphereShifts C a d g B Y) center isLog (oddChainEndpoints Y d M (j.val + 1)) 1 x +
        sphereOrdVec a d g B Y k₀ (sphereShifts C a d g B Y) center isLog (oddChainEndpoints Y d M j.val) 1 x) i).natAbs ≤ H_W)
    (hb_q : ∀ x ∈ ECIdentity.Shell.shell k₀ H_sh, ∀ r : Fin d, ∀ i,
      (sphereQuotVec a d g B k₀ (sphereShifts C a d g B Y) center isLog r x i).natAbs ≤ H_C) :
    let s := sphereCols a d g
    let T := mapFamily (buildSphereFamilyLinear C hz₂ hΔ hlong a d g B Y hord hq) φ
    let sh := sphereShifts C a d g B Y
    let sep := (sphereShifts_spec C hz₂ hΔ hlong a d g B Y hord).2.2
    let hker := (C.frame hz₂).kernel (C.regular hz₂ hΔ) (C.spans hz₂) hlong
    let b_col := mapBases (Columns.bases (C.frame hz₂) (C.π hz₂ hΔ hlong) hker sep) φ
    let D₀ := denomCommon (familyRingData T) T.o (List.finRange s) (sphereNz C a d g B Y)
    let U_br : Fin s → Bool → ECIdentity.Flatten.Jet K K_deg := fun i b => cut K K_deg (T.Y i b)
    ∀ (I_br : Fin s → ECIdentity.Flatten.Jet K K_deg),
      (∀ i, (U_br i true - U_br i false) * I_br i = 1) →
      ∀ (recSum : (Fin s → Bool) → K[X]),
        (∀ ε : Fin s → Bool,
          cut K K_deg (liftTrunc (seriesComp (polyToTrunc K_deg (recSum ε))
              (truncSeries K_deg ((T.path ε).main (T.seed ε)).t))) =
            ∑ j : Fin (oddSteps Y d 0 M).length,
              cut K K_deg
                (∑ x ∈ ECIdentity.Shell.shell k₀ H_sh,
                  let A_end := oddChainEndpoints Y d M
                  let v_ord (q : ℕ) := sphereOrdVec a d g B Y k₀ sh center isLog (A_end q) 1 x
                  let v_top := v_ord (j.val + 1) + v_ord j.val
                  let v_q (r : ℕ) := if hr : r < d then sphereQuotVec a d g B k₀ sh center isLog ⟨r, hr⟩ x else 0
                  let extS := sphereExtScalar b_col Y d M j v_ord v_top v_q
                  (stepSummand T.frame Y d M j v_ord v_top v_q (T.vars.C extS)).2 ε)) →
        let totalJet : ECIdentity.Flatten.Jet K K_deg :=
          ∑ ε : Fin s → Bool,
            Project.jetWeight K_deg T.y₀ U_br I_br ε *
              (cut K K_deg ((D₀.2 ε) ^ e₀) *
                cut K K_deg (liftTrunc (seriesComp (polyToTrunc K_deg (recSum ε))
                  (truncSeries K_deg ((T.path ε).main (T.seed ε)).t))))
        ((ECIdentity.Flatten.rep totalJet).eval 1 ≠ 0 ↔
          ECIdentity.Shell.sumAt (chainWeight (C.frame hz₂) Y d M (if isLog then Chart.Input.second else 0))
            (B : ℤ) k₀ center H_sh ≠ 0) := by
  intro s T sh sep hker b_col D₀ U_br I_br hI_br recSum hrecSum totalJet
  have hPos : T.Positions := mapFamily_positions φ
    (buildSphereFamilyLinear_positions C hz₂ hΔ hlong a d g B Y hord hq)
  let o : Fin s := ⟨0, sphereCols_pos a d g⟩
  let t_col := ECIdentity.Digits.shift (rawCol B Y (e1Cols a d g) d) o sh
  have hsh_spec := sphereShifts_spec C hz₂ hΔ hlong a d g B Y hord
  let b_col0 := Columns.bases (C.frame hz₂) (C.π hz₂ hΔ hlong) hker sep
  have hr : t_col o = (C.frame hz₂).e := by
    have hsh0 : sh o = 0 := hsh_spec.1
    dsimp only [t_col, ECIdentity.Digits.shift]
    rw [hsh0, zero_smul, add_zero]
    simp only [o, rawCol, e1Cols_pos, ↓reduceIte, pow_zero, one_zsmul]
    exact (C.first_axis hz₂).symm
  have hdest0 := CurveNetBridgePT.sphereChain_eq_dest (C.frame hz₂)
    (C.regular hz₂ hΔ) (C.spans hz₂) hlong (C.first_axis hz₂)
    hB_pos hY_def hY_gt1 hY_odd hM_odd hM_lt hP_kill isLog hQ_kill
    hk₀ center hcenter H_sh sh hsh_spec.1 b_col0
  have hnz_iff : ∀ v : Fin s → ℤ, sphereNz C a d g B Y v = true ↔ T.F.W v ≠ 0 := by
    intro v
    have hq_le : 2 * sphereCols a d g + 4 ≤ B_pres.q := by omega
    have h1 := BranchPrepPT.sphereNz_iff C hz₂ hΔ hlong a d g B Y hord hq_le v
    have hF_eq : T.F.W v = φ ((buildSphereFamily C hz₂ hΔ hlong a d g B Y hord hq_le).F.W v) := by
      change φ ((buildSphereFamilyLinear C hz₂ hΔ hlong a d g B Y hord hq).F.W v) = _
      rw [buildSphereFamilyLinear_F_eq]
    rw [hF_eq, h1]
    constructor
    · intro hne h0; exact hne (φ.injective (h0.trans (map_zero _).symm))
    · intro hne h0; exact hne (by rw [h0, map_zero])
  let f_j : Fin (oddSteps Y d 0 M).length → Project.Ring (Fin s) K := fun j =>
    ∑ x ∈ ECIdentity.Shell.shell k₀ H_sh,
      let A_end := oddChainEndpoints Y d M
      let v_ord (q : ℕ) := sphereOrdVec a d g B Y k₀ sh center isLog (A_end q) 1 x
      let v_top := v_ord (j.val + 1) + v_ord j.val
      let v_q (r : ℕ) := if hr : r < d then sphereQuotVec a d g B k₀ sh center isLog ⟨r, hr⟩ x else 0
      let extS := sphereExtScalar b_col Y d M j v_ord v_top v_q
      stepSummand T.frame Y d M j v_ord v_top v_q (T.vars.C extS)
  have hRec_j : ∀ j : Fin (oddSteps Y d 0 M).length,
      D₀.1 ≠ 0 ∧
      (ECIdentity.Flatten.rep (∑ ε : Fin s → Bool,
        Project.jetWeight K_deg T.y₀ U_br I_br ε * (cut K K_deg ((D₀.2 ε) ^ e₀ * (f_j j).2 ε)))).eval 1 / (D₀.1 ^ e₀) =
          (f_j j).1 := by
    intro j
    have hrec := CurveNetBridge.sphereStep_cleared_recover T hPos
      (List.finRange s) (List.nodup_finRange s) (fun i => List.mem_finRange i)
      (sphereNz C a d g B Y) hnz_iff Y d M hY_gt1 hY_odd j
      (ECIdentity.Shell.shell k₀ H_sh)
      (fun x q => sphereOrdVec a d g B Y k₀ sh center isLog (oddChainEndpoints Y d M q) 1 x)
      (fun x => sphereOrdVec a d g B Y k₀ sh center isLog (oddChainEndpoints Y d M (j.val + 1)) 1 x +
                sphereOrdVec a d g B Y k₀ sh center isLog (oddChainEndpoints Y d M j.val) 1 x)
      (fun x r => if hr : r < d then sphereQuotVec a d g B k₀ sh center isLog ⟨r, hr⟩ x else 0)
      (fun x => sphereExtScalar b_col Y d M j
        (fun q => sphereOrdVec a d g B Y k₀ sh center isLog (oddChainEndpoints Y d M q) 1 x)
        (sphereOrdVec a d g B Y k₀ sh center isLog (oddChainEndpoints Y d M (j.val + 1)) 1 x +
         sphereOrdVec a d g B Y k₀ sh center isLog (oddChainEndpoints Y d M j.val) 1 x)
        (fun r => if hr : r < d then sphereQuotVec a d g B k₀ sh center isLog ⟨r, hr⟩ x else 0))
      H_W H_C hHW hHC
      (fun x hx q i => hb_ord x hx q i)
      (fun x hx i => hb_top j x hx i)
      (fun x hx r i => by
        split_ifs with hrl
        · exact hb_q x hx ⟨r, hrl⟩ i
        · simp)
    refine ⟨hrec.1, ?_⟩
    exact recover_cast_K hK_eq he0_eq T D₀ (f_j j) hrec.2.2 U_br I_br (fun _ _ => rfl) hI_br
  have hD0_ne : D₀.1 ≠ 0 := by
    have hne_steps : 0 < (oddSteps Y d 0 M).length := by
      by_contra h0
      have hlen0 : (oddSteps Y d 0 M).length = 0 := by omega
      have hend := oddChainEndpoints_end hY_gt1 d M hM_lt
      unfold oddChainEndpoints at hend
      rw [hlen0] at hend
      simp at hend
      omega
    exact (hRec_j ⟨0, hne_steps⟩).1
  refine jet_sum_recovery_iff φ T D₀ hD0_ne U_br I_br f_j
    (fun j => (hRec_j j).2)
    (fun ε => cut K K_deg (liftTrunc (seriesComp (polyToTrunc K_deg (recSum ε))
      (truncSeries K_deg ((T.path ε).main (T.seed ε)).t))))
    (fun ε => by
      rw [hrecSum ε]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      dsimp only [f_j]
      rw [Prod.snd_sum, Finset.sum_apply])
    (ECIdentity.Shell.sumAt
      (chainWeight (C.frame hz₂) Y d M (if isLog then Chart.Input.second else 0))
      (B : ℤ) k₀ center H_sh)
    (by
      have hTF : T.F = mapFrame (Columns.frame (C.frame hz₂) b_col0 hr) φ := rfl
      have hbcol : b_col = mapBases b_col0 φ := rfl
      rw [hdest0, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [f_j]
      rw [Prod.fst_sum, map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [fst_stepSummand]; erw [map_stepSummand, map_sphereExtScalar, hTF, hbcol]
      rfl)

/-- **Master Single-Query Algebraic Recovery Theorem (`outer_query_recovery_eq`)**:
For any `D : BigInput` and any valid sphere query `(isLog, k₀, center, H_sh)` with `k₀ ≤ a`,
`center.natAbs < B^(2*a+4)`, `0 ≤ H_sh ≤ budget a B`:
summing the recovered polynomials `recSum ε` for each branch `ε : Fin s → Bool`, composing with
`t_S`, multiplying by `(D₀.2 ε) ^ e₀` and the branch weight `jetWeight ε`, summing over `ε`,
and testing whether `.rep.eval 1 ≠ 0` gives the **EXACT** Boolean `decide (sumAt (chainWeight ...) ≠ 0)`! -/
theorem outer_query_recovery_eq
    (D : BigInput)
    {z₂ : Fin 2 → (Primary.projected D.val.val).1.K} (hz₂ : Chart.Seeds z₂ 0)
    (isLog : Bool) (k₀ : ℕ) (center : ℤ) (H_sh : ℤ)
    (hk₀ : k₀ ≤ aComp (ECIdentity.Rate.bits D.val.val.q))
    (hcenter : center.natAbs < (BComp (ECIdentity.Rate.bits D.val.val.q)) ^ (2 * aComp (ECIdentity.Rate.bits D.val.val.q) + 4))
    (hH_nn : 0 ≤ H_sh) (hH_le : H_sh ≤ ECIdentity.Shell.budget (aComp (ECIdentity.Rate.bits D.val.val.q)) (BComp (ECIdentity.Rate.bits D.val.val.q) : ℤ)) :
    let V := (Primary.projected D.val.val).1
    let M := (Primary.projected D.val.val).2
    let n := ECIdentity.Rate.bits D.val.val.q
    let a := aComp n; let d := dComp n; let g := gComp n; let B := BComp n; let Y := YComp n
    let s := sphereCols a d g
    let K_deg := outerKDeg n
    let e₀ := outerE0 n
    let K := AdjoinRoot (ArrayScanVM.ctxPoly V.presentation.p (fRemOfPres V.presentation))
    let C := bigChartInput D
    let T := bigSphereFamily D hz₂
    let b_col := bigSphereBases D hz₂
    let D₀ := denomCommon (familyRingData T) T.o (List.finRange s) (sphereNz C a d g B Y)
    let U_br : Fin s → Bool → ECIdentity.Flatten.Jet K K_deg := fun i b => cut K K_deg (T.Y i b)
    ∀ (I_br : Fin s → ECIdentity.Flatten.Jet K K_deg),
      (∀ i, (U_br i true - U_br i false) * I_br i = 1) →
      ∀ (recSum : (Fin s → Bool) → K[X]),
        (∀ ε : Fin s → Bool,
          cut K K_deg (liftTrunc (seriesComp (polyToTrunc K_deg (recSum ε))
              (truncSeries K_deg ((T.path ε).main (T.seed ε)).t))) =
            ∑ j : Fin (oddSteps Y d 0 M).length,
              cut K K_deg
                (∑ x ∈ ECIdentity.Shell.shell k₀ H_sh,
                  let A_end := oddChainEndpoints Y d M
                  let v_ord (q : ℕ) := sphereOrdVec a d g B Y k₀ (sphereShifts C a d g B Y) center isLog (A_end q) 1 x
                  let v_top := v_ord (j.val + 1) + v_ord j.val
                  let v_q (r : ℕ) := if hr : r < d then sphereQuotVec a d g B k₀ (sphereShifts C a d g B Y) center isLog ⟨r, hr⟩ x else 0
                  let extS := sphereExtScalar b_col Y d M j v_ord v_top v_q
                  (stepSummand T.frame Y d M j v_ord v_top v_q (T.vars.C extS)).2 ε)) →
        let totalJet : ECIdentity.Flatten.Jet K K_deg :=
          ∑ ε : Fin s → Bool,
            Project.jetWeight K_deg T.y₀ U_br I_br ε *
              (cut K K_deg ((D₀.2 ε) ^ e₀) *
                cut K K_deg (liftTrunc (seriesComp (polyToTrunc K_deg (recSum ε))
                  (truncSeries K_deg ((T.path ε).main (T.seed ε)).t))))
        ((ECIdentity.Flatten.rep totalJet).eval 1 ≠ 0 ↔
          ECIdentity.Shell.sumAt (chainWeight (C.frame hz₂) Y d M (if isLog then Chart.Input.second else 0))
            (B : ℤ) k₀ center H_sh ≠ 0) := by
  let V := (Primary.projected D.val.val).1
  let M := (Primary.projected D.val.val).2
  let n := ECIdentity.Rate.bits D.val.val.q
  let a := aComp n; let d := dComp n; let g := gComp n; let B := BComp n; let Y := YComp n
  let C := bigChartInput D
  have hspec := outerQ0_spec D.val.property
  have hnone := smallOrderAndLog_none D.val.property D.property
  have hready := (hnone.2.1.route M V.Q).ready
  have hproj_ready := Primary.projected_ready D.val.val
  have hn900 : 900 ≤ n := hspec.2.1
  have hn4 : 4 ≤ n := by omega
  have hn1 : 1 < n := by omega
  have ha_eq : a = SqrtTwelveRate.a n := aComp_eq n
  have hd_eq : d = SqrtTwelveRate.d n := dComp_eq hn1
  have hg_eq : g = SqrtTwelveRate.g n := gComp_eq hn1
  have hB_eq : B = SqrtTwelveRate.B n := BComp_eq hn1
  have hY_eq : Y = SqrtTwelveRate.Y n := YComp_eq hn1
  have hB5 : 5 ≤ B := by rw [hB_eq]; exact B_ge_five hn1
  have hB_pos : 0 < B := by omega
  have hB_odd : Odd B := by rw [hB_eq]; exact B_odd hn1
  have hg_pos : 1 ≤ g := by
    have ha1 : 1 ≤ a := by rw [ha_eq]; exact a_ge_one hn1
    have hcl_pos : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) hn1
    have hd1 : 0 < d := by
      change 0 < ceilSqrtDiv (12 * n) (Nat.clog 2 n)
      rw [ceilSqrtDiv_eq_natCeil hcl_pos]
      exact Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    change 1 ≤ ceilDiv a d
    unfold ceilDiv
    exact Nat.div_pos (by omega) hd1
  have hY_def : Y = B ^ g := rfl
  have hY_gt1 : 1 < Y := by rw [hY_def]; exact one_lt_pow₀ (by omega) (by omega)
  have hY_odd : Odd Y := by rw [hY_def]; exact hB_odd.pow
  have hM_lt : M < Y ^ d := by
    have hM_le : M ≤ 2 * (D.val.val.q + 1) := Primary.oddModulus_le D.val.val
    have h2 : 2 * (D.val.val.q + 1) < Y ^ d := by rw [hY_eq, hd_eq]; exact hspec.2.2.2.2.2.2.1
    omega
  have hsh_spec := sphereShifts_spec C hz₂ (hready.smooth V.smooth) hready.base_long a d g B Y (bigInput_hord D)
  have hP_kill : M • (C.frame hz₂).base = 0 := by
    change M • hready.input.P = 0
    exact (hready.base_kill M).mpr hproj_ready.base
  have hQ_kill : M • (C.frame hz₂).hom (C.regular hz₂ (hready.smooth V.smooth)) (C.spans hz₂) hready.base_long
      (if isLog then Chart.Input.second else 0) = 0 := by
    cases isLog
    · simp
    · change M • C.π hz₂ (hready.smooth V.smooth) hready.base_long Chart.Input.second = 0
      rw [C.second_eq hz₂ (hready.smooth V.smooth) hready.base_long]
      exact (hready.mark_kill V.smooth M).mpr ((hnone.2.1.route M V.Q).kill hproj_ready.base)
  exact outer_query_recovery_abstract C hz₂ (hready.smooth V.smooth) hready.base_long
    (presEquiv V.presentation) a d g B Y M (outerKDeg n) (outerE0 n) (outerHW n) (outerHC n)
    hB_pos hY_def hY_gt1 hY_odd hproj_ready.positive hproj_ready.odd hM_lt
    (bigInput_hord D) (bigInput_hq D) (outerHW_ge_one n) (outerHC_ge_one n)
    rfl (outerKDeg_eq_cleared hn1)
    isLog k₀ center H_sh hk₀ hcenter hP_kill hQ_kill
    (fun x hx q i => (OuterParams.sphereVecs_bounded hn4 hk₀ H_sh hH_nn hH_le _ hsh_spec.2.1 center isLog
      (oddChainEndpoints Y d M q) 0 hx).1 i)
    (fun j x hx i => (OuterParams.sphereVecs_bounded hn4 hk₀ H_sh hH_nn hH_le _ hsh_spec.2.1 center isLog
      (oddChainEndpoints Y d M j.val) (oddChainEndpoints Y d M (j.val + 1)) hx).2.1 i)
    (fun x hx r i => (OuterParams.sphereVecs_bounded hn4 hk₀ H_sh hH_nn hH_le _ hsh_spec.2.1 center isLog
      0 0 hx).2.2 r i)

end QueryRecovery

end Sqrt12.OuterFieldBridge

#print axioms Sqrt12.OuterFieldBridge.ctxPoly_fRemOfPres_eq
#print axioms Sqrt12.OuterFieldBridge.evalElem_elemToRingElem
#print axioms Sqrt12.OuterFieldBridge.P_fRemOfPres
#print axioms Sqrt12.OuterFieldBridge.P_elemToRingElem
#print axioms Sqrt12.OuterFieldBridge.buildSphereFamilyLinear_positions
#print axioms Sqrt12.OuterFieldBridge.buildSphereFamilyLinear_t_coeff_one_ne_zero
#print axioms Sqrt12.OuterFieldBridge.outer_query_recovery_eq
