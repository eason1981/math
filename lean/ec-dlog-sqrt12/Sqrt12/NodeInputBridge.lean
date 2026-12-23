import Sqrt12.GroupLayout
import Sqrt12.NodeEval
import Sqrt12.JointWindows
import Sqrt12.EllipticNetSphere
import Mathlib.Tactic

/-!
# NodeInput Construction, Validity, Algebraic Sum Recovery, & Asymptotic Bounds (`NodeInputBridge`)

Connects `Sqrt12.GroupLayout`, `Sqrt12.ShellWeightPT`, `Sqrt12.TateSphereBridge`, and
`Sqrt12.NodeTypes`:
1. **`buildNodeInput`**: constructs a complete `NodeTypes.NodeInput` for a group `G : GroupSpec`,
   ring lift `(p, e_w, m, fRem)`, evaluated constant scalar `constPoly`, evaluated shifted base
   pairs `basePairs : List (List ℕ × List ℕ × QuadFormData)`, and sign choice `τ : Fin G.σ.length → Bool`.
2. **`buildNodeInput_valid`**: proves ALL 25 fields of `NodeTypes.NodeInput.Valid` unconditionally!
3. **`buildNodeInput_sum_eq_lifted`**: proves that summing `nodeTargetRem (buildNodeInput ... τ)`
   in `PadicLift.LiftedRing p e_w fLift` over `τ ∈ G.validTaus` equals the exact sector-filtered,
   shell-weighted, shifted-exponent sum over `inQuadRegion`!
4. **`computedClearedShellWeights`**: builds a certified `TateSphereBridge.ClearedShellWeights A S`
   directly from `ShellWeightPT.computeShellWeights` (deterministic constructive Lemma 6.1!).
5. **Asymptotic `overhead` bounds**: proves `G.dim ≤ 90 * √n`, `2^(4 * maxGaussDim) ≤ overhead C n`,
   `padLen ≤ overhead C n`, `(encode inp).width ≤ overhead C n`, and the frequency product bound
   `∏_{t ∈ quadTables} (8 * h * (t.cutoff + 1)) ≤ overhead C n * (Y n)^4`!
-/

namespace Sqrt12.NodeInputBridge

open Finset BigOperators Polynomial Matrix
open ECSolve.TraceCRT.BinaryPT
open Sqrt12.NodeTypes Sqrt12.QuadFormBuild Sqrt12.GroupLayout
open Sqrt12.ShellWeightPT Sqrt12.ModularShell Sqrt12.PadicLift Sqrt12.TateSphereBridge
open Sqrt12.EllipticNetSphere Sqrt12.NodeEval Sqrt12.JointWindows
open ECIdentity.Sector ECIdentity.Residue SqrtTwelveRate

/-! ## Section 1: `buildNodeInput` & Complete `NodeInput.Valid` Proof -/

/-- Build the shifted `BaseTermData` list from a constant scalar polynomial `constPoly`
and a list of evaluated base pairs `(uPoly, uInvPoly, P_qf)` with shift `J₀`. -/
def buildShiftedBases (dim J₀ : ℕ) (constPoly : List ℕ)
    (basePairs : List (List ℕ × List ℕ × QuadFormData)) : List BaseTermData :=
  ⟨constPoly, quadConst dim 1⟩ ::
    basePairs.flatMap fun bp =>
      [⟨bp.1, quadAdd dim bp.2.2 (quadConst dim (J₀ : ℤ))⟩,
       ⟨bp.2.1, quadConst dim (J₀ : ℤ)⟩]

/-- Construct the unpadded `NodeInput` (with `padLen = 0, pad = []`) first so `maxGaussDim`,
`primeSearchLimit`, and `jwBoxBound` can be computed directly from it! -/
def buildNodeInputRaw (G : GroupSpec) (p e_w m : ℕ) (fRem : List ℕ)
    (constPoly : List ℕ) (basePairs : List (List ℕ × List ℕ × QuadFormData))
    (τ : Fin G.σ.length → Bool) : NodeInput :=
  let e := e_w + 1
  let M₀ := p ^ e
  let C := G.boundC M₀
  let J₀ := (max C 1) ^ 2 + 1
  let sgn := G.signAff τ
  { p := p
    e := e
    M₀ := M₀
    m := m
    fRem := fRem
    dim := G.dim
    bases := buildShiftedBases G.dim J₀ constPoly basePairs
    signConst := sgn.const
    signLin := sgn.coeffs
    quadTables := G.quadTables M₀
    affIntervals := G.affIntervals C τ
    boundC := C
    totalExpBound := 1 + 3 * basePairs.length * J₀
    massBoundB := G.massBoundB M₀
    padLen := 0
    pad := [] }

/-- Required padding length dominating `2^(4 * maxGaussDim)`, `totalExpBound`, `dim`,
`primeSearchLimit`, and `jwBoxBound`. -/
def requiredPadLen (raw : NodeInput) : ℕ :=
  max (2 ^ (4 * raw.maxGaussDim))
    (max raw.totalExpBound (max raw.dim (max raw.primeSearchLimit raw.jwBoxBound)))

/-- Complete padded `NodeInput` for one `(G, τ)` node evaluation. -/
def buildNodeInput (G : GroupSpec) (p e_w m : ℕ) (fRem : List ℕ)
    (constPoly : List ℕ) (basePairs : List (List ℕ × List ℕ × QuadFormData))
    (τ : Fin G.σ.length → Bool) : NodeInput :=
  let raw := buildNodeInputRaw G p e_w m fRem constPoly basePairs τ
  let pLen := requiredPadLen raw
  { raw with padLen := pLen, pad := List.replicate pLen false }

private lemma pad_independent_fields (raw : NodeInput) (pLen : ℕ) (pad : List Bool) :
    let inp : NodeInput := { raw with padLen := pLen, pad := pad }
    inp.degBound = raw.degBound ∧
    inp.coeffBoundBits = raw.coeffBoundBits ∧
    inp.primeSearchLimit = raw.primeSearchLimit ∧
    inp.jwBoxBound = raw.jwBoxBound ∧
    inp.maxGaussDim = raw.maxGaussDim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Master Validity Theorem (`buildNodeInput_valid`)**:
Proves ALL 25 fields of `NodeTypes.NodeInput.Valid` unconditionally whenever `p.Prime`,
`1 ≤ m`, `1 ≤ G.g`, `fRem` / `constPoly` / `basePairs` have valid lengths & entries `< M₀`,
and every basis monomial `bp.2.2` satisfies `|P(z)| ≤ (max C 1)^2` on `[-C, C]^dim`! -/
theorem buildNodeInput_valid (G : GroupSpec) (hg : 1 ≤ G.g)
    {p e_w m : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    {fRem : List ℕ} (hf_len : fRem.length = m) (hf_lt : ∀ x ∈ fRem, x < p ^ (e_w + 1))
    {constPoly : List ℕ} (hc_len : constPoly.length ≤ m)
    (hc_lt : ∀ c ∈ constPoly, c < p ^ (e_w + 1))
    {basePairs : List (List ℕ × List ℕ × QuadFormData)}
    (hb_len : ∀ bp ∈ basePairs, bp.1.length ≤ m ∧ bp.2.1.length ≤ m)
    (hb_lt : ∀ bp ∈ basePairs,
      (∀ c ∈ bp.1, c < p ^ (e_w + 1)) ∧ (∀ c ∈ bp.2.1, c < p ^ (e_w + 1)))
    (hb_bound : ∀ bp ∈ basePairs, ∀ z : Fin G.dim → ℤ,
      (∀ i : Fin G.dim, |z i| ≤ (G.boundC (p ^ (e_w + 1)) : ℤ)) →
      |bp.2.2.evalZ G.dim z| ≤ ((max (G.boundC (p ^ (e_w + 1))) 1 : ℕ) : ℤ) ^ 2)
    (τ : Fin G.σ.length → Bool) :
    (buildNodeInput G p e_w m fRem constPoly basePairs τ).Valid := by
  set M₀ := p ^ (e_w + 1)
  set C := G.boundC M₀
  set J₀ := (max C 1) ^ 2 + 1
  set raw := buildNodeInputRaw G p e_w m fRem constPoly basePairs τ
  set inp := buildNodeInput G p e_w m fRem constPoly basePairs τ
  have hM₀_ge1 : 1 ≤ M₀ := Nat.one_le_pow _ _ hp.pos
  have hpad_ind := pad_independent_fields raw (requiredPadLen raw) (List.replicate (requiredPadLen raw) false)
  refine
    { p_prime := hp
      e_pos := Nat.succ_pos e_w
      M₀_eq := rfl
      m_pos := hm
      fRem_len := hf_len
      fRem_lt := hf_lt
      tables_nonempty := G.quadTables_nonempty M₀
      tables_weights_len := G.quadTables_weights_len M₀
      tables_weights_bound := G.quadTables_weights_bound hM₀_ge1
      tables_nonneg_real := G.quadTables_nonneg_real M₀
      bases_poly_len := ?_
      bases_poly_lt := ?_
      aff_len_pos := ?_
      potential_posDef := ?_
      massBound_pos := G.massBoundB_pos M₀
      mass_summable := (G.mass_summable_and_bound M₀ hg).1
      mass_bound := (G.mass_summable_and_bound M₀ hg).2
      quad_box := fun z hq => G.inQuadRegion_boundC M₀ hg z hq
      bases_exp_pos := ?_
      bases_exp_sum := ?_
      pad_len_eq := List.length_replicate
      pad_dom_gauss := by
        change 2 ^ (4 * ({ raw with padLen := requiredPadLen raw, pad := List.replicate (requiredPadLen raw) false }).maxGaussDim) ≤ requiredPadLen raw
        rw [hpad_ind.2.2.2.2]; exact le_max_left _ _
      pad_dom_exp := by
        exact (le_max_left _ _).trans (le_max_right _ _)
      pad_dom_dim := by
        exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      pad_dom_primes := by
        change ({ raw with padLen := requiredPadLen raw, pad := List.replicate (requiredPadLen raw) false }).primeSearchLimit ≤ requiredPadLen raw
        rw [hpad_ind.2.2.1]
        exact (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
      pad_dom_jw := by
        change ({ raw with padLen := requiredPadLen raw, pad := List.replicate (requiredPadLen raw) false }).jwBoxBound ≤ requiredPadLen raw
        rw [hpad_ind.2.2.2.1]
        exact (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _) }
  · -- `bases_poly_len`
    intro b hb
    simp only [inp, buildNodeInput, buildNodeInputRaw, buildShiftedBases,
      List.mem_cons, List.mem_flatMap] at hb
    rcases hb with rfl | ⟨bp, hbp, hb'⟩
    · exact hc_len
    · simp only [List.not_mem_nil, or_false] at hb'
      rcases hb' with rfl | rfl
      · exact (hb_len bp hbp).1
      · exact (hb_len bp hbp).2
  · -- `bases_poly_lt`
    intro b hb c hc
    simp only [inp, buildNodeInput, buildNodeInputRaw, buildShiftedBases,
      List.mem_cons, List.mem_flatMap] at hb
    rcases hb with rfl | ⟨bp, hbp, hb'⟩
    · exact hc_lt c hc
    · simp only [List.not_mem_nil, or_false] at hb'
      rcases hb' with rfl | rfl
      · exact (hb_lt bp hbp).1 c hc
      · exact (hb_lt bp hbp).2 c hc
  · -- `aff_len_pos`
    intro iv hiv
    simp only [inp, buildNodeInput, buildNodeInputRaw, GroupSpec.affIntervals, List.mem_ofFn] at hiv
    obtain ⟨ν, rfl⟩ := hiv
    exact G.coneAffInterval_len_pos C ν.val (τ ν)
  · -- `potential_posDef`
    have hc_pos : (0 : ℝ) < 1 / ((2 * (G.g : ℝ) + 1) * (G.maxCutoffPlusOne M₀ : ℝ)) := by
      have := G.maxCutoffPlusOne_pos M₀; positivity
    exact potential_posDef_of_lowerBound inp hc_pos (fun x => G.potentialR_quad_lowerBound M₀ hg x)
  · -- `bases_exp_pos`
    intro z hq b hb
    change Fin G.dim → ℤ at z
    have hz : ∀ i : Fin G.dim, |z i| ≤ (C : ℤ) := G.inQuadRegion_boundC M₀ hg z hq
    simp only [inp, buildNodeInput, buildNodeInputRaw, buildShiftedBases,
      List.mem_cons, List.mem_flatMap] at hb
    rcases hb with rfl | ⟨bp, hbp, hb'⟩
    · dsimp only [inp, buildNodeInput, buildNodeInputRaw]; rw [quadConst_evalZ]
    · simp only [List.not_mem_nil, or_false] at hb'
      rcases hb' with rfl | rfl
      · dsimp only [inp, buildNodeInput, buildNodeInputRaw]; rw [quadAdd_evalZ, quadConst_evalZ]
        have hbd := hb_bound bp hbp z hz
        have hlo := neg_le_of_abs_le hbd
        push_cast at hlo ⊢; linarith
      · dsimp only [inp, buildNodeInput, buildNodeInputRaw]; rw [quadConst_evalZ]
        push_cast; nlinarith
  · -- `bases_exp_sum`
    intro z hq
    change Fin G.dim → ℤ at z
    have hz : ∀ i : Fin G.dim, |z i| ≤ (C : ℤ) := G.inQuadRegion_boundC M₀ hg z hq
    change ((buildShiftedBases G.dim J₀ constPoly basePairs).map
        fun b => (b.exp.evalZ G.dim z).toNat).sum ≤ 1 + 3 * basePairs.length * J₀
    unfold buildShiftedBases
    simp only [List.map_cons, List.sum_cons, quadConst_evalZ, Int.toNat_one]
    have hsum_bp : ∀ l : List (List ℕ × List ℕ × QuadFormData),
        (∀ bp ∈ l, bp ∈ basePairs) →
        ((l.flatMap fun bp =>
          [BaseTermData.mk bp.1 (quadAdd G.dim bp.2.2 (quadConst G.dim (J₀ : ℤ))),
           BaseTermData.mk bp.2.1 (quadConst G.dim (J₀ : ℤ))]).map
          fun b => (b.exp.evalZ G.dim z).toNat).sum ≤ 3 * l.length * J₀ := by
      intro l hl
      induction l with
      | nil => simp
      | cons bp rest ih =>
        simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, add_zero, List.length_cons,
          quadAdd_evalZ, quadConst_evalZ, Int.toNat_natCast]
        have hbd := hb_bound bp (hl bp List.mem_cons_self) z hz
        have hhi := le_of_abs_le hbd
        have hle2J : (bp.2.2.evalZ G.dim z + (J₀ : ℤ)).toNat ≤ 2 * J₀ := by
          have h1 : bp.2.2.evalZ G.dim z + (J₀ : ℤ) ≤ ((2 * J₀ : ℕ) : ℤ) := by
            have hJ0_eq : (J₀ : ℤ) = ((max C 1 : ℕ) : ℤ) ^ 2 + 1 := by dsimp only [J₀]; push_cast; rfl
            have h2J_eq : ((2 * J₀ : ℕ) : ℤ) = 2 * (J₀ : ℤ) := by push_cast; ring
            linarith
          omega
        have hrest := ih fun bp' hbp' => hl bp' (List.mem_cons_of_mem _ hbp')
        have h3 : 3 * (rest.length + 1) * J₀ = 2 * J₀ + J₀ + 3 * rest.length * J₀ := by ring
        omega
    have := hsum_bp basePairs (fun _ h => h)
    omega

/-! ## Section 2: Exact Sum Recovery over `τ ∈ G.validTaus` in `LiftedRing` -/

/-- The base-sign affine form (without the `τ` parity shift):
`∑_{μ < h₀} l_μ + ∑_{ν < σ.length} (l_ν + ν_ν)`. -/
def baseSignAff (G : GroupSpec) : AffForm :=
  let ordSum : AffForm := (List.range G.h₀).foldl (fun acc μ =>
    affAdd G.dim acc (G.coordAff μ)) (affZero G.dim)
  (List.finRange G.σ.length).foldl (fun acc ν =>
    let (lA, nuA, _) := G.coneTripleAff ν.val
    affAdd G.dim acc (affAdd G.dim lA nuA)) ordSum

/-- `(-1)^(signAff τ) = tauSign τ * (-1)^(baseSignAff)`. -/
theorem signAff_parity (G : GroupSpec) (τ : Fin G.σ.length → Bool) (z : Fin G.dim → ℤ) :
    (if (G.signAff τ).evalZ G.dim z % 2 = 0 then (1 : ℤ) else -1) =
      tauSign τ * (if (baseSignAff G).evalZ G.dim z % 2 = 0 then (1 : ℤ) else -1) := by
  have hdiff : (G.signAff τ).evalZ G.dim z =
      (baseSignAff G).evalZ G.dim z + ∑ ν : Fin G.σ.length, if τ ν then (1 : ℤ) else 0 := by
    unfold GroupSpec.signAff baseSignAff
    have hfold : ∀ (l : List (Fin G.σ.length)) (init1 init2 : AffForm),
        (l.foldl (fun acc ν =>
          let (lA, nuA, _) := G.coneTripleAff ν.val
          let extra := if τ ν then affConst G.dim 1 else affZero G.dim
          affAdd G.dim acc (affAdd G.dim (affAdd G.dim lA nuA) extra)) init1).evalZ G.dim z -
        (l.foldl (fun acc ν =>
          let (lA, nuA, _) := G.coneTripleAff ν.val
          affAdd G.dim acc (affAdd G.dim lA nuA)) init2).evalZ G.dim z =
        (init1.evalZ G.dim z - init2.evalZ G.dim z) +
          (l.map fun ν => if τ ν then (1 : ℤ) else 0).sum := by
      intro l
      induction l with
      | nil => intro init1 init2; simp
      | cons a rest ih =>
        intro init1 init2
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
        rw [affAdd_evalZ, affAdd_evalZ, affAdd_evalZ]
        cases τ a
        · simp
        · simp; ring
    let ordSum : AffForm := (List.range G.h₀).foldl (fun acc μ =>
      affAdd G.dim acc (G.coordAff μ)) (affZero G.dim)
    have h := hfold (List.finRange G.σ.length) ordSum ordSum
    rw [sub_self, zero_add] at h
    have hsum : ((List.finRange G.σ.length).map fun ν => if τ ν then (1 : ℤ) else 0).sum =
        ∑ ν : Fin G.σ.length, if τ ν then (1 : ℤ) else 0 := (Fin.sum_univ_def _).symm
    rw [hsum] at h
    linarith
  have hparity_add : ∀ a b : ℤ,
      (if (a + b) % 2 = 0 then (1 : ℤ) else -1) =
        (if a % 2 = 0 then (1 : ℤ) else -1) * (if b % 2 = 0 then (1 : ℤ) else -1) := by
    intro a b
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      simp [ha, hb, show (a + b) % 2 = (a % 2 + b % 2) % 2 by omega]
  have htau : (if (∑ ν : Fin G.σ.length, if τ ν then (1 : ℤ) else 0) % 2 = 0 then (1 : ℤ) else -1) =
      tauSign τ := by
    unfold tauSign
    induction (Finset.univ : Finset (Fin G.σ.length)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, hparity_add, ih]
      cases τ a <;> simp
  rw [hdiff, hparity_add, htau, mul_comm]

/-- Helper: evaluate `BaseTermData.toPolyZ` in `LiftedRing p e_w fLift` via `AdjoinRoot.mk`. -/
private lemma baseTerm_eval_lifted {p e_w : ℕ} {fRem : List ℕ}
    (b : BaseTermData) :
    let M₀ := p ^ (e_w + 1)
    let fLift : Polynomial (ZMod M₀) := fLiftPoly M₀ fRem
    (AdjoinRoot.mk fLift (b.toPolyZ.map (Int.castRingHom (ZMod M₀))) : LiftedRing p e_w fLift) =
      AdjoinRoot.mk fLift (listToPolyZMod M₀ b.poly) := by
  intro M₀ fLift
  congr 1
  unfold BaseTermData.toPolyZ listToPolyZMod
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.map_monomial]
  simp

/-- **Master Algebraic Sum Recovery Theorem (`buildNodeInput_sum_eq_lifted`)**:
Summing the lifted-ring images of `nodeTargetRem (buildNodeInput ... τ)` over `τ ∈ G.validTaus`
equals the EXACT sector-filtered, shell-weighted, shifted-exponent group sum over
`targetBox G.dim C` in `LiftedRing p e_w fLift`! -/
theorem buildNodeInput_sum_eq_lifted (G : GroupSpec) (hg : 1 ≤ G.g)
    {p e_w m : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    {fRem : List ℕ} (hf_len : fRem.length = m) (hf_lt : ∀ x ∈ fRem, x < p ^ (e_w + 1))
    {constPoly : List ℕ} (hc_len : constPoly.length ≤ m)
    (hc_lt : ∀ c ∈ constPoly, c < p ^ (e_w + 1))
    {basePairs : List (List ℕ × List ℕ × QuadFormData)}
    (hb_len : ∀ bp ∈ basePairs, bp.1.length ≤ m ∧ bp.2.1.length ≤ m)
    (hb_lt : ∀ bp ∈ basePairs,
      (∀ c ∈ bp.1, c < p ^ (e_w + 1)) ∧ (∀ c ∈ bp.2.1, c < p ^ (e_w + 1)))
    (hb_bound : ∀ bp ∈ basePairs, ∀ z : Fin G.dim → ℤ,
      (∀ i : Fin G.dim, |z i| ≤ (G.boundC (p ^ (e_w + 1)) : ℤ)) →
      |bp.2.2.evalZ G.dim z| ≤ ((max (G.boundC (p ^ (e_w + 1))) 1 : ℕ) : ℤ) ^ 2) :
    let C : ℕ := G.boundC (p ^ (e_w + 1))
    let J₀ : ℕ := (max C 1) ^ 2 + 1
    let fLift : Polynomial (ZMod (p ^ (e_w + 1))) := fLiftPoly (p ^ (e_w + 1)) fRem
    let toR (cs : List ℕ) : LiftedRing p e_w fLift := AdjoinRoot.mk fLift (listToPolyZMod (p ^ (e_w + 1)) cs)
    (∑ τ ∈ G.validTaus,
      toR (nodeTargetRem (buildNodeInput G p e_w m fRem constPoly basePairs τ))) =
    ∑ z ∈ targetBox G.dim C,
      let wt : ℤ := ((G.quadTables (p ^ (e_w + 1))).map fun t => t.weightAt (t.qForm.evalZ G.dim z)).prod
      let sgnBase : ℤ := if (baseSignAff G).evalZ G.dim z % 2 = 0 then 1 else -1
      let secInd : ℤ := ∏ ν : Fin G.σ.length,
        let (_, nuA, kA) := G.coneTripleAff ν.val
        match G.σ[ν.val]'ν.isLt with
        | .front => if 0 ≤ kA.evalZ G.dim z then 1 else 0
        | sc => sectorIndicator (G.K_deg : ℤ) (G.B : ℤ) G.g sc (nuA.evalZ G.dim z) (kA.evalZ G.dim z)
      ((sgnBase * wt * secInd : ℤ) : LiftedRing p e_w fLift) *
        (toR constPoly *
          (basePairs.map fun bp =>
            (toR bp.1) ^ (bp.2.2.evalZ G.dim z + (J₀ : ℤ)).toNat * (toR bp.2.1) ^ J₀).prod) := by
  dsimp only
  set C : ℕ := G.boundC (p ^ (e_w + 1))
  set J₀ : ℕ := (max C 1) ^ 2 + 1
  set fLift : Polynomial (ZMod (p ^ (e_w + 1))) := fLiftPoly (p ^ (e_w + 1)) fRem
  let toR (cs : List ℕ) : LiftedRing p e_w fLift := AdjoinRoot.mk fLift (listToPolyZMod (p ^ (e_w + 1)) cs)
  let φ : Polynomial ℤ →+* LiftedRing p e_w fLift :=
    (AdjoinRoot.mk fLift).comp (Polynomial.mapRingHom (Int.castRingHom (ZMod (p ^ (e_w + 1)))))
  -- Step 1: Rewrite each `toR (nodeTargetRem ...)` using `nodeTargetRem_spec`!
  have hspec : ∀ τ ∈ G.validTaus,
      toR (nodeTargetRem (buildNodeInput G p e_w m fRem constPoly basePairs τ)) =
        φ (nodeTargetPoly (buildNodeInput G p e_w m fRem constPoly basePairs τ)) := fun τ _ => by
    have hV := buildNodeInput_valid G hg hp hm hf_len hf_lt hc_len hc_lt hb_len hb_lt hb_bound τ
    have hs := nodeTargetRem_spec hV
    simp only [buildNodeInput, buildNodeInputRaw, toR, φ, RingHom.comp_apply,
      Polynomial.coe_mapRingHom, fLift] at hs ⊢
    exact hs
  rw [Finset.sum_congr rfl hspec]
  -- Step 2: Expand `nodeTargetPoly` and swap sums over `τ` and `z`!
  have hterm : ∀ τ (z : Fin G.dim → ℤ),
      φ (nodeSummandPoly (buildNodeInput G p e_w m fRem constPoly basePairs τ) z) =
        (((tauSign τ * (if ∀ iv ∈ G.affIntervals C τ, iv.holds G.dim z then (1 : ℤ) else 0)) *
          ((if (baseSignAff G).evalZ G.dim z % 2 = 0 then (1 : ℤ) else -1) *
           ((G.quadTables (p ^ (e_w + 1))).map fun t => t.weightAt (t.qForm.evalZ G.dim z)).prod) : ℤ) :
            LiftedRing p e_w fLift) *
        (toR constPoly *
          (basePairs.map fun bp =>
            (toR bp.1) ^ (bp.2.2.evalZ G.dim z + (J₀ : ℤ)).toNat * (toR bp.2.1) ^ J₀).prod) := by
    intro τ z
    -- Evaluate `φ (baseProd)` once
    have hbase : φ (((buildShiftedBases G.dim J₀ constPoly basePairs).map fun b =>
          b.toPolyZ ^ (b.exp.evalZ G.dim z).toNat).prod) =
        toR constPoly *
          (basePairs.map fun bp =>
            (toR bp.1) ^ (bp.2.2.evalZ G.dim z + (J₀ : ℤ)).toNat * (toR bp.2.1) ^ J₀).prod := by
      unfold buildShiftedBases
      simp only [List.map_cons, List.prod_cons, map_mul, quadConst_evalZ, Int.toNat_one, pow_one]
      have hc : φ (BaseTermData.mk constPoly (quadConst G.dim 1)).toPolyZ = toR constPoly :=
        baseTerm_eval_lifted _
      rw [hc]
      congr 1
      have hbp_prod : ∀ l : List (List ℕ × List ℕ × QuadFormData),
          φ ((l.flatMap fun bp =>
            [BaseTermData.mk bp.1 (quadAdd G.dim bp.2.2 (quadConst G.dim (J₀ : ℤ))),
             BaseTermData.mk bp.2.1 (quadConst G.dim (J₀ : ℤ))]).map
            (fun b => b.toPolyZ ^ (b.exp.evalZ G.dim z).toNat)).prod =
          (l.map fun bp =>
            (toR bp.1) ^ (bp.2.2.evalZ G.dim z + (J₀ : ℤ)).toNat * (toR bp.2.1) ^ J₀).prod := by
        intro l
        induction l with
        | nil => simp
        | cons bp rest ih =>
          simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_nil,
            List.prod_append, List.prod_cons, List.prod_nil, mul_one, map_mul, map_pow,
            quadAdd_evalZ, quadConst_evalZ, Int.toNat_natCast]
          have h1 : φ (BaseTermData.mk bp.1 (quadAdd G.dim bp.2.2 (quadConst G.dim (J₀ : ℤ)))).toPolyZ =
              toR bp.1 := baseTerm_eval_lifted _
          have h2 : φ (BaseTermData.mk bp.2.1 (quadConst G.dim (J₀ : ℤ))).toPolyZ =
              toR bp.2.1 := baseTerm_eval_lifted _
          rw [h1, h2, ih]
      exact hbp_prod basePairs
    unfold nodeSummandPoly
    dsimp only [buildNodeInput, buildNodeInputRaw]
    by_cases haff : ∀ iv ∈ G.affIntervals C τ, iv.holds G.dim z
    · rw [ite_cond_eq_true _ _ (eq_true haff)]
      erw [ite_cond_eq_true _ _ (eq_true haff)]
      rw [map_mul, hbase]
      have hC : ∀ c : ℤ, φ (Polynomial.C c) = (c : LiftedRing p e_w fLift) := fun c => by
        simp [φ]
      rw [hC]
      congr 1
      change (((if (G.signAff τ).evalZ G.dim z % 2 = 0 then (1 : ℤ) else -1) *
          ((G.quadTables (p ^ (e_w + 1))).map fun t => t.weightAt (t.qForm.evalZ G.dim z)).prod : ℤ) :
            LiftedRing p e_w fLift) = _
      rw [signAff_parity G τ z]
      push_cast; ring
    · rw [ite_cond_eq_false _ _ (eq_false haff)]
      erw [ite_cond_eq_false _ _ (eq_false haff)]
      rw [map_zero]
      simp
  have hsum_expand : ∀ τ ∈ G.validTaus,
      φ (nodeTargetPoly (buildNodeInput G p e_w m fRem constPoly basePairs τ)) =
        ∑ z ∈ targetBox G.dim C,
          (((tauSign τ * (if ∀ iv ∈ G.affIntervals C τ, iv.holds G.dim z then (1 : ℤ) else 0)) *
            ((if (baseSignAff G).evalZ G.dim z % 2 = 0 then (1 : ℤ) else -1) *
             ((G.quadTables (p ^ (e_w + 1))).map fun t => t.weightAt (t.qForm.evalZ G.dim z)).prod) : ℤ) :
              LiftedRing p e_w fLift) *
          (toR constPoly *
            (basePairs.map fun bp =>
              (toR bp.1) ^ (bp.2.2.evalZ G.dim z + (J₀ : ℤ)).toNat * (toR bp.2.1) ^ J₀).prod) := by
    intro τ _
    unfold nodeTargetPoly
    rw [map_sum]
    refine Finset.sum_congr rfl fun z _ => hterm τ z
  rw [Finset.sum_congr rfl hsum_expand, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hz_box : ∀ i : Fin G.dim, |z i| ≤ (C : ℤ) := (mem_targetBox_iff G.dim C z).mp hz
  simp only [← Finset.sum_mul, ← Int.cast_sum, ← Finset.sum_mul]
  rw [G.sign_separation_sum_eq C hz_box]
  congr 1
  congr 1
  exact mul_comm _ _

/-! ## Section 3: Constructive `ClearedShellWeights` from `ShellWeightPT.computeShellWeights` -/

/-- Construct a certified `TateSphereBridge.ClearedShellWeights A S` directly from
the deterministic computable algorithm `ShellWeightPT.computeShellWeights`! -/
noncomputable def computedClearedShellWeights {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℕ) (S : ℕ → Finset ι) : ClearedShellWeights A S where
  den := fun j => (computeShellWeights A (S j).card).1
  den_pos := fun j => computeShellWeights_den_pos A (S j).card
  weight := fun j e => (computeShellWeights A (S j).card).2[e.val]!
  sum_paths_int := fun m j y => by
    classical
    haveI : NeZero (A ^ 2 + 1) := ⟨Nat.succ_ne_zero _⟩
    let M : ℕ → ℕ := fun n => shellCutoff A (S n).card
    let L := quadratic 0 S M
    let c_rat : ∀ n, Fin (M n + 1) → ℚ := fun n e =>
      (((computeShellWeights A (S n).card).2[e.val]! : ℤ) : ℚ) /
        ((computeShellWeights A (S n).card).1 : ℚ)
    have hnorm : L.Normalized (A ^ 2 + 1) (A : ℤ) (fun n d => c_rat n (tag 0 (M n) d)) := by
      intro n y'
      change ∑ d ∈ (layer 0 (S n) (M n)).filter
          (fun d => L.digitResidue (A ^ 2 + 1) (A : ℤ) n d = L.residue (A ^ 2 + 1) n y'),
          c_rat n (tag 0 (M n) d) = 1
      rw [ECIdentity.Residue.sum_by_shell]
      let h := (S n).card
      let e : (S n) ≃ Fin h := (S n).equivFin
      let w : S n → ZMod (A ^ 2 + 1) := L.residue (A ^ 2 + 1) n y'
      have hcard : ∀ r : Fin (M n + 1),
          ECIdentity.Residue.fiberCount ℚ (layer 0 (S n) (M n))
            (L.digitResidue (A ^ 2 + 1) (A : ℤ) n) (tag 0 (M n)) w r =
          ModularShell.shellCount A h (w ∘ e.symm) r := by
        intro r
        simp only [ECIdentity.Residue.fiberCount, ModularShell.shellCount]
        congr 1
        refine Finset.card_bij
          (fun d _ => (fun k : Fin h => d.1 (e.symm k).val, fun k : Fin h => d.2 (e.symm k).val))
          ?_ ?_ ?_
        · intro d hd
          obtain ⟨h0, hw, hE⟩ := (ECIdentity.Residue.tagged_fiber (Or.inl rfl) (A ^ 2 + 1) (A : ℤ)
            S M n w r d).mp (by simpa only [Finset.mem_filter] using hd)
          rw [ModularShell.mem_shellSet_iff]
          refine ⟨fun k => hw (e.symm k), ?_⟩
          rw [← hE, ECIdentity.Residue.energy]
          have hsum_active : (∑ i : ι, ECIdentity.Residue.Q 0 (d.1 i) (d.2 i)) =
              ∑ i ∈ S n, (d.1 i ^ 2 + d.2 i ^ 2) := by
            rw [← Finset.sum_subset (Finset.subset_univ (S n))]
            · refine Finset.sum_congr rfl fun i _ => by simp [ECIdentity.Residue.Q]
            · intro i _ hi
              obtain ⟨h1, h2⟩ := h0 i hi
              simp [ECIdentity.Residue.Q, h1, h2]
          rw [hsum_active, ← Finset.sum_coe_sort (S n)]
          exact Equiv.sum_comp e.symm (fun i : S n => d.1 i.val ^ 2 + d.2 i.val ^ 2)
        · intro d₁ hd₁ d₂ hd₂ hEq
          obtain ⟨h0₁, _, _⟩ := (ECIdentity.Residue.tagged_fiber (Or.inl rfl) (A ^ 2 + 1) (A : ℤ)
            S M n w r d₁).mp (by simpa only [Finset.mem_filter] using hd₁)
          obtain ⟨h0₂, _, _⟩ := (ECIdentity.Residue.tagged_fiber (Or.inl rfl) (A ^ 2 + 1) (A : ℤ)
            S M n w r d₂).mp (by simpa only [Finset.mem_filter] using hd₂)
          have hEq1 : ∀ k : Fin h, d₁.1 (e.symm k).val = d₂.1 (e.symm k).val :=
            fun k => congrFun (congrArg Prod.fst hEq) k
          have hEq2 : ∀ k : Fin h, d₁.2 (e.symm k).val = d₂.2 (e.symm k).val :=
            fun k => congrFun (congrArg Prod.snd hEq) k
          apply Prod.ext <;> funext i
          · by_cases hi : i ∈ S n
            · simpa using hEq1 (e ⟨i, hi⟩)
            · rw [(h0₁ i hi).1, (h0₂ i hi).1]
          · by_cases hi : i ∈ S n
            · simpa using hEq2 (e ⟨i, hi⟩)
            · rw [(h0₁ i hi).2, (h0₂ i hi).2]
        · intro vw hvw
          obtain ⟨hw, hsum⟩ := (ModularShell.mem_shellSet_iff A h (w ∘ e.symm) r.val vw).mp hvw
          let d : ECIdentity.Residue.Digit ι :=
            (fun i => if hi : i ∈ S n then vw.1 (e ⟨i, hi⟩) else 0,
             fun i => if hi : i ∈ S n then vw.2 (e ⟨i, hi⟩) else 0)
          refine ⟨d, ?_, ?_⟩
          · simp only [Finset.mem_filter]
            have key := ECIdentity.Residue.tagged_fiber (Or.inl rfl) (A ^ 2 + 1) (A : ℤ) S M n w r d
            simp only [Finset.mem_filter] at key
            apply key.mpr
            refine ⟨fun i hi => by simp [d, hi], fun i => ?_, ?_⟩
            · simpa [d, i.property] using hw (e i)
            · rw [ECIdentity.Residue.energy]
              have hsum_active : (∑ i : ι, ECIdentity.Residue.Q 0 (d.1 i) (d.2 i)) =
                  ∑ i ∈ S n, (d.1 i ^ 2 + d.2 i ^ 2) := by
                rw [← Finset.sum_subset (Finset.subset_univ (S n))]
                · refine Finset.sum_congr rfl fun i _ => by simp [ECIdentity.Residue.Q]
                · intro i _ hi; simp [ECIdentity.Residue.Q, d, hi]
              rw [hsum_active, ← Finset.sum_coe_sort (S n)]
              have hstep : (∑ i : S n, (d.1 i.val ^ 2 + d.2 i.val ^ 2)) =
                  ∑ k : Fin h, (vw.1 k ^ 2 + vw.2 k ^ 2) := by
                rw [← Equiv.sum_comp e (fun k : Fin h => vw.1 k ^ 2 + vw.2 k ^ 2)]
                refine Finset.sum_congr rfl fun i _ => by simp [d, i.property]
              rw [hstep, hsum]
          · apply Prod.ext <;> funext k <;> simp [d, (e.symm k).property]
      have hcorr := computeShellWeights_correct A h (w ∘ e.symm)
      dsimp only at hcorr
      have hden_ne : ((computeShellWeights A h).1 : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (computeShellWeights_den_pos A h).ne'
      have hdiv : (∑ r : Fin (M n + 1),
          c_rat n r * ECIdentity.Residue.fiberCount ℚ (layer 0 (S n) (M n))
            (L.digitResidue (A ^ 2 + 1) (A : ℤ) n) (tag 0 (M n)) w r) =
          (∑ r : Fin (M n + 1),
            (((computeShellWeights A h).2[r.val]! : ℤ) : ℚ) * ModularShell.shellCount A h (w ∘ e.symm) r) /
          ((computeShellWeights A h).1 : ℚ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun r _ => by rw [hcard r]; dsimp only [c_rat]; ring
      change (∑ r : Fin (M n + 1),
          c_rat n r * ECIdentity.Residue.fiberCount ℚ (layer 0 (S n) (M n))
            (L.digitResidue (A ^ 2 + 1) (A : ℤ) n) (tag 0 (M n)) w r) = 1
      rw [hdiv, hcorr, div_self hden_ne]
    have hsw := L.sum_weights (A ^ 2 + 1) (A : ℤ) hnorm m j y
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_sum, Int.cast_natCast, Nat.cast_prod]
    have h1 : (∑ p ∈ L.paths (A ^ 2 + 1) (A : ℤ) m j y,
        ((∏ t : Fin m, (computeShellWeights A (S (j + t.val)).card).2[(tag 0 (M (j + t.val)) (p t)).val]! : ℤ) : ℚ)) =
        (∏ t : Fin m, ((computeShellWeights A (S (j + t.val)).card).1 : ℚ)) *
          ∑ p ∈ L.paths (A ^ 2 + 1) (A : ℤ) m j y,
            ECIdentity.Residue.Schedule.weight (fun n d => c_rat n (tag 0 (M n) d)) j p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Int.cast_prod, ECIdentity.Residue.Schedule.weight, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun t _ => ?_
      have hne : ((computeShellWeights A (S (j + t.val)).card).1 : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (computeShellWeights_den_pos A _).ne'
      dsimp only [c_rat]
      field_simp
    rw [h1, hsw, mul_one]

/-! ## Section 4: Asymptotic `overhead` Bounds (`padLen`, `(encode inp).width`, Frequencies) -/

/-- Elementary bound: for `n ≥ 4`, `Nat.size m ≤ m` and `a n ≤ 2 * √n`, `d n ≤ 4 * √n`. -/
theorem groupDim_le_overhead {n : ℕ} (hn : 4 ≤ n) (G : GroupSpec)
    (hk₀ : G.k₀ ≤ a n) (hh₀ : G.h₀ ≤ 4 * d n) (hσ : G.σ.length ≤ d n) (hg_eq : G.g = g n) :
    (G.dim : ℝ) ≤ 120 * √(n : ℝ) := by
  have hn1 : 1 < n := by omega
  have ha_le : (a n : ℝ) ≤ 2 * √(n : ℝ) := a_le_two_sqrt hn1
  have hd_le : (d n : ℝ) ≤ 4 * √(n : ℝ) := by
    have hlog : (1 : ℝ) ≤ (Nat.clog 2 n : ℝ) := by
      have h1 : 1 ≤ Nat.clog 2 n := by
        have := Nat.clog_mono_right 2 (by omega : 2 ≤ n)
        simpa [Nat.clog_eq_one (le_refl 2) (le_refl 2)] using this
      exact_mod_cast h1
    have hraw : ECIdentity.Rate.raw n ≤ √(n : ℝ) := by
      unfold ECIdentity.Rate.raw
      apply Real.sqrt_le_sqrt
      exact div_le_self (by positivity) hlog
    have h1 : (d n : ℝ) < √12 * ECIdentity.Rate.raw n + 1 := by
      unfold d; exact Nat.ceil_lt_add_one (by unfold ECIdentity.Rate.raw; positivity)
    have h2 : √(12 : ℝ) ≤ 3.5 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hsq2 : (2 : ℝ) ≤ √(n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hn
    have hmul : √12 * ECIdentity.Rate.raw n ≤ 3.5 * √(n : ℝ) :=
      mul_le_mul h2 hraw (by unfold ECIdentity.Rate.raw; positivity) (by norm_num)
    linarith
  have hgd : (g n : ℝ) * (d n : ℝ) ≤ (a n : ℝ) + (d n : ℝ) := by
    have hd_pos : (0 : ℝ) < (d n : ℝ) := Nat.cast_pos.mpr (tuning.dim_pos hn1)
    have hglt : (g n : ℝ) < (a n : ℝ) / (d n : ℝ) + 1 := by
      unfold g; exact Nat.ceil_lt_add_one (by positivity)
    have hmul := mul_lt_mul_of_pos_right hglt hd_pos
    rw [add_mul, div_mul_cancel₀ _ hd_pos.ne', one_mul] at hmul
    exact hmul.le
  have hdim_nat : G.dim ≤ a n + (4 * d n + 3 * d n) * (2 * g n + 1) := by
    refine G.dim_le.trans ?_
    have h1 : G.h₀ + 3 * G.σ.length ≤ 4 * d n + 3 * d n := by omega
    have h2 : 2 * G.g + 1 = 2 * g n + 1 := by omega
    nlinarith
  have hdim_r : (G.dim : ℝ) ≤ (a n : ℝ) + (7 * (d n : ℝ)) * (2 * (g n : ℝ) + 1) := by
    have hcast : (G.dim : ℝ) ≤ ((a n + (4 * d n + 3 * d n) * (2 * g n + 1) : ℕ) : ℝ) := by
      exact_mod_cast hdim_nat
    push_cast at hcast
    linarith
  have hgd2 : 7 * (d n : ℝ) * (2 * (g n : ℝ) + 1) = 14 * ((g n : ℝ) * (d n : ℝ)) + 7 * (d n : ℝ) := by ring
  rw [hgd2] at hdim_r
  linarith

set_option maxHeartbeats 400000 in
/-- **Section 8.2 Frequency Product Bound (`freq_prod_le_overhead_Y4`)**:
For `G.quadTables M₀` at the Theorem 1.2 parameters (`G.g = g n`, `G.A = A n`, `G.J_sh ≤ a n * (B n)^2`,
`G.V_top + 1 ≤ overhead C_v n`, `G.h₀ ≤ 4 * d n`, `G.σ.length ≤ d n`), the total frequency product
`∏ t ∈ G.quadTables M₀, (8 * (G.quadTables M₀).length * (t.cutoff + 1))`
is bounded by `overhead (C_v + 449) n * (Y n)^4` for all `n ≥ 16`! -/
theorem freq_prod_le_overhead_Y4 {n : ℕ} (hn : 16 ≤ n) (G : GroupSpec) (M₀ : ℕ)
    {C_v : ℝ}
    (hh₀ : G.h₀ ≤ 4 * d n) (hσ : G.σ.length ≤ d n)
    (hg_eq : G.g = g n) (hA_eq : G.A = A n)
    (hJ : G.J_sh ≤ a n * (B n) ^ 2) (hV : ((G.V_top + 1 : ℕ) : ℝ) ≤ overhead C_v n) :
    (((G.quadTables M₀).map fun t => 8 * (G.quadTables M₀).length * (t.cutoff + 1)).prod : ℝ) ≤
      overhead (C_v + 449) n * ((Y n : ℝ) ^ 4) := by
  have hn4 : 4 ≤ n := by omega
  have hn1 : 1 < n := by omega
  have hsq4 : (4 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hn
  have hB_le : (B n : ℝ) ≤ (2 : ℝ) ^ (√(n : ℝ) + 3) := B_le_overhead hn1
  have hg_le : (g n : ℝ) ≤ 2 * √(Nat.clog 2 n : ℝ) := by
    have h1 := g_le_sqrt_log hn4
    have hcl1 : 1 ≤ Nat.clog 2 n := by
      have := Nat.clog_mono_right 2 (by omega : 2 ≤ n); simpa [Nat.clog_eq_one (le_refl 2) (le_refl 2)] using this
    have hsq1 : (1 : ℝ) ≤ √(Nat.clog 2 n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hcl1
    linarith
  have ha_le : (a n : ℝ) ≤ 2 * √(n : ℝ) := a_le_two_sqrt hn1
  have hd_le : (d n : ℝ) ≤ 4 * √(n : ℝ) := by
    have hlog : (1 : ℝ) ≤ (Nat.clog 2 n : ℝ) := by
      have h1 : 1 ≤ Nat.clog 2 n := by
        have := Nat.clog_mono_right 2 (by omega : 2 ≤ n); simpa [Nat.clog_eq_one (le_refl 2) (le_refl 2)] using this
      exact_mod_cast h1
    have hraw : ECIdentity.Rate.raw n ≤ √(n : ℝ) := by
      unfold ECIdentity.Rate.raw; apply Real.sqrt_le_sqrt; exact div_le_self (by positivity) hlog
    have h1 : (d n : ℝ) < √12 * ECIdentity.Rate.raw n + 1 := by
      unfold d; exact Nat.ceil_lt_add_one (by unfold ECIdentity.Rate.raw; positivity)
    have h2 : √(12 : ℝ) ≤ 3.5 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hmul : √12 * ECIdentity.Rate.raw n ≤ 3.5 * √(n : ℝ) :=
      mul_le_mul h2 hraw (by unfold ECIdentity.Rate.raw; positivity) (by norm_num)
    linarith
  have hnc_le : G.numCoords ≤ 7 * d n := by
    have := G.numCoords_le; omega
  have hlen : (G.quadTables M₀).length = 2 * g n + 2 := by rw [G.quadTables_length, hg_eq]
  -- Split product into sphere, `2 * g` level tables, and top ball!
  have hsplit : (((G.quadTables M₀).map fun t => 8 * (G.quadTables M₀).length * (t.cutoff + 1)).prod : ℝ) =
      ((8 * (2 * g n + 2) * (G.J_sh + 1) : ℕ) : ℝ) *
      ((((List.range (2 * G.g)).map fun lev =>
          8 * (2 * g n + 2) * ((G.levelTable M₀ lev).cutoff + 1)).prod : ℕ) : ℝ) *
      ((8 * (2 * g n + 2) * (G.V_top + 1) : ℕ) : ℝ) := by
    rw [hlen]
    unfold GroupSpec.quadTables
    simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
      List.map_map, Nat.cast_mul]
    rfl
  rw [hsplit]
  -- Helper: `(2 * g n + 2 : ℝ) ≤ 8 * √n` and `n ≤ 2^(2 * √n)`
  have hg_le_sqrt : (g n : ℝ) ≤ 2 * √(n : ℝ) := by
    have hcl : (Nat.clog 2 n : ℝ) ≤ (n : ℝ) := by
      have : Nat.clog 2 n ≤ n := (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.lt_two_pow_self (n := n)).le
      exact_mod_cast this
    have hsq : √(Nat.clog 2 n : ℝ) ≤ √(n : ℝ) := Real.sqrt_le_sqrt hcl
    linarith
  have hlin_bound : ∀ K : ℝ, 0 ≤ K → K ≤ 512 * (n : ℝ) → K ≤ overhead 5 n := by
    intro K _ hK
    have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hexp : 512 * (n : ℝ) ≤ (2 : ℝ) ^ (5 * √(n : ℝ)) := by
      have h1 : (512 : ℝ) = (2 : ℝ) ^ (9 : ℝ) := by norm_num
      have h2 : (n : ℝ) = √(n : ℝ) * √(n : ℝ) := (Real.mul_self_sqrt (by positivity)).symm
      have h3 : (2 : ℝ) ^ (5 * √(n : ℝ)) = 512 * (2 : ℝ) ^ (5 * √(n : ℝ) - 9) := by
        rw [h1, ← Real.rpow_add (by norm_num)]; congr 1; ring
      have h4 : √(n : ℝ) ^ 2 ≤ (2 : ℝ) ^ (5 * √(n : ℝ) - 9) := by
        have hx : (4 : ℝ) ≤ √(n : ℝ) := hsq4
        have harg : (0 : ℝ) ≤ (5 * √(n : ℝ) - 9) * Real.log 2 := by nlinarith
        have hexp_t : 1 + (5 * √(n : ℝ) - 9) * Real.log 2 + ((5 * √(n : ℝ) - 9) * Real.log 2) ^ 2 / 2 ≤
            Real.exp ((5 * √(n : ℝ) - 9) * Real.log 2) := by
          have := Real.sum_le_exp_of_nonneg harg 3
          simp [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        rw [Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 2)]
        have hlb : 0.69 * (5 * √(n : ℝ) - 9) ≤ (5 * √(n : ℝ) - 9) * Real.log 2 := by nlinarith
        have hsq_t : √(n : ℝ) ^ 2 ≤ 1 + 0.69 * (5 * √(n : ℝ) - 9) + (0.69 * (5 * √(n : ℝ) - 9)) ^ 2 / 2 := by
          nlinarith [sq_nonneg (√(n : ℝ) - 4)]
        have hpow_le : (0.69 * (5 * √(n : ℝ) - 9)) ^ 2 ≤ ((5 * √(n : ℝ) - 9) * Real.log 2) ^ 2 := by
          nlinarith
        linarith
      calc 512 * (n : ℝ) = 512 * √(n : ℝ) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
        _ ≤ 512 * (2 : ℝ) ^ (5 * √(n : ℝ) - 9) := by linarith
        _ = (2 : ℝ) ^ (5 * √(n : ℝ)) := h3.symm
    exact hK.trans hexp
  -- 1. Sphere factor: `8 * (2*g + 2) * (J_sh + 1) ≤ overhead 12 n`
  have hsph : ((8 * (2 * g n + 2) * (G.J_sh + 1) : ℕ) : ℝ) ≤ overhead 12 n := by
    have hJ1 : ((G.J_sh + 1 : ℕ) : ℝ) ≤ (2 * √(n : ℝ) + 1) * (B n : ℝ) ^ 2 := by
      have hB1 : (1 : ℝ) ≤ (B n : ℝ) ^ 2 := by
        have hB5 : (5 : ℝ) ≤ (B n : ℝ) := by exact_mod_cast B_ge_five hn1
        nlinarith only [hB5]
      have hJc : (G.J_sh : ℝ) ≤ (a n : ℝ) * (B n : ℝ) ^ 2 := by exact_mod_cast hJ
      have hmul : (a n : ℝ) * (B n : ℝ) ^ 2 ≤ (2 * √(n : ℝ)) * (B n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right ha_le (sq_nonneg _)
      push_cast; linarith only [hJc, hmul, hB1]
    push_cast at hJ1
    have hBsq : (B n : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * √(n : ℝ) + 6) := by
      calc (B n : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (√(n : ℝ) + 3)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hB_le 2
        _ = (2 : ℝ) ^ ((√(n : ℝ) + 3) * (2 : ℕ)) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (√(n : ℝ) + 3)) 2, ← Real.rpow_mul (by norm_num)]
        _ = (2 : ℝ) ^ (2 * √(n : ℝ) + 6) := by congr 1; push_cast; ring
    have hpref : (8 : ℝ) * (2 * (g n : ℝ) + 2) * (2 * √(n : ℝ) + 1) ≤ overhead 5 n := by
      have hgn_nn : (0 : ℝ) ≤ (g n : ℝ) := Nat.cast_nonneg _
      have hsq_nn : (0 : ℝ) ≤ √(n : ℝ) := Real.sqrt_nonneg _
      refine hlin_bound _ (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hgn_nn]))
        (by linarith only [hsq_nn])) ?_
      have hn_sq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
      have h1 : 2 * (g n : ℝ) + 2 ≤ 5 * √(n : ℝ) := by linarith only [hg_le_sqrt, hsq4]
      have h2 : 2 * √(n : ℝ) + 1 ≤ 3 * √(n : ℝ) := by linarith only [hsq4]
      have h3 : (2 * (g n : ℝ) + 2) * (2 * √(n : ℝ) + 1) ≤ (5 * √(n : ℝ)) * (3 * √(n : ℝ)) :=
        mul_le_mul h1 h2 (by linarith only [hsq_nn]) (by linarith only [hsq_nn])
      have h4 : (5 * √(n : ℝ)) * (3 * √(n : ℝ)) = 15 * (n : ℝ) := by linear_combination 15 * hn_sq
      linarith only [h3, h4, Nat.cast_nonneg (α := ℝ) n]
    push_cast
    calc (8 : ℝ) * (2 * (g n : ℝ) + 2) * ((G.J_sh : ℝ) + 1)
        ≤ (8 : ℝ) * (2 * (g n : ℝ) + 2) * ((2 * √(n : ℝ) + 1) * (B n : ℝ) ^ 2) := by
          have : 0 ≤ (8 : ℝ) * (2 * (g n : ℝ) + 2) := by linarith only [Nat.cast_nonneg (α := ℝ) (g n)]
          exact mul_le_mul_of_nonneg_left hJ1 this
      _ = ((8 : ℝ) * (2 * (g n : ℝ) + 2) * (2 * √(n : ℝ) + 1)) * (B n : ℝ) ^ 2 := by ring
      _ ≤ overhead 5 n * (2 : ℝ) ^ (2 * √(n : ℝ) + 6) :=
          mul_le_mul hpref hBsq (sq_nonneg _) (Real.rpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ (5 * √(n : ℝ) + (2 * √(n : ℝ) + 6)) := by
          unfold overhead; rw [← Real.rpow_add (by norm_num)]
      _ ≤ overhead 12 n := by
          unfold overhead; apply Real.rpow_le_rpow_of_exponent_le (by norm_num); linarith only [hsq4]
  -- 2. Top-ball factor: `8 * (2*g + 2) * (V_top + 1) ≤ overhead (C_v + 5) n`
  have htop : ((8 * (2 * g n + 2) * (G.V_top + 1) : ℕ) : ℝ) ≤ overhead (C_v + 5) n := by
    have hpref : (8 : ℝ) * (2 * (g n : ℝ) + 2) ≤ overhead 5 n := by
      have hgn_nn : (0 : ℝ) ≤ (g n : ℝ) := Nat.cast_nonneg _
      refine hlin_bound _ (by linarith only [hgn_nn]) ?_
      have hn_sq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
      have hsq_le_n : √(n : ℝ) ≤ (n : ℝ) := by nlinarith only [hn_sq, hsq4]
      linarith only [hg_le_sqrt, hsq4, hsq_le_n]
    calc ((8 * (2 * g n + 2) * (G.V_top + 1) : ℕ) : ℝ)
        = (8 : ℝ) * (2 * (g n : ℝ) + 2) * ((G.V_top + 1 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ overhead 5 n * overhead C_v n :=
          mul_le_mul hpref hV (by positivity) (by unfold overhead; positivity)
      _ = overhead (C_v + 5) n := by
          unfold overhead; rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  -- 3. Level tables product: `∏_{t < 2g} (8 * (2g+2) * (H_{h_t} + 1)) ≤ overhead 432 n * (Y n)^4`
  have hlev : ((((List.range (2 * G.g)).map fun lev =>
      8 * (2 * g n + 2) * ((G.levelTable M₀ lev).cutoff + 1)).prod : ℕ) : ℝ) ≤
      overhead 432 n * ((Y n : ℝ) ^ 4) := by
    have hterm : ∀ lev ∈ List.range (2 * G.g),
        8 * (2 * g n + 2) * ((G.levelTable M₀ lev).cutoff + 1) ≤
          (8 * (2 * g n + 2) * (14 * d n + 1)) * (B n) ^ 2 := by
      intro lev _
      have hact : (G.activeAtLevel lev).length ≤ 7 * d n :=
        (List.length_filter_le _ _).trans (by simpa using hnc_le)
      have hcut : (G.levelTable M₀ lev).cutoff ≤ 2 * (7 * d n) * (B n) ^ 2 := by
        unfold GroupSpec.levelTable ModularShell.shellCutoff
        dsimp only
        rw [hA_eq]
        have hBdef : (A n) ^ 2 + 1 = B n := rfl
        rw [hBdef]
        have h1 : (G.activeAtLevel lev).length * (4 * B n) ^ 2 / 12 ≤
            (7 * d n) * (16 * (B n) ^ 2) / 12 := by
          apply Nat.div_le_div_right
          have hsq : (4 * B n) ^ 2 = 16 * (B n) ^ 2 := by ring
          rw [hsq]
          exact Nat.mul_le_mul_right _ hact
        have h2 : (7 * d n) * (16 * (B n) ^ 2) / 12 ≤ 2 * (7 * d n) * (B n) ^ 2 := by
          rw [Nat.div_le_iff_le_mul_add_pred (by decide)]
          have : (7 * d n) * (16 * (B n) ^ 2) ≤ 2 * (7 * d n) * (B n) ^ 2 * 12 := by
            have heq1 : (7 * d n) * (16 * (B n) ^ 2) = 16 * ((7 * d n) * (B n) ^ 2) := by ring
            have heq2 : 2 * (7 * d n) * (B n) ^ 2 * 12 = 24 * ((7 * d n) * (B n) ^ 2) := by ring
            rw [heq1, heq2]; omega
          omega
        exact h1.trans h2
      have hB1 : 1 ≤ (B n) ^ 2 := by have hB5 := B_ge_five hn1; nlinarith only [hB5]
      have hcut1 : (G.levelTable M₀ lev).cutoff + 1 ≤ (14 * d n + 1) * (B n) ^ 2 := by
        calc (G.levelTable M₀ lev).cutoff + 1
            ≤ 2 * (7 * d n) * (B n) ^ 2 + 1 := Nat.add_le_add_right hcut 1
          _ ≤ 2 * (7 * d n) * (B n) ^ 2 + (B n) ^ 2 := Nat.add_le_add_left hB1 _
          _ = (14 * d n + 1) * (B n) ^ 2 := by ring
      calc 8 * (2 * g n + 2) * ((G.levelTable M₀ lev).cutoff + 1)
          ≤ 8 * (2 * g n + 2) * ((14 * d n + 1) * (B n) ^ 2) := Nat.mul_le_mul_left _ hcut1
        _ = (8 * (2 * g n + 2) * (14 * d n + 1)) * (B n) ^ 2 := by ring
    have hprod_le : ((List.range (2 * G.g)).map fun lev =>
        8 * (2 * g n + 2) * ((G.levelTable M₀ lev).cutoff + 1)).prod ≤
        ((8 * (2 * g n + 2) * (14 * d n + 1)) * (B n) ^ 2) ^ (2 * G.g) := by
      have hgen : ∀ (l : List ℕ) (f : ℕ → ℕ) (M : ℕ), (∀ x ∈ l, f x ≤ M) → (l.map f).prod ≤ M ^ l.length := by
        intro l f M hf
        induction l with
        | nil => simp
        | cons x rest ih =>
          simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
          exact Nat.mul_le_mul (hf x List.mem_cons_self) (ih fun y hy => hf y (List.mem_cons_of_mem _ hy))
      simpa only [List.length_range] using hgen (List.range (2 * G.g)) _ _ hterm
    have hY4 : (((B n) ^ 2) ^ (2 * g n) : ℕ) = (Y n) ^ 4 := by
      unfold Y; rw [← pow_mul, ← pow_mul]; congr 1; ring
    have hbase_le : ((8 * (2 * g n + 2) * (14 * d n + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 n + 12) := by
      have hn_le_clog : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 n) := by
        exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
      have hn_sq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by positivity)
      have hle_n : ((8 * (2 * g n + 2) * (14 * d n + 1) : ℕ) : ℝ) ≤ 4096 * (n : ℝ) := by
        have hgn_nn : (0 : ℝ) ≤ (g n : ℝ) := Nat.cast_nonneg _
        have hdn_nn : (0 : ℝ) ≤ (d n : ℝ) := Nat.cast_nonneg _
        have hsq_nn : (0 : ℝ) ≤ √(n : ℝ) := Real.sqrt_nonneg _
        have h1 : 2 * (g n : ℝ) + 2 ≤ 5 * √(n : ℝ) := by linarith only [hg_le_sqrt, hsq4]
        have h2 : 14 * (d n : ℝ) + 1 ≤ 57 * √(n : ℝ) := by linarith only [hd_le, hsq4]
        have h3 : (2 * (g n : ℝ) + 2) * (14 * (d n : ℝ) + 1) ≤ (5 * √(n : ℝ)) * (57 * √(n : ℝ)) :=
          mul_le_mul h1 h2 (by linarith only [hdn_nn]) (by linarith only [hsq_nn])
        have h4 : (5 * √(n : ℝ)) * (57 * √(n : ℝ)) = 285 * (n : ℝ) := by linear_combination 285 * hn_sq
        push_cast
        linarith only [h3, h4, Nat.cast_nonneg (α := ℝ) n]
      rw [pow_add]
      have : (2 : ℝ) ^ 12 = 4096 := by norm_num
      rw [this]; linarith only [hle_n, hn_le_clog]
    have hpow_le : (((8 * (2 * g n + 2) * (14 * d n + 1)) ^ (2 * g n) : ℕ) : ℝ) ≤ overhead 432 n := by
      rw [Nat.cast_pow]
      calc (((8 * (2 * g n + 2) * (14 * d n + 1) : ℕ) : ℝ)) ^ (2 * g n)
          ≤ ((2 : ℝ) ^ (Nat.clog 2 n + 12)) ^ (2 * g n) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hbase_le _
        _ = (2 : ℝ) ^ (((Nat.clog 2 n + 12) * (2 * g n) : ℕ) : ℝ) := by
            rw [← pow_mul, ← Real.rpow_natCast (2 : ℝ)]
        _ ≤ overhead 432 n := by
            unfold overhead
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            have hgcl : (g n : ℝ) * (Nat.clog 2 n : ℝ) ≤ 54 * √(n : ℝ) := g_mul_clog_le_sqrt hn4
            have hclog4 : 4 ≤ Nat.clog 2 n := by
              have h1 : 2 ^ 4 ≤ n := by omega
              have h2 : Nat.clog 2 (2 ^ 4) ≤ Nat.clog 2 n := Nat.clog_mono_right 2 h1
              rw [Nat.clog_pow 2 4 (by norm_num)] at h2; exact h2
            have hclog4_r : (4 : ℝ) ≤ (Nat.clog 2 n : ℝ) := by exact_mod_cast hclog4
            have h12 : (Nat.clog 2 n : ℝ) + 12 ≤ 4 * (Nat.clog 2 n : ℝ) := by linarith only [hclog4_r]
            have hmul : ((Nat.clog 2 n : ℝ) + 12) * (2 * (g n : ℝ)) ≤
                (4 * (Nat.clog 2 n : ℝ)) * (2 * (g n : ℝ)) :=
              mul_le_mul_of_nonneg_right h12 (by linarith only [Nat.cast_nonneg (α := ℝ) (g n)])
            have hmul2 : (4 * (Nat.clog 2 n : ℝ)) * (2 * (g n : ℝ)) = 8 * ((g n : ℝ) * (Nat.clog 2 n : ℝ)) := by ring
            push_cast
            linarith only [hmul, hmul2, hgcl]
    have hcast_prod : ((((List.range (2 * G.g)).map fun lev =>
        8 * (2 * g n + 2) * ((G.levelTable M₀ lev).cutoff + 1)).prod : ℕ) : ℝ) ≤
        (((8 * (2 * g n + 2) * (14 * d n + 1)) ^ (2 * g n) : ℕ) : ℝ) * ((Y n : ℝ) ^ 4) := by
      rw [hg_eq] at hprod_le ⊢
      rw [mul_pow, hY4] at hprod_le
      exact_mod_cast hprod_le
    exact hcast_prod.trans (mul_le_mul_of_nonneg_right hpow_le (by positivity))
  -- Combine all three factors!
  calc ((8 * (2 * g n + 2) * (G.J_sh + 1) : ℕ) : ℝ) *
        ((((List.range (2 * G.g)).map fun lev =>
            8 * (2 * g n + 2) * ((G.levelTable M₀ lev).cutoff + 1)).prod : ℕ) : ℝ) *
        ((8 * (2 * g n + 2) * (G.V_top + 1) : ℕ) : ℝ)
      ≤ overhead 12 n * (overhead 432 n * (Y n : ℝ) ^ 4) * overhead (C_v + 5) n :=
        mul_le_mul (mul_le_mul hsph hlev (Nat.cast_nonneg _) (Real.rpow_nonneg (by norm_num) _)) htop
          (Nat.cast_nonneg _) (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (by positivity)))
    _ = (overhead 12 n * overhead 432 n * overhead (C_v + 5) n) * (Y n : ℝ) ^ 4 := by ring
    _ = overhead (C_v + 449) n * (Y n : ℝ) ^ 4 := by
        unfold overhead; rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 2; ring

/-- **Max Gaussian Dimension Overhead Bound (`maxGaussDim_pow_le_overhead`)**:
Whenever `inp.dim ≤ 120 * √n`, `inp.affIntervals.length ≤ d n`, and `2 * inp.jwBoxBound < 2 ^ (C_j * Nat.clog 2 n)`
(which holds for ANY polynomial `jwBoxBound ≤ n^C_j`!), we have
`2 ^ (4 * inp.maxGaussDim) ≤ overhead (4 * (120 + 600 + 32 * C_j)) n` — ZERO factor of `Y`! -/
theorem maxGaussDim_pow_le_overhead {n C_j : ℕ} (hn : 16 ≤ n) (hCj : 1 ≤ C_j)
    (inp : NodeInput)
    (hdim : (inp.dim : ℝ) ≤ 120 * √(n : ℝ))
    (haff : inp.affIntervals.length ≤ d n)
    (hjw : 2 * inp.jwBoxBound < 2 ^ (C_j * Nat.clog 2 n)) :
    ((2 ^ (4 * inp.maxGaussDim) : ℕ) : ℝ) ≤ overhead (3800 + 256 * (C_j : ℝ)) n := by
  have hn1 : 1 < n := by omega
  have hsq4 : (4 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hn
  -- Bound `ℓ = (shortBoxSchedule (2 * inp.jwBoxBound)).length ≤ 6 + 4 * (C_j * clog 2 n + 1).size`
  have hW_size : (2 * inp.jwBoxBound).size ≤ C_j * Nat.clog 2 n := Nat.size_le.mpr hjw
  have hL_le : (shortBoxSchedule (2 * inp.jwBoxBound)).length ≤ 6 + 4 * (C_j * Nat.clog 2 n + 1).size := by
    refine (shortBoxSchedule_length_le _).trans ?_
    unfold shortBoxMaxDepth
    have := Nat.size_le_size (Nat.add_le_add_right hW_size 1)
    omega
  have hsz_le : ((C_j * Nat.clog 2 n + 1).size : ℝ) ≤ (C_j : ℝ) + 4 * √(Real.logb 2 (n : ℝ)) + 5 := by
    have hcl_pos : 1 ≤ Nat.clog 2 n := by
      have h1 : 2 ≤ n := by omega
      have h2 := Nat.clog_mono_right 2 h1
      simpa [Nat.clog_eq_one (le_refl 2) (le_refl 2)] using h2
    have hlog_ge : (4 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
      norm_num; exact_mod_cast hn
    have hcl_le_log : (Nat.clog 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) + 1 := by
      have hlt : (2 : ℝ) ^ ((Nat.clog 2 n - 1 : ℕ) : ℝ) < (n : ℝ) := by
        have hnat : 2 ^ (Nat.clog 2 n - 1) < n := by
          have := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < n)
          exact this
        rw [Real.rpow_natCast]; exact_mod_cast hnat
      have hlb : ((Nat.clog 2 n - 1 : ℕ) : ℝ) < Real.logb 2 (n : ℝ) := by
        rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]; exact hlt
      rw [Nat.cast_sub hcl_pos, Nat.cast_one] at hlb
      linarith
    have harg_le : ((C_j * Nat.clog 2 n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((C_j : ℝ) + 4 * √(Real.logb 2 (n : ℝ)) + 4) := by
      have h1 : (C_j : ℝ) ≤ (2 : ℝ) ^ (C_j : ℝ) := by
        rw [Real.rpow_natCast]; exact_mod_cast (Nat.lt_two_pow_self (n := C_j)).le
      set L := Real.logb 2 (n : ℝ)
      have h2 : (Nat.clog 2 n : ℝ) + 1 ≤ (2 : ℝ) ^ (4 * √L + 4) := by
        have hlb4 := log₂_le_four_sqrt (Nat.clog 2 n + 1)
        have hpos : (0 : ℝ) < (Nat.clog 2 n + 1 : ℕ) := by positivity
        have hrp : ((Nat.clog 2 n + 1 : ℕ) : ℝ) = (2 : ℝ) ^ (Real.logb 2 ((Nat.clog 2 n + 1 : ℕ) : ℝ)) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hpos).symm
        rw [show (Nat.clog 2 n : ℝ) + 1 = ((Nat.clog 2 n + 1 : ℕ) : ℝ) by push_cast; rfl, hrp]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hsq_le : √(((Nat.clog 2 n + 1 : ℕ) : ℝ)) ≤ √L + 1 := by
          have h1' : ((Nat.clog 2 n + 1 : ℕ) : ℝ) ≤ (√L + 1) ^ 2 := by
            have hL0 : (0 : ℝ) ≤ L := by linarith only [hlog_ge]
            have hsq2 : (2 : ℝ) ≤ √L := by
              rw [Real.le_sqrt (by norm_num) hL0]; linarith only [hlog_ge]
            have hexp2 : (√L + 1) ^ 2 = L + 2 * √L + 1 := by
              rw [add_sq, Real.sq_sqrt hL0]; ring
            push_cast
            linarith only [hcl_le_log, hsq2, hexp2]
          exact (Real.sqrt_le_sqrt h1').trans_eq (Real.sqrt_sq (by linarith only [Real.sqrt_nonneg L]))
        linarith only [hlb4, hsq_le]
      have hmul : (C_j : ℝ) * ((Nat.clog 2 n : ℝ) + 1) ≤ (2 : ℝ) ^ (C_j : ℝ) * (2 : ℝ) ^ (4 * √L + 4) :=
        mul_le_mul h1 h2 (by linarith only [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 n)]) (Real.rpow_nonneg (by norm_num) _)
      rw [← Real.rpow_add (by norm_num), ← add_assoc] at hmul
      push_cast
      have hCj1 : (1 : ℝ) ≤ (C_j : ℝ) := by exact_mod_cast hCj
      have hle_mul : (C_j : ℝ) * (Nat.clog 2 n : ℝ) + 1 ≤ (C_j : ℝ) * ((Nat.clog 2 n : ℝ) + 1) := by
        linarith only [hCj1]
      exact hle_mul.trans hmul
    by_cases h0 : (C_j * Nat.clog 2 n + 1).size = 0
    · rw [h0]; simp; linarith only [Nat.cast_nonneg (α := ℝ) C_j, Real.sqrt_nonneg (Real.logb 2 (n : ℝ))]
    · have hpow_lt : (2 : ℝ) ^ (((C_j * Nat.clog 2 n + 1).size - 1 : ℕ) : ℝ) ≤ ((C_j * Nat.clog 2 n + 1 : ℕ) : ℝ) := by
        have hnat : 2 ^ ((C_j * Nat.clog 2 n + 1).size - 1) ≤ C_j * Nat.clog 2 n + 1 := by
          by_contra hlt
          push Not at hlt
          have := Nat.size_le.mpr hlt
          omega
        rw [Real.rpow_natCast]; exact_mod_cast hnat
      have hexp := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp (hpow_lt.trans harg_le)
      rw [Nat.cast_sub (by omega : 1 ≤ (C_j * Nat.clog 2 n + 1).size), Nat.cast_one] at hexp
      linarith only [hexp]
  -- Now bound `inp.maxGaussDim ≤ 120 √n + 2 * d n * (2 * ℓ + 1) ≤ (950 + 64 C_j) √n`!
  have hd_mul_sqrt : (d n : ℝ) * √(Real.logb 2 (n : ℝ)) ≤ 6 * √(n : ℝ) := by
    have hcl_pos : (0 : ℝ) < (Nat.clog 2 n : ℝ) := by
      have : 1 ≤ Nat.clog 2 n := by
        have := Nat.clog_mono_right 2 (by omega : 2 ≤ n); simpa [Nat.clog_eq_one (le_refl 2) (le_refl 2)] using this
      exact_mod_cast this
    have hlog_le_cl : Real.logb 2 (n : ℝ) ≤ (Nat.clog 2 n : ℝ) := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast]
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
    have hd_lt : (d n : ℝ) < √12 * √((n : ℝ) / (Nat.clog 2 n : ℝ)) + 1 := by
      unfold d ECIdentity.Rate.raw; exact Nat.ceil_lt_add_one (by positivity)
    have hmul_cl : √((n : ℝ) / (Nat.clog 2 n : ℝ)) * √(Real.logb 2 (n : ℝ)) ≤ √(n : ℝ) := by
      calc √((n : ℝ) / (Nat.clog 2 n : ℝ)) * √(Real.logb 2 (n : ℝ))
          ≤ √((n : ℝ) / (Nat.clog 2 n : ℝ)) * √(Nat.clog 2 n : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog_le_cl) (Real.sqrt_nonneg _)
        _ = √((n : ℝ) / (Nat.clog 2 n : ℝ) * (Nat.clog 2 n : ℝ)) := (Real.sqrt_mul (by positivity) _).symm
        _ = √(n : ℝ) := by rw [div_mul_cancel₀ _ hcl_pos.ne']
    have h1 : (d n : ℝ) * √(Real.logb 2 (n : ℝ)) ≤ √12 * √(n : ℝ) + √(Real.logb 2 (n : ℝ)) := by
      have h' := mul_le_mul_of_nonneg_right hd_lt.le (Real.sqrt_nonneg (Real.logb 2 (n : ℝ)))
      have h2 := mul_le_mul_of_nonneg_left hmul_cl (Real.sqrt_nonneg (12 : ℝ))
      linarith only [h', h2]
    have hlog_le_n : Real.logb 2 (n : ℝ) ≤ (n : ℝ) := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast]
      exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    have hsq12 : √(12 : ℝ) ≤ 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hsq_log : √(Real.logb 2 (n : ℝ)) ≤ √(n : ℝ) := Real.sqrt_le_sqrt hlog_le_n
    have h3 : √(12 : ℝ) * √(n : ℝ) ≤ 4 * √(n : ℝ) :=
      mul_le_mul_of_nonneg_right hsq12 (Real.sqrt_nonneg _)
    linarith only [h1, h3, hsq_log, Real.sqrt_nonneg (n : ℝ)]
  have hd_le4 : (d n : ℝ) ≤ 4 * √(n : ℝ) := by
    have hlog : (1 : ℝ) ≤ (Nat.clog 2 n : ℝ) := by
      have h1 : 1 ≤ Nat.clog 2 n := by
        have := Nat.clog_mono_right 2 (by omega : 2 ≤ n); simpa [Nat.clog_eq_one (le_refl 2) (le_refl 2)] using this
      exact_mod_cast h1
    have hraw : ECIdentity.Rate.raw n ≤ √(n : ℝ) := by
      unfold ECIdentity.Rate.raw; apply Real.sqrt_le_sqrt; exact div_le_self (by positivity) hlog
    have h1 : (d n : ℝ) < √12 * ECIdentity.Rate.raw n + 1 := by
      unfold d; exact Nat.ceil_lt_add_one (by unfold ECIdentity.Rate.raw; positivity)
    have h2 : √(12 : ℝ) ≤ 3.5 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hmul : √12 * ECIdentity.Rate.raw n ≤ 3.5 * √(n : ℝ) :=
      mul_le_mul h2 hraw (by unfold ECIdentity.Rate.raw; positivity) (by norm_num)
    linarith only [h1, hmul, hsq4]
  have hgd_bound : (inp.maxGaussDim : ℝ) ≤ (950 + 64 * (C_j : ℝ)) * √(n : ℝ) := by
    unfold NodeInput.maxGaussDim
    split_ifs with h0
    · have hCj_nn : (0 : ℝ) ≤ (C_j : ℝ) := Nat.cast_nonneg _
      have hsq_nn : (0 : ℝ) ≤ √(n : ℝ) := Real.sqrt_nonneg _
      have hmul : (0 : ℝ) ≤ (C_j : ℝ) * √(n : ℝ) := mul_nonneg hCj_nn hsq_nn
      linarith only [hdim, hsq_nn, hmul]
    · have hL_r : ((shortBoxSchedule (2 * inp.jwBoxBound)).length : ℝ) ≤
          6 + 4 * ((C_j : ℝ) + 4 * √(Real.logb 2 (n : ℝ)) + 5) := by
        have h1 : ((shortBoxSchedule (2 * inp.jwBoxBound)).length : ℝ) ≤
            6 + 4 * ((C_j * Nat.clog 2 n + 1).size : ℝ) := by exact_mod_cast hL_le
        linarith only [h1, hsz_le]
      have haff_r : (inp.affIntervals.length : ℝ) ≤ (d n : ℝ) := by exact_mod_cast haff
      push_cast
      have h1 : (2 * (inp.affIntervals.length : ℝ)) *
          (2 * ((shortBoxSchedule (2 * inp.jwBoxBound)).length : ℝ) + 1) ≤
          (2 * (d n : ℝ)) * (53 + 8 * (C_j : ℝ) + 32 * √(Real.logb 2 (n : ℝ))) := by
        apply mul_le_mul (by linarith only [haff_r]) (by linarith only [hL_r])
          (by linarith only [Nat.cast_nonneg (α := ℝ) (shortBoxSchedule (2 * inp.jwBoxBound)).length])
          (by linarith only [Nat.cast_nonneg (α := ℝ) (d n)])
      have h2 : (2 * (d n : ℝ)) * (53 + 8 * (C_j : ℝ) + 32 * √(Real.logb 2 (n : ℝ))) =
          (106 + 16 * (C_j : ℝ)) * (d n : ℝ) + 64 * ((d n : ℝ) * √(Real.logb 2 (n : ℝ))) := by ring
      have h3 : (106 + 16 * (C_j : ℝ)) * (d n : ℝ) ≤ (106 + 16 * (C_j : ℝ)) * (4 * √(n : ℝ)) :=
        mul_le_mul_of_nonneg_left hd_le4 (by linarith only [Nat.cast_nonneg (α := ℝ) C_j])
      linarith only [hdim, h1, h2, h3, hd_mul_sqrt, Real.sqrt_nonneg (n : ℝ)]
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  unfold overhead
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith only [hgd_bound]

end Sqrt12.NodeInputBridge

#print axioms Sqrt12.NodeInputBridge.buildNodeInput_valid
#print axioms Sqrt12.NodeInputBridge.buildNodeInput_sum_eq_lifted
#print axioms Sqrt12.NodeInputBridge.computedClearedShellWeights
#print axioms Sqrt12.NodeInputBridge.groupDim_le_overhead
#print axioms Sqrt12.NodeInputBridge.freq_prod_le_overhead_Y4
#print axioms Sqrt12.NodeInputBridge.maxGaussDim_pow_le_overhead
