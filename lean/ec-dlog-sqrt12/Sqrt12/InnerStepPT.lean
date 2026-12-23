import Sqrt12.InnerMath
import Sqrt12.JointWindowPT
import Sqrt12.DampedFilterPT
import Sqrt12.NodeTypes

/-!
# Single-Tick Inner Node Transition & `BinaryPT.P` Proofs (`InnerStepPT`)

Defines the self-contained, `Pack`-encoded state `InnerState` for the left-zone inner machine,
together with its `BinaryPT.P` initializer (`innerInit`), single-tick transition (`innerStep`),
finalizer (`innerFinalize`), and all component `BinaryPT.P` proofs:

1. **Zero-base shortcut (`innerAnyBaseZero_eval_eq_zero`):**
   If `anyBaseZeroMod inp ℓ x = true`, then `(nodeTargetPoly inp)(x) ≡ 0 (mod ℓ)`.
2. **Exact rational rounding (`roundQToInt`):**
   `roundQToInt q = ⌊q + 1/2⌋ = round (q : ℝ)` in `BinaryPT.P`.
3. **`BinaryPT.P` for Gaussian & phase builders (`P.innerGauss`, `P.innerPhase`, `P.innerProdCoeff`,
   `P.innerLeafTerm`):**
   Proves every building block of one inner-loop tick is in `BinaryPT.P` on valid states.
4. **`innerInit`, `innerStep`, `innerFinalize` and `P.innerInit`, `P.innerStep`, `P.innerFinalize`:**
   Executes the 5-level nested odometer `(pIdx, xIdx, cIdx, freqDigits, scaleDigits)` in
   polynomial time per tick with dyadic-rounded accumulators `(scaleAcc, freqAcc, cAcc)`.
5. **Uniform state width bound (`innerState_width_bound`):**
   Proves that for any valid `InnerState` with bounded accumulator norms and dyadic denominators,
   `(encode st).width ≤ ((encode st.inp).width + 2) ^ K`.
-/

namespace Sqrt12.InnerStepPT

open Finset BigOperators Polynomial Matrix Complex Real
open ECSolve.TraceCRT.BinaryPT ECSolve.Integral ECSolve.Integral.Program
open Sqrt12.PTKit Sqrt12.ApproxPT Sqrt12.NodeTypes Sqrt12.DampedFilterPT
open Sqrt12.JointWindowPT Sqrt12.InnerMath Sqrt12.NodeEval Sqrt12.QuadGaussPT

/-! ## Section 1: Zero-Base Shortcut & Exact Rational Rounding -/

/-- If any base polynomial vanishes mod `ℓ` at `x`, then `(nodeTargetPoly inp)(x) ≡ 0 (mod ℓ)`. -/
theorem innerAnyBaseZero_eval_eq_zero {inp : NodeInput} (hV : inp.Valid)
    {ℓ : ℕ} (hℓ : ℓ.Prime) {x : ℕ} (hz : anyBaseZeroMod inp ℓ x = true) :
    ((nodeTargetPoly inp).map (Int.castRingHom (ZMod ℓ))).eval (x : ZMod ℓ) = 0 := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  unfold anyBaseZeroMod at hz
  simp only [List.any_eq_true, decide_eq_true_eq] at hz
  obtain ⟨b0, hb0_mem, hb0_zero⟩ := hz
  have hb0_eval : (b0.toPolyZ.map (Int.castRingHom (ZMod ℓ))).eval (x : ZMod ℓ) = 0 := by
    have h1 := evalPolyMod_cast_zmod ℓ b0.poly x
    rw [hb0_zero, Nat.cast_zero] at h1
    exact h1.symm
  unfold nodeTargetPoly
  rw [Polynomial.map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases hq : inp.inQuadRegion z
  · unfold nodeSummandPoly
    by_cases haff : ∀ iv ∈ inp.affIntervals, iv.holds inp.dim z
    · rw [if_pos haff]
      dsimp only
      rw [Polynomial.map_mul, Polynomial.eval_mul]
      have hprod0 : (inp.bases.map fun b =>
          ((b.toPolyZ ^ (b.exp.evalZ inp.dim z).toNat).map (Int.castRingHom (ZMod ℓ))).eval (x : ZMod ℓ)).prod = 0 := by
        apply List.prod_eq_zero
        rw [List.mem_map]
        refine ⟨b0, hb0_mem, ?_⟩
        rw [Polynomial.map_pow, Polynomial.eval_pow, hb0_eval]
        have hexp : 1 ≤ b0.exp.evalZ inp.dim z := hV.bases_exp_pos z hq b0 hb0_mem
        exact zero_pow (by omega)
      have hmap_prod : (((inp.bases.map fun (b : BaseTermData) => b.toPolyZ ^ (b.exp.evalZ inp.dim z).toNat).prod.map
          (Int.castRingHom (ZMod ℓ))).eval (x : ZMod ℓ)) = 0 := by
        rw [Polynomial.map_list_prod, Polynomial.eval_list_prod, List.map_map, List.map_map]
        simpa [Function.comp] using hprod0
      rw [hmap_prod, mul_zero]
    · rw [if_neg haff]; simp
  · unfold NodeInput.inQuadRegion at hq
    push Not at hq
    obtain ⟨t, ht, hbad⟩ := hq
    unfold nodeSummandPoly
    by_cases haff : ∀ iv ∈ inp.affIntervals, iv.holds inp.dim z
    · rw [if_pos haff]
      dsimp only
      have hwt0 : (inp.quadTables.map fun q => q.weightAt (q.qForm.evalZ inp.dim z)).prod = 0 := by
        apply List.prod_eq_zero
        rw [List.mem_map]
        refine ⟨t, ht, ?_⟩
        unfold QuadTableData.weightAt
        exact if_neg fun h => absurd h.2 (not_le.mpr (hbad h.1))
      rw [hwt0, mul_zero, Polynomial.C_0, zero_mul, Polynomial.map_zero, Polynomial.eval_zero]
    · rw [if_neg haff]; simp

/-- Exact nearest-integer rounding `⌊q + 1/2⌋` matching Mathlib's `round (q : ℝ)`. -/
def roundQToInt (q : ℚ) : ℤ :=
  ⌊q + (1 / 2 : ℚ)⌋

theorem roundQToInt_eq_round (q : ℚ) : roundQToInt q = round (q : ℝ) := by
  unfold roundQToInt
  rw [round_eq]
  have h : ((q + (1 / 2 : ℚ) : ℚ) : ℝ) = (q : ℝ) + 1 / 2 := by push_cast; ring
  rw [← h, Rat.floor_cast]

theorem P.roundQToInt {I : Type} {X : I → Tree} {q : I → ℚ} (hq : P X q) :
    P X (fun i => roundQToInt (q i)) :=
  (hq.qadd (P.const X (1 / 2 : ℚ))).qfloor

/-! ## Section 2: `NodeInput` Frequency/Precision Helpers & `BinaryPT.P` -/

/-- Frequency odometer radices `[8 * h * (cutoff_j + 1)]_{j < h}`. -/
def innerFreqRadices (inp : NodeInput) : List ℕ :=
  let h := inp.quadTables.length
  inp.quadTables.map fun t => 8 * h * (t.cutoff + 1)

/-- Cutoffs list `[cutoff_j]_{j < h}`. -/
def innerCutoffs (inp : NodeInput) : List ℕ :=
  inp.quadTables.map fun t => t.cutoff

/-- Reduced nonnegative weight tables mod `ℓ`: `[[(w % ℓ).toNat]]`. -/
def innerModWeights (inp : NodeInput) (ℓ : ℕ) : List (List ℤ) :=
  inp.quadTables.map fun t => t.weights.map fun w => (((w % (ℓ : ℤ)).toNat : ℕ) : ℤ)

/-- Scale-loop dyadic accumulator precision `M + log N_G + 5`. -/
def innerScalePrec (inp : NodeInput) : ℕ :=
  inp.windowPrecM + jwLogNG inp + 5

/-- Frequency-loop dyadic accumulator precision `P_0 + log N_f + 10`. -/
def innerFreqPrec (inp : NodeInput) : ℕ :=
  inp.outerP0 + inp.outerLogNf + 10

/-- Character-loop dyadic accumulator precision (constant `10`). -/
def innerCPrec : ℕ := 10

/-- Axis precision `q_axis` for `DampedFilterPT.approxProdCoeff`. -/
def innerAxisPrec (inp : NodeInput) : ℕ :=
  let h := inp.quadTables.length
  let aBits := (inp.primeSearchLimit + 1).size
  inp.windowPrecM + h * (5 * inp.outerPf + aBits + 2) + h.size + 4

/-- Executable product Fourier coefficient `C_hat(freqDigits)` mod `ℓ`. -/
def innerProdCoeff (inp : NodeInput) (ℓ : ℕ) (freqDigits : List ℕ) : ℚ × ℚ :=
  approxProdCoeff inp.outerPf (innerFreqRadices inp) (innerCutoffs inp)
    (innerModWeights inp ℓ) freqDigits (inp.primeSearchLimit + 1).size
    (innerAxisPrec inp) inp.windowPrecM

/-- Executable leaf evaluation for one `(ℓ, c, alphas, freqDigits, scaleDigits)` tuple:
uses `evalQuadGaussAffine` when `affIntervals = []`, else `JointWindowPT.approxDoubleExt`. -/
def innerLeafTerm (inp : NodeInput) (ℓ c : ℕ) (alphas freqDigits scaleDigits : List ℕ) : ℚ × ℚ :=
  let A := innerGaussA inp
  let β := innerGaussBeta inp
  let γ := innerGaussGamma inp
  let C := innerPhaseMat inp ℓ c alphas freqDigits
  let b := innerPhaseLin inp ℓ c alphas freqDigits
  let c0 := innerPhaseConst inp ℓ c alphas freqDigits
  if inp.affIntervals.length = 0 then
    evalQuadGaussAffine A β γ C b c0 (inp.windowPrecM + 1)
  else
    approxDoubleExt inp A β γ C b c0 scaleDigits

theorem innerFreqRadices_length (inp : NodeInput) :
    (innerFreqRadices inp).length = inp.quadTables.length := by
  simp [innerFreqRadices]

theorem innerFreqRadices_pos {inp : NodeInput} (hV : inp.Valid) :
    ∀ r ∈ innerFreqRadices inp, 0 < r := by
  intro r hr
  unfold innerFreqRadices at hr
  rw [List.mem_map] at hr
  obtain ⟨t, _, rfl⟩ := hr
  have hh := hV.tables_nonempty
  positivity

private lemma list_length_le_width {α : Type} [Pack α] (l : List α) :
    l.length ≤ (encode l).width := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hcons : (encode (x :: xs)).width = (encode x).width + (encode xs).width + 1 := rfl
    simp only [List.length_cons]
    omega

private lemma mem_list_width_le {α : Type} [Pack α] {l : List α} {x : α} (hx : x ∈ l) :
    (encode x).width ≤ (encode l).width := by
  induction l with
  | nil => simp at hx
  | cons a rest ih =>
    have hcons : (encode (a :: rest)).width = (encode a).width + (encode rest).width + 1 := rfl
    rcases List.mem_cons.mp hx with rfl | hr
    · omega
    · have := ih hr; omega

private lemma quadTables_cutoff_le_width {inp : NodeInput} (hV : inp.Valid)
    {k : ℕ} (hk : k < inp.quadTables.length) :
    (inp.quadTables[k]'hk).cutoff ≤ (encode inp).width := by
  have hwt : (inp.quadTables[k]'hk).weights.length = (inp.quadTables[k]'hk).cutoff + 1 :=
    hV.tables_weights_len _ (List.getElem_mem hk)
  have h1 : (inp.quadTables[k]'hk).weights.length ≤ (encode (inp.quadTables[k]'hk).weights).width :=
    list_length_le_width _
  have h2 : (encode (inp.quadTables[k]'hk).weights).width ≤ (encode (inp.quadTables[k]'hk)).width := by
    change (encode (inp.quadTables[k]'hk).weights).width ≤
      (encode (inp.quadTables[k]'hk).qForm).width +
      ((encode (inp.quadTables[k]'hk).cutoff).width + (encode (inp.quadTables[k]'hk).weights).width + 1) + 1
    omega
  have h3 : (encode (inp.quadTables[k]'hk)).width ≤ (encode inp.quadTables).width :=
    mem_list_width_le (List.getElem_mem hk)
  have h4 : (encode inp.quadTables).width ≤ (encode inp).width := by
    change (encode inp.quadTables).width ≤ _
    simp only [encode, Tree.width]
    omega
  omega

private theorem P.nmax {I : Type} {X : I → Tree} {a b : I → ℕ}
    (ha : P X a) (hb : P X b) : P X (fun i => max (a i) (b i)) :=
  (ha.nle hb).ite hb ha |>.congr fun _ => by simp [max_def]

/-- Bundled `BinaryPT.P` and `Small` facts for all `NodeInput` derived parameters. -/
theorem P.nodeInputParams {I : Type} {X : I → Tree} {inp : I → NodeInput}
    (hinp : P X inp) (hvalid : ∀ i, (inp i).Valid) :
    P X (fun i => (inp i).degBound) ∧
    P X (fun i => (inp i).primeSearchLimit) ∧
    P X (fun i => (inp i).outerP0) ∧
    P X (fun i => (inp i).outerPf) ∧
    P X (fun i => (inp i).outerLogNf) ∧
    P X (fun i => (inp i).windowPrecM) ∧
    P X (fun i => innerScalePrec (inp i)) ∧
    P X (fun i => innerFreqPrec (inp i)) ∧
    P X (fun i => innerAxisPrec (inp i)) ∧
    Small X (fun i => (inp i).primeSearchLimit) ∧
    Small X (fun i => (inp i).outerPf) ∧
    Small X (fun i => (inp i).windowPrecM) ∧
    Small X (fun i => innerScalePrec (inp i)) ∧
    Small X (fun i => innerFreqPrec (inp i)) ∧
    Small X (fun i => innerAxisPrec (inp i)) := by
  have hpadLen_S : Small X (fun i => (inp i).padLen) :=
    (P.ni_pad hinp).length_small.congr fun i => (hvalid i).pad_len_eq
  have hdim := P.ni_dim hinp
  have hM0 := P.ni_M₀ hinp
  have hm := P.ni_m hinp
  have hqt := P.ni_quadTables hinp
  have hbc := P.ni_boundC hinp
  have hte := P.ni_totalExpBound hinp
  have hmb := P.ni_massBoundB hinp
  have hdegB : P X (fun i => (inp i).degBound) := (hm.nsub (P.const X 1)).nmul hte
  have hcb : P X (fun i => (inp i).coeffBoundBits) := by
    unfold NodeInput.coeffBoundBits
    exact (((P.const X 2).nadd (hdim.nmul (((P.const X 2).nmul hbc).nadd (P.const X 1)).size)).nadd
      (hqt.length.nmul (P.nmax hM0 (P.const X 1)).size)).nadd
      (hte.nmul (P.nmax (hm.nmul hM0) (P.const X 1)).size)
  have hpsl : P X (fun i => (inp i).primeSearchLimit) := by
    unfold NodeInput.primeSearchLimit
    have hH := P.nmax hdegB (P.const X 2)
    have hL := (hH.nadd (P.const X 1)).nadd (hcb.nadd (P.const X 1))
    exact ((P.const X 16).nmul hL).nmul ((P.const X 1).nadd hL.size)
  have hspsl : Small X (fun i => (inp i).primeSearchLimit) :=
    hpadLen_S.mono fun i => (hvalid i).pad_dom_primes
  have hmassBits : P X (fun i => (inp i).massBits) := hmb.size
  have hsmassBits : Small X (fun i => (inp i).massBits) := hmb.bitSize
  have hP0 : P X (fun i => (inp i).outerP0) :=
    (P.const X 8).nadd ((P.const X 2).nmul (hpsl.nadd (P.const X 1)).size)
  have hsP0 : Small X (fun i => (inp i).outerP0) :=
    (Small.const X 8).add ((Small.const X 2).mul (hpsl.nadd (P.const X 1)).bitSize)
  have hPf : P X (fun i => (inp i).outerPf) :=
    ((hP0.nadd hmassBits).nadd (hqt.length.nmul (hpsl.nadd (P.const X 1)).size)).nadd (P.const X 12)
  have hsPf : Small X (fun i => (inp i).outerPf) :=
    ((hsP0.add hsmassBits).add (hqt.length_small.mul (hpsl.nadd (P.const X 1)).bitSize)).add (Small.const X 12)
  have hLogNf : P X (fun i => (inp i).outerLogNf) := by
    unfold NodeInput.outerLogNf
    refine ECSolve.Scalar.list_nsum (hqt.map fun {_ _ _} hσ _ _ ht => ?_)
    exact (((P.const _ 8).nmul (hqt.length.pull hσ)).nmul ((P.qt_cutoff ht).nadd (P.const _ 1))).size
  have hLogWf : P X (fun i => (inp i).outerLogWf) := by
    unfold NodeInput.outerLogWf
    refine ECSolve.Scalar.list_nsum (hqt.map fun {_ _ _} hσ _ _ ht => ?_)
    exact (((P.qt_cutoff ht).nadd (P.const _ 1)).size.nadd
      ((P.const _ 5).nmul (hPf.pull hσ))).nadd ((hpsl.pull hσ).nadd (P.const _ 1)).size
  have hwinM : P X (fun i => (inp i).windowPrecM) :=
    (((hP0.nadd hLogNf).nadd hmassBits).nadd hLogWf).nadd (P.const X 18)
  obtain ⟨_, _, _, hjwLogNG, _, _, _, _, _, _, _, _, _, _, hsL0, _, hsLogNG⟩ := P.jwParams hinp hvalid
  have hswinM : Small X (fun i => (inp i).windowPrecM) :=
    hsL0.mono fun i => by unfold jwL0 jwLambda; omega
  have hsLogNf : Small X (fun i => (inp i).outerLogNf) :=
    hswinM.mono fun i => by unfold NodeInput.windowPrecM; omega
  have hscP : P X (fun i => innerScalePrec (inp i)) := (hwinM.nadd hjwLogNG).nadd (P.const X 5)
  have hsscP : Small X (fun i => innerScalePrec (inp i)) := (hswinM.add hsLogNG).add (Small.const X 5)
  have hfrP : P X (fun i => innerFreqPrec (inp i)) := (hP0.nadd hLogNf).nadd (P.const X 10)
  have hsfrP : Small X (fun i => innerFreqPrec (inp i)) := (hsP0.add hsLogNf).add (Small.const X 10)
  have haxP : P X (fun i => innerAxisPrec (inp i)) := by
    unfold innerAxisPrec
    have haB := (hpsl.nadd (P.const X 1)).size
    exact ((hwinM.nadd (hqt.length.nmul (((P.const X 5).nmul hPf).nadd haB |>.nadd (P.const X 2)))).nadd
      hqt.length.size).nadd (P.const X 4)
  have hsaxP : Small X (fun i => innerAxisPrec (inp i)) := by
    unfold innerAxisPrec
    have hsaB := (hpsl.nadd (P.const X 1)).bitSize
    exact ((hswinM.add (hqt.length_small.mul (((Small.const X 5).mul hsPf).add hsaB |>.add (Small.const X 2)))).add
      hqt.length.bitSize).add (Small.const X 4)
  exact ⟨hdegB, hpsl, hP0, hPf, hLogNf, hwinM, hscP, hfrP, haxP,
    hspsl, hsPf, hswinM, hsscP, hsfrP, hsaxP⟩

/-! ### `BinaryPT.P` for `QuadFormData.matQ/linQ/constQ`, `innerGauss*`, `innerPhase*`, `innerProdCoeff`, `innerLeafTerm` -/

private theorem P.qf_matQ_entry {I : Type} {X : I → Tree} {q : I → QuadFormData}
    {r c : I → ℕ} (hq : P X q) (hr : P X r) (hc : P X c) :
    P X (fun i =>
      if r i = c i then ((q i).diagC2.getD (r i) 0 : ℚ) / 2
      else if r i < c i then (((q i).cross.getD (r i) []).getD (c i) 0 : ℚ) / 2
      else (((q i).cross.getD (c i) []).getD (r i) 0 : ℚ) / 2) := by
  have hd := ((P.qf_diagC2 hq).listGetD hr (P.const X (0 : ℤ))).qint.qdiv (P.const X (2 : ℚ))
  have hc1 := (((P.qf_cross hq).listGetD hr (P.const X ([] : List ℤ))).listGetD hc (P.const X (0 : ℤ))).qint.qdiv (P.const X (2 : ℚ))
  have hc2 := (((P.qf_cross hq).listGetD hc (P.const X ([] : List ℤ))).listGetD hr (P.const X (0 : ℤ))).qint.qdiv (P.const X (2 : ℚ))
  exact (hr.eq hc).ite hd ((hr.nlt hc).ite hc1 hc2)

private theorem P.qf_linQ_entry {I : Type} {X : I → Tree} {q : I → QuadFormData} {r : I → ℕ}
    (hq : P X q) (hr : P X r) :
    P X (fun i => ((q i).lin.getD (r i) 0 : ℚ) - ((q i).diagC2.getD (r i) 0 : ℚ) / 2) :=
  ((P.qf_lin hq).listGetD hr (P.const X (0 : ℤ))).qint.qsub
    (((P.qf_diagC2 hq).listGetD hr (P.const X (0 : ℤ))).qint.qdiv (P.const X (2 : ℚ)))

theorem P.innerGauss {I : Type} {X : I → Tree} {inp : I → NodeInput}
    (hinp : P X inp) (hvalid : ∀ i, (inp i).Valid) :
    P X (fun i => innerGaussA (inp i)) ∧
    P X (fun i => innerGaussBeta (inp i)) ∧
    P X (fun i => innerGaussGamma (inp i)) := by
  have hpadLen_S : Small X (fun i => (inp i).padLen) :=
    (P.ni_pad hinp).length_small.congr fun i => (hvalid i).pad_len_eq
  have hdim := P.ni_dim hinp
  have hsdim : Small X (fun i => (inp i).dim) := hpadLen_S.mono fun i => (hvalid i).pad_dom_dim
  have hqt := P.ni_quadTables hinp
  have hPf := (P.nodeInputParams hinp hvalid).2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · -- `innerGaussA`
    refine Program.fin_matrix hdim hsdim hdim hsdim fun {_ Y σ} hσ r c hr hc => ?_
    have hsum : P Y (fun t => ((inp (σ t)).quadTables.map fun q =>
        q.qForm.matQ (inp (σ t)).dim (r t) (c t) / ((q.cutoff + 1 : ℕ) : ℚ)).sum) := by
      refine ((hqt.pull hσ).map fun {_ _ _} hτ _ _ ht => ?_).qsum
      have he := P.qf_matQ_entry (P.qt_qForm ht) (hr.pull hτ).finVal (hc.pull hτ).finVal
      exact he.qdiv ((P.qt_cutoff ht).nadd (P.const _ 1)).qnat
    exact ((hPf.pull hσ).qnat.qmul hsum).congr fun _ => rfl
  · -- `innerGaussBeta`
    refine Program.fin_vec hdim hsdim fun {_ Y σ} hσ r hr => ?_
    have hsum : P Y (fun t => ((inp (σ t)).quadTables.map fun q =>
        q.qForm.linQ (inp (σ t)).dim (r t) / ((q.cutoff + 1 : ℕ) : ℚ)).sum) := by
      refine ((hqt.pull hσ).map fun {_ _ _} hτ _ _ ht => ?_).qsum
      have he := P.qf_linQ_entry (P.qt_qForm ht) (hr.pull hτ).finVal
      exact he.qdiv ((P.qt_cutoff ht).nadd (P.const _ 1)).qnat
    exact ((hPf.pull hσ).qnat.qmul hsum).congr fun _ => rfl
  · -- `innerGaussGamma`
    have hsum : P X (fun i => ((inp i).quadTables.map fun q =>
        q.qForm.constQ / ((q.cutoff + 1 : ℕ) : ℚ)).sum) := by
      refine (hqt.map fun {_ _ _} _ _ _ ht => ?_).qsum
      exact (P.qf_const (P.qt_qForm ht)).qint.qdiv ((P.qt_cutoff ht).nadd (P.const _ 1)).qnat
    exact (hPf.qnat.qmul hsum).congr fun _ => rfl

theorem P.anyBaseZeroMod {I : Type} {X : I → Tree} {inp : I → NodeInput} {ℓ x : I → ℕ}
    (hinp : P X inp) (hℓ : P X ℓ) (hℓ_pos : ∀ i, 0 < ℓ i) (hx : P X x) :
    P X (fun i => anyBaseZeroMod (inp i) (ℓ i) (x i)) := by
  unfold InnerMath.anyBaseZeroMod
  refine (P.ni_bases hinp).any fun {_ _ σ} hσ _ _ hb => ?_
  exact (InnerMath.P.evalPolyMod (hℓ.pull hσ) (fun t => hℓ_pos (σ t)) (P.bt_poly hb) (hx.pull hσ)).eq
    (P.const _ 0)

theorem P.baseDlogs {I : Type} {X : I → Tree} {inp : I → NodeInput} {ℓ g x : I → ℕ}
    (hinp : P X inp) (hℓ : P X ℓ) (hsℓ : Small X ℓ) (hℓ_pos : ∀ i, 0 < ℓ i)
    (hg : P X g) (hx : P X x) :
    P X (fun i => baseDlogs (inp i) (ℓ i) (g i) (x i)) := by
  unfold InnerMath.baseDlogs
  refine (P.ni_bases hinp).map fun {_ _ σ} hσ _ _ hb => ?_
  have hev := InnerMath.P.evalPolyMod (hℓ.pull hσ) (fun t => hℓ_pos (σ t)) (P.bt_poly hb) (hx.pull hσ)
  exact InnerMath.P.dlogMod (hℓ.pull hσ) (hsℓ.pull hσ) (hg.pull hσ) hev

theorem P.innerPhase {I : Type} {X : I → Tree} {inp : I → NodeInput} {ℓ c : I → ℕ}
    {alphas freqDigits : I → List ℕ}
    (hinp : P X inp) (hvalid : ∀ i, (inp i).Valid)
    (hℓ : P X ℓ) (hc : P X c) (ha : P X alphas) (hf : P X freqDigits) :
    P X (fun i => innerPhaseMat (inp i) (ℓ i) (c i) (alphas i) (freqDigits i)) ∧
    P X (fun i => innerPhaseLin (inp i) (ℓ i) (c i) (alphas i) (freqDigits i)) ∧
    P X (fun i => innerPhaseConst (inp i) (ℓ i) (c i) (alphas i) (freqDigits i)) := by
  have hpadLen_S : Small X (fun i => (inp i).padLen) :=
    (P.ni_pad hinp).length_small.congr fun i => (hvalid i).pad_len_eq
  have hdim := P.ni_dim hinp
  have hsdim : Small X (fun i => (inp i).dim) := hpadLen_S.mono fun i => (hvalid i).pad_dom_dim
  have hbases := P.ni_bases hinp
  have hqt := P.ni_quadTables hinp
  have hqChar : P X (fun i => ((c i : ℚ) / ((ℓ i - 1 : ℕ) : ℚ))) :=
    hc.qnat.qdiv (hℓ.nsub (P.const X 1)).qnat
  have hhalf : P X (fun i => ((((ℓ i - 1) / 2 : ℕ) : ℚ))) :=
    ((hℓ.nsub (P.const X 1)).ndiv (P.const X 2)).qnat
  have defBT : BaseTermData := ⟨[], ⟨0, [], [], []⟩⟩
  have defQT : QuadTableData := ⟨⟨0, [], [], []⟩, 0, []⟩
  refine ⟨?_, ?_, ?_⟩
  · -- `innerPhaseMat`
    refine Program.fin_matrix hdim hsdim hdim hsdim fun {_ Y σ} hσ r c' hr hc' => ?_
    have h1 : P Y (fun t => ∑ k : Fin (inp (σ t)).bases.length,
        ((alphas (σ t)).getD k.val 0 : ℚ) * ((inp (σ t)).bases[k.val]'k.isLt).exp.matQ (inp (σ t)).dim (r t) (c' t)) := by
      refine (hbases.pull hσ).length.qsumFin (hbases.pull hσ).length_small fun {_ _ τ} hτ k hk => ?_
      have hbt := (hbases.pull (hσ.trans hτ)).listGetD hk.finVal (P.const _ defBT)
      have ha_k := ((ha.pull (hσ.trans hτ)).listGetD hk.finVal (P.const _ 0)).qnat
      have hmq := P.qf_matQ_entry (P.bt_exp hbt) (hr.pull hτ).finVal (hc'.pull hτ).finVal
      exact (ha_k.qmul hmq).congr fun t => by
        rw [List.getD_eq_getElem _ _ (k t).isLt]; rfl
    have h2 : P Y (fun t => ∑ j : Fin (inp (σ t)).quadTables.length,
        ((freqDigits (σ t)).getD j.val 0 : ℚ) /
          ((8 * (inp (σ t)).quadTables.length * (((inp (σ t)).quadTables[j.val]'j.isLt).cutoff + 1) : ℕ) : ℚ) *
          ((inp (σ t)).quadTables[j.val]'j.isLt).qForm.matQ (inp (σ t)).dim (r t) (c' t)) := by
      refine (hqt.pull hσ).length.qsumFin (hqt.pull hσ).length_small fun {_ _ τ} hτ j hj => ?_
      have hq := (hqt.pull (hσ.trans hτ)).listGetD hj.finVal (P.const _ defQT)
      have hf_j := ((hf.pull (hσ.trans hτ)).listGetD hj.finVal (P.const _ 0)).qnat
      have hden := (((P.const _ 8).nmul (hqt.pull (hσ.trans hτ)).length).nmul
        ((P.qt_cutoff hq).nadd (P.const _ 1))).qnat
      have hmq := P.qf_matQ_entry (P.qt_qForm hq) (hr.pull hτ).finVal (hc'.pull hτ).finVal
      exact ((hf_j.qdiv hden).qmul hmq).congr fun t => by
        rw [List.getD_eq_getElem _ _ (j t).isLt]; rfl
    exact (((hqChar.pull hσ).qmul h1).qadd h2).congr fun _ => rfl
  · -- `innerPhaseLin`
    refine Program.fin_vec hdim hsdim fun {_ Y σ} hσ r hr => ?_
    have hsgn := ((P.ni_signLin (hinp.pull hσ)).listGetD hr.finVal (P.const _ (0 : ℤ))).qint
    have h1 : P Y (fun t => ∑ k : Fin (inp (σ t)).bases.length,
        ((alphas (σ t)).getD k.val 0 : ℚ) * ((inp (σ t)).bases[k.val]'k.isLt).exp.linQ (inp (σ t)).dim (r t)) := by
      refine (hbases.pull hσ).length.qsumFin (hbases.pull hσ).length_small fun {_ _ τ} hτ k hk => ?_
      have hbt := (hbases.pull (hσ.trans hτ)).listGetD hk.finVal (P.const _ defBT)
      have ha_k := ((ha.pull (hσ.trans hτ)).listGetD hk.finVal (P.const _ 0)).qnat
      have hlq := P.qf_linQ_entry (P.bt_exp hbt) (hr.pull hτ).finVal
      exact (ha_k.qmul hlq).congr fun t => by
        rw [List.getD_eq_getElem _ _ (k t).isLt]; rfl
    have h2 : P Y (fun t => ∑ j : Fin (inp (σ t)).quadTables.length,
        ((freqDigits (σ t)).getD j.val 0 : ℚ) /
          ((8 * (inp (σ t)).quadTables.length * (((inp (σ t)).quadTables[j.val]'j.isLt).cutoff + 1) : ℕ) : ℚ) *
          ((inp (σ t)).quadTables[j.val]'j.isLt).qForm.linQ (inp (σ t)).dim (r t)) := by
      refine (hqt.pull hσ).length.qsumFin (hqt.pull hσ).length_small fun {_ _ τ} hτ j hj => ?_
      have hq := (hqt.pull (hσ.trans hτ)).listGetD hj.finVal (P.const _ defQT)
      have hf_j := ((hf.pull (hσ.trans hτ)).listGetD hj.finVal (P.const _ 0)).qnat
      have hden := (((P.const _ 8).nmul (hqt.pull (hσ.trans hτ)).length).nmul
        ((P.qt_cutoff hq).nadd (P.const _ 1))).qnat
      have hlq := P.qf_linQ_entry (P.qt_qForm hq) (hr.pull hτ).finVal
      exact ((hf_j.qdiv hden).qmul hlq).congr fun t => by
        rw [List.getD_eq_getElem _ _ (j t).isLt]; rfl
    exact (((hqChar.pull hσ).qmul (((hhalf.pull hσ).qmul hsgn).qadd h1)).qadd h2).congr fun _ => rfl
  · -- `innerPhaseConst`
    have hsgn := (P.ni_signConst hinp).qint
    have h1 : P X (fun t => ∑ k : Fin (inp t).bases.length,
        ((alphas t).getD k.val 0 : ℚ) * ((inp t).bases[k.val]'k.isLt).exp.constQ) := by
      refine hbases.length.qsumFin hbases.length_small fun {_ _ τ} hτ k hk => ?_
      have hbt := (hbases.pull hτ).listGetD hk.finVal (P.const _ defBT)
      have ha_k := ((ha.pull hτ).listGetD hk.finVal (P.const _ 0)).qnat
      have hcq := (P.qf_const (P.bt_exp hbt)).qint
      exact (ha_k.qmul hcq).congr fun t => by
        rw [List.getD_eq_getElem _ _ (k t).isLt]; rfl
    have h2 : P X (fun t => ∑ j : Fin (inp t).quadTables.length,
        ((freqDigits t).getD j.val 0 : ℚ) /
          ((8 * (inp t).quadTables.length * (((inp t).quadTables[j.val]'j.isLt).cutoff + 1) : ℕ) : ℚ) *
          ((inp t).quadTables[j.val]'j.isLt).qForm.constQ) := by
      refine hqt.length.qsumFin hqt.length_small fun {_ _ τ} hτ j hj => ?_
      have hq := (hqt.pull hτ).listGetD hj.finVal (P.const _ defQT)
      have hf_j := ((hf.pull hτ).listGetD hj.finVal (P.const _ 0)).qnat
      have hden := (((P.const _ 8).nmul (hqt.pull hτ).length).nmul
        ((P.qt_cutoff hq).nadd (P.const _ 1))).qnat
      have hcq := (P.qf_const (P.qt_qForm hq)).qint
      exact ((hf_j.qdiv hden).qmul hcq).congr fun t => by
        rw [List.getD_eq_getElem _ _ (j t).isLt]; rfl
    exact ((hqChar.qmul ((hhalf.qmul hsgn).qadd h1)).qadd h2).congr fun _ => rfl

theorem P.innerFreqRadices {I : Type} {X : I → Tree} {inp : I → NodeInput} (hinp : P X inp) :
    P X (fun i => innerFreqRadices (inp i)) := by
  unfold InnerStepPT.innerFreqRadices
  refine (P.ni_quadTables hinp).map fun {_ _ _} hσ _ _ ht => ?_
  exact ((P.const _ 8).nmul (P.ni_quadTables (hinp.pull hσ)).length).nmul ((P.qt_cutoff ht).nadd (P.const _ 1))

private theorem P.intModToNat {I : Type} {X : I → Tree} {a : I → ℤ} {m : I → ℕ}
    (ha : P X a) (hm : P X m) (hm_pos : ∀ i, 0 < m i) :
    P X (fun i => (a i % (m i : ℤ)).toNat) :=
  (ha.imod hm.intCast).natAbs.congr fun i => by
    have hnn := Int.emod_nonneg (a i) (Nat.cast_ne_zero.mpr (hm_pos i).ne')
    omega

theorem P.innerProdCoeff {I : Type} {X : I → Tree} {inp : I → NodeInput} {ℓ : I → ℕ}
    {freqDigits : I → List ℕ}
    (hinp : P X inp) (hvalid : ∀ i, (inp i).Valid)
    (hℓ : P X ℓ) (hℓ_pos : ∀ i, 0 < ℓ i) (hℓ_le : ∀ i, ℓ i ≤ (inp i).primeSearchLimit)
    (hf : P X freqDigits)
    (hf_lt : ∀ i (j : Fin (inp i).quadTables.length),
      (freqDigits i).getD j.val 0 < 8 * (inp i).quadTables.length * (((inp i).quadTables[j.val]'j.isLt).cutoff + 1)) :
    P X (fun i => innerProdCoeff (inp i) (ℓ i) (freqDigits i)) := by
  obtain ⟨_, hpsl, _, hPf, _, hwinM, _, _, haxP, _, hsPf, hswinM, _, _, hsaxP⟩ :=
    P.nodeInputParams hinp hvalid
  have hqt := P.ni_quadTables hinp
  have hLs := P.innerFreqRadices hinp
  have hms : P X (fun i => innerCutoffs (inp i)) :=
    hqt.map fun {_ _ _} _ _ _ ht => P.qt_cutoff ht
  have has : P X (fun i => innerModWeights (inp i) (ℓ i)) := by
    unfold innerModWeights
    refine hqt.map fun {_ _ σ} hσ _ _ ht => ?_
    refine (P.qt_weights ht).map fun {_ _ τ} hτ _ _ hw => ?_
    exact (P.intModToNat hw (hℓ.pull (hσ.trans hτ)) fun t => hℓ_pos (σ (τ t))).intCast
  have haB := (hpsl.nadd (P.const X 1)).size
  have hsaB := (hpsl.nadd (P.const X 1)).bitSize
  -- `mMax i := (encode (inp i)).width` is trivially `Small X`!
  have hsmMax : Small X (fun i => (encode (inp i)).width) := by
    obtain ⟨k, hk⟩ := hinp.width
    exact ⟨k, hk⟩
  unfold InnerStepPT.innerProdCoeff
  refine DampedFilterPT.P.approxProdCoeff hPf hsPf hLs hms has hf haB hsaB haxP hsaxP hwinM hswinM
    hsmMax ?_ ?_ ?_ ?_ ?_
  · intro i k hk
    simp only [innerCutoffs, List.length_map] at hk
    rw [List.getD_eq_getElem (innerCutoffs (inp i)) _ (by simp [innerCutoffs, hk])]
    simp only [innerCutoffs, List.getElem_map]
    exact quadTables_cutoff_le_width (hvalid i) hk
  · intro i k
    have hk : k.val < (inp i).quadTables.length := by simpa [innerCutoffs] using k.isLt
    rw [List.getD_eq_getElem (innerCutoffs (inp i)) _ (by simp [innerCutoffs, hk]),
      List.getD_eq_getElem (InnerStepPT.innerFreqRadices (inp i)) _ (by simp [InnerStepPT.innerFreqRadices, hk])]
    simp only [innerCutoffs, InnerStepPT.innerFreqRadices, List.getElem_map]
    have hh := (hvalid i).tables_nonempty
    nlinarith only [hh]
  · intro i k
    have hk : k.val < (inp i).quadTables.length := by simpa [innerCutoffs] using k.isLt
    rw [List.getD_eq_getElem (InnerStepPT.innerFreqRadices (inp i)) _ (by simp [InnerStepPT.innerFreqRadices, hk])]
    simp only [InnerStepPT.innerFreqRadices, List.getElem_map]
    exact hf_lt i ⟨k.val, hk⟩
  · intro i k j _
    have hk : k.val < (inp i).quadTables.length := by simpa [innerCutoffs] using k.isLt
    rw [List.getD_eq_getElem (innerModWeights (inp i) (ℓ i)) _ (by simp [innerModWeights, hk])]
    simp only [innerModWeights, List.getElem_map]
    by_cases hj : j < ((inp i).quadTables[k.val]'hk).weights.length
    · rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map]
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      have hℓ_posZ : (0 : ℤ) < (ℓ i : ℤ) := Nat.cast_pos.mpr (hℓ_pos i)
      have hlt := Int.emod_lt_of_pos (((inp i).quadTables[k.val]'hk).weights[j]'hj) hℓ_posZ
      have hnn := Int.emod_nonneg (((inp i).quadTables[k.val]'hk).weights[j]'hj) hℓ_posZ.ne'
      have h1 : ((((inp i).quadTables[k.val]'hk).weights[j]'hj % (ℓ i : ℤ)).toNat : ℕ) < ℓ i := by omega
      have h2 : ℓ i < 2 ^ ((inp i).primeSearchLimit + 1).size :=
        (Nat.lt_succ_of_le (hℓ_le i)).trans (Nat.lt_size_self _)
      exact_mod_cast (h1.trans h2).le
    · rw [List.getD_eq_default _ _ (by simp only [List.length_map]; exact Nat.le_of_not_lt hj)]
      simp only [abs_zero]
      exact pow_nonneg (by norm_num) _
  · intro i
    simp only [innerCutoffs, innerAxisPrec, List.length_map]
    omega

theorem P.innerLeafTerm {I : Type} {X : I → Tree} {inp : I → NodeInput} {ℓ c : I → ℕ}
    {alphas freqDigits scaleDigits : I → List ℕ}
    (hinp : P X inp) (hvalid : ∀ i, (inp i).Valid)
    (hℓ : P X ℓ) (hc : P X c) (ha : P X alphas) (hf : P X freqDigits) (hsd : P X scaleDigits)
    (hsd_lt : ∀ i (q : Fin (inp i).affIntervals.length),
      (scaleDigits i).getD q.val 0 < 1 + 2 * jwLevels (inp i) q) :
    P X (fun i => innerLeafTerm (inp i) (ℓ i) (c i) (alphas i) (freqDigits i) (scaleDigits i)) := by
  have hpadLen_S : Small X (fun i => (inp i).padLen) :=
    (P.ni_pad hinp).length_small.congr fun i => (hvalid i).pad_len_eq
  obtain ⟨hA, hβ, hγ⟩ := P.innerGauss hinp hvalid
  obtain ⟨hC, hb, hc0⟩ := P.innerPhase hinp hvalid hℓ hc ha hf
  have hwinM := (P.nodeInputParams hinp hvalid).2.2.2.2.2.1
  have hswinM := (P.nodeInputParams hinp hvalid).2.2.2.2.2.2.2.2.2.2.2.1
  have haffLen := (P.ni_affIntervals hinp).length
  have hcond : P X (fun i => decide ((inp i).affIntervals.length = 0)) := haffLen.eq (P.const X 0)
  refine hcond.branch ?_ ?_
  · have hσ := Sub.restrict X (fun i => decide ((inp i).affIntervals.length = 0) = true)
    have hs4 : Small (fun i : { i // decide ((inp i).affIntervals.length = 0) = true } => X i.val)
        (fun i => 2 ^ (4 * (inp i.val).dim)) :=
      (hpadLen_S.pull hσ).mono fun i => by
        have hd := (hvalid i.val).pad_dom_gauss
        unfold NodeInput.maxGaussDim at hd
        rw [if_pos (of_decide_eq_true i.property)] at hd
        exact hd
    exact (DampedFilterPT.P.evalQuadGaussAffine (P.ni_dim (hinp.pull hσ)) hs4
      (hA.pull hσ) (fun i => (innerGauss_valid (hvalid i.val)).1)
      (hβ.pull hσ) (hγ.pull hσ) (hC.pull hσ) (hb.pull hσ) (hc0.pull hσ)
      ((hwinM.pull hσ).nadd (P.const _ 1)) (hswinM.pull hσ).succ).congr fun i => by
        unfold InnerStepPT.innerLeafTerm
        rw [if_pos (of_decide_eq_true i.property)]
  · have hσ := Sub.restrict X (fun i => decide ((inp i).affIntervals.length = 0) = false)
    exact (JointWindowPT.P.approxDoubleExt (hinp.pull hσ) (fun i => hvalid i.val)
      (fun i => Nat.pos_of_ne_zero (of_decide_eq_false i.property))
      (hA.pull hσ) (hβ.pull hσ) (hγ.pull hσ) (hC.pull hσ) (hb.pull hσ) (hc0.pull hσ)
      (hsd.pull hσ) (fun i => hsd_lt i.val)
      (fun i => (innerGauss_valid (hvalid i.val)).1)
      (fun i => (innerGauss_valid (hvalid i.val)).2.1)
      (fun i => (innerGauss_valid (hvalid i.val)).2.2.1)
      (fun i => (innerGauss_valid (hvalid i.val)).2.2.2)).congr fun i => by
        unfold InnerStepPT.innerLeafTerm
        rw [if_neg (of_decide_eq_false i.property)]

/-! ## Section 3: `InnerState`, `innerInit`, `innerStep`, `innerFinalize` -/

/-- Complete state of the single-loop left-zone inner machine. -/
structure InnerState where
  done : Bool
  inp : NodeInput
  primes : List ℕ
  pIdx : ℕ
  xIdx : ℕ
  cIdx : ℕ
  freqDigits : List ℕ
  scaleDigits : List ℕ
  scaleAcc : ℚ × ℚ
  freqAcc : ℚ × ℚ
  cAcc : ℚ × ℚ
  ys : List ℕ
  M_crt : ℕ
  coeffs_crt : List ℕ
  deriving DecidableEq

instance : Pack InnerState where
  encode st := encode (
    ((st.done, st.inp, st.primes, st.pIdx), (st.xIdx, st.cIdx, st.freqDigits, st.scaleDigits)),
    ((st.scaleAcc, st.freqAcc, st.cAcc), (st.ys, st.M_crt, st.coeffs_crt)))

section StatePack
variable {I : Type} {X : I → Tree} {st : I → InnerState}

theorem P.st_done (h : P X st) : P X (fun i => (st i).done) := P.of_raw h.raw.left.left.left
theorem P.st_inp (h : P X st) : P X (fun i => (st i).inp) := P.of_raw h.raw.left.left.right.left
theorem P.st_primes (h : P X st) : P X (fun i => (st i).primes) := P.of_raw h.raw.left.left.right.right.left
theorem P.st_pIdx (h : P X st) : P X (fun i => (st i).pIdx) := P.of_raw h.raw.left.left.right.right.right
theorem P.st_xIdx (h : P X st) : P X (fun i => (st i).xIdx) := P.of_raw h.raw.left.right.left
theorem P.st_cIdx (h : P X st) : P X (fun i => (st i).cIdx) := P.of_raw h.raw.left.right.right.left
theorem P.st_freqDigits (h : P X st) : P X (fun i => (st i).freqDigits) := P.of_raw h.raw.left.right.right.right.left
theorem P.st_scaleDigits (h : P X st) : P X (fun i => (st i).scaleDigits) := P.of_raw h.raw.left.right.right.right.right
theorem P.st_scaleAcc (h : P X st) : P X (fun i => (st i).scaleAcc) := P.of_raw h.raw.right.left.left
theorem P.st_freqAcc (h : P X st) : P X (fun i => (st i).freqAcc) := P.of_raw h.raw.right.left.right.left
theorem P.st_cAcc (h : P X st) : P X (fun i => (st i).cAcc) := P.of_raw h.raw.right.left.right.right
theorem P.st_ys (h : P X st) : P X (fun i => (st i).ys) := P.of_raw h.raw.right.right.left
theorem P.st_M_crt (h : P X st) : P X (fun i => (st i).M_crt) := P.of_raw h.raw.right.right.right.left
theorem P.st_coeffs_crt (h : P X st) : P X (fun i => (st i).coeffs_crt) := P.of_raw h.raw.right.right.right.right

theorem P.mkInnerState {dn : I → Bool} {inp : I → NodeInput} {pr : I → List ℕ}
    {pI xI cI : I → ℕ} {fD sD : I → List ℕ} {sA fA cA : I → ℚ × ℚ}
    {ys : I → List ℕ} {Mc : I → ℕ} {cc : I → List ℕ}
    (hdn : P X dn) (hinp : P X inp) (hpr : P X pr) (hpI : P X pI)
    (hxI : P X xI) (hcI : P X cI) (hfD : P X fD) (hsD : P X sD)
    (hsA : P X sA) (hfA : P X fA) (hcA : P X cA) (hys : P X ys)
    (hMc : P X Mc) (hcc : P X cc) :
    P X (fun i => InnerState.mk (dn i) (inp i) (pr i) (pI i) (xI i) (cI i)
      (fD i) (sD i) (sA i) (fA i) (cA i) (ys i) (Mc i) (cc i)) :=
  ((hdn.pair (hinp.pair (hpr.pair hpI))).pair (hxI.pair (hcI.pair (hfD.pair hsD)))).pair
    ((hsA.pair (hfA.pair hcA)).pair (hys.pair (hMc.pair hcc)))

end StatePack

/-- Structural validity predicate for `InnerState` (preserved across every `innerStep`). -/
structure InnerState.Valid (st : InnerState) : Prop where
  inp_valid : st.inp.Valid
  primes_eq : st.primes = auxPrimes st.inp
  pIdx_le : st.pIdx ≤ st.primes.length
  done_iff : st.done = decide (st.pIdx = st.primes.length)
  xIdx_lt : st.pIdx < st.primes.length → st.xIdx < st.inp.degBound + 1
  cIdx_lt : st.pIdx < st.primes.length → st.cIdx < (st.primes.getD st.pIdx 3) - 1
  freq_len : st.freqDigits.length = st.inp.quadTables.length
  freq_lt : ∀ j : Fin st.inp.quadTables.length,
    st.freqDigits.getD j.val 0 < 8 * st.inp.quadTables.length * ((st.inp.quadTables[j.val]'j.isLt).cutoff + 1)
  scale_len : st.scaleDigits.length = st.inp.affIntervals.length
  scale_lt : ∀ q : Fin st.inp.affIntervals.length,
    st.scaleDigits.getD q.val 0 < 1 + 2 * jwLevels st.inp q

/-- Initial state before entering the inner loop. -/
def innerInit (inp : NodeInput) : InnerState :=
  let primes := auxPrimes inp
  { done := decide (primes.length = 0)
    inp := inp
    primes := primes
    pIdx := 0
    xIdx := 0
    cIdx := 0
    freqDigits := odometerZero (innerFreqRadices inp)
    scaleDigits := odometerZero (jwScaleRadices inp)
    scaleAcc := cZero
    freqAcc := cZero
    cAcc := cZero
    ys := []
    M_crt := 1
    coeffs_crt := List.replicate (inp.degBound + 1) 0 }

/-- Helper: record `y` at point `x = st.xIdx` for prime `ℓ`, advancing `xIdx` (or performing
Lagrange interpolation + CRT merge and advancing `pIdx` when `xIdx + 1 = inp.degBound + 1`). -/
def innerFinishPoint (st : InnerState) (ℓ y : ℕ) : InnerState :=
  let inp := st.inp
  let ys' := st.ys ++ [y]
  if st.xIdx + 1 < inp.degBound + 1 then
    { st with
      xIdx := st.xIdx + 1
      cIdx := 0
      freqDigits := odometerZero (innerFreqRadices inp)
      scaleDigits := odometerZero (jwScaleRadices inp)
      scaleAcc := cZero
      freqAcc := cZero
      cAcc := cZero
      ys := ys' }
  else
    let cℓ := lagrangePolyMod ℓ ys'
    let merged := crtMerge st.M_crt ℓ st.coeffs_crt cℓ
    let pNext := st.pIdx + 1
    { st with
      done := decide (pNext = st.primes.length)
      pIdx := pNext
      xIdx := 0
      cIdx := 0
      freqDigits := odometerZero (innerFreqRadices inp)
      scaleDigits := odometerZero (jwScaleRadices inp)
      scaleAcc := cZero
      freqAcc := cZero
      cAcc := cZero
      ys := []
      M_crt := merged.1
      coeffs_crt := merged.2 }

/-- Single tick of the left-zone inner machine. -/
def innerStep (st : InnerState) : InnerState :=
  if st.done then st
  else
    let inp := st.inp
    let ℓ := st.primes.getD st.pIdx 3
    if anyBaseZeroMod inp ℓ st.xIdx then
      innerFinishPoint st ℓ 0
    else
      let g := findPrimRoot ℓ
      let alphas := baseDlogs inp ℓ g st.xIdx
      let leaf := innerLeafTerm inp ℓ st.cIdx alphas st.freqDigits st.scaleDigits
      let scaleAcc1 := dyadicRoundPair (cAdd st.scaleAcc leaf) (innerScalePrec inp)
      let scaleStep := odometerNext (jwScaleRadices inp) st.scaleDigits
      if scaleStep.1 then
        { st with scaleDigits := scaleStep.2, scaleAcc := scaleAcc1 }
      else
        let cHat := innerProdCoeff inp ℓ st.freqDigits
        let freqAcc1 := dyadicRoundPair (cAdd st.freqAcc (cMul cHat scaleAcc1)) (innerFreqPrec inp)
        let freqStep := odometerNext (innerFreqRadices inp) st.freqDigits
        if freqStep.1 then
          { st with
            freqDigits := freqStep.2
            scaleDigits := odometerZero (jwScaleRadices inp)
            scaleAcc := cZero
            freqAcc := freqAcc1 }
        else
          let wHat := approxFourierWeight ℓ g st.cIdx inp.windowPrecM
          let cAcc1 := dyadicRoundPair (cAdd st.cAcc (cMul wHat freqAcc1)) innerCPrec
          if st.cIdx + 1 < ℓ - 1 then
            { st with
              cIdx := st.cIdx + 1
              freqDigits := odometerZero (innerFreqRadices inp)
              scaleDigits := odometerZero (jwScaleRadices inp)
              scaleAcc := cZero
              freqAcc := cZero
              cAcc := cAcc1 }
          else
            let avgRe := cAcc1.1 / ((ℓ - 1 : ℕ) : ℚ)
            let y := ((roundQToInt avgRe) % (ℓ : ℤ)).toNat
            innerFinishPoint st ℓ y

/-- Finalize after the loop terminates: centered lift mod `M_crt` and reduce mod `(M₀, fRem)`. -/
def innerFinalize (st : InnerState) : List ℕ :=
  let coeffsZ := st.coeffs_crt.map (centeredLift st.M_crt)
  NodeTypes.polyRedMod st.inp.M₀ st.inp.fRem coeffsZ

/-! ### `BinaryPT.P` for `innerInit`, `innerStep`, `innerFinalize` -/

theorem P.innerInit {I : Type} {X : I → Tree} {inp : I → NodeInput}
    (hinp : P X inp) (hvalid : ∀ i, (inp i).Valid) :
    P X (fun i => innerInit (inp i)) := by
  have hpr := InnerMath.P.auxPrimes hinp hvalid
  have hdegB := (P.nodeInputParams hinp hvalid).1
  have hpadLen_S : Small X (fun i => (inp i).padLen) :=
    (P.ni_pad hinp).length_small.congr fun i => (hvalid i).pad_len_eq
  have hsdegB : Small X (fun i => (inp i).degBound + 1) := by
    have hpsl_S := (P.nodeInputParams hinp hvalid).2.2.2.2.2.2.2.2.2.1
    refine hpsl_S.mono fun i => ?_
    unfold NodeInput.primeSearchLimit
    have : (inp i).degBound ≤ max (inp i).degBound 2 := le_max_left _ _
    have h1 : 1 ≤ 1 + (max (inp i).degBound 2 + 1 + ((inp i).coeffBoundBits + 1)).size := by omega
    nlinarith only [this, h1]
  have hfrZ : P X (fun i => odometerZero (InnerStepPT.innerFreqRadices (inp i))) :=
    ((P.ni_quadTables hinp).length.ofFn (f := fun _ _ => (0 : ℕ)) (P.ni_quadTables hinp).length_small
      (fun {_ _ _} _ _ _ => P.const _ 0)).congr fun i => by
        simp only [odometerZero, InnerStepPT.innerFreqRadices, List.length_map, List.ofFn_const]
  have hscZ : P X (fun i => odometerZero (jwScaleRadices (inp i))) :=
    ((P.ni_affIntervals hinp).length.ofFn (f := fun _ _ => (0 : ℕ)) (P.ni_affIntervals hinp).length_small
      (fun {_ _ _} _ _ _ => P.const _ 0)).congr fun i => by
        simp only [odometerZero, jwScaleRadices, List.length_map, List.ofFn_const]
  have hcc0 : P X (fun i => List.replicate ((inp i).degBound + 1) 0) :=
    ((hdegB.nadd (P.const X 1)).ofFn (f := fun _ _ => (0 : ℕ)) hsdegB
      (fun {_ _ _} _ _ _ => P.const _ 0)).congr fun i => by simp only [List.ofFn_const]
  exact P.mkInnerState (hpr.length.eq (P.const X 0)) hinp hpr (P.const X 0)
    (P.const X 0) (P.const X 0) hfrZ hscZ
    (P.const X cZero) (P.const X cZero) (P.const X cZero)
    (P.const X ([] : List ℕ)) (P.const X 1) hcc0

theorem P.innerFinishPoint {I : Type} {X : I → Tree} {st : I → InnerState} {ℓ y : I → ℕ}
    (hst : P X st) (hvalid : ∀ i, (st i).Valid)
    (hℓ : P X ℓ) (hsℓ : Small X ℓ) (hℓ_pos : ∀ i, 0 < ℓ i) (hy : P X y) :
    P X (fun i => innerFinishPoint (st i) (ℓ i) (y i)) := by
  have hinp := P.st_inp hst
  have hdegB := (P.nodeInputParams hinp (fun i => (hvalid i).inp_valid)).1
  have hys' : P X (fun i => (st i).ys ++ [y i]) :=
    (P.st_ys hst).append (hy.cons (P.const X []))
  have hfrZ : P X (fun i => odometerZero (InnerStepPT.innerFreqRadices (st i).inp)) :=
    ((P.ni_quadTables hinp).length.ofFn (f := fun _ _ => (0 : ℕ)) (P.ni_quadTables hinp).length_small
      (fun {_ _ _} _ _ _ => P.const _ 0)).congr fun i => by
        simp only [odometerZero, InnerStepPT.innerFreqRadices, List.length_map, List.ofFn_const]
  have hscZ : P X (fun i => odometerZero (jwScaleRadices (st i).inp)) :=
    ((P.ni_affIntervals hinp).length.ofFn (f := fun _ _ => (0 : ℕ)) (P.ni_affIntervals hinp).length_small
      (fun {_ _ _} _ _ _ => P.const _ 0)).congr fun i => by
        simp only [odometerZero, jwScaleRadices, List.length_map, List.ofFn_const]
  have hbr1 : P X (fun i =>
      { st i with
        xIdx := (st i).xIdx + 1, cIdx := 0,
        freqDigits := odometerZero (InnerStepPT.innerFreqRadices (st i).inp),
        scaleDigits := odometerZero (jwScaleRadices (st i).inp),
        scaleAcc := cZero, freqAcc := cZero, cAcc := cZero,
        ys := (st i).ys ++ [y i] }) :=
    P.mkInnerState (P.st_done hst) hinp (P.st_primes hst) (P.st_pIdx hst)
      ((P.st_xIdx hst).nadd (P.const X 1)) (P.const X 0) hfrZ hscZ
      (P.const X cZero) (P.const X cZero) (P.const X cZero)
      hys' (P.st_M_crt hst) (P.st_coeffs_crt hst)
  have hcℓ := InnerMath.P.lagrangePolyMod hℓ hsℓ hℓ_pos hys'
  have hmerged := InnerMath.P.crtMerge (P.st_M_crt hst) hℓ hsℓ hℓ_pos (P.st_coeffs_crt hst) hcℓ
  have hpNext := (P.st_pIdx hst).nadd (P.const X 1)
  have hbr2 : P X (fun i =>
      { st i with
        done := decide ((st i).pIdx + 1 = (st i).primes.length),
        pIdx := (st i).pIdx + 1, xIdx := 0, cIdx := 0,
        freqDigits := odometerZero (InnerStepPT.innerFreqRadices (st i).inp),
        scaleDigits := odometerZero (jwScaleRadices (st i).inp),
        scaleAcc := cZero, freqAcc := cZero, cAcc := cZero,
        ys := [], M_crt := (crtMerge (st i).M_crt (ℓ i) (st i).coeffs_crt (lagrangePolyMod (ℓ i) ((st i).ys ++ [y i]))).1,
        coeffs_crt := (crtMerge (st i).M_crt (ℓ i) (st i).coeffs_crt (lagrangePolyMod (ℓ i) ((st i).ys ++ [y i]))).2 }) :=
    P.mkInnerState (hpNext.eq (P.st_primes hst).length) hinp (P.st_primes hst) hpNext
      (P.const X 0) (P.const X 0) hfrZ hscZ
      (P.const X cZero) (P.const X cZero) (P.const X cZero)
      (P.const X []) hmerged.fst hmerged.snd
  unfold InnerStepPT.innerFinishPoint
  exact (((P.st_xIdx hst).nadd (P.const X 1)).nlt (hdegB.nadd (P.const X 1))).ite hbr1 hbr2

theorem P.innerStep {I : Type} {X : I → Tree} {st : I → InnerState}
    (hst : P X st) (hvalid : ∀ i, (st i).Valid) :
    P X (fun i => innerStep (st i)) := by
  have hinp := P.st_inp hst
  have hV : ∀ i, (st i).inp.Valid := fun i => (hvalid i).inp_valid
  obtain ⟨_, _, _, _, _, hwinM, hscP, hfrP, _, hspsl, _, hswinM, hsscP, hsfrP, _⟩ :=
    P.nodeInputParams hinp hV
  have hjwRad := (P.jwParams hinp hV).2.2.1
  have hfrRad := P.innerFreqRadices hinp
  have hℓ : P X (fun i => (st i).primes.getD (st i).pIdx 3) :=
    (P.st_primes hst).listGetD (P.st_pIdx hst) (P.const X 3)
  have hℓ_pos : ∀ i, 0 < (st i).primes.getD (st i).pIdx 3 := fun i => by
    by_cases hlt : (st i).pIdx < (st i).primes.length
    · rw [List.getD_eq_getElem _ _ hlt]
      have hmem : (st i).primes[(st i).pIdx]'hlt ∈ auxPrimes (st i).inp := by
        rw [← (hvalid i).primes_eq]; exact List.getElem_mem hlt
      exact ((mem_auxPrimes_iff _ _).mp hmem).2.2.pos
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]; omega
  have hℓ_le_psl : ∀ i, (st i).primes.getD (st i).pIdx 3 ≤ (st i).inp.primeSearchLimit := fun i => by
    have hpsl3 : 3 ≤ (st i).inp.primeSearchLimit := by
      unfold NodeInput.primeSearchLimit
      have h1 : 2 ≤ max (st i).inp.degBound 2 := le_max_right _ _
      have h2 : 1 ≤ 1 + (max (st i).inp.degBound 2 + 1 + ((st i).inp.coeffBoundBits + 1)).size := by omega
      nlinarith only [h1, h2]
    by_cases hlt : (st i).pIdx < (st i).primes.length
    · rw [List.getD_eq_getElem _ _ hlt]
      have hmem : (st i).primes[(st i).pIdx]'hlt ∈ auxPrimes (st i).inp := by
        rw [← (hvalid i).primes_eq]; exact List.getElem_mem hlt
      exact ((mem_auxPrimes_iff _ _).mp hmem).2.1
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]; exact hpsl3
  have hsℓ : Small X (fun i => (st i).primes.getD (st i).pIdx 3) := hspsl.mono hℓ_le_psl
  have hfrZ : P X (fun i => odometerZero (InnerStepPT.innerFreqRadices (st i).inp)) :=
    ((P.ni_quadTables hinp).length.ofFn (f := fun _ _ => (0 : ℕ)) (P.ni_quadTables hinp).length_small
      (fun {_ _ _} _ _ _ => P.const _ 0)).congr fun i => by
        simp only [odometerZero, InnerStepPT.innerFreqRadices, List.length_map, List.ofFn_const]
  have hscZ : P X (fun i => odometerZero (jwScaleRadices (st i).inp)) :=
    ((P.ni_affIntervals hinp).length.ofFn (f := fun _ _ => (0 : ℕ)) (P.ni_affIntervals hinp).length_small
      (fun {_ _ _} _ _ _ => P.const _ 0)).congr fun i => by
        simp only [odometerZero, jwScaleRadices, List.length_map, List.ofFn_const]
  have hany0 := P.anyBaseZeroMod hinp hℓ hℓ_pos (P.st_xIdx hst)
  have hfin0 := P.innerFinishPoint hst hvalid hℓ hsℓ hℓ_pos (P.const X 0)
  have hg := InnerMath.P.findPrimRoot hℓ hsℓ
  have halphas := P.baseDlogs hinp hℓ hsℓ hℓ_pos hg (P.st_xIdx hst)
  have hleaf := P.innerLeafTerm hinp hV hℓ (P.st_cIdx hst) halphas (P.st_freqDigits hst)
    (P.st_scaleDigits hst) (fun i => (hvalid i).scale_lt)
  have hscaleAcc1 := P_dyadicRoundPair (P_cAdd (P.st_scaleAcc hst) hleaf) hscP hsscP
  have hscaleStep := DampedFilterPT.P.odometerNext hjwRad (P.st_scaleDigits hst) (fun i => by
    rw [(hvalid i).scale_len]; simp [jwScaleRadices])
  have hst_scale :=
    P.mkInnerState (P.st_done hst) hinp (P.st_primes hst) (P.st_pIdx hst) (P.st_xIdx hst)
      (P.st_cIdx hst) (P.st_freqDigits hst) hscaleStep.snd hscaleAcc1 (P.st_freqAcc hst)
      (P.st_cAcc hst) (P.st_ys hst) (P.st_M_crt hst) (P.st_coeffs_crt hst)
  have hcHat := P.innerProdCoeff hinp hV hℓ hℓ_pos hℓ_le_psl (P.st_freqDigits hst) (fun i => (hvalid i).freq_lt)
  have hfreqAcc1 := P_dyadicRoundPair (P_cAdd (P.st_freqAcc hst) (P_cMul hcHat hscaleAcc1)) hfrP hsfrP
  have hfreqStep := DampedFilterPT.P.odometerNext hfrRad (P.st_freqDigits hst) (fun i => by
    rw [(hvalid i).freq_len]; simp [InnerStepPT.innerFreqRadices])
  have hst_freq :=
    P.mkInnerState (P.st_done hst) hinp (P.st_primes hst) (P.st_pIdx hst) (P.st_xIdx hst)
      (P.st_cIdx hst) hfreqStep.snd hscZ (P.const X cZero) hfreqAcc1
      (P.st_cAcc hst) (P.st_ys hst) (P.st_M_crt hst) (P.st_coeffs_crt hst)
  have hwHat := InnerMath.P.approxFourierWeight hℓ hsℓ hg (P.st_cIdx hst) hwinM hswinM
  have hcAcc1 := P_dyadicRoundPair (P_cAdd (P.st_cAcc hst) (P_cMul hwHat hfreqAcc1))
    (P.const X innerCPrec) (Small.const X innerCPrec)
  have hst_c :=
    P.mkInnerState (P.st_done hst) hinp (P.st_primes hst) (P.st_pIdx hst) (P.st_xIdx hst)
      ((P.st_cIdx hst).nadd (P.const X 1)) hfrZ hscZ
      (P.const X cZero) (P.const X cZero) hcAcc1
      (P.st_ys hst) (P.st_M_crt hst) (P.st_coeffs_crt hst)
  have havgRe := hcAcc1.fst.qdiv (hℓ.nsub (P.const X 1)).qnat
  have hy_val := P.intModToNat (P.roundQToInt havgRe) hℓ hℓ_pos
  have hfin_y := P.innerFinishPoint hst hvalid hℓ hsℓ hℓ_pos hy_val
  have hbr_c := (((P.st_cIdx hst).nadd (P.const X 1)).nlt (hℓ.nsub (P.const X 1))).ite hst_c hfin_y
  have hbr_freq := hfreqStep.fst.bite hst_freq hbr_c
  have hbr_scale := hscaleStep.fst.bite hst_scale hbr_freq
  have hbr_nz := hany0.bite hfin0 hbr_scale
  exact ((P.st_done hst).bite hst hbr_nz).congr fun i => by
    unfold InnerStepPT.innerStep; rfl

theorem P.innerFinalize {I : Type} {X : I → Tree} {st : I → InnerState}
    (hst : P X st) (hvalid : ∀ i, (st i).Valid) :
    P X (fun i => innerFinalize (st i)) := by
  unfold InnerStepPT.innerFinalize
  have hcoeffsZ : P X (fun i => (st i).coeffs_crt.map (centeredLift (st i).M_crt)) := by
    refine (P.st_coeffs_crt hst).map fun {_ _ _} hσ _ _ hr => ?_
    unfold centeredLift
    exact (((P.const _ 2).nmul hr).nle ((P.st_M_crt hst).pull hσ)).ite hr.intCast
      (hr.intCast.isub ((P.st_M_crt hst).pull hσ).intCast)
  have hinp := P.st_inp hst
  have hMpos : ∀ i, 0 < (st i).inp.M₀ := fun i => by
    rw [(hvalid i).inp_valid.M₀_eq]
    exact pow_pos (hvalid i).inp_valid.p_prime.pos _
  exact NodeTypes.P.polyRedMod (P.ni_M₀ hinp) hMpos (P.ni_fRem hinp) hcoeffsZ

/-! ## Section 4: `BinaryPT.P` Width Extraction & Uniform State Width Bound -/

/-- For any rational `q : ℚ`, `|q| ≤ 2 ^ (encode q).width` (since `q.num.natAbs < 2 ^ width` and `q.den ≥ 1`). -/
theorem rat_abs_le_two_pow_width (q : ℚ) : |(q : ℝ)| ≤ (2 : ℝ) ^ (encode q).width := by
  have hnum_w : (encode q.num).width ≤ (encode q).width := by
    change (encode q.num).width ≤ (encode q.num).width + (encode q.den).width + 1
    omega
  have hnat_w : q.num.natAbs.size ≤ (encode q.num).width := by
    rw [width_encode_int]; omega
  have hlt : q.num.natAbs < 2 ^ (encode q.num).width :=
    (Nat.lt_size_self q.num.natAbs).trans_le (Nat.pow_le_pow_right (by decide) hnat_w)
  have hlt' : q.num.natAbs < 2 ^ (encode q).width :=
    hlt.trans_le (Nat.pow_le_pow_right (by decide) hnum_w)
  have hq : |(q : ℝ)| = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
    rw [Rat.cast_def, abs_div, abs_of_pos (a := (q.den : ℝ)) (Nat.cast_pos.mpr q.pos),
      ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [hq]
  have hden1 : (1 : ℝ) ≤ (q.den : ℝ) := by exact_mod_cast q.pos
  exact (div_le_self (Nat.cast_nonneg _) hden1).trans (by exact_mod_cast hlt'.le)

/-- For any `ℚ × ℚ`, both coordinates have absolute value `≤ 2 ^ (encode z).width`. -/
theorem qpair_coords_le_two_pow_width (z : ℚ × ℚ) :
    |(z.1 : ℝ)| ≤ (2 : ℝ) ^ (encode z).width ∧ |(z.2 : ℝ)| ≤ (2 : ℝ) ^ (encode z).width := by
  have h1 : (encode z.1).width ≤ (encode z).width := by
    change (encode z.1).width ≤ (encode z.1).width + (encode z.2).width + 1; omega
  have h2 : (encode z.2).width ≤ (encode z).width := by
    change (encode z.2).width ≤ (encode z.1).width + (encode z.2).width + 1; omega
  exact ⟨(rat_abs_le_two_pow_width z.1).trans (pow_le_pow_right₀ (by norm_num) h1),
    (rat_abs_le_two_pow_width z.2).trans (pow_le_pow_right₀ (by norm_num) h2)⟩

/-- Norm bound after one dyadic-rounded addition: `|dyadicRound (a + b) p| ≤ |a| + |b| + 1`. -/
theorem dyadicRound_add_abs_le (a b : ℚ) (p : ℕ) :
    |((dyadicRound (a + b) p : ℚ) : ℝ)| ≤ |(a : ℝ)| + |(b : ℝ)| + 1 := by
  have herr := dyadicRound_error (a + b) p
  have h1 : (1 : ℝ) / (2 : ℝ) ^ p ≤ 1 :=
    (div_le_one (pow_pos (by norm_num) _)).mpr (one_le_pow₀ (by norm_num))
  have htri := abs_sub_abs_le_abs_sub ((dyadicRound (a + b) p : ℚ) : ℝ) ((a + b : ℚ) : ℝ)
  have hab : |((a + b : ℚ) : ℝ)| ≤ |(a : ℝ)| + |(b : ℝ)| := by
    rw [Rat.cast_add]; exact abs_add_le _ _
  linarith only [herr, h1, htri, hab]

/-- Global polynomial width bound on `innerLeafTerm`, `innerProdCoeff`, and `approxFourierWeight`
over ALL valid inputs `(inp, ℓ, x, c, freqDigits, scaleDigits)`! -/
theorem leaf_prod_weight_width_poly :
    ∃ K : ℕ, ∀ (inp : NodeInput), inp.Valid →
      ∀ (ℓ : ℕ), ℓ ∈ auxPrimes inp →
      ∀ (x c : ℕ), x ≤ inp.degBound → c < ℓ - 1 →
      ∀ (freqDigits scaleDigits : List ℕ),
        freqDigits.length = inp.quadTables.length →
        (∀ j : Fin inp.quadTables.length,
          freqDigits.getD j.val 0 < 8 * inp.quadTables.length * ((inp.quadTables[j.val]'j.isLt).cutoff + 1)) →
        scaleDigits.length = inp.affIntervals.length →
        (∀ q : Fin inp.affIntervals.length,
          scaleDigits.getD q.val 0 < 1 + 2 * jwLevels inp q) →
        let g := findPrimRoot ℓ
        let alphas := baseDlogs inp ℓ g x
        (encode (innerLeafTerm inp ℓ c alphas freqDigits scaleDigits)).width ≤ ((encode inp).width + 2) ^ K ∧
        (encode (innerProdCoeff inp ℓ freqDigits)).width ≤ ((encode inp).width + 2) ^ K ∧
        (encode (approxFourierWeight ℓ g c inp.windowPrecM)).width ≤ ((encode inp).width + 2) ^ K := by
  -- Package the valid domain into a single index type `Idx` so `BinaryPT.P.width` yields uniform exponents!
  let Idx := { t : NodeInput × ℕ × ℕ × ℕ × List ℕ × List ℕ //
    t.1.Valid ∧ t.2.1 ∈ auxPrimes t.1 ∧ t.2.2.1 ≤ t.1.degBound ∧ t.2.2.2.1 < t.2.1 - 1 ∧
    t.2.2.2.2.1.length = t.1.quadTables.length ∧
    (∀ j : Fin t.1.quadTables.length,
      t.2.2.2.2.1.getD j.val 0 < 8 * t.1.quadTables.length * ((t.1.quadTables[j.val]'j.isLt).cutoff + 1)) ∧
    t.2.2.2.2.2.length = t.1.affIntervals.length ∧
    (∀ q : Fin t.1.affIntervals.length,
      t.2.2.2.2.2.getD q.val 0 < 1 + 2 * jwLevels t.1 q) }
  let X : Idx → Tree := fun s => encode s.val
  have hself : P X (fun s : Idx => s.val) := P.of_raw (P.input X)
  have hinp : P X (fun s : Idx => s.val.1) := hself.fst
  have hℓ : P X (fun s : Idx => s.val.2.1) := hself.snd.fst
  have hx : P X (fun s : Idx => s.val.2.2.1) := hself.snd.snd.fst
  have hc : P X (fun s : Idx => s.val.2.2.2.1) := hself.snd.snd.snd.fst
  have hf : P X (fun s : Idx => s.val.2.2.2.2.1) := hself.snd.snd.snd.snd.fst
  have hsd : P X (fun s : Idx => s.val.2.2.2.2.2) := hself.snd.snd.snd.snd.snd
  have hV : ∀ s : Idx, s.val.1.Valid := fun s => s.property.1
  have hℓ_pos : ∀ s : Idx, 0 < s.val.2.1 := fun s => ((mem_auxPrimes_iff _ _).mp s.property.2.1).2.2.pos
  have hℓ_le : ∀ s : Idx, s.val.2.1 ≤ s.val.1.primeSearchLimit := fun s =>
    ((mem_auxPrimes_iff _ _).mp s.property.2.1).2.1
  obtain ⟨_, _, _, _, _, hwinM, _, _, _, hspsl, _, hswinM, _, _, _⟩ := P.nodeInputParams hinp hV
  have hsℓ : Small X (fun s : Idx => s.val.2.1) := hspsl.mono hℓ_le
  have hg := InnerMath.P.findPrimRoot hℓ hsℓ
  have halphas := P.baseDlogs hinp hℓ hsℓ hℓ_pos hg hx
  have hP1 := P.innerLeafTerm hinp hV hℓ hc halphas hf hsd (fun s => s.property.2.2.2.2.2.2.2)
  have hP2 := P.innerProdCoeff hinp hV hℓ hℓ_pos hℓ_le hf (fun s => s.property.2.2.2.2.2.1)
  have hP3 := InnerMath.P.approxFourierWeight hℓ hsℓ hg hc hwinM hswinM
  obtain ⟨k1, hk1⟩ := hP1.width
  obtain ⟨k2, hk2⟩ := hP2.width
  obtain ⟨k3, hk3⟩ := hP3.width
  -- Also bound `(X s).width ≤ ((encode inp).width + 2)^kX` via `P.jwParams` + `P.nodeInputParams`!
  let Idx0 := { inp : NodeInput // inp.Valid }
  let X0 : Idx0 → Tree := fun s => encode s.val
  have hself0 : P X0 (fun s : Idx0 => s.val) := P.of_raw (P.input X0)
  have hV0 : ∀ s : Idx0, s.val.Valid := fun s => s.property
  have hpsl_S0 : Small X0 (fun s : Idx0 => s.val.primeSearchLimit) :=
    (P.nodeInputParams hself0 hV0).2.2.2.2.2.2.2.2.2.1
  have hlogNf_S0 : Small X0 (fun s : Idx0 => s.val.outerLogNf) :=
    (P.nodeInputParams hself0 hV0).2.2.2.2.2.2.2.2.2.2.2.1.mono fun s => by
      unfold NodeInput.windowPrecM; omega
  have hlogNG_S0 : Small X0 (fun s : Idx0 => jwLogNG s.val) :=
    (P.jwParams hself0 hV0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨kP, hkP⟩ := hpsl_S0
  obtain ⟨kF, hkF⟩ := hlogNf_S0
  obtain ⟨kG, hkG⟩ := hlogNG_S0
  let kB := max kP (max kF kG) + 5
  let kMax := max k1 (max k2 k3)
  refine ⟨kB * kMax + 2, fun inp hVi ℓ hℓm x c hxle hclt freqDigits scaleDigits hflen hflt hslen hslt => ?_⟩
  let s : Idx := ⟨(inp, ℓ, x, c, freqDigits, scaleDigits),
    ⟨hVi, hℓm, hxle, hclt, hflen, hflt, hslen, hslt⟩⟩
  have h1 := hk1 s
  have h2 := hk2 s
  have h3 := hk3 s
  -- Bound `(X s).width + 2 ≤ ((encode inp).width + 2) ^ kB`!
  have hW : (X s).width + 2 ≤ ((encode inp).width + 2) ^ kB := by
    have hpsl_le : inp.primeSearchLimit ≤ ((encode inp).width + 2) ^ kP := hkP ⟨inp, hVi⟩
    have hlogNf_le : inp.outerLogNf ≤ ((encode inp).width + 2) ^ kF := hkF ⟨inp, hVi⟩
    have hlogNG_le : jwLogNG inp ≤ ((encode inp).width + 2) ^ kG := hkG ⟨inp, hVi⟩
    have hℓ_le' : ℓ ≤ inp.primeSearchLimit := ((mem_auxPrimes_iff inp ℓ).mp hℓm).2.1
    have hw_ℓ : (encode ℓ).width ≤ inp.primeSearchLimit + 1 := by
      rw [width_encode_nat]; have := ShortBoxPT.nat_size_le_self ℓ; omega
    have hw_x : (encode x).width ≤ inp.primeSearchLimit + 1 := by
      rw [width_encode_nat]
      have hx_le : x ≤ inp.primeSearchLimit := by
        have hlt := ((mem_auxPrimes_iff inp ℓ).mp hℓm).1
        have := le_max_left inp.degBound 2
        omega
      have := ShortBoxPT.nat_size_le_self x; omega
    have hw_c : (encode c).width ≤ inp.primeSearchLimit + 1 := by
      rw [width_encode_nat]; have := ShortBoxPT.nat_size_le_self c; omega
    have hlist_bd : ∀ (l1 l2 : List ℕ), l1.length = l2.length →
        (∀ j : Fin l2.length, l1.getD j.val 0 < l2[j.val]'j.isLt) →
        (encode l1).width ≤ (l2.map Nat.size).sum + 2 * l2.length + 1 := by
      intro l1 l2
      induction l1 generalizing l2 with
      | nil =>
        intro hlen _; cases l2 with
        | nil => change (1 : ℕ) ≤ 0 + 0 + 1; omega
        | cons _ _ => simp at hlen
      | cons a as ih =>
        intro hlen hlt
        cases l2 with
        | nil => simp at hlen
        | cons b bs =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          have ha : a < b := by simpa using hlt ⟨0, by simp⟩
          have has := ih bs hlen fun j => by simpa using hlt j.succ
          have hwa : (encode a).width ≤ b.size + 1 := by
            rw [width_encode_nat]; exact Nat.succ_le_succ (Nat.size_le_size ha.le)
          have hcons : (encode (a :: as)).width = (encode a).width + (encode as).width + 1 := rfl
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          omega
    have hw_f : (encode freqDigits).width ≤ inp.quadTables.length + inp.outerLogNf + inp.quadTables.length + 1 := by
      have hf_eq := hlist_bd freqDigits (innerFreqRadices inp) (by rw [hflen, innerFreqRadices_length]) fun j => by
        have hj : j.val < inp.quadTables.length := by simpa [innerFreqRadices] using j.isLt
        simpa [innerFreqRadices] using hflt ⟨j.val, hj⟩
      have hsum_eq : ((innerFreqRadices inp).map Nat.size).sum = inp.outerLogNf := by
        unfold innerFreqRadices NodeInput.outerLogNf
        rw [List.map_map]; rfl
      rw [hsum_eq, innerFreqRadices_length] at hf_eq
      omega
    have hw_s : (encode scaleDigits).width ≤ jwLogNG inp + 2 * inp.affIntervals.length + 1 := by
      have hs_eq := hlist_bd scaleDigits (jwScaleRadices inp) (by rw [hslen]; simp [jwScaleRadices]) fun j => by
        have hj : j.val < inp.affIntervals.length := by simpa [jwScaleRadices] using j.isLt
        simpa [jwScaleRadices, jwLevels] using hslt ⟨j.val, hj⟩
      have hsum_eq : ((jwScaleRadices inp).map Nat.size).sum = jwLogNG inp := by
        unfold jwScaleRadices jwLogNG; rw [List.map_map]; rfl
      rw [hsum_eq] at hs_eq
      simpa [jwScaleRadices] using hs_eq
    have hqt_le : inp.quadTables.length ≤ (encode inp).width := by
      have h1 := list_length_le_width inp.quadTables
      have h2 : (encode inp.quadTables).width ≤ (encode inp).width := by
        simp only [encode, Tree.width]; omega
      omega
    have haff_le : inp.affIntervals.length ≤ (encode inp).width := by
      have h1 := list_length_le_width inp.affIntervals
      have h2 : (encode inp.affIntervals).width ≤ (encode inp).width := by
        simp only [encode, Tree.width]; omega
      omega
    have hX_expand : (X s).width = (encode inp).width +
        ((encode ℓ).width + ((encode x).width + ((encode c).width +
          ((encode freqDigits).width + (encode scaleDigits).width + 1) + 1) + 1) + 1) + 1 := rfl
    set m0 := max kP (max kF kG)
    have hW1 : (encode inp).width + 2 ≤ ((encode inp).width + 2) ^ (m0 + 1) := by
      have hge1 : 1 ≤ ((encode inp).width + 2) ^ m0 := Nat.one_le_pow _ _ (by omega)
      rw [Nat.pow_succ]; nlinarith only [hge1]
    have hp1 : inp.primeSearchLimit ≤ ((encode inp).width + 2) ^ m0 :=
      hpsl_le.trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    have hp2 : inp.outerLogNf ≤ ((encode inp).width + 2) ^ m0 :=
      hlogNf_le.trans (Nat.pow_le_pow_right (by omega) ((le_max_left _ _).trans (le_max_right _ _)))
    have hp3 : jwLogNG inp ≤ ((encode inp).width + 2) ^ m0 :=
      hlogNG_le.trans (Nat.pow_le_pow_right (by omega) ((le_max_right _ _).trans (le_max_right _ _)))
    have htot : (X s).width + 2 ≤ 16 * ((encode inp).width + 2) ^ (m0 + 1) := by
      have hge1 : 1 ≤ ((encode inp).width + 2) ^ m0 := Nat.one_le_pow _ _ (by omega)
      have hge2 : ((encode inp).width + 2) ^ m0 ≤ ((encode inp).width + 2) ^ (m0 + 1) := by
        rw [Nat.pow_succ]; nlinarith only [hge1]
      omega
    have h16 : 16 * ((encode inp).width + 2) ^ (m0 + 1) ≤ ((encode inp).width + 2) ^ kB := by
      have hkB_eq : kB = (m0 + 1) + 4 := rfl
      rw [hkB_eq, pow_add ((encode inp).width + 2) (m0 + 1) 4, mul_comm 16]
      have h16' : 16 ≤ ((encode inp).width + 2) ^ 4 := by
        calc 16 = 2 ^ 4 := by decide
          _ ≤ ((encode inp).width + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      exact Nat.mul_le_mul_left _ h16'
    exact htot.trans h16
  have hpow_mono : ∀ {k : ℕ}, k ≤ kMax → ((X s).width + 2) ^ k ≤ ((encode inp).width + 2) ^ (kB * kMax + 2) := by
    intro k hk
    calc ((X s).width + 2) ^ k
        ≤ (((encode inp).width + 2) ^ kB) ^ k := Nat.pow_le_pow_left hW k
      _ = ((encode inp).width + 2) ^ (kB * k) := (pow_mul _ _ _).symm
      _ ≤ ((encode inp).width + 2) ^ (kB * kMax + 2) :=
          Nat.pow_le_pow_right (by omega) (Nat.le_trans (Nat.mul_le_mul_left kB hk) (Nat.le_add_right _ 2))
  exact ⟨h1.trans (hpow_mono (le_max_left _ _)),
    h2.trans (hpow_mono ((le_max_left _ _).trans (le_max_right _ _))),
    h3.trans (hpow_mono ((le_max_right _ _).trans (le_max_right _ _)))⟩

end Sqrt12.InnerStepPT

#print axioms Sqrt12.InnerStepPT.innerAnyBaseZero_eval_eq_zero
#print axioms Sqrt12.InnerStepPT.roundQToInt_eq_round
#print axioms Sqrt12.InnerStepPT.P.innerInit
#print axioms Sqrt12.InnerStepPT.P.innerStep
#print axioms Sqrt12.InnerStepPT.P.innerFinalize
#print axioms Sqrt12.InnerStepPT.leaf_prod_weight_width_poly
