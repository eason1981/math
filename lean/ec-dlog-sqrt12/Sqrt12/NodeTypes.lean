import Sqrt12.PadicLift
import Sqrt12.PTKit
import Sqrt12.DampedFilter
import Sqrt12.JointWindows
import Sqrt12.NodeEval
import Sqrt12.QuadGaussPT
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Data Types, `Pack` Instances, and Specification for the Left-Zone Inner Machine (`NodeTypes`)

Defines the executable, `Pack`-encoded input representation (`NodeInput` and its components
`QuadFormData`, `BaseTermData`, `QuadTableData`, `AffIntervalData`), the exact mathematical
target polynomial `nodeTargetPoly : NodeInput → Polynomial ℤ` and its reduction
`nodeTargetRem : NodeInput → List ℕ`, the validity predicate `NodeInput.Valid`, the
ShortBox recursion schedule `shortBoxSchedule` with explicit `O(log log B₀)` depth bound,
and `nodeTargetRem_spec` connecting `nodeTargetRem` to `Sqrt12.PadicLift.LiftedRing`.
-/

namespace Sqrt12.NodeTypes

open Finset Polynomial Matrix
open ECSolve.TraceCRT.BinaryPT ECSolve.Integral ECSolve.Integral.Program
open Sqrt12.PTKit Sqrt12.QuadGaussPT Sqrt12.PadicLift

/-! ## Section 1: Core Data Structures & `Pack` Instances -/

/-- Integer-valued degree-≤2 polynomial in the integral binomial basis on `Fin dim → ℤ`:
`Q(z) = const + ∑_i lin[i] * z_i + ∑_i diagC2[i] * (z_i * (z_i - 1) / 2)
        + ∑_{i < j} cross[i][j] * z_i * z_j`. -/
structure QuadFormData where
  const : ℤ
  lin : List ℤ
  diagC2 : List ℤ
  cross : List (List ℤ)
  deriving DecidableEq

/-- A base polynomial `β(T) ∈ ℤ[T]` (coeffs in `[0, M₀)`, length `≤ m`) raised to a
quadratic integer exponent `exp(z) ≥ 1`. -/
structure BaseTermData where
  poly : List ℕ
  exp : QuadFormData
  deriving DecidableEq

/-- A nonnegative integer-valued quadratic constraint `J_i(z) ≤ cutoff` with integer weight
table `weights[J_i(z)]` (length `cutoff + 1`). -/
structure QuadTableData where
  qForm : QuadFormData
  cutoff : ℕ
  weights : List ℤ
  deriving DecidableEq

/-- An affine integer interval constraint `lo ≤ const + ∑_i coeffs[i] * z_i < lo + len`. -/
structure AffIntervalData where
  const : ℤ
  coeffs : List ℤ
  lo : ℤ
  len : ℕ
  deriving DecidableEq

/-- Complete self-contained node input passed across the zone boundary to the left-zone
inner machine (Lemma 10.2 / `cost.tex`). -/
structure NodeInput where
  p : ℕ
  e : ℕ
  M₀ : ℕ
  m : ℕ
  fRem : List ℕ
  dim : ℕ
  bases : List BaseTermData
  signConst : ℤ
  signLin : List ℤ
  quadTables : List QuadTableData
  affIntervals : List AffIntervalData
  boundC : ℕ
  totalExpBound : ℕ
  massBoundB : ℕ
  padLen : ℕ
  pad : List Bool
  deriving DecidableEq

instance : Pack QuadFormData where
  encode q := encode ((q.const, q.lin), (q.diagC2, q.cross))

instance : Pack BaseTermData where
  encode b := encode (b.poly, b.exp)

instance : Pack QuadTableData where
  encode t := encode (t.qForm, (t.cutoff, t.weights))

instance : Pack AffIntervalData where
  encode iv := encode ((iv.const, iv.coeffs), (iv.lo, iv.len))

instance : Pack NodeInput where
  encode inp := encode (
    ((inp.p, inp.e, inp.M₀, inp.m), (inp.fRem, inp.dim, inp.bases, inp.signConst)),
    ((inp.signLin, inp.quadTables, inp.affIntervals, inp.boundC),
     (inp.totalExpBound, inp.massBoundB, inp.padLen, inp.pad)))

section PackProjections

variable {I : Type} {X : I → Tree}

theorem P.mkQuadFormData {c : I → ℤ} {l d : I → List ℤ} {cr : I → List (List ℤ)}
    (hc : P X c) (hl : P X l) (hd : P X d) (hcr : P X cr) :
    P X (fun i => QuadFormData.mk (c i) (l i) (d i) (cr i)) :=
  (hc.pair hl).pair (hd.pair hcr)

theorem P.qf_const {q : I → QuadFormData} (h : P X q) : P X (fun i => (q i).const) :=
  P.of_raw h.raw.left.left
theorem P.qf_lin {q : I → QuadFormData} (h : P X q) : P X (fun i => (q i).lin) :=
  P.of_raw h.raw.left.right
theorem P.qf_diagC2 {q : I → QuadFormData} (h : P X q) : P X (fun i => (q i).diagC2) :=
  P.of_raw h.raw.right.left
theorem P.qf_cross {q : I → QuadFormData} (h : P X q) : P X (fun i => (q i).cross) :=
  P.of_raw h.raw.right.right

theorem P.mkBaseTermData {po : I → List ℕ} {ex : I → QuadFormData}
    (hpo : P X po) (hex : P X ex) :
    P X (fun i => BaseTermData.mk (po i) (ex i)) :=
  hpo.pair hex

theorem P.bt_poly {b : I → BaseTermData} (h : P X b) : P X (fun i => (b i).poly) :=
  P.of_raw h.raw.left
theorem P.bt_exp {b : I → BaseTermData} (h : P X b) : P X (fun i => (b i).exp) :=
  P.of_raw h.raw.right

theorem P.mkQuadTableData {qf : I → QuadFormData} {co : I → ℕ} {wt : I → List ℤ}
    (hqf : P X qf) (hco : P X co) (hwt : P X wt) :
    P X (fun i => QuadTableData.mk (qf i) (co i) (wt i)) :=
  hqf.pair (hco.pair hwt)

theorem P.qt_qForm {t : I → QuadTableData} (h : P X t) : P X (fun i => (t i).qForm) :=
  P.of_raw h.raw.left
theorem P.qt_cutoff {t : I → QuadTableData} (h : P X t) : P X (fun i => (t i).cutoff) :=
  P.of_raw h.raw.right.left
theorem P.qt_weights {t : I → QuadTableData} (h : P X t) : P X (fun i => (t i).weights) :=
  P.of_raw h.raw.right.right

theorem P.mkAffIntervalData {co : I → ℤ} {cf : I → List ℤ} {lo : I → ℤ} {ln : I → ℕ}
    (hco : P X co) (hcf : P X cf) (hlo : P X lo) (hln : P X ln) :
    P X (fun i => AffIntervalData.mk (co i) (cf i) (lo i) (ln i)) :=
  (hco.pair hcf).pair (hlo.pair hln)

theorem P.ai_const {iv : I → AffIntervalData} (h : P X iv) : P X (fun i => (iv i).const) :=
  P.of_raw h.raw.left.left
theorem P.ai_coeffs {iv : I → AffIntervalData} (h : P X iv) : P X (fun i => (iv i).coeffs) :=
  P.of_raw h.raw.left.right
theorem P.ai_lo {iv : I → AffIntervalData} (h : P X iv) : P X (fun i => (iv i).lo) :=
  P.of_raw h.raw.right.left
theorem P.ai_len {iv : I → AffIntervalData} (h : P X iv) : P X (fun i => (iv i).len) :=
  P.of_raw h.raw.right.right

theorem P.ni_p {inp : I → NodeInput} (h : P X inp) : P X (fun i => (inp i).p) :=
  P.of_raw h.raw.left.left.left
theorem P.ni_e {inp : I → NodeInput} (h : P X inp) : P X (fun i => (inp i).e) :=
  P.of_raw h.raw.left.left.right.left
theorem P.ni_M₀ {inp : I → NodeInput} (h : P X inp) : P X (fun i => (inp i).M₀) :=
  P.of_raw h.raw.left.left.right.right.left
theorem P.ni_m {inp : I → NodeInput} (h : P X inp) : P X (fun i => (inp i).m) :=
  P.of_raw h.raw.left.left.right.right.right
theorem P.ni_fRem {inp : I → NodeInput} (h : P X inp) : P X (fun i => (inp i).fRem) :=
  P.of_raw h.raw.left.right.left
theorem P.ni_dim {inp : I → NodeInput} (h : P X inp) : P X (fun i => (inp i).dim) :=
  P.of_raw h.raw.left.right.right.left
theorem P.ni_bases {inp : I → NodeInput} (h : P X inp) : P X (fun i => (inp i).bases) :=
  P.of_raw h.raw.left.right.right.right.left
theorem P.ni_signConst {inp : I → NodeInput} (h : P X inp) : P X (fun i => (inp i).signConst) :=
  P.of_raw h.raw.left.right.right.right.right
theorem P.ni_signLin {inp : I → NodeInput} (h : P X inp) : P X (fun i => (inp i).signLin) :=
  P.of_raw h.raw.right.left.left
theorem P.ni_quadTables {inp : I → NodeInput} (h : P X inp) : P X (fun i => (inp i).quadTables) :=
  P.of_raw h.raw.right.left.right.left
theorem P.ni_affIntervals {inp : I → NodeInput} (h : P X inp) : P X (fun i => (inp i).affIntervals) :=
  P.of_raw h.raw.right.left.right.right.left
theorem P.ni_boundC {inp : I → NodeInput} (h : P X inp) : P X (fun i => (inp i).boundC) :=
  P.of_raw h.raw.right.left.right.right.right
theorem P.ni_totalExpBound {inp : I → NodeInput} (h : P X inp) : P X (fun i => (inp i).totalExpBound) :=
  P.of_raw h.raw.right.right.left
theorem P.ni_massBoundB {inp : I → NodeInput} (h : P X inp) : P X (fun i => (inp i).massBoundB) :=
  P.of_raw h.raw.right.right.right.left
theorem P.ni_padLen {inp : I → NodeInput} (h : P X inp) : P X (fun i => (inp i).padLen) :=
  P.of_raw h.raw.right.right.right.right.left
theorem P.ni_pad {inp : I → NodeInput} (h : P X inp) : P X (fun i => (inp i).pad) :=
  P.of_raw h.raw.right.right.right.right.right

end PackProjections

/-! ## Section 2: Quadratic Form & Affine Interval Evaluators -/

/-- Exact integer evaluation of `QuadFormData` on `z : Fin dim → ℤ`. -/
def QuadFormData.evalZ (dim : ℕ) (q : QuadFormData) (z : Fin dim → ℤ) : ℤ :=
  q.const
  + (∑ i : Fin dim, q.lin.getD i.val 0 * z i)
  + (∑ i : Fin dim, q.diagC2.getD i.val 0 * (z i * (z i - 1) / 2))
  + (∑ i : Fin dim, ∑ j : Fin dim,
      if i.val < j.val then (q.cross.getD i.val []).getD j.val 0 * z i * z j else 0)

/-- Symmetric rational quadratic matrix `C` for `QuadFormData`. -/
def QuadFormData.matQ (dim : ℕ) (q : QuadFormData) : Matrix (Fin dim) (Fin dim) ℚ :=
  Matrix.of fun i j =>
    if i.val = j.val then (q.diagC2.getD i.val 0 : ℚ) / 2
    else if i.val < j.val then ((q.cross.getD i.val []).getD j.val 0 : ℚ) / 2
    else ((q.cross.getD j.val []).getD i.val 0 : ℚ) / 2

/-- Rational linear vector `b` for `QuadFormData`. -/
def QuadFormData.linQ (dim : ℕ) (q : QuadFormData) : Fin dim → ℚ :=
  fun i => (q.lin.getD i.val 0 : ℚ) - (q.diagC2.getD i.val 0 : ℚ) / 2

/-- Rational constant term `c` for `QuadFormData`. -/
def QuadFormData.constQ (q : QuadFormData) : ℚ := (q.const : ℚ)

theorem QuadFormData.matQ_sym (dim : ℕ) (q : QuadFormData) (i j : Fin dim) :
    q.matQ dim i j = q.matQ dim j i := by
  unfold QuadFormData.matQ
  simp only [Matrix.of_apply]
  by_cases heq : i.val = j.val
  · simp [heq]
  · by_cases hlt : i.val < j.val
    · have hgt : ¬ j.val < i.val := by omega
      have hne : j.val ≠ i.val := by omega
      simp [heq, hlt, hgt, hne]
    · have hgt : j.val < i.val := by omega
      have hne : j.val ≠ i.val := by omega
      simp [heq, hlt, hgt, hne]

private lemma int_choose2_cast (z : ℤ) :
    ((z * (z - 1) / 2 : ℤ) : ℚ) = (z : ℚ) * (z : ℚ) / 2 - (z : ℚ) / 2 := by
  have heven : (2 : ℤ) ∣ z * (z - 1) := by
    rcases Int.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by ring⟩
  obtain ⟨m, hm⟩ := heven
  have hdiv : z * (z - 1) / 2 = m := by omega
  rw [hdiv]
  have hmq : (2 : ℚ) * (m : ℚ) = (z : ℚ) * ((z : ℚ) - 1) := by exact_mod_cast hm.symm
  linarith

/-- Exact algebraic equivalence between `QuadFormData.evalZ` and `quadPhaseQ (matQ) (linQ) (constQ)`. -/
theorem QuadFormData.evalZ_eq_quadPhaseQ (dim : ℕ) (q : QuadFormData) (z : Fin dim → ℤ) :
    quadPhaseQ (q.matQ dim) (q.linQ dim) q.constQ z = (q.evalZ dim z : ℚ) := by
  unfold quadPhaseQ QuadFormData.evalZ QuadFormData.matQ QuadFormData.linQ QuadFormData.constQ
  simp only [Matrix.of_apply, Int.cast_add, Int.cast_sum, Int.cast_mul]
  have hsplit : ∀ i j : Fin dim,
      (z i : ℚ) * (if i.val = j.val then (q.diagC2.getD i.val 0 : ℚ) / 2
        else if i.val < j.val then ((q.cross.getD i.val []).getD j.val 0 : ℚ) / 2
        else ((q.cross.getD j.val []).getD i.val 0 : ℚ) / 2) * (z j : ℚ) =
      (if i.val = j.val then (q.diagC2.getD i.val 0 : ℚ) / 2 * (z i : ℚ) * (z i : ℚ) else 0) +
      (if i.val < j.val then ((q.cross.getD i.val []).getD j.val 0 : ℚ) / 2 * (z i : ℚ) * (z j : ℚ) else 0) +
      (if j.val < i.val then ((q.cross.getD j.val []).getD i.val 0 : ℚ) / 2 * (z j : ℚ) * (z i : ℚ) else 0) := by
    intro i j
    by_cases h1 : i.val = j.val
    · have hij : i = j := Fin.ext h1
      subst hij
      simp only [↓reduceIte, lt_irrefl, add_zero]; ring
    · by_cases h2 : i.val < j.val
      · have h3 : ¬ j.val < i.val := by omega
        simp only [h1, h2, h3, ↓reduceIte, zero_add, add_zero]; ring
      · have h3 : j.val < i.val := by omega
        simp only [h1, h2, h3, ↓reduceIte, zero_add]; ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hdiag : (∑ i : Fin dim, ∑ j : Fin dim,
      if i.val = j.val then (q.diagC2.getD i.val 0 : ℚ) / 2 * (z i : ℚ) * (z i : ℚ) else 0) =
      ∑ i : Fin dim, (q.diagC2.getD i.val 0 : ℚ) / 2 * (z i : ℚ) * (z i : ℚ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne; rw [if_neg (fun he => hne (Fin.ext he.symm))]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hsym_cross : (∑ i : Fin dim, ∑ j : Fin dim,
      if j.val < i.val then ((q.cross.getD j.val []).getD i.val 0 : ℚ) / 2 * (z j : ℚ) * (z i : ℚ) else 0) =
      ∑ i : Fin dim, ∑ j : Fin dim,
        if i.val < j.val then ((q.cross.getD i.val []).getD j.val 0 : ℚ) / 2 * (z i : ℚ) * (z j : ℚ) else 0 :=
    Finset.sum_comm
  rw [hdiag, hsym_cross]
  have hcross_combine :
      (∑ i : Fin dim, ∑ j : Fin dim,
        if i.val < j.val then ((q.cross.getD i.val []).getD j.val 0 : ℚ) / 2 * (z i : ℚ) * (z j : ℚ) else 0) +
      (∑ i : Fin dim, ∑ j : Fin dim,
        if i.val < j.val then ((q.cross.getD i.val []).getD j.val 0 : ℚ) / 2 * (z i : ℚ) * (z j : ℚ) else 0) =
      ∑ i : Fin dim, ∑ j : Fin dim,
        ((if i.val < j.val then (q.cross.getD i.val []).getD j.val 0 * z i * z j else 0 : ℤ) : ℚ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> push_cast <;> ring
  have hlin_diag :
      (∑ i : Fin dim, (q.diagC2.getD i.val 0 : ℚ) / 2 * (z i : ℚ) * (z i : ℚ)) +
      (∑ i : Fin dim, ((q.lin.getD i.val 0 : ℚ) - (q.diagC2.getD i.val 0 : ℚ) / 2) * (z i : ℚ)) =
      (∑ i : Fin dim, (q.lin.getD i.val 0 : ℚ) * (z i : ℚ)) +
      (∑ i : Fin dim, (q.diagC2.getD i.val 0 : ℚ) * ((z i * (z i - 1) / 2 : ℤ) : ℚ)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [int_choose2_cast (z i)]
    ring
  linarith

/-- Real-valued quadratic evaluation of `QuadFormData` on `x : Fin dim → ℝ`. -/
noncomputable def QuadFormData.evalR (dim : ℕ) (q : QuadFormData) (x : Fin dim → ℝ) : ℝ :=
  (∑ i : Fin dim, ∑ j : Fin dim, x i * ((q.matQ dim i j : ℚ) : ℝ) * x j) +
  (∑ i : Fin dim, ((q.linQ dim i : ℚ) : ℝ) * x i) + ((q.constQ : ℚ) : ℝ)

theorem QuadFormData.evalR_int (dim : ℕ) (q : QuadFormData) (z : Fin dim → ℤ) :
    q.evalR dim (fun i => (z i : ℝ)) = (q.evalZ dim z : ℝ) := by
  have hq := q.evalZ_eq_quadPhaseQ dim z
  have hcast : ((quadPhaseQ (q.matQ dim) (q.linQ dim) q.constQ z : ℚ) : ℝ) = (q.evalZ dim z : ℝ) := by
    rw [hq]; simp
  rw [← hcast]
  unfold QuadFormData.evalR quadPhaseQ
  push_cast
  rfl

section QuadFormPT

variable {I : Type} {X : I → Tree}

theorem P.qf_matQ {dim : I → ℕ} {q : I → QuadFormData}
    (hd : P X dim) (hsd : Small X dim) (hq : P X q) :
    P X (fun i => (q i).matQ (dim i)) := by
  refine Program.fin_matrix hd hsd hd hsd ?_
  intro J Y σ hσ r c hr hc
  have hq' := hq.pull hσ
  have hdiag := ((P.qf_diagC2 hq').listGetD hr.finVal (P.const Y 0)).qint.qdiv (P.const Y 2)
  have hlt_v := (((P.qf_cross hq').listGetD hr.finVal (P.const Y [])).listGetD hc.finVal (P.const Y 0)).qint.qdiv (P.const Y 2)
  have hgt_v := (((P.qf_cross hq').listGetD hc.finVal (P.const Y [])).listGetD hr.finVal (P.const Y 0)).qint.qdiv (P.const Y 2)
  exact ((hr.finVal.eq hc.finVal).ite hdiag ((hr.finVal.nlt hc.finVal).ite hlt_v hgt_v)).congr fun t => rfl

theorem P.qf_linQ {dim : I → ℕ} {q : I → QuadFormData}
    (hd : P X dim) (hsd : Small X dim) (hq : P X q) :
    P X (fun i => (q i).linQ (dim i)) := by
  refine Program.fin_vec hd hsd ?_
  intro J Y σ hσ r hr
  have hq' := hq.pull hσ
  have hlin := ((P.qf_lin hq').listGetD hr.finVal (P.const Y 0)).qint
  have hdiag := ((P.qf_diagC2 hq').listGetD hr.finVal (P.const Y 0)).qint.qdiv (P.const Y 2)
  exact (hlin.qsub hdiag).congr fun t => rfl

theorem P.qf_constQ {q : I → QuadFormData} (hq : P X q) :
    P X (fun i => (q i).constQ) :=
  (P.qf_const hq).qint

end QuadFormPT

/-- Affine linear evaluation on `z : Fin dim → ℤ`. -/
def AffIntervalData.evalZ (dim : ℕ) (iv : AffIntervalData) (z : Fin dim → ℤ) : ℤ :=
  iv.const + ∑ i : Fin dim, iv.coeffs.getD i.val 0 * z i

/-- Affine interval membership predicate `lo ≤ evalZ z < lo + len`. -/
def AffIntervalData.holds (dim : ℕ) (iv : AffIntervalData) (z : Fin dim → ℤ) : Prop :=
  iv.lo ≤ iv.evalZ dim z ∧ iv.evalZ dim z < iv.lo + (iv.len : ℤ)

instance (dim : ℕ) (iv : AffIntervalData) (z : Fin dim → ℤ) :
    Decidable (iv.holds dim z) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Weight lookup for a `QuadTableData` at integer value `v`: `weights[v]` if `0 ≤ v ≤ cutoff`, else `0`. -/
def QuadTableData.weightAt (t : QuadTableData) (v : ℤ) : ℤ :=
  if 0 ≤ v ∧ v ≤ (t.cutoff : ℤ) then t.weights.getD v.toNat 0 else 0

/-- Integer polynomial represented by `BaseTermData.poly`. -/
noncomputable def BaseTermData.toPolyZ (b : BaseTermData) : Polynomial ℤ :=
  ∑ j ∈ Finset.range b.poly.length, Polynomial.monomial j ((b.poly.getD j 0 : ℕ) : ℤ)

theorem BaseTermData.natDegree_toPolyZ_le (b : BaseTermData) :
    b.toPolyZ.natDegree ≤ b.poly.length - 1 := by
  unfold BaseTermData.toPolyZ
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  have hjlt : j < b.poly.length := Finset.mem_range.mp hj
  exact (Polynomial.natDegree_monomial_le _).trans (by omega)

theorem BaseTermData.coeff_toPolyZ (b : BaseTermData) (k : ℕ) :
    b.toPolyZ.coeff k = if k < b.poly.length then ((b.poly.getD k 0 : ℕ) : ℤ) else 0 := by
  unfold BaseTermData.toPolyZ
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial_apply]
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_range]

/-! ## Section 3: ShortBox Recursion Schedule & Depth Bound (`O(log log B₀)`) -/

/-- Binary-search step for minimal `q ≥ 1` with `W ≤ q ^ 5`. -/
def fifthRootSearchStep (W : ℕ) (lh : ℕ × ℕ) : ℕ × ℕ :=
  let lo := lh.1
  let hi := lh.2
  if lo < hi then
    let mid := (lo + hi) / 2
    if W ≤ mid ^ 5 then (lo, mid) else (mid + 1, hi)
  else (lo, hi)

def fifthRootSearch (W : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, max W 1)
  | k + 1 => fifthRootSearchStep W (fifthRootSearch W k)

/-- Minimal `q ≥ 1` with `W ≤ q ^ 5`, computed in `W.size + 1` binary-search steps. -/
def fifthRootCeil (W : ℕ) : ℕ :=
  (fifthRootSearch W (W.size + 1)).1

theorem fifthRootSearch_inv (W : ℕ) :
    ∀ k, let p := fifthRootSearch W k
      1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ max W 1 ∧
      W ≤ p.2 ^ 5 ∧ (∀ q, 1 ≤ q → q < p.1 → q ^ 5 < W) ∧
      p.2 - p.1 ≤ (max W 1) / 2 ^ k := by
  intro k
  induction k with
  | zero =>
    simp only [fifthRootSearch, pow_zero, Nat.div_one]
    refine ⟨le_rfl, le_max_right W 1, le_rfl, ?_, fun q h1 hlt => by omega, by omega⟩
    exact (le_max_left W 1).trans (Nat.le_self_pow (by decide) _)
  | succ k ih =>
    obtain ⟨h1, hle, hmax, hhi5, hlo5, hdiff⟩ := ih
    set p := fifthRootSearch W k
    simp only [fifthRootSearch, fifthRootSearchStep]
    change let p' := if p.1 < p.2 then
        let mid := (p.1 + p.2) / 2
        if W ≤ mid ^ 5 then (p.1, mid) else (mid + 1, p.2)
      else (p.1, p.2)
      1 ≤ p'.1 ∧ p'.1 ≤ p'.2 ∧ p'.2 ≤ max W 1 ∧
      W ≤ p'.2 ^ 5 ∧ (∀ q, 1 ≤ q → q < p'.1 → q ^ 5 < W) ∧
      p'.2 - p'.1 ≤ max W 1 / 2 ^ (k + 1)
    by_cases hlt : p.1 < p.2
    · rw [if_pos hlt]
      set mid := (p.1 + p.2) / 2
      have hdiv2 : (p.2 - p.1) / 2 ≤ max W 1 / 2 ^ (k + 1) := by
        rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
        exact Nat.div_le_div_right hdiff
      by_cases hm : W ≤ mid ^ 5
      · rw [if_pos hm]
        refine ⟨h1, by omega, by omega, hm, hlo5, ?_⟩
        have : mid - p.1 ≤ (p.2 - p.1) / 2 := by omega
        exact this.trans hdiv2
      · rw [if_neg hm]
        refine ⟨by omega, by omega, hmax, hhi5, ?_, ?_⟩
        · intro q hq1 hqlt
          have hqm : q ≤ mid := by omega
          exact (Nat.pow_le_pow_left hqm 5).trans_lt (Nat.lt_of_not_ge hm)
        · have : p.2 - (mid + 1) ≤ (p.2 - p.1) / 2 := by omega
          exact this.trans hdiv2
    · rw [if_neg hlt]
      have heq : p.1 = p.2 := by omega
      refine ⟨h1, hle, hmax, hhi5, hlo5, ?_⟩
      rw [heq, Nat.sub_self]; exact Nat.zero_le _

theorem fifthRootCeil_ge_one (W : ℕ) : 1 ≤ fifthRootCeil W :=
  (fifthRootSearch_inv W (W.size + 1)).1

theorem fifthRootCeil_le (W : ℕ) : fifthRootCeil W ≤ max W 1 :=
  (fifthRootSearch_inv W (W.size + 1)).2.1.trans (fifthRootSearch_inv W (W.size + 1)).2.2.1

theorem fifthRootCeil_spec (W : ℕ) :
    W ≤ (fifthRootCeil W) ^ 5 ∧ (1 < fifthRootCeil W → (fifthRootCeil W - 1) ^ 5 < W) := by
  have hinv := fifthRootSearch_inv W (W.size + 1)
  have hpow : max W 1 < 2 ^ (W.size + 1) := by
    have h1 := Nat.lt_size_self W
    have h2 : 1 ≤ 2 ^ W.size := Nat.one_le_two_pow
    rw [pow_succ]; omega
  have hdiff0 : (fifthRootSearch W (W.size + 1)).2 - (fifthRootSearch W (W.size + 1)).1 = 0 := by
    have hle := hinv.2.2.2.2.2
    have hdiv0 : max W 1 / 2 ^ (W.size + 1) = 0 := Nat.div_eq_of_lt hpow
    omega
  have heq : (fifthRootSearch W (W.size + 1)).1 = (fifthRootSearch W (W.size + 1)).2 := by
    have := hinv.2.1; omega
  constructor
  · unfold fifthRootCeil; rw [heq]; exact hinv.2.2.2.1
  · intro hgt
    have h1 : 1 ≤ fifthRootCeil W - 1 := by omega
    have hlt' : fifthRootCeil W - 1 < (fifthRootSearch W (W.size + 1)).1 := by
      unfold fifthRootCeil at hgt ⊢; omega
    exact hinv.2.2.2.2.1 (fifthRootCeil W - 1) h1 hlt'

theorem P.fifthRootCeil {I : Type} {X : I → Tree} {W : I → ℕ} (hW : P X W) :
    P X (fun i => fifthRootCeil (W i)) := by
  have hsteps : P X (fun i => (W i).size + 1) := hW.size.succ
  have hsSteps : Small X (fun i => (W i).size + 1) := hW.bitSize.succ
  have hinit : P X (fun i => (1, max (W i) 1)) :=
    (P.const X 1).pair ((hW.nle (P.const X 1)).ite (P.const X 1) hW |>.congr fun i => by
      simp [max_def])
  have hloop : P X (fun i => fifthRootSearch (W i) ((W i).size + 1)) := by
    refine hsteps.loop hsSteps (fun i k => fifthRootSearch (W i) k) ?_ hinit ?_
    · obtain ⟨kw, hkw⟩ := hW.width
      refine ⟨kw + 3, fun i k _ => ?_⟩
      have hinv := fifthRootSearch_inv (W i) k
      have hsz : (W i + 1).size ≤ (W i).size + 1 := by
        have hlt : W i + 1 < 2 ^ ((W i).size + 1) := by
          have := Nat.lt_size_self (W i); rw [pow_succ]; omega
        exact Nat.size_le.mpr hlt
      have h1 : (encode (fifthRootSearch (W i) k).1).width ≤ (encode (W i)).width + 2 := by
        rw [width_encode_nat, width_encode_nat]
        have hle : (fifthRootSearch (W i) k).1 ≤ W i + 1 := by
          have := hinv.2.1.trans hinv.2.2.1; omega
        exact Nat.succ_le_succ ((Nat.size_le_size hle).trans hsz) |>.trans (by omega)
      have h2 : (encode (fifthRootSearch (W i) k).2).width ≤ (encode (W i)).width + 2 := by
        rw [width_encode_nat, width_encode_nat]
        have hle : (fifthRootSearch (W i) k).2 ≤ W i + 1 := by
          have := hinv.2.2.1; omega
        exact Nat.succ_le_succ ((Nat.size_le_size hle).trans hsz) |>.trans (by omega)
      have hpair : (encode (fifthRootSearch (W i) k)).width ≤ 2 * (encode (W i)).width + 5 := by
        change (encode (fifthRootSearch (W i) k).1).width +
          (encode (fifthRootSearch (W i) k).2).width + 1 ≤ _
        omega
      have hwk : (encode (W i)).width ≤ ((X i).width + 2) ^ kw := hkw i
      have hpow1 : 1 ≤ ((X i).width + 2) ^ kw := Nat.one_le_pow _ _ (by omega)
      have hbase : 8 ≤ ((X i).width + 2) ^ 3 := by
        have h2b : 2 ≤ (X i).width + 2 := by omega
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ ((X i).width + 2) ^ 3 := Nat.pow_le_pow_left h2b 3
      calc (encode (fifthRootSearch (W i) k)).width
          ≤ 2 * ((X i).width + 2) ^ kw + 5 := by omega
        _ ≤ 8 * ((X i).width + 2) ^ kw := by omega
        _ ≤ ((X i).width + 2) ^ 3 * ((X i).width + 2) ^ kw := Nat.mul_le_mul_right _ hbase
        _ = ((X i).width + 2) ^ (kw + 3) := by rw [pow_add, mul_comm]
    · intro J Y σ hσ j _ _ hacc
      have hW' := hW.pull hσ
      have hlo := hacc.fst
      have hhi := hacc.snd
      have hmid := (hlo.nadd hhi).ndiv (P.const Y 2)
      have hmid5 := hmid.npow (P.const Y 5) (Small.const Y 5)
      have hinner := (hW'.nle hmid5).ite (hlo.pair hmid) (hmid.succ.pair hhi)
      exact ((hlo.nlt hhi).ite hinner hacc).congr fun t => rfl
  exact hloop.fst

/-- One ShortBox radius update: `W' = 40 * (fifthRootCeil W)^3`. -/
def shortBoxNextW (W : ℕ) : ℕ :=
  40 * (fifthRootCeil W) ^ 3

/-- Terminal threshold `32768 = 8^5` for the ShortBox recursion. -/
def shortBoxThresh : ℕ := 32768

/-- Maximum number of ShortBox recursion levels for initial radius `W₀`:
`4 * (W₀.size).size + 6 = O(log log W₀)`. -/
def shortBoxMaxDepth (W₀ : ℕ) : ℕ :=
  6 + 4 * (W₀.size + 1).size

/-- Iterated radius sequence `shortBoxW W₀ t`: shrinks while `> shortBoxThresh`. -/
def shortBoxW (W₀ : ℕ) : ℕ → ℕ
  | 0 => W₀
  | t + 1 =>
    let w := shortBoxW W₀ t
    if shortBoxThresh < w then shortBoxNextW w else w

/-- Explicit ShortBox scale schedule: list of `(A_t, W_t)` pairs while `W_t > shortBoxThresh`,
capped at `shortBoxMaxDepth W₀` steps (which is proved to ALWAYS reach `W ≤ shortBoxThresh`!). -/
def shortBoxScheduleAux (W₀ : ℕ) : ℕ → ℕ × List (ℕ × ℕ)
  | 0 => (W₀, [])
  | k + 1 =>
    let (w, acc) := shortBoxScheduleAux W₀ k
    if shortBoxThresh < w then
      (shortBoxNextW w, acc ++ [(fifthRootCeil w, w)])
    else (w, acc)

def shortBoxSchedule (W₀ : ℕ) : List (ℕ × ℕ) :=
  (shortBoxScheduleAux W₀ (shortBoxMaxDepth W₀)).2

def shortBoxFinalW (W₀ : ℕ) : ℕ :=
  (shortBoxScheduleAux W₀ (shortBoxMaxDepth W₀)).1

theorem shortBoxScheduleAux_fst (W₀ k : ℕ) :
    (shortBoxScheduleAux W₀ k).1 = shortBoxW W₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [shortBoxScheduleAux, shortBoxW, ih]
    split_ifs <;> rfl

theorem shortBoxNextW_lt_of_gt {W : ℕ} (hW : shortBoxThresh < W) :
    shortBoxNextW W < W := by
  unfold shortBoxNextW
  have ⟨hge, hlt⟩ := fifthRootCeil_spec W
  set q := fifthRootCeil W
  have hq9 : 9 ≤ q := by
    by_contra h
    push Not at h
    have hq8 : q ≤ 8 := by omega
    have h5 : q ^ 5 ≤ 8 ^ 5 := Nat.pow_le_pow_left hq8 5
    have : 8 ^ 5 = shortBoxThresh := by decide
    omega
  have h1 : 1 < q := by omega
  have hsub := hlt h1
  have hpoly : 40 * q ^ 3 < (q - 1) ^ 5 := by
    obtain ⟨t, htq⟩ : ∃ t, q = t + 9 := ⟨q - 9, by omega⟩
    rw [htq]
    have ht : t + 9 - 1 = t + 8 := by omega
    rw [ht]
    have hdiff : (t + 8) ^ 5 = 40 * (t + 9) ^ 3 +
        (t ^ 5 + 40 * t ^ 4 + 600 * t ^ 3 + 4040 * t ^ 2 + 10760 * t + 3608) := by ring
    omega
  exact hpoly.trans hsub

theorem shortBoxNextW_pow5_lt_pow4 {W : ℕ} (hW : 44 ^ 5 < W) :
    (shortBoxNextW W) ^ 5 < W ^ 4 := by
  unfold shortBoxNextW
  have ⟨hge, hlt⟩ := fifthRootCeil_spec W
  set q := fifthRootCeil W
  have hq45 : 45 ≤ q := by
    by_contra h
    push Not at h
    have hq44 : q ≤ 44 := by omega
    have h5 : q ^ 5 ≤ 44 ^ 5 := Nat.pow_le_pow_left hq44 5
    omega
  have hsub := hlt (by omega)
  have h4 : 40 * q ^ 3 < (q - 1) ^ 4 := by
    obtain ⟨t, htq⟩ : ∃ t, q = t + 45 := ⟨q - 45, by omega⟩
    rw [htq]
    have ht : t + 45 - 1 = t + 44 := by omega
    rw [ht]
    have hdiff : (t + 44) ^ 4 = 40 * (t + 45) ^ 3 +
        (t ^ 4 + 136 * t ^ 3 + 6216 * t ^ 2 + 97736 * t + 103096) := by ring
    omega
  calc (40 * q ^ 3) ^ 5
      < ((q - 1) ^ 4) ^ 5 := Nat.pow_lt_pow_left h4 (by decide)
    _ = ((q - 1) ^ 5) ^ 4 := by ring
    _ ≤ W ^ 4 := Nat.pow_le_pow_left hsub.le 4

private theorem shortBoxW_mono (W₀ : ℕ) {a b : ℕ} (hab : a ≤ b) :
    shortBoxW W₀ b ≤ shortBoxW W₀ a := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine le_trans ?_ ih
    show (if shortBoxThresh < shortBoxW W₀ m then shortBoxNextW (shortBoxW W₀ m) else shortBoxW W₀ m) ≤
      shortBoxW W₀ m
    split_ifs with h
    · exact (shortBoxNextW_lt_of_gt h).le
    · exact le_rfl

private theorem shortBoxW_add (W₀ a b : ℕ) :
    shortBoxW W₀ (a + b) = shortBoxW (shortBoxW W₀ a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [shortBoxW, ih]

private theorem shortBoxW_five_steps_of_le_44_5 {W : ℕ} (hW : W ≤ 44 ^ 5) :
    shortBoxW W 5 ≤ shortBoxThresh := by
  have step_bound : ∀ (w B q : ℕ), w ≤ B → B ≤ q ^ 5 → shortBoxW w 1 ≤ max (40 * q ^ 3) shortBoxThresh := by
    intro w B q hw hB
    simp only [shortBoxW]
    show (if shortBoxThresh < w then shortBoxNextW w else w) ≤ max (40 * q ^ 3) shortBoxThresh
    split_ifs with hgt
    · apply le_max_of_le_left
      unfold shortBoxNextW
      have hq : fifthRootCeil w ≤ q := by
        by_contra hlt
        push Not at hlt
        have h1 : 1 < fifthRootCeil w := by
          have : 1 ≤ q := by
            by_contra hq0
            have hqz : q = 0 := by omega
            subst hqz; simp at hB; unfold shortBoxThresh at hgt; omega
          omega
        have hlt5 := (fifthRootCeil_spec w).2 h1
        have hqle : q ≤ fifthRootCeil w - 1 := by omega
        have := Nat.pow_le_pow_left hqle 5
        omega
      exact Nat.mul_le_mul_left 40 (Nat.pow_le_pow_left hq 3)
    · exact le_max_of_le_right (by omega)
  have h1 : shortBoxW W 1 ≤ 3407360 := by
    have := step_bound W (44 ^ 5) 44 hW le_rfl
    have : max (40 * 44 ^ 3) shortBoxThresh = 3407360 := by decide
    omega
  have h2 : shortBoxW W 2 ≤ 370440 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, shortBoxW_add]
    have := step_bound (shortBoxW W 1) 3407360 21 h1 (by decide)
    have : max (40 * 21 ^ 3) shortBoxThresh = 370440 := by decide
    omega
  have h3 : shortBoxW W 3 ≤ 109760 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, shortBoxW_add]
    have := step_bound (shortBoxW W 2) 370440 14 h2 (by decide)
    have : max (40 * 14 ^ 3) shortBoxThresh = 109760 := by decide
    omega
  have h4 : shortBoxW W 4 ≤ 53240 := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, shortBoxW_add]
    have := step_bound (shortBoxW W 3) 109760 11 h3 (by decide)
    have : max (40 * 11 ^ 3) shortBoxThresh = 53240 := by decide
    omega
  rw [show (5 : ℕ) = 4 + 1 by rfl, shortBoxW_add]
  have := step_bound (shortBoxW W 4) 53240 9 h4 (by decide)
  have : max (40 * 9 ^ 3) shortBoxThresh = shortBoxThresh := by decide
  omega

private theorem shortBoxW_four_steps_sq {W : ℕ} (hW : 44 ^ 5 < shortBoxW W 3) :
    (shortBoxW W 4) ^ 2 < W := by
  have h0 : 44 ^ 5 < shortBoxW W 0 := lt_of_lt_of_le hW (shortBoxW_mono W (by decide))
  have h1 : 44 ^ 5 < shortBoxW W 1 := lt_of_lt_of_le hW (shortBoxW_mono W (by decide))
  have h2 : 44 ^ 5 < shortBoxW W 2 := lt_of_lt_of_le hW (shortBoxW_mono W (by decide))
  have hgt : ∀ t ≤ 3, shortBoxThresh < shortBoxW W t := fun t ht => by
    have : shortBoxThresh < 44 ^ 5 := by decide
    exact this.trans (lt_of_lt_of_le hW (shortBoxW_mono W ht))
  have hstep_eq : ∀ t ≤ 3, shortBoxW W (t + 1) = shortBoxNextW (shortBoxW W t) := by
    intro t ht
    show (if shortBoxThresh < shortBoxW W t then shortBoxNextW (shortBoxW W t) else shortBoxW W t) = _
    rw [if_pos (hgt t ht)]
  have hs1 : (shortBoxW W 1) ^ 5 < W ^ 4 := by
    rw [hstep_eq 0 (by decide)]; exact shortBoxNextW_pow5_lt_pow4 h0
  have hs2 : (shortBoxW W 2) ^ 5 < (shortBoxW W 1) ^ 4 := by
    rw [hstep_eq 1 (by decide)]; exact shortBoxNextW_pow5_lt_pow4 h1
  have hs3 : (shortBoxW W 3) ^ 5 < (shortBoxW W 2) ^ 4 := by
    rw [hstep_eq 2 (by decide)]; exact shortBoxNextW_pow5_lt_pow4 h2
  have hs4 : (shortBoxW W 4) ^ 5 < (shortBoxW W 3) ^ 4 := by
    rw [hstep_eq 3 (by decide)]; exact shortBoxNextW_pow5_lt_pow4 hW
  have hcomb : (shortBoxW W 4) ^ 625 < W ^ 256 := by
    have h4a : (shortBoxW W 4) ^ 625 < (shortBoxW W 3) ^ 500 := by
      calc (shortBoxW W 4) ^ 625 = ((shortBoxW W 4) ^ 5) ^ 125 := by rw [← pow_mul]
        _ < ((shortBoxW W 3) ^ 4) ^ 125 := Nat.pow_lt_pow_left hs4 (by decide)
        _ = (shortBoxW W 3) ^ 500 := by rw [← pow_mul]
    have h3a : (shortBoxW W 3) ^ 500 < (shortBoxW W 2) ^ 400 := by
      calc (shortBoxW W 3) ^ 500 = ((shortBoxW W 3) ^ 5) ^ 100 := by rw [← pow_mul]
        _ < ((shortBoxW W 2) ^ 4) ^ 100 := Nat.pow_lt_pow_left hs3 (by decide)
        _ = (shortBoxW W 2) ^ 400 := by rw [← pow_mul]
    have h2a : (shortBoxW W 2) ^ 400 < (shortBoxW W 1) ^ 320 := by
      calc (shortBoxW W 2) ^ 400 = ((shortBoxW W 2) ^ 5) ^ 80 := by rw [← pow_mul]
        _ < ((shortBoxW W 1) ^ 4) ^ 80 := Nat.pow_lt_pow_left hs2 (by decide)
        _ = (shortBoxW W 1) ^ 320 := by rw [← pow_mul]
    have h1a : (shortBoxW W 1) ^ 320 < W ^ 256 := by
      calc (shortBoxW W 1) ^ 320 = ((shortBoxW W 1) ^ 5) ^ 64 := by rw [← pow_mul]
        _ < (W ^ 4) ^ 64 := Nat.pow_lt_pow_left hs1 (by decide)
        _ = W ^ 256 := by rw [← pow_mul]
    exact h4a.trans (h3a.trans (h2a.trans h1a))
  by_contra hge
  push Not at hge
  have h1 : W ^ 256 ≤ ((shortBoxW W 4) ^ 2) ^ 256 := Nat.pow_le_pow_left hge 256
  have h2 : ((shortBoxW W 4) ^ 2) ^ 256 = (shortBoxW W 4) ^ (2 * 256) := (pow_mul _ 2 256).symm
  have hW1 : 1 ≤ W := by
    have : 1 ≤ 44 ^ 5 := by decide
    have h0' : 44 ^ 5 < W := h0
    omega
  have h4ge1 : 0 < shortBoxW W 4 := by
    by_contra h0'
    push Not at h0'
    have hz : shortBoxW W 4 = 0 := by omega
    rw [hz] at hge
    simp at hge; omega
  have h3 : (shortBoxW W 4) ^ (2 * 256) ≤ (shortBoxW W 4) ^ 625 := by
    rw [show (625 : ℕ) = 2 * 256 + 113 by rfl, pow_add]
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos h4ge1)
  rw [h2] at h1
  exact absurd (h1.trans h3) (not_le.mpr hcomb)

/-- Key termination theorem: within `shortBoxMaxDepth W₀` steps, `shortBoxFinalW W₀ ≤ 32768`! -/
theorem shortBoxFinalW_le (W₀ : ℕ) : shortBoxFinalW W₀ ≤ shortBoxThresh := by
  unfold shortBoxFinalW
  rw [shortBoxScheduleAux_fst]
  suffices hgen : ∀ (k : ℕ) (W : ℕ), W < 2 ^ (2 ^ k) → shortBoxW W (4 * k + 6) ≤ shortBoxThresh by
    have hlt : W₀ < 2 ^ (2 ^ (W₀.size + 1).size) := by
      have h1 : W₀ < 2 ^ W₀.size := Nat.lt_size_self W₀
      have h2 : W₀.size ≤ 2 ^ (W₀.size + 1).size := by
        have := Nat.lt_size_self (W₀.size + 1); omega
      exact h1.trans_le (Nat.pow_le_pow_right (by decide) h2)
    have heq : shortBoxMaxDepth W₀ = 4 * (W₀.size + 1).size + 6 := by
      unfold shortBoxMaxDepth; omega
    rw [heq]
    exact hgen (W₀.size + 1).size W₀ hlt
  intro k
  induction k with
  | zero =>
    intro W hW
    simp only [pow_zero, pow_one, mul_zero, zero_add] at hW ⊢
    have hle : W ≤ shortBoxThresh := by unfold shortBoxThresh; omega
    exact (shortBoxW_mono W (Nat.zero_le 6)).trans hle
  | succ k ih =>
    intro W hW
    by_cases h3 : shortBoxW W 3 ≤ 44 ^ 5
    · have h5 : shortBoxW W (3 + 5) ≤ shortBoxThresh := by
        rw [shortBoxW_add]
        exact shortBoxW_five_steps_of_le_44_5 h3
      exact (shortBoxW_mono W (by omega : 3 + 5 ≤ 4 * (k + 1) + 6)).trans h5
    · push Not at h3
      have hsq : (shortBoxW W 4) ^ 2 < W := shortBoxW_four_steps_sq h3
      have hlt' : shortBoxW W 4 < 2 ^ (2 ^ k) := by
        by_contra hge
        push Not at hge
        have hsq2 : (2 ^ (2 ^ k)) ^ 2 ≤ (shortBoxW W 4) ^ 2 := Nat.pow_le_pow_left hge 2
        have hpow : (2 ^ (2 ^ k)) ^ 2 = 2 ^ (2 ^ (k + 1)) := by
          rw [← pow_mul, pow_succ]
        omega
      rw [show 4 * (k + 1) + 6 = 4 + (4 * k + 6) by omega, shortBoxW_add]
      exact ih (shortBoxW W 4) hlt'

theorem shortBoxSchedule_length_le (W₀ : ℕ) :
    (shortBoxSchedule W₀).length ≤ shortBoxMaxDepth W₀ := by
  unfold shortBoxSchedule
  suffices ∀ k, (shortBoxScheduleAux W₀ k).2.length ≤ k from this _
  intro k
  induction k with
  | zero => simp [shortBoxScheduleAux]
  | succ k ih =>
    simp only [shortBoxScheduleAux]
    split_ifs <;> simp <;> omega

/-! ## Section 4: Derived `NodeInput` Budgets, Validity, and Target Polynomial -/

/-- Degree bound `D_Z = (m - 1) * totalExpBound`. -/
def NodeInput.degBound (inp : NodeInput) : ℕ :=
  (inp.m - 1) * inp.totalExpBound

/-- Integer coefficient norm bound `U_Z` for `nodeTargetPoly inp`. -/
def NodeInput.coeffBound (inp : NodeInput) : ℕ :=
  (2 * inp.boundC + 1) ^ inp.dim *
  (max inp.M₀ 1) ^ inp.quadTables.length *
  (max (inp.m * inp.M₀) 1) ^ inp.totalExpBound

/-- Polynomial upper bound on `(2 * inp.coeffBound).size` computable without constructing `U_Z`. -/
def NodeInput.coeffBoundBits (inp : NodeInput) : ℕ :=
  2 + inp.dim * (2 * inp.boundC + 1).size
    + inp.quadTables.length * (max inp.M₀ 1).size
    + inp.totalExpBound * (max (inp.m * inp.M₀) 1).size

theorem NodeInput.two_coeffBound_lt_two_pow (inp : NodeInput) :
    2 * inp.coeffBound < 2 ^ inp.coeffBoundBits := by
  unfold NodeInput.coeffBound NodeInput.coeffBoundBits
  have h1 : (2 * inp.boundC + 1) ^ inp.dim ≤ 2 ^ (inp.dim * (2 * inp.boundC + 1).size) := by
    rw [mul_comm (inp.dim), pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_size_self _).le _
  have h2 : (max inp.M₀ 1) ^ inp.quadTables.length ≤ 2 ^ (inp.quadTables.length * (max inp.M₀ 1).size) := by
    rw [mul_comm (inp.quadTables.length), pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_size_self _).le _
  have h3 : (max (inp.m * inp.M₀) 1) ^ inp.totalExpBound ≤
      2 ^ (inp.totalExpBound * (max (inp.m * inp.M₀) 1).size) := by
    rw [mul_comm (inp.totalExpBound), pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_size_self _).le _
  have hprod : inp.coeffBound ≤
      2 ^ (inp.dim * (2 * inp.boundC + 1).size +
        inp.quadTables.length * (max inp.M₀ 1).size +
        inp.totalExpBound * (max (inp.m * inp.M₀) 1).size) := by
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  set E := inp.dim * (2 * inp.boundC + 1).size +
    inp.quadTables.length * (max inp.M₀ 1).size +
    inp.totalExpBound * (max (inp.m * inp.M₀) 1).size
  have h2lt : 2 * inp.coeffBound < 4 * 2 ^ E := by
    have hpos : 0 < 2 ^ E := Nat.two_pow_pos E
    omega
  refine h2lt.trans_le (le_of_eq ?_)
  have hE : 2 + inp.dim * (2 * inp.boundC + 1).size +
      inp.quadTables.length * (max inp.M₀ 1).size +
      inp.totalExpBound * (max (inp.m * inp.M₀) 1).size = 2 + E := by
    dsimp only [E]; omega
  rw [hE, pow_add 2 2 E]
  dsimp only [E]
  rw [pow_add]
  norm_num

theorem NodeInput.size_two_coeffBound_le (inp : NodeInput) :
    (2 * inp.coeffBound).size ≤ inp.coeffBoundBits :=
  Nat.size_le.mpr inp.two_coeffBound_lt_two_pow

/-- Deterministic upper bound on auxiliary odd primes needed to exceed `2 * U_Z`. -/
def NodeInput.primeSearchLimit (inp : NodeInput) : ℕ :=
  let H := max inp.degBound 2
  let r := inp.coeffBoundBits + 1
  let L := H + 1 + r
  16 * L * (1 + L.size)

theorem NodeInput.primeSupply_limit_le (inp : NodeInput) :
    let H := max inp.degBound 2
    let r := (2 * inp.coeffBound).size + 1
    ECIdentity.PrimeSupply.limit (H + 1 + 0 + r) ≤ inp.primeSearchLimit := by
  intro H r
  unfold NodeInput.primeSearchLimit ECIdentity.PrimeSupply.limit
  dsimp only
  have hr : r ≤ inp.coeffBoundBits + 1 := Nat.add_le_add_right inp.size_two_coeffBound_le 1
  have hL : H + 1 + 0 + r ≤ H + 1 + (inp.coeffBoundBits + 1) := by omega
  have hclog : Nat.clog 2 (H + 1 + 0 + r) ≤ (H + 1 + (inp.coeffBoundBits + 1)).size := by
    apply Nat.clog_le_of_le_pow
    exact hL.trans (Nat.lt_size_self _).le
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 16 hL) (Nat.add_le_add_left hclog 1)

/-- Normalized potential quadratic form `V(x) = ∑_i J_i(x) / (m_i + 1)` over `ℚ`. -/
def NodeInput.potentialMat (inp : NodeInput) : Matrix (Fin inp.dim) (Fin inp.dim) ℚ :=
  Matrix.of fun r c =>
    (inp.quadTables.map fun t => t.qForm.matQ inp.dim r c / ((t.cutoff + 1 : ℕ) : ℚ)).sum

def NodeInput.potentialLin (inp : NodeInput) : Fin inp.dim → ℚ :=
  fun r =>
    (inp.quadTables.map fun t => t.qForm.linQ inp.dim r / ((t.cutoff + 1 : ℕ) : ℚ)).sum

def NodeInput.potentialConst (inp : NodeInput) : ℚ :=
  (inp.quadTables.map fun t => t.qForm.constQ / ((t.cutoff + 1 : ℕ) : ℚ)).sum

noncomputable def NodeInput.potentialR (inp : NodeInput) (x : Fin inp.dim → ℝ) : ℝ :=
  (inp.quadTables.map fun t => t.qForm.evalR inp.dim x / ((t.cutoff + 1 : ℕ) : ℝ)).sum

/-- Linear sign exponent `σ(z) = signConst + ∑_i signLin[i] * z_i`. -/
def NodeInput.signZ (inp : NodeInput) (z : Fin inp.dim → ℤ) : ℤ :=
  inp.signConst + ∑ i : Fin inp.dim, inp.signLin.getD i.val 0 * z i

/-- Precision budget for Section 8.2 damped congruences and Section 9 joint windows. -/
def NodeInput.outerP0 (inp : NodeInput) : ℕ :=
  8 + 2 * (inp.primeSearchLimit + 1).size

def NodeInput.massBits (inp : NodeInput) : ℕ :=
  inp.massBoundB.size

def NodeInput.outerPf (inp : NodeInput) : ℕ :=
  inp.outerP0 + inp.massBits + inp.quadTables.length * (inp.primeSearchLimit + 1).size + 12

def NodeInput.outerLogNf (inp : NodeInput) : ℕ :=
  let h := inp.quadTables.length
  (inp.quadTables.map fun t => (8 * h * (t.cutoff + 1)).size).sum

def NodeInput.outerLogWf (inp : NodeInput) : ℕ :=
  let pf := inp.outerPf
  let lbits := (inp.primeSearchLimit + 1).size
  (inp.quadTables.map fun t => (t.cutoff + 1).size + 5 * pf + lbits).sum

def NodeInput.windowPrecM (inp : NodeInput) : ℕ :=
  inp.outerP0 + inp.outerLogNf + inp.massBits + inp.outerLogWf + 18

/-- ShortBox box radius `B₀` for the Section 9 half-grid extrapolation on `inp`. -/
def NodeInput.jwBoxBound (inp : NodeInput) : ℕ :=
  let d' := inp.affIntervals.length
  let M := inp.windowPrecM
  let b := inp.massBits
  let T := M + b + d' + 32
  let A₀ := ECIdentity.HalfGrid.cutoff T
  let logNG := (inp.affIntervals.map fun iv => (1 + 2 * (2 * A₀ * iv.len).size).size).sum
  let Λ := M + b + 5 * d' + logNG + 32
  let l₀ := 1024 * Λ
  let r := 16 * l₀ + b + 20 * d' + 32
  let J_grid := 8 * r * r
  let l₁ := 8 * (16 * l₀ + b + d' * (8 * J_grid).size + 32)
  let A := 64 * J_grid + 4 * l₁
  max J_grid (A + l₁)

/-- Maximum Gaussian lattice dimension encountered inside `quadGaussEval` for `inp`. -/
def NodeInput.maxGaussDim (inp : NodeInput) : ℕ :=
  if inp.affIntervals.length = 0 then inp.dim
  else
    let m_x := 2 * inp.affIntervals.length
    let ℓ := (shortBoxSchedule (2 * inp.jwBoxBound)).length
    inp.dim + m_x * (2 * ℓ + 1)

/-- Constrained quadratic region `∀ t ∈ quadTables, 0 ≤ J_t(z) ≤ cutoff_t`. -/
def NodeInput.inQuadRegion (inp : NodeInput) (z : Fin inp.dim → ℤ) : Prop :=
  ∀ t ∈ inp.quadTables, 0 ≤ t.qForm.evalZ inp.dim z ∧ t.qForm.evalZ inp.dim z ≤ (t.cutoff : ℤ)

/-- Constrained affine region `∀ iv ∈ affIntervals, iv.holds dim z`. -/
def NodeInput.inAffRegion (inp : NodeInput) (z : Fin inp.dim → ℤ) : Prop :=
  ∀ iv ∈ inp.affIntervals, iv.holds inp.dim z

/-- Full mathematical validity predicate for `NodeInput`. -/
structure NodeInput.Valid (inp : NodeInput) : Prop where
  p_prime : inp.p.Prime
  e_pos : 1 ≤ inp.e
  M₀_eq : inp.M₀ = inp.p ^ inp.e
  m_pos : 1 ≤ inp.m
  fRem_len : inp.fRem.length = inp.m
  fRem_lt : ∀ x ∈ inp.fRem, x < inp.M₀
  tables_nonempty : 1 ≤ inp.quadTables.length
  tables_weights_len : ∀ t ∈ inp.quadTables, t.weights.length = t.cutoff + 1
  tables_weights_bound : ∀ t ∈ inp.quadTables, ∀ w ∈ t.weights, |w| ≤ (inp.M₀ : ℤ)
  tables_nonneg_real : ∀ t ∈ inp.quadTables, ∀ x : Fin inp.dim → ℝ, 0 ≤ t.qForm.evalR inp.dim x
  bases_poly_len : ∀ b ∈ inp.bases, b.poly.length ≤ inp.m
  bases_poly_lt : ∀ b ∈ inp.bases, ∀ c ∈ b.poly, c < inp.M₀
  aff_len_pos : ∀ iv ∈ inp.affIntervals, 0 < iv.len
  potential_posDef : (inp.potentialMat.map (Rat.cast : ℚ → ℝ)).PosDef
  massBound_pos : 1 ≤ inp.massBoundB
  mass_summable : Summable (fun z : Fin inp.dim → ℤ =>
    Real.exp (-Real.pi * inp.potentialR (fun i => (z i : ℝ)) / 2))
  mass_bound : (∑' z : Fin inp.dim → ℤ,
    Real.exp (-Real.pi * inp.potentialR (fun i => (z i : ℝ)) / 2)) ≤ (inp.massBoundB : ℝ)
  quad_box : ∀ z : Fin inp.dim → ℤ, inp.inQuadRegion z → ∀ i : Fin inp.dim, |z i| ≤ (inp.boundC : ℤ)
  bases_exp_pos : ∀ z : Fin inp.dim → ℤ, inp.inQuadRegion z →
    ∀ b ∈ inp.bases, 1 ≤ b.exp.evalZ inp.dim z
  bases_exp_sum : ∀ z : Fin inp.dim → ℤ, inp.inQuadRegion z →
    (inp.bases.map fun b => (b.exp.evalZ inp.dim z).toNat).sum ≤ inp.totalExpBound
  pad_len_eq : inp.pad.length = inp.padLen
  pad_dom_gauss : 2 ^ (4 * inp.maxGaussDim) ≤ inp.padLen
  pad_dom_exp : inp.totalExpBound ≤ inp.padLen
  pad_dom_dim : inp.dim ≤ inp.padLen
  pad_dom_primes : inp.primeSearchLimit ≤ inp.padLen
  pad_dom_jw : inp.jwBoxBound ≤ inp.padLen

/-! ## Section 5: Target Polynomial `nodeTargetPoly` and Reduction `nodeTargetRem` -/

/-- The finite box `[-boundC, boundC]^dim` as a `Finset (Fin dim → ℤ)`. -/
noncomputable def targetBox (dim boundC : ℕ) : Finset (Fin dim → ℤ) :=
  Fintype.piFinset fun _ : Fin dim => Finset.Icc (-(boundC : ℤ)) (boundC : ℤ)

theorem mem_targetBox_iff (dim boundC : ℕ) (z : Fin dim → ℤ) :
    z ∈ targetBox dim boundC ↔ ∀ i : Fin dim, |z i| ≤ (boundC : ℤ) := by
  simp only [targetBox, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

/-- Single integer summand of `nodeTargetPoly inp` at lattice point `z`. -/
noncomputable def nodeSummandPoly (inp : NodeInput) (z : Fin inp.dim → ℤ) : Polynomial ℤ :=
  if ∀ iv ∈ inp.affIntervals, iv.holds inp.dim z then
    let sgn : ℤ := if inp.signZ z % 2 = 0 then 1 else -1
    let wt : ℤ := (inp.quadTables.map fun t => t.weightAt (t.qForm.evalZ inp.dim z)).prod
    let baseProd : Polynomial ℤ :=
      (inp.bases.map fun b => b.toPolyZ ^ (b.exp.evalZ inp.dim z).toNat).prod
    Polynomial.C (sgn * wt) * baseProd
  else 0

/-- Exact integer target polynomial `Z(T) ∈ ℤ[T]` summed over `[-boundC, boundC]^dim`. -/
noncomputable def nodeTargetPoly (inp : NodeInput) : Polynomial ℤ :=
  ∑ z ∈ targetBox inp.dim inp.boundC, nodeSummandPoly inp z

/-- Integer-coefficient list to `Polynomial ℤ`. -/
noncomputable def listToPolyZ (cs : List ℤ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range cs.length, Polynomial.monomial j (cs.getD j 0)

/-- Natural-coefficient list to `Polynomial (ZMod M₀)`. -/
noncomputable def listToPolyZMod (M₀ : ℕ) (cs : List ℕ) : Polynomial (ZMod M₀) :=
  ∑ j ∈ Finset.range cs.length, Polynomial.monomial j ((cs.getD j 0 : ℕ) : ZMod M₀)

/-- Monic lifted modulus polynomial `fLift(T) = T^m - ∑_{j < m} fRem[j] T^j` over `ZMod M₀`. -/
noncomputable def fLiftPoly (M₀ : ℕ) (fRem : List ℕ) : Polynomial (ZMod M₀) :=
  Polynomial.X ^ fRem.length - listToPolyZMod M₀ fRem

/-- Horner reduction of an integer coefficient list `coeffs = [c_0, c_1, ..., c_d]`
modulo `(M₀, X^m - fRem)`, returning a length-`m` list in `[0, M₀)`. -/
def polyRedMod (M₀ : ℕ) (fRem : List ℕ) (coeffs : List ℤ) : List ℕ :=
  coeffs.reverse.foldl (fun acc c =>
    let acc' := PTKit.rMulX M₀ fRem acc
    let cMod : ℕ := (c % (M₀ : ℤ)).toNat
    let cPoly : List ℕ := List.ofFn fun i : Fin fRem.length => if i.val = 0 then cMod else 0
    PTKit.rAdd M₀ acc' cPoly) (List.replicate fRem.length 0)

/-- Exact target output `nodeTargetRem inp : List ℕ` (length `m`, entries `< M₀`). -/
noncomputable def nodeTargetRem (inp : NodeInput) : List ℕ :=
  polyRedMod inp.M₀ inp.fRem
    (List.ofFn fun k : Fin (inp.degBound + 1) => (nodeTargetPoly inp).coeff k.val)

/-! ### Degree & Coefficient Bounds for `nodeTargetPoly` -/

private lemma natDegree_list_prod_le (ps : List (Polynomial ℤ)) :
    ps.prod.natDegree ≤ (ps.map Polynomial.natDegree).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add_left ih _)

private lemma coeff_abs_le_sum_abs_mul (p q : Polynomial ℤ) (Bp Bq : ℕ)
    (hp : ∑ k ∈ p.support, |p.coeff k| ≤ (Bp : ℤ))
    (hq : ∑ k ∈ q.support, |q.coeff k| ≤ (Bq : ℤ)) :
    ∑ k ∈ (p * q).support, |(p * q).coeff k| ≤ ((Bp * Bq : ℕ) : ℤ) := by
  classical
  have h1 : ∑ k ∈ (p * q).support, |(p * q).coeff k| ≤
      ∑ k ∈ (p * q).support, ∑ xy ∈ Finset.antidiagonal k, |p.coeff xy.1| * |q.coeff xy.2| := by
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Polynomial.coeff_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact Finset.sum_le_sum fun xy _ => by rw [abs_mul]
  let N := p.natDegree + q.natDegree + 1
  have hsub : (p * q).support ⊆ Finset.range N := by
    intro k hk
    rw [Finset.mem_range]
    have hlt : k ≤ (p * q).natDegree := Polynomial.le_natDegree_of_mem_supp k hk
    have hd := Polynomial.natDegree_mul_le (p := p) (q := q)
    omega
  have h2 : (∑ k ∈ (p * q).support, ∑ xy ∈ Finset.antidiagonal k, |p.coeff xy.1| * |q.coeff xy.2|) ≤
      ∑ k ∈ Finset.range N, ∑ xy ∈ Finset.antidiagonal k, |p.coeff xy.1| * |q.coeff xy.2| :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
      Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have h3 : (∑ k ∈ Finset.range N, ∑ xy ∈ Finset.antidiagonal k, |p.coeff xy.1| * |q.coeff xy.2|) ≤
      (∑ i ∈ p.support, |p.coeff i|) * (∑ j ∈ q.support, |q.coeff j|) := by
    rw [Finset.sum_mul_sum]
    have hprod_eq : (∑ k ∈ Finset.range N, ∑ xy ∈ Finset.antidiagonal k, |p.coeff xy.1| * |q.coeff xy.2|) =
        ∑ xy ∈ (Finset.range N).biUnion Finset.antidiagonal, |p.coeff xy.1| * |q.coeff xy.2| := by
      rw [Finset.sum_biUnion]
      intro a _ b _ hab
      change Disjoint (Finset.antidiagonal a) (Finset.antidiagonal b)
      rw [Finset.disjoint_left]
      intro xy hxa hxb
      rw [Finset.mem_antidiagonal] at hxa hxb
      exact hab (by omega)
    rw [hprod_eq]
    have hfilt : (∑ xy ∈ (Finset.range N).biUnion Finset.antidiagonal, |p.coeff xy.1| * |q.coeff xy.2|) =
        ∑ xy ∈ ((Finset.range N).biUnion Finset.antidiagonal).filter (fun xy => xy ∈ p.support ×ˢ q.support),
          |p.coeff xy.1| * |q.coeff xy.2| := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun xy _ => ?_
      by_cases hmem : xy ∈ p.support ×ˢ q.support
      · rw [if_pos hmem]
      · rw [if_neg hmem]
        simp only [Finset.mem_product, Polynomial.mem_support_iff, not_and_or, not_not] at hmem
        rcases hmem with h0 | h0 <;> simp [h0]
    rw [hfilt, ← Finset.sum_product']
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun xy : ℕ × ℕ => |p.coeff xy.1| * |q.coeff xy.2|)
      (fun xy hxy => (Finset.mem_filter.mp hxy).2)
      (fun _ _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have h4 : (∑ i ∈ p.support, |p.coeff i|) * (∑ j ∈ q.support, |q.coeff j|) ≤ (Bp : ℤ) * (Bq : ℤ) :=
    mul_le_mul hp hq (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg Bp)
  have hcast : ((Bp * Bq : ℕ) : ℤ) = (Bp : ℤ) * (Bq : ℤ) := by push_cast; rfl
  linarith

private lemma l1_norm_pow_le (p : Polynomial ℤ) (B n : ℕ)
    (hp : ∑ k ∈ p.support, |p.coeff k| ≤ (B : ℤ)) :
    ∑ k ∈ (p ^ n).support, |(p ^ n).coeff k| ≤ ((B ^ n : ℕ) : ℤ) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    have hsupp : (1 : Polynomial ℤ).support = {0} := by
      ext k; simp [Polynomial.mem_support_iff, Polynomial.coeff_one]
    rw [hsupp, Finset.sum_singleton, Polynomial.coeff_one_zero, abs_one]
    simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact coeff_abs_le_sum_abs_mul (p ^ n) p (B ^ n) B ih hp

private lemma l1_norm_base_le {inp : NodeInput} (hV : inp.Valid) {b : BaseTermData}
    (hb : b ∈ inp.bases) :
    ∑ k ∈ b.toPolyZ.support, |b.toPolyZ.coeff k| ≤ ((max (inp.m * inp.M₀) 1 : ℕ) : ℤ) := by
  have hsub : b.toPolyZ.support ⊆ Finset.range b.poly.length := by
    intro k hk
    rw [Polynomial.mem_support_iff, b.coeff_toPolyZ] at hk
    by_contra hnot
    rw [Finset.mem_range] at hnot
    rw [if_neg hnot] at hk
    exact hk rfl
  calc ∑ k ∈ b.toPolyZ.support, |b.toPolyZ.coeff k|
      ≤ ∑ k ∈ Finset.range b.poly.length, |b.toPolyZ.coeff k| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
    _ ≤ ∑ _k ∈ Finset.range b.poly.length, (inp.M₀ : ℤ) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hklt : k < b.poly.length := Finset.mem_range.mp hk
        rw [b.coeff_toPolyZ, if_pos hklt, abs_of_nonneg (Nat.cast_nonneg _)]
        have hmem : b.poly.getD k 0 ∈ b.poly := by
          rw [List.getD_eq_getElem _ _ hklt]; exact List.getElem_mem hklt
        exact_mod_cast (hV.bases_poly_lt b hb _ hmem).le
    _ = (b.poly.length : ℤ) * (inp.M₀ : ℤ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (inp.m : ℤ) * (inp.M₀ : ℤ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hV.bases_poly_len b hb) (Nat.cast_nonneg _)
    _ ≤ ((max (inp.m * inp.M₀) 1 : ℕ) : ℤ) := by
        have : inp.m * inp.M₀ ≤ max (inp.m * inp.M₀) 1 := le_max_left _ _
        exact_mod_cast this

private lemma l1_norm_list_prod_bases {inp : NodeInput} (hV : inp.Valid)
    (bs : List BaseTermData) (hbs : ∀ b ∈ bs, b ∈ inp.bases) (z : Fin inp.dim → ℤ) :
    let B := max (inp.m * inp.M₀) 1
    let E := (bs.map fun b => (b.exp.evalZ inp.dim z).toNat).sum
    let P := (bs.map fun b => b.toPolyZ ^ (b.exp.evalZ inp.dim z).toNat).prod
    ∑ k ∈ P.support, |P.coeff k| ≤ ((B ^ E : ℕ) : ℤ) := by
  induction bs with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.prod_nil, pow_zero]
    have hsupp : (1 : Polynomial ℤ).support = {0} := by
      ext k; simp [Polynomial.mem_support_iff, Polynomial.coeff_one]
    rw [hsupp, Finset.sum_singleton, Polynomial.coeff_one_zero, abs_one]; simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons, pow_add]
    have hb := hbs b List.mem_cons_self
    have hbs' : ∀ b' ∈ bs, b' ∈ inp.bases := fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb')
    have hhead := l1_norm_pow_le b.toPolyZ (max (inp.m * inp.M₀) 1)
      (b.exp.evalZ inp.dim z).toNat (l1_norm_base_le hV hb)
    exact coeff_abs_le_sum_abs_mul _ _ _ _ hhead (ih hbs')

private lemma nodeSummandPoly_eq_zero_of_not_inQuad {inp : NodeInput} {z : Fin inp.dim → ℤ}
    (hnot : ¬ inp.inQuadRegion z) :
    nodeSummandPoly inp z = 0 := by
  unfold NodeInput.inQuadRegion at hnot
  push Not at hnot
  obtain ⟨t, ht, hbad⟩ := hnot
  have hwt0 : t.weightAt (t.qForm.evalZ inp.dim z) = 0 := by
    unfold QuadTableData.weightAt
    rw [if_neg]
    intro ⟨h0, hle⟩
    exact absurd hle (not_le.mpr (hbad h0))
  have hprod0 : (inp.quadTables.map fun t => t.weightAt (t.qForm.evalZ inp.dim z)).prod = 0 :=
    List.prod_eq_zero (List.mem_map.mpr ⟨t, ht, hwt0⟩)
  unfold nodeSummandPoly
  split_ifs <;> simp [hprod0]

theorem nodeTargetPoly_natDegree_le {inp : NodeInput} (hV : inp.Valid) :
    (nodeTargetPoly inp).natDegree ≤ inp.degBound := by
  unfold nodeTargetPoly NodeInput.degBound
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun z _ => ?_
  by_cases hq : inp.inQuadRegion z
  · unfold nodeSummandPoly
    by_cases haff : ∀ iv ∈ inp.affIntervals, iv.holds inp.dim z
    · rw [if_pos haff]
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (natDegree_list_prod_le _).trans ?_
      have hmap : ((inp.bases.map fun b => b.toPolyZ ^ (b.exp.evalZ inp.dim z).toNat).map
          Polynomial.natDegree).sum ≤
          (inp.m - 1) * (inp.bases.map fun b => (b.exp.evalZ inp.dim z).toNat).sum := by
        rw [List.map_map]
        have hgen : ∀ bs : List BaseTermData, (∀ b ∈ bs, b ∈ inp.bases) →
            (bs.map (fun b => (b.toPolyZ ^ (b.exp.evalZ inp.dim z).toNat).natDegree)).sum ≤
              (inp.m - 1) * (bs.map fun b => (b.exp.evalZ inp.dim z).toNat).sum := by
          intro bs hbs
          induction bs with
          | nil => simp
          | cons b bs ih =>
            simp only [List.map_cons, List.sum_cons, Nat.mul_add]
            have hb := hbs b List.mem_cons_self
            have hdeg_b : b.toPolyZ.natDegree ≤ inp.m - 1 :=
              b.natDegree_toPolyZ_le.trans (Nat.sub_le_sub_right (hV.bases_poly_len b hb) 1)
            have hpow : (b.toPolyZ ^ (b.exp.evalZ inp.dim z).toNat).natDegree ≤
                (inp.m - 1) * (b.exp.evalZ inp.dim z).toNat := by
              calc (b.toPolyZ ^ (b.exp.evalZ inp.dim z).toNat).natDegree
                  ≤ (b.exp.evalZ inp.dim z).toNat * b.toPolyZ.natDegree :=
                    Polynomial.natDegree_pow_le
                _ ≤ (b.exp.evalZ inp.dim z).toNat * (inp.m - 1) :=
                    Nat.mul_le_mul_left _ hdeg_b
                _ = (inp.m - 1) * (b.exp.evalZ inp.dim z).toNat := Nat.mul_comm _ _
            exact Nat.add_le_add hpow (ih fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb'))
        exact hgen inp.bases (fun _ h => h)
      exact hmap.trans (Nat.mul_le_mul_left _ (hV.bases_exp_sum z hq))
    · rw [if_neg haff]; simp
  · rw [nodeSummandPoly_eq_zero_of_not_inQuad hq]; simp

private lemma abs_list_prod_weights {inp : NodeInput} (hV : inp.Valid)
    (ts : List QuadTableData) (hts : ∀ t ∈ ts, t ∈ inp.quadTables) (z : Fin inp.dim → ℤ) :
    |(ts.map fun t => t.weightAt (t.qForm.evalZ inp.dim z)).prod| ≤
      ((max inp.M₀ 1 : ℕ) : ℤ) ^ ts.length := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', abs_mul]
    have ht := hts t List.mem_cons_self
    have hw : |t.weightAt (t.qForm.evalZ inp.dim z)| ≤ ((max inp.M₀ 1 : ℕ) : ℤ) := by
      unfold QuadTableData.weightAt
      split_ifs with h
      · have hlt : (t.qForm.evalZ inp.dim z).toNat < t.weights.length := by
          rw [hV.tables_weights_len t ht]; omega
        have hmem : t.weights.getD (t.qForm.evalZ inp.dim z).toNat 0 ∈ t.weights := by
          rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
        exact (hV.tables_weights_bound t ht _ hmem).trans (by exact_mod_cast le_max_left inp.M₀ 1)
      · simp
    exact mul_le_mul hw (ih fun t' ht' => hts t' (List.mem_cons_of_mem _ ht')) (abs_nonneg _)
      (Nat.cast_nonneg _)

theorem nodeTargetPoly_coeff_bound {inp : NodeInput} (hV : inp.Valid) (k : ℕ) :
    |(nodeTargetPoly inp).coeff k| ≤ (inp.coeffBound : ℤ) := by
  unfold nodeTargetPoly
  rw [Polynomial.finsetSum_coeff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ z ∈ targetBox inp.dim inp.boundC,
      |(nodeSummandPoly inp z).coeff k| ≤
        ((max inp.M₀ 1) ^ inp.quadTables.length * (max (inp.m * inp.M₀) 1) ^ inp.totalExpBound : ℕ) := by
    intro z _
    by_cases hq : inp.inQuadRegion z
    · unfold nodeSummandPoly
      by_cases haff : ∀ iv ∈ inp.affIntervals, iv.holds inp.dim z
      · rw [if_pos haff]
        dsimp only
        rw [Polynomial.coeff_C_mul, abs_mul, abs_mul]
        have hsgn : |(if inp.signZ z % 2 = 0 then (1 : ℤ) else -1)| = 1 := by
          split_ifs <;> decide
        rw [hsgn, one_mul]
        have hwt := abs_list_prod_weights hV inp.quadTables (fun _ h => h) z
        have hbase_l1 := l1_norm_list_prod_bases hV inp.bases (fun _ h => h) z
        set P := (inp.bases.map fun b => b.toPolyZ ^ (b.exp.evalZ inp.dim z).toNat).prod
        have hcoeff_le : |P.coeff k| ≤ ∑ j ∈ P.support, |P.coeff j| := by
          by_cases hk : k ∈ P.support
          · exact Finset.single_le_sum (f := fun j => |P.coeff j|) (fun _ _ => abs_nonneg _) hk
          · have h0 : P.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
            rw [h0, abs_zero]
            exact Finset.sum_nonneg fun _ _ => abs_nonneg _
        have hpow_le : (max (inp.m * inp.M₀) 1) ^ (inp.bases.map fun b => (b.exp.evalZ inp.dim z).toNat).sum ≤
            (max (inp.m * inp.M₀) 1) ^ inp.totalExpBound :=
          Nat.pow_le_pow_right (by omega : 0 < max (inp.m * inp.M₀) 1) (hV.bases_exp_sum z hq)
        have hbase : |P.coeff k| ≤ ((max (inp.m * inp.M₀) 1) ^ inp.totalExpBound : ℕ) :=
          hcoeff_le.trans (hbase_l1.trans (by exact_mod_cast hpow_le))
        have hmul := mul_le_mul hwt hbase (abs_nonneg _) (by positivity)
        push_cast at hmul ⊢
        exact hmul
      · rw [if_neg haff]; simp
    · rw [nodeSummandPoly_eq_zero_of_not_inQuad hq]; simp
  calc ∑ z ∈ targetBox inp.dim inp.boundC, |(nodeSummandPoly inp z).coeff k|
      ≤ ∑ _z ∈ targetBox inp.dim inp.boundC,
          (((max inp.M₀ 1) ^ inp.quadTables.length *
            (max (inp.m * inp.M₀) 1) ^ inp.totalExpBound : ℕ) : ℤ) :=
        Finset.sum_le_sum hterm
    _ = ((targetBox inp.dim inp.boundC).card : ℤ) *
          (((max inp.M₀ 1) ^ inp.quadTables.length *
            (max (inp.m * inp.M₀) 1) ^ inp.totalExpBound : ℕ) : ℤ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (inp.coeffBound : ℤ) := by
        have hcard : (targetBox inp.dim inp.boundC).card = (2 * inp.boundC + 1) ^ inp.dim := by
          unfold targetBox
          rw [Fintype.card_piFinset_const, Int.card_Icc]
          have hsub : (inp.boundC : ℤ) + 1 - -(inp.boundC : ℤ) = ((2 * inp.boundC + 1 : ℕ) : ℤ) := by
            push_cast; ring
          rw [hsub, Int.toNat_natCast]
        rw [hcard]
        unfold NodeInput.coeffBound
        push_cast; ring

/-! ### Exact Specification of `polyRedMod` and `nodeTargetRem_spec` -/

theorem polyRedMod_length (M₀ : ℕ) (fRem : List ℕ) (coeffs : List ℤ) :
    (polyRedMod M₀ fRem coeffs).length = fRem.length := by
  unfold Sqrt12.NodeTypes.polyRedMod
  suffices ∀ l : List ℤ,
      (l.foldl (fun acc c =>
        PTKit.rAdd M₀ (PTKit.rMulX M₀ fRem acc)
          (List.ofFn fun i : Fin fRem.length => if i.val = 0 then (c % (M₀ : ℤ)).toNat else 0))
        (List.replicate fRem.length 0)).length = fRem.length from this _
  intro l
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l c _ =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, rAdd_length, rMulX_length]

theorem polyRedMod_mem_lt {M₀ : ℕ} (hM : 0 < M₀) (fRem : List ℕ) (coeffs : List ℤ) :
    ∀ x ∈ polyRedMod M₀ fRem coeffs, x < M₀ := by
  unfold Sqrt12.NodeTypes.polyRedMod
  suffices ∀ l : List ℤ, ∀ x ∈ l.foldl (fun acc c =>
      PTKit.rAdd M₀ (PTKit.rMulX M₀ fRem acc)
        (List.ofFn fun i : Fin fRem.length => if i.val = 0 then (c % (M₀ : ℤ)).toNat else 0))
      (List.replicate fRem.length 0), x < M₀ from this _
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro x hx
    simp only [List.foldl_nil, List.mem_replicate] at hx
    rw [hx.2]; exact hM
  | append_singleton l c _ =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact rAdd_mem_lt hM _ _

private lemma listToPolyZMod_coeff (M₀ : ℕ) (cs : List ℕ) (k : ℕ) :
    (listToPolyZMod M₀ cs).coeff k = if k < cs.length then ((cs.getD k 0 : ℕ) : ZMod M₀) else 0 := by
  unfold listToPolyZMod
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial_apply]
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_range]

private lemma listToPolyZMod_rAdd (M₀ : ℕ) (a b : List ℕ) (hlen : a.length = b.length) :
    listToPolyZMod M₀ (PTKit.rAdd M₀ a b) = listToPolyZMod M₀ a + listToPolyZMod M₀ b := by
  ext k
  rw [Polynomial.coeff_add, listToPolyZMod_coeff, listToPolyZMod_coeff, listToPolyZMod_coeff,
    rAdd_length, hlen]
  by_cases hk : k < b.length
  · rw [if_pos hk, if_pos hk, if_pos hk]
    have hka : k < (PTKit.rAdd M₀ a b).length := by rw [rAdd_length, hlen]; exact hk
    rw [List.getD_eq_getElem _ _ hka]
    simp only [PTKit.rAdd, List.getElem_ofFn, ZMod.natCast_mod, Nat.cast_add]
  · simp [hk]

private lemma listToPolyZMod_rMulX {M₀ : ℕ} (fRem a : List ℕ) (hm : 1 ≤ fRem.length)
    (hlen : a.length = fRem.length) :
    AdjoinRoot.mk (fLiftPoly M₀ fRem) (listToPolyZMod M₀ (PTKit.rMulX M₀ fRem a)) =
      AdjoinRoot.mk (fLiftPoly M₀ fRem) (Polynomial.X * listToPolyZMod M₀ a) := by
  set m := fRem.length
  set top : ℕ := a.getD (m - 1) 0
  have hpoly : listToPolyZMod M₀ (PTKit.rMulX M₀ fRem a) =
      Polynomial.X * listToPolyZMod M₀ a - Polynomial.C (top : ZMod M₀) * fLiftPoly M₀ fRem := by
    ext k
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      fLiftPoly, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      listToPolyZMod_coeff, listToPolyZMod_coeff, rMulX_length]
    by_cases hk : k < m
    · rw [if_pos hk, if_pos hk, if_neg (by omega : k ≠ m)]
      have hk' : k < (PTKit.rMulX M₀ fRem a).length := by rw [rMulX_length]; exact hk
      rw [List.getD_eq_getElem _ _ hk']
      simp only [PTKit.rMulX, List.getElem_ofFn, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
      cases k with
      | zero =>
        simp [top, m]
      | succ k' =>
        rw [Polynomial.coeff_X_mul, listToPolyZMod_coeff, if_pos (by omega : k' < a.length)]
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        ring
    · rw [if_neg hk, if_neg hk]
      by_cases hkm : k = m
      · subst hkm
        rw [if_pos rfl]
        cases hm' : m with
        | zero => omega
        | succ k' =>
          rw [Polynomial.coeff_X_mul, listToPolyZMod_coeff, if_pos (by omega : k' < a.length)]
          simp only [Nat.add_sub_cancel, top, hm']
          ring
      · rw [if_neg hkm]
        cases k with
        | zero => omega
        | succ k' =>
          rw [Polynomial.coeff_X_mul, listToPolyZMod_coeff, if_neg (by omega : ¬ k' < a.length)]
          simp
  rw [hpoly, map_sub, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, sub_zero]

private lemma listToPolyZ_map_zmod (M₀ : ℕ) (cs : List ℤ) :
    (listToPolyZ cs).map (Int.castRingHom (ZMod M₀)) =
      ∑ j ∈ Finset.range cs.length, Polynomial.monomial j ((cs.getD j 0 : ℤ) : ZMod M₀) := by
  unfold listToPolyZ
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.map_monomial]; rfl

private lemma int_mod_toNat_cast_zmod {M₀ : ℕ} (hM : 0 < M₀) (c : ℤ) :
    (((c % (M₀ : ℤ)).toNat : ℕ) : ZMod M₀) = (c : ZMod M₀) := by
  have hnn : 0 ≤ c % (M₀ : ℤ) := Int.emod_nonneg c (by exact_mod_cast hM.ne')
  have hcast : (((c % (M₀ : ℤ)).toNat : ℕ) : ℤ) = c % (M₀ : ℤ) := Int.toNat_of_nonneg hnn
  have hdiv := Int.emod_add_mul_ediv c (M₀ : ℤ)
  have hz := congrArg (Int.cast : ℤ → ZMod M₀) hdiv
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
    add_zero] at hz
  rw [← Int.cast_natCast, hcast, hz]

/-- Exact algebraic correctness of `polyRedMod` in `AdjoinRoot (fLiftPoly M₀ fRem)`. -/
theorem polyRedMod_spec {M₀ : ℕ} (hM : 0 < M₀) {fRem : List ℕ} (hm : 1 ≤ fRem.length)
    (coeffs : List ℤ) :
    AdjoinRoot.mk (fLiftPoly M₀ fRem) (listToPolyZMod M₀ (polyRedMod M₀ fRem coeffs)) =
      AdjoinRoot.mk (fLiftPoly M₀ fRem) ((listToPolyZ coeffs).map (Int.castRingHom (ZMod M₀))) := by
  let step : List ℕ → ℤ → List ℕ := fun acc c =>
    PTKit.rAdd M₀ (PTKit.rMulX M₀ fRem acc)
      (List.ofFn fun i : Fin fRem.length => if i.val = 0 then (c % (M₀ : ℤ)).toNat else 0)
  have hfold : ∀ l : List ℤ,
      let res := l.foldl step (List.replicate fRem.length 0)
      res.length = fRem.length ∧
      AdjoinRoot.mk (fLiftPoly M₀ fRem) (listToPolyZMod M₀ res) =
        AdjoinRoot.mk (fLiftPoly M₀ fRem) ((listToPolyZ l.reverse).map (Int.castRingHom (ZMod M₀))) := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      refine ⟨by simp, ?_⟩
      simp only [List.foldl_nil, List.reverse_nil, listToPolyZ, List.length_nil, Finset.range_zero,
        Finset.sum_empty, Polynomial.map_zero]
      have hz : listToPolyZMod M₀ (List.replicate fRem.length 0) = 0 := by
        ext k; rw [listToPolyZMod_coeff, List.length_replicate]
        split_ifs with h
        · rw [List.getD_eq_getElem _ _ (by simp [h]), List.getElem_replicate]; simp
        · rfl
      rw [hz]
    | append_singleton l c ih =>
      obtain ⟨hlen, hmk⟩ := ih
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨by simp [step, rAdd_length, rMulX_length], ?_⟩
      set acc := l.foldl step (List.replicate fRem.length 0)
      set cPoly : List ℕ := List.ofFn fun i : Fin fRem.length => if i.val = 0 then (c % (M₀ : ℤ)).toNat else 0
      have hlen_mul : (PTKit.rMulX M₀ fRem acc).length = cPoly.length := by
        simp [rMulX_length, cPoly]
      have hcPoly_eq : listToPolyZMod M₀ cPoly = Polynomial.C (c : ZMod M₀) := by
        ext k
        rw [listToPolyZMod_coeff, Polynomial.coeff_C]
        have hclen : cPoly.length = fRem.length := by simp [cPoly]
        rw [hclen]
        cases k with
        | zero =>
          rw [if_pos (by omega : 0 < fRem.length), if_pos rfl]
          rw [List.getD_eq_getElem _ _ (by rw [hclen]; omega)]
          simp only [cPoly, List.getElem_ofFn, ↓reduceIte]
          exact int_mod_toNat_cast_zmod hM c
        | succ k' =>
          rw [if_neg (Nat.succ_ne_zero k')]
          split_ifs with hk
          · rw [List.getD_eq_getElem _ _ (by rw [hclen]; exact hk)]
            simp [cPoly]
          · rfl
      change AdjoinRoot.mk (fLiftPoly M₀ fRem) (listToPolyZMod M₀ (PTKit.rAdd M₀ (PTKit.rMulX M₀ fRem acc) cPoly)) = _
      rw [listToPolyZMod_rAdd M₀ _ _ hlen_mul, map_add, listToPolyZMod_rMulX fRem acc hm hlen,
        hcPoly_eq, map_mul, hmk, ← map_mul, ← map_add]
      congr 1
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
      rw [listToPolyZ_map_zmod, listToPolyZ_map_zmod]
      ext k
      rw [Polynomial.coeff_add, Polynomial.coeff_C]
      cases k with
      | zero =>
        simp [Polynomial.finsetSum_coeff, Finsupp.single_apply, Finset.sum_ite_eq']
      | succ k' =>
        rw [Polynomial.coeff_X_mul, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
        simp only [Polynomial.coeff_monomial_apply, Finset.sum_ite_eq', Finset.mem_range,
          List.length_cons, Nat.add_lt_add_iff_right, Nat.succ_ne_zero, ↓reduceIte,
          add_zero, List.getD_cons_succ]
  have h := (hfold coeffs.reverse).2
  simpa only [polyRedMod, List.reverse_reverse] using h

theorem nodeTargetRem_length {inp : NodeInput} (hV : inp.Valid) :
    (nodeTargetRem inp).length = inp.m := by
  rw [nodeTargetRem, polyRedMod_length, hV.fRem_len]

theorem nodeTargetRem_mem_lt {inp : NodeInput} (hV : inp.Valid) :
    ∀ x ∈ nodeTargetRem inp, x < inp.M₀ := by
  have hM : 0 < inp.M₀ := by rw [hV.M₀_eq]; exact pow_pos hV.p_prime.pos _
  exact polyRedMod_mem_lt hM _ _

/-- **Main Algebraic Specification (`nodeTargetRem_spec`):**
Connects `nodeTargetRem inp` directly to the image of `nodeTargetPoly inp` inside
`PadicLift.LiftedRing inp.p (inp.e - 1) fLift`! -/
theorem nodeTargetRem_spec {inp : NodeInput} (hV : inp.Valid) :
    let e' := inp.e - 1
    let M₀' := inp.p ^ (e' + 1)
    let fLift : Polynomial (ZMod M₀') := fLiftPoly M₀' inp.fRem
    (AdjoinRoot.mk fLift (listToPolyZMod M₀' (nodeTargetRem inp)) : LiftedRing inp.p e' fLift) =
      AdjoinRoot.mk fLift ((nodeTargetPoly inp).map (Int.castRingHom (ZMod M₀'))) := by
  intro e' M₀' fLift
  have hMeq : inp.M₀ = M₀' := by
    rw [hV.M₀_eq]
    dsimp only [M₀', e']
    congr 1; have := hV.e_pos; omega
  have hMpos : 0 < M₀' := by dsimp only [M₀']; exact pow_pos hV.p_prime.pos _
  have hm : 1 ≤ inp.fRem.length := by rw [hV.fRem_len]; exact hV.m_pos
  have hpoly_eq : listToPolyZ (List.ofFn fun k : Fin (inp.degBound + 1) => (nodeTargetPoly inp).coeff k.val) =
      nodeTargetPoly inp := by
    ext k
    unfold listToPolyZ
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial_apply, Finset.sum_ite_eq', Finset.mem_range, List.length_ofFn]
    by_cases hk : k < inp.degBound + 1
    · rw [if_pos hk, List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_ofFn]
    · rw [if_neg hk]
      have hdeg := nodeTargetPoly_natDegree_le hV
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  unfold nodeTargetRem
  rw [hMeq]
  have hspec := polyRedMod_spec hMpos hm
    (List.ofFn fun k : Fin (inp.degBound + 1) => (nodeTargetPoly inp).coeff k.val)
  rw [hpoly_eq] at hspec
  exact hspec

/-- `polyRedMod` is in `BinaryPT.P`. -/
theorem P.polyRedMod {I : Type} {X : I → Tree} {M₀ : I → ℕ} {fRem : I → List ℕ}
    {coeffs : I → List ℤ}
    (hM : P X M₀) (hMpos : ∀ i, 0 < M₀ i) (hf : P X fRem) (hc : P X coeffs) :
    P X (fun i => polyRedMod (M₀ i) (fRem i) (coeffs i)) := by
  unfold Sqrt12.NodeTypes.polyRedMod
  have hrev := hc.reverse
  have hinit : P X (fun i => List.replicate (fRem i).length 0) :=
    (hf.length.ofFn (f := fun _ _ => (0 : ℕ)) hf.length_small
      (fun {_ _ _} _ _ _ => P.const _ 0)).congr fun i => by simp [List.ofFn_const]
  refine hrev.foldl_of_step hinit ?_ ?_
  · intro J Y σ hσ j hj _ hacc hcoeff
    have hM' := hM.pull hσ
    have hf' := hf.pull hσ
    have hmulX := P.rMulX hM' hf' hacc
    have hcPoly : P Y (fun t => List.ofFn fun k : Fin (fRem (σ t)).length =>
        if k.val = 0 then (((coeffs (σ t)).reverse[j t]'(hj t) % (M₀ (σ t) : ℤ)).toNat) else 0) := by
      refine hf'.length.ofFn hf'.length_small ?_
      intro K Z τ hτ k hk
      have hmod := (hcoeff.pull hτ).imod (hM'.pull hτ).intCast
      have htoNat : P Z (fun t => (((coeffs (σ (τ t))).reverse[j (τ t)]'(hj (τ t)) % (M₀ (σ (τ t)) : ℤ)).toNat)) :=
        hmod.natAbs.congr fun t => by
          have hnn : 0 ≤ (coeffs (σ (τ t))).reverse[j (τ t)]'(hj (τ t)) % (M₀ (σ (τ t)) : ℤ) :=
            Int.emod_nonneg _ (by exact_mod_cast (hMpos (σ (τ t))).ne')
          omega
      exact (hk.finVal.eq (P.const Z 0)).ite htoNat (P.const Z 0)
    exact P.rAdd hM' hmulX hcPoly
  · have hw : Small X (fun i => (fRem i).length * ((M₀ i).size + 2) + 1) :=
      (hf.length_small.mul (hM.bitSize.add (Small.const X 2))).succ
    obtain ⟨k, hk⟩ := hw
    refine ⟨k, fun i j _ => ?_⟩
    suffices hinv : ∀ l : List ℤ,
        let acc := l.foldl (fun acc c =>
          PTKit.rAdd (M₀ i) (PTKit.rMulX (M₀ i) (fRem i) acc)
            (List.ofFn fun idx : Fin (fRem i).length => if idx.val = 0 then (c % (M₀ i : ℤ)).toNat else 0))
          (List.replicate (fRem i).length 0)
        acc.length = (fRem i).length ∧ ∀ x ∈ acc, x < M₀ i by
      obtain ⟨hlen, hlt⟩ := hinv (List.take j (coeffs i).reverse)
      have hwl := width_encode_list_le
        ((List.take j (coeffs i).reverse).foldl (fun acc c =>
          PTKit.rAdd (M₀ i) (PTKit.rMulX (M₀ i) (fRem i) acc)
            (List.ofFn fun idx : Fin (fRem i).length => if idx.val = 0 then (c % (M₀ i : ℤ)).toNat else 0))
          (List.replicate (fRem i).length 0))
        (w := (M₀ i).size + 1) (fun x hx => by
          rw [width_encode_nat]
          exact Nat.succ_le_succ (Nat.size_le_size (hlt x hx).le))
      rw [hlen] at hwl
      exact (by linarith : _ ≤ (fRem i).length * ((M₀ i).size + 2) + 1).trans (hk i)
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      refine ⟨by simp, fun x hx => ?_⟩
      simp only [List.foldl_nil, List.mem_replicate] at hx
      rw [hx.2]; exact hMpos i
    | append_singleton l c _ =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact ⟨by simp [rAdd_length, rMulX_length], rAdd_mem_lt (hMpos i) _ _⟩

end Sqrt12.NodeTypes

#print axioms Sqrt12.NodeTypes.QuadFormData.evalZ_eq_quadPhaseQ
#print axioms Sqrt12.NodeTypes.fifthRootCeil_spec
#print axioms Sqrt12.NodeTypes.shortBoxFinalW_le
#print axioms Sqrt12.NodeTypes.nodeTargetPoly_natDegree_le
#print axioms Sqrt12.NodeTypes.nodeTargetPoly_coeff_bound
#print axioms Sqrt12.NodeTypes.nodeTargetRem_spec
#print axioms Sqrt12.NodeTypes.P.polyRedMod
