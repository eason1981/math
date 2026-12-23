import Sqrt12.ApproxPT
import Sqrt12.VoronoiCVPPT
import Sqrt12.LinearPhasePT
import Sqrt12.GramEvalPT
import Sqrt12.QuadraticGaussFull
import ECSolve.TraceCRTLists

/-!
# Executable Certified Polynomial-Time Solver for Appendix A Theorem A.1 (`QuadGaussPT`)

This module assembles the complete computable, certified, `BinaryPT.P` solver for rational
quadratic lattice Gaussian sums (`gaussian.tex`, Theorem A.1), and re-exports Parts 1 & 2:

- **Part 1 (`Sqrt12.ApproxPT`):** `approxExpNegPi`, `approxEE`, `approxSqrt`, `dyadicRound`,
  `dyadicRoundPair`, `toComplex` (all certified + `BinaryPT.P`).
- **Part 2 (`Sqrt12.LinearPhasePT`):** `linearPhaseEval`, `linearPhaseEval_correct`,
  `linearPhaseEval_P` (rank-`r` doubling + Voronoi CVP, `BinaryPT.P` when `Small X (2^(2*r))`
  and `Small X t`).
- **Part 3 (`Sqrt12.QuadGaussPT`):**
  - `quadGaussEval`: executable depth-bounded (`K_max = 4 * (h + P + s + 8)`) single-child
    Gram recursion using a two-phase forward path (`fwdLoop`) + backward reconstruction
    (`List.foldl bwdStep`), evaluating Gram diagonals and pivot columns via rank-`2s`
    bilinear-phase Poisson summation (`Sqrt12.GramEvalPT.gramEntryEval`).
  - `quadGaussEval_correct`: proves
    `‖toComplex (quadGaussEval A a C b c P_prec) - quadGaussSum (matQuad (A.map Rat.cast)) (fun i => (a i : ℝ)) (quadPhase C b c)‖ ≤ 1 / (2 : ℝ) ^ P_prec`
    directly via `QuadraticGaussFull.certifiedRun_error` and `stopping_at_max_depth`.
  - `quadGaussEval_P`: proves `BinaryPT.P X quadGaussEval` whenever
    `Small X (fun i => 2 ^ (4 * s i))` and `Small X P_prec`.
-/

namespace Sqrt12.QuadGaussPT

-- Re-export Parts 1 & 2 + Gram helpers cleanly under `Sqrt12.QuadGaussPT`:
export Sqrt12.ApproxPT
  (toComplex cZero cOne cAdd cSub cMul cConj cScale cDiv cDivReal
   dyadicRound dyadicRound_error dyadicRound_den_dvd dyadicRound_den_le P_dyadicRound
   dyadicRoundPair dyadicRoundPair_error P_dyadicRoundPair
   approxSqrt approxSqrt_nonneg approxSqrt_error P_approxSqrt
   approxEE approxEE_error P_approxEE
   approxExpNegPi approxExpNegPi_error P_approxExpNegPi)

export Sqrt12.LinearPhasePT
  (linearPhaseSum linearPhaseEval linearPhaseEval_correct linearPhaseEval_P)

export Sqrt12.GramEvalPT
  (symMat quadPhaseQ quadPhase qRound nearestRatVec levelBaseEval gramEntryEval)

open Finset Complex Real Matrix
open scoped ComplexConjugate
open ECSolve.TraceCRT.BinaryPT ECSolve.Integral ECSolve.Integral.Program
open ECIdentity.Gram
open Sqrt12.DampedFilter Sqrt12.QuadraticGauss Sqrt12.QuadraticGaussFull
open Sqrt12.ApproxPT Sqrt12.VoronoiCVPPT Sqrt12.LinearPhasePT Sqrt12.GramEvalPT

/-! ## Section 1: Pivot Selection (`argmaxDiag`) & Pivot Column Sum (`pivotColSum`) -/

section PivotAndColumn

/-- One scan step for finding the maximizer of `(v j).1` over `j : Fin (2 ^ s)`. -/
def argmaxStep {s : ℕ} (v : Fin (2 ^ s) → ℚ × ℚ) (best : Fin (2 ^ s)) (t : ℕ) : Fin (2 ^ s) :=
  if h : t < 2 ^ s then
    if (v best).1 < (v ⟨t, h⟩).1 then ⟨t, h⟩ else best
  else best

/-- Iterative argmax over indices `0, ..., t - 1`. -/
def argmaxLoop {s : ℕ} (v : Fin (2 ^ s) → ℚ × ℚ) : ℕ → Fin (2 ^ s)
  | 0 => ⟨0, Nat.two_pow_pos s⟩
  | t + 1 => argmaxStep v (argmaxLoop v t) t

/-- Executable maximizer of `(v j).1` over `j : Fin (2 ^ s)`. -/
def argmaxDiag {s : ℕ} (v : Fin (2 ^ s) → ℚ × ℚ) : Fin (2 ^ s) :=
  argmaxLoop v (2 ^ s)

theorem argmaxLoop_spec {s : ℕ} (v : Fin (2 ^ s) → ℚ × ℚ) (t : ℕ) (ht : t ≤ 2 ^ s) :
    ∀ j : Fin (2 ^ s), j.val < t → (v j).1 ≤ (v (argmaxLoop v t)).1 := by
  induction t with
  | zero => intro j hj; omega
  | succ t ih =>
    intro j hj
    have hlt : t < 2 ^ s := by omega
    simp only [argmaxLoop, argmaxStep, hlt, dite_true]
    by_cases hjt : j.val = t
    · have hj_eq : j = ⟨t, hlt⟩ := Fin.ext hjt
      subst hj_eq
      split_ifs with h
      · exact le_rfl
      · exact not_lt.mp h
    · have hle : (v j).1 ≤ (v (argmaxLoop v t)).1 := ih (by omega) j (by omega)
      split_ifs with h
      · exact hle.trans h.le
      · exact hle

theorem argmaxDiag_spec {s : ℕ} (v : Fin (2 ^ s) → ℚ × ℚ) :
    ∀ j : Fin (2 ^ s), (v j).1 ≤ (v (argmaxDiag v)).1 :=
  fun j => argmaxLoop_spec v (2 ^ s) le_rfl j j.isLt

/-- Gram diagonal vector at node `(k, d)` with precision `m`. -/
def diagVec {s : ℕ} (A Ainv : Matrix (Fin s) (Fin s) ℚ) (detA : ℚ) (h : ℕ)
    (a : Fin s → ℚ) (C_sym : Matrix (Fin s) (Fin s) ℚ) (b : Fin s → ℚ) (c : ℚ)
    (k : ℕ) (d : Fin s → ℤ) (m : ℕ) : Fin (2 ^ s) → ℚ × ℚ :=
  fun idx =>
    let bits := natToBits s idx.val
    gramEntryEval A Ainv detA h a C_sym b c k d m bits bits

/-- Sum of the pivot column `∑ ε, G_{ε, p}` at node `(k, d)` with precision `m`. -/
def pivotColSum {s : ℕ} (A Ainv : Matrix (Fin s) (Fin s) ℚ) (detA : ℚ) (h : ℕ)
    (a : Fin s → ℚ) (C_sym : Matrix (Fin s) (Fin s) ℚ) (b : Fin s → ℚ) (c : ℚ)
    (k : ℕ) (d : Fin s → ℤ) (m : ℕ) (pIdx : Fin (2 ^ s)) : ℚ × ℚ :=
  let pBits := natToBits s pIdx.val
  ∑ idx : Fin (2 ^ s),
    gramEntryEval A Ainv detA h a C_sym b c k d m (natToBits s idx.val) pBits

/-- Denominator of a sum of rationals whose denominators all divide `D > 0` divides `D`. -/
theorem rat_add_den_dvd {x y : ℚ} {D : ℕ} (hD : 0 < D) (hx : x.den ∣ D) (hy : y.den ∣ D) :
    (x + y).den ∣ D := by
  obtain ⟨kx, hkx⟩ := hx
  obtain ⟨ky, hky⟩ := hy
  have hxy : x + y = mkRat (x.num * (kx : ℤ) + y.num * (ky : ℤ)) D := by
    rw [Rat.mkRat_eq_div]
    have hx_eq : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
    have hy_eq : y = (y.num : ℚ) / (y.den : ℚ) := (Rat.num_div_den y).symm
    have hD_ne : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
    have hxden_ne : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
    have hyden_ne : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_nz
    have hkxQ : (D : ℚ) = (x.den : ℚ) * (kx : ℚ) := by exact_mod_cast hkx
    have hkyQ : (D : ℚ) = (y.den : ℚ) * (ky : ℚ) := by exact_mod_cast hky
    conv_lhs => rw [hx_eq, hy_eq]
    rw [div_add_div _ _ hxden_ne hyden_ne,
      div_eq_div_iff (mul_ne_zero hxden_ne hyden_ne) hD_ne]
    push_cast
    linear_combination (x.num : ℚ) * (y.den : ℚ) * hkxQ + (y.num : ℚ) * (x.den : ℚ) * hkyQ
  rw [hxy, Rat.den_mkRat, if_neg hD.ne']
  exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

theorem rat_sum_den_dvd {α : Type*} (S : Finset α) (f : α → ℚ) {D : ℕ} (hD : 0 < D)
    (hf : ∀ a ∈ S, (f a).den ∣ D) :
    (∑ a ∈ S, f a).den ∣ D := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact rat_add_den_dvd hD (hf a (Finset.mem_insert_self a S))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

theorem dyadicRoundPair_den_dvd (z : ℚ × ℚ) (p : ℕ) :
    (dyadicRoundPair z p).1.den ∣ 2 ^ (p + 1) ∧ (dyadicRoundPair z p).2.den ∣ 2 ^ (p + 1) :=
  ⟨dyadicRound_den_dvd z.1 (p + 1), dyadicRound_den_dvd z.2 (p + 1)⟩

theorem gramEntryEval_den_dvd {s : ℕ} (A Ainv : Matrix (Fin s) (Fin s) ℚ) (detA : ℚ) (h : ℕ)
    (a : Fin s → ℚ) (C_sym : Matrix (Fin s) (Fin s) ℚ) (b : Fin s → ℚ) (c : ℚ)
    (k : ℕ) (d : Fin s → ℤ) (m : ℕ) (ε η : Fin s → Bool) :
    (gramEntryEval A Ainv detA h a C_sym b c k d m ε η).1.den ∣ 2 ^ (2 * m + 2 * s + 13) ∧
    (gramEntryEval A Ainv detA h a C_sym b c k d m ε η).2.den ∣ 2 ^ (2 * m + 2 * s + 13) := by
  rw [show 2 * m + 2 * s + 13 = (2 * m + 2 * s + 12) + 1 by omega]
  unfold gramEntryEval
  exact dyadicRoundPair_den_dvd _ (2 * m + 2 * s + 12)

theorem pivotColSum_den_le {s : ℕ} (A Ainv : Matrix (Fin s) (Fin s) ℚ) (detA : ℚ) (h : ℕ)
    (a : Fin s → ℚ) (C_sym : Matrix (Fin s) (Fin s) ℚ) (b : Fin s → ℚ) (c : ℚ)
    (k : ℕ) (d : Fin s → ℤ) (m : ℕ) (pIdx : Fin (2 ^ s)) :
    (pivotColSum A Ainv detA h a C_sym b c k d m pIdx).1.den ≤ 2 ^ (2 * m + 2 * s + 13) ∧
    (pivotColSum A Ainv detA h a C_sym b c k d m pIdx).2.den ≤ 2 ^ (2 * m + 2 * s + 13) := by
  unfold pivotColSum
  rw [Prod.fst_sum, Prod.snd_sum]
  have hpos : 0 < 2 ^ (2 * m + 2 * s + 13) := Nat.two_pow_pos _
  refine ⟨Nat.le_of_dvd hpos (rat_sum_den_dvd _ _ hpos fun idx _ =>
      (gramEntryEval_den_dvd A Ainv detA h a C_sym b c k d m _ _).1),
    Nat.le_of_dvd hpos (rat_sum_den_dvd _ _ hpos fun idx _ =>
      (gramEntryEval_den_dvd A Ainv detA h a C_sym b c k d m _ _).2)⟩

theorem pivotColSum_toComplex {s : ℕ} (A Ainv : Matrix (Fin s) (Fin s) ℚ) (detA : ℚ) (h : ℕ)
    (a : Fin s → ℚ) (C_sym : Matrix (Fin s) (Fin s) ℚ) (b : Fin s → ℚ) (c : ℚ)
    (k : ℕ) (d : Fin s → ℤ) (m : ℕ) (pIdx : Fin (2 ^ s)) :
    toComplex (pivotColSum A Ainv detA h a C_sym b c k d m pIdx) =
      ∑ ε : Fin s → Bool,
        toComplex (gramEntryEval A Ainv detA h a C_sym b c k d m ε (natToBits s pIdx.val)) := by
  have hsum : toComplex (pivotColSum A Ainv detA h a C_sym b c k d m pIdx) =
      ∑ idx : Fin (2 ^ s),
        toComplex (gramEntryEval A Ainv detA h a C_sym b c k d m
          (natToBits s idx.val) (natToBits s pIdx.val)) := by
    apply Complex.ext <;> simp [toComplex, pivotColSum, Prod.fst_sum, Prod.snd_sum]
  rw [hsum]
  exact Fintype.sum_equiv (bitsEquivFin s).symm _ _ fun idx => rfl

theorem pivotColSum_norm_le {s : ℕ}
    {A : Matrix (Fin s) (Fin s) ℚ} (hA : (A.map (Rat.cast : ℚ → ℝ)).PosDef)
    (a : Fin s → ℚ) {C_sym : Matrix (Fin s) (Fin s) ℚ} (hCsym : ∀ i j, C_sym i j = C_sym j i)
    (b : Fin s → ℚ) (c : ℚ) (k : ℕ) (d : Fin s → ℤ) (m : ℕ) (pIdx : Fin (2 ^ s)) :
    ‖toComplex (pivotColSum A (qInv A) (qDet A) (invNormExp A) a C_sym b c k d m pIdx)‖ ≤
      (2 : ℝ) ^ s * ((2 : ℝ) ^ (2 * s * (invNormExp A + 2)) + 1) := by
  rw [pivotColSum_toComplex]
  calc ‖∑ ε : Fin s → Bool,
          toComplex (gramEntryEval A (qInv A) (qDet A) (invNormExp A) a C_sym b c k d m
            ε (natToBits s pIdx.val))‖
      ≤ ∑ _ε : Fin s → Bool, ((2 : ℝ) ^ (2 * s * (invNormExp A + 2)) + 1) :=
        norm_sum_le_of_le Finset.univ fun ε _ =>
          gramEntryEval_norm_le hA a hCsym b c k d m ε (natToBits s pIdx.val)
    _ = (2 : ℝ) ^ s * ((2 : ℝ) ^ (2 * s * (invNormExp A + 2)) + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

section PivotPT
variable {I : Type} {X : I → Tree}

theorem nat_size_le_self (n : ℕ) : n.size ≤ n :=
  Nat.size_le.mpr Nat.lt_two_pow_self

theorem nat_width_le (n : ℕ) : (encode n).width ≤ n + 2 := by
  have h := width_encode_nat n
  have hs := nat_size_le_self n
  omega

theorem P_argmaxDiag {s : I → ℕ} {v : ∀ i, Fin (2 ^ (s i)) → ℚ × ℚ}
    (hs : P X s) (hs2s : Small X (fun i => 2 ^ (s i))) (hv : P X v) :
    P X (fun i => argmaxDiag (v i)) := by
  have hss : Small X s := hs2s.mono fun i => Nat.lt_two_pow_self.le
  have h2s : P X (fun i => 2 ^ (s i)) := (P.const X 2).npow hs hss
  have hw_fin : ∃ k : ℕ, ∀ i t, t ≤ 2 ^ (s i) →
      (encode (argmaxLoop (v i) t)).width ≤ ((X i).width + 2) ^ k := by
    obtain ⟨k0, hk0⟩ := hs2s
    refine ⟨k0 + 2, fun i t _ => ?_⟩
    have h1 : (encode (argmaxLoop (v i) t)).width ≤ 2 * (2 ^ (s i)) + 2 := by
      have hv_lt : (argmaxLoop (v i) t).val < 2 ^ (s i) := (argmaxLoop (v i) t).isLt
      have hw : (encode (argmaxLoop (v i) t)).width = (encode (argmaxLoop (v i) t).val).width := rfl
      rw [hw]
      have hnw := nat_width_le (argmaxLoop (v i) t).val
      omega
    have hX2 : 2 ≤ (X i).width + 2 := by omega
    have hpowk : ((X i).width + 2) ^ k0 * 4 ≤ ((X i).width + 2) ^ (k0 + 2) := by
      rw [pow_add]
      have : 4 ≤ ((X i).width + 2) ^ 2 := by nlinarith
      exact Nat.mul_le_mul_left _ this
    have hk0i : 2 ^ (s i) ≤ ((X i).width + 2) ^ k0 := hk0 i
    have h1_le : 1 ≤ ((X i).width + 2) ^ k0 := Nat.one_le_pow _ _ (by omega)
    omega
  refine h2s.loop (A := fun i _ => Fin (2 ^ (s i))) hs2s
    (fun i t => argmaxLoop (v i) t) hw_fin ?_ ?_
  · exact P.finMk (P.const X 0) fun i => Nat.two_pow_pos (s i)
  · intro J Y σ hσ t ht htp hbest
    have hidx : P Y (fun u => (⟨t u, ht u⟩ : Fin (2 ^ (s (σ u))))) := P.finMk htp ht
    have hvBest := (Program.fin_entry (hv.pull hσ) hbest).fst
    have hvCur := (Program.fin_entry (hv.pull hσ) hidx).fst
    refine ((hvBest.qlt hvCur).ite hidx hbest).congr fun u => ?_
    simp only [argmaxLoop, argmaxStep, ht u, dite_true]

theorem P_diagVec {s : I → ℕ}
    {A : ∀ i, Matrix (Fin (s i)) (Fin (s i)) ℚ}
    {a : ∀ i, Fin (s i) → ℚ}
    {C_sym : ∀ i, Matrix (Fin (s i)) (Fin (s i)) ℚ}
    {b : ∀ i, Fin (s i) → ℚ} {c : I → ℚ}
    {k : I → ℕ} {d : ∀ i, Fin (s i) → ℤ} {m : I → ℕ}
    (hs : P X s) (hs4 : Small X (fun i => 2 ^ (4 * s i)))
    (hA : P X A) (hApd : ∀ i, ((A i).map (Rat.cast : ℚ → ℝ)).PosDef)
    (ha : P X a) (hC : P X C_sym) (hb : P X b) (hc : P X c)
    (hk : P X k) (hsk : Small X k) (hd : P X d) (hm : P X m) (hsm : Small X m) :
    P X (fun i => diagVec (A i) (qInv (A i)) (qDet (A i)) (invNormExp (A i))
      (a i) (C_sym i) (b i) (c i) (k i) (d i) (m i)) := by
  have hss : Small X s := hs4.mono fun i =>
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hs2s : Small X (fun i => 2 ^ (s i)) :=
    hs4.mono fun i => Nat.pow_le_pow_right (by decide) (by omega)
  have h2s : P X (fun i => 2 ^ (s i)) := (P.const X 2).npow hs hss
  refine Program.fin_vec h2s hs2s ?_
  intro J Y σ hσ idx hidx
  have hbits := P_natToBits (hs.pull hσ) (hss.pull hσ) hidx.finVal
  exact P_gramEntryEval (hs.pull hσ) (hs4.pull hσ) (hA.pull hσ) (fun t => hApd (σ t))
    (ha.pull hσ) (hC.pull hσ) (hb.pull hσ) (hc.pull hσ)
    (hk.pull hσ) (hsk.pull hσ) (hd.pull hσ) (hm.pull hσ) (hsm.pull hσ) hbits hbits

theorem P_pivotColSum {s : I → ℕ}
    {A : ∀ i, Matrix (Fin (s i)) (Fin (s i)) ℚ}
    {a : ∀ i, Fin (s i) → ℚ}
    {C_sym : ∀ i, Matrix (Fin (s i)) (Fin (s i)) ℚ}
    {b : ∀ i, Fin (s i) → ℚ} {c : I → ℚ}
    {k : I → ℕ} {d : ∀ i, Fin (s i) → ℤ} {m : I → ℕ}
    {pIdx : ∀ i, Fin (2 ^ (s i))}
    (hs : P X s) (hs4 : Small X (fun i => 2 ^ (4 * s i)))
    (hA : P X A) (hApd : ∀ i, ((A i).map (Rat.cast : ℚ → ℝ)).PosDef)
    (ha : P X a) (hC : P X C_sym) (hb : P X b) (hc : P X c)
    (hk : P X k) (hsk : Small X k) (hd : P X d) (hm : P X m) (hsm : Small X m)
    (hpIdx : P X pIdx) :
    P X (fun i => pivotColSum (A i) (qInv (A i)) (qDet (A i)) (invNormExp (A i))
      (a i) (C_sym i) (b i) (c i) (k i) (d i) (m i) (pIdx i)) := by
  have hss : Small X s := hs4.mono fun i =>
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hs2s : Small X (fun i => 2 ^ (s i)) :=
    hs4.mono fun i => Nat.pow_le_pow_right (by decide) (by omega)
  have h2s : P X (fun i => 2 ^ (s i)) := (P.const X 2).npow hs hss
  have hpBits := P_natToBits hs hss hpIdx.finVal
  refine h2s.qpairSumFin hs2s ?_
  intro J Y σ hσ idx hidx
  have hbits := P_natToBits (hs.pull hσ) (hss.pull hσ) hidx.finVal
  exact P_gramEntryEval (hs.pull hσ) (hs4.pull hσ) (hA.pull hσ) (fun t => hApd (σ t))
    (ha.pull hσ) (hC.pull hσ) (hb.pull hσ) (hc.pull hσ)
    (hk.pull hσ) (hsk.pull hσ) (hd.pull hσ) (hm.pull hσ) (hsm.pull hσ) hbits (hpBits.pull hσ)

end PivotPT

end PivotAndColumn

/-! ## Section 2: Recursive Specification (`quadGaussRec`) & `CertifiedRun` Soundness -/

section RecursiveSpec

/-- Depth parameter `H₀ = h + P + s + 8`. -/
def quadGaussH0 (h P_prec s : ℕ) : ℕ := h + P_prec + s + 8

/-- Maximum recursion depth `K_max = 4 * H₀`. -/
def quadGaussKMax (h P_prec s : ℕ) : ℕ := 4 * quadGaussH0 h P_prec s

/-- Stopping condition at depth `k` with precision `m`: `64 * (s + m + 1)^2 * 2^h ≤ 2^(2*k)`. -/
def stopCond (s h k m : ℕ) : Bool :=
  decide (64 * (s + m + 1) ^ 2 * 2 ^ h ≤ 2 ^ (2 * k))

theorem stopCond_true_iff (s h k m : ℕ) :
    stopCond s h k m = true ↔
      (64 * (s + m + 1 : ℕ) ^ 2 : ℝ) ≤ (2 : ℝ) ^ (2 * k) / (2 : ℝ) ^ h := by
  unfold stopCond
  rw [decide_eq_true_eq, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ h)]
  constructor
  · intro hnat
    have hr : ((64 * (s + m + 1) ^ 2 * 2 ^ h : ℕ) : ℝ) ≤ ((2 ^ (2 * k) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hr
  · intro hr
    have hnat_r : ((64 * (s + m + 1) ^ 2 * 2 ^ h : ℕ) : ℝ) ≤ ((2 ^ (2 * k) : ℕ) : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hr
    exact_mod_cast hnat_r

/-- Rational threshold `4 * τ² = 4 * (1 / (16 * 2^m * 2^s))²`. -/
def pivotThresh (s m : ℕ) : ℚ :=
  4 * (1 / ((16 * 2 ^ m * 2 ^ s : ℕ) : ℚ)) ^ 2

theorem pivotThresh_cast (s m : ℕ) :
    (pivotThresh s m : ℝ) = 4 * ((1 / (2 : ℝ) ^ m) / (16 * (2 : ℝ) ^ s)) ^ 2 := by
  unfold pivotThresh
  push_cast
  have h1 : (2 : ℝ) ^ m ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ s ≠ 0 := by positivity
  field_simp

/-- One backward reconstruction step: `dyadicRoundPair (colSum / conj w) (m + 4)`. -/
def bwdStep (w : ℚ × ℚ) (frame : ℕ × (ℚ × ℚ)) : ℚ × ℚ :=
  dyadicRoundPair (cDiv frame.2 (cConj w)) (frame.1 + 4)

/-- Fuel-indexed single-child Gram recursion (used as specification for `CertifiedRun`). -/
def quadGaussRec {s : ℕ} (A Ainv : Matrix (Fin s) (Fin s) ℚ) (detA : ℚ) (h : ℕ)
    (a : Fin s → ℚ) (C_sym : Matrix (Fin s) (Fin s) ℚ) (b : Fin s → ℚ) (c : ℚ)
    (P_prec : ℕ) : (fuel : ℕ) → (k : ℕ) → (d : Fin s → ℤ) → ℚ × ℚ
  | 0, k, d => levelBaseEval A a C_sym b c k d (P_prec + (s + 6) * k)
  | fuel + 1, k, d =>
    let m := P_prec + (s + 6) * k
    if stopCond s h k m then
      levelBaseEval A a C_sym b c k d m
    else
      let diag := diagVec A Ainv detA h a C_sym b c k d m
      let pIdx := argmaxDiag diag
      if (diag pIdx).1 ≤ pivotThresh s m then
        (0, 0)
      else
        let colSum := pivotColSum A Ainv detA h a C_sym b c k d m pIdx
        let pBits := natToBits s pIdx.val
        let dNext : Fin s → ℤ := fun i => d i + ((2 ^ k : ℕ) : ℤ) * (if pBits i then 1 else 0)
        let w := quadGaussRec A Ainv detA h a C_sym b c P_prec fuel (k + 1) dNext
        bwdStep w (m, colSum)

/-- **CertifiedRun Soundness of `quadGaussRec`:**
For any `(fuel, k, d)` with `fuel + k = quadGaussKMax (invNormExp A) P_prec s`,
the output of `quadGaussRec` satisfies `QuadraticGaussFull.CertifiedRun`! -/
theorem quadGaussRec_certified {s : ℕ}
    {A : Matrix (Fin s) (Fin s) ℚ} (hA : (A.map (Rat.cast : ℚ → ℝ)).PosDef)
    (a : Fin s → ℚ) {C_sym : Matrix (Fin s) (Fin s) ℚ} (hCsym : ∀ i j, C_sym i j = C_sym j i)
    (b : Fin s → ℚ) (c : ℚ) (P_prec : ℕ) :
    ∀ (fuel k : ℕ) (d : Fin s → ℤ),
      fuel + k = quadGaussKMax (invNormExp A) P_prec s →
      CertifiedRun (invNormExp A) k (P_prec + (s + 6) * k)
        (matQuad ((levelQuadMat A k).map (Rat.cast : ℚ → ℝ)))
        (fun i => (levelShift a k d i : ℝ))
        (levelPhase C_sym b c k d)
        (toComplex (quadGaussRec A (qInv A) (qDet A) (invNormExp A) a C_sym b c P_prec fuel k d)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k d hfk
    have hk_eq : k = quadGaussKMax (invNormExp A) P_prec s := by omega
    refine CertifiedRun.stop (levelQuadMat_dom hA k) ?_ (levelBaseEval_error hA a C_sym b c k d _)
    rw [hk_eq]
    simpa only [quadGaussKMax, quadGaussH0, zero_add] using
      stopping_at_max_depth 0 (invNormExp A) P_prec s
  | succ fuel ih =>
    intro k d hfk
    set h := invNormExp A
    set m := P_prec + (s + 6) * k
    unfold quadGaussRec
    dsimp only
    change CertifiedRun h k m _ _ _ (toComplex (if stopCond s h k m = true then _ else _))
    by_cases hst : stopCond s h k m = true
    · rw [if_pos hst]
      exact CertifiedRun.stop (levelQuadMat_dom hA k)
        ((stopCond_true_iff s h k m).mp hst)
        (levelBaseEval_error hA a C_sym b c k d m)
    · rw [if_neg hst]
      set diagV := diagVec A (qInv A) (qDet A) h a C_sym b c k d m
      set pIdx := argmaxDiag diagV
      set pBits := natToBits s pIdx.val
      set colSum := pivotColSum A (qInv A) (qDet A) h a C_sym b c k d m pIdx
      set dNext : Fin s → ℤ := fun i => d i + ((2 ^ k : ℕ) : ℤ) * (if pBits i then 1 else 0)
      set wQ := quadGaussRec A (qInv A) (qDet A) h a C_sym b c P_prec fuel (k + 1) dNext
      let diagC : (Fin s → Bool) → ℂ := fun ε => toComplex (diagV (bitsToFin ε))
      let colC : (Fin s → Bool) → ℂ := fun ε =>
        toComplex (gramEntryEval A (qInv A) (qDet A) h a C_sym b c k d m ε pBits)
      have hpIdx_eq : bitsToFin pBits = pIdx := by
        ext; exact bitsToNat_natToBits pIdx.isLt
      have htoC_re : ∀ z : ℚ × ℚ, (toComplex z).re = (z.1 : ℝ) := fun z => by
        simp [toComplex]
      have hpiv : IsPivot Finset.univ diagC pBits := by
        refine ⟨Finset.mem_univ _, fun ε _ => ?_⟩
        dsimp only [diagC]
        rw [htoC_re, htoC_re, hpIdx_eq]
        exact Rat.cast_le.mpr (argmaxDiag_spec diagV (bitsToFin ε))
      have hdiag_err : ∀ ε : Fin s → Bool,
          ‖diagC ε - childSum (matQuad ((levelQuadMat A k).map (Rat.cast : ℚ → ℝ)))
            (fun i => (levelShift a k d i : ℝ)) (levelPhase C_sym b c k d) ε *
            conj (childSum (matQuad ((levelQuadMat A k).map (Rat.cast : ℚ → ℝ)))
              (fun i => (levelShift a k d i : ℝ)) (levelPhase C_sym b c k d) ε)‖ ≤
            ((1 / (2 : ℝ) ^ m) / (16 * 2 ^ s)) ^ 2 / 4 := by
        intro ε
        have hbits : natToBits s (bitsToFin ε).val = ε := natToBits_bitsToNat ε
        have hdiag_def : diagC ε = toComplex (gramEntryEval A (qInv A) (qDet A) h a C_sym b c k d m
            (natToBits s (bitsToFin ε).val) (natToBits s (bitsToFin ε).val)) := rfl
        rw [hdiag_def, hbits]
        exact gramEntryEval_error hA a hCsym b c k d m ε ε
      have hcol_err : ∀ ε : Fin s → Bool,
          ‖colC ε - childSum (matQuad ((levelQuadMat A k).map (Rat.cast : ℚ → ℝ)))
            (fun i => (levelShift a k d i : ℝ)) (levelPhase C_sym b c k d) ε *
            conj (childSum (matQuad ((levelQuadMat A k).map (Rat.cast : ℚ → ℝ)))
              (fun i => (levelShift a k d i : ℝ)) (levelPhase C_sym b c k d) pBits)‖ ≤
            ((1 / (2 : ℝ) ^ m) / (16 * 2 ^ s)) ^ 2 / 4 := fun ε =>
        gramEntryEval_error hA a hCsym b c k d m ε pBits
      have hrec : 4 * ((1 / (2 : ℝ) ^ m) / (16 * 2 ^ s)) ^ 2 < (diagC pBits).re →
          CertifiedRun h (k + 1) (m + s + 6)
            (fun y => matQuad ((levelQuadMat A k).map (Rat.cast : ℚ → ℝ)) (fun i => 2 * y i))
            (fun i => ((levelShift a k d i : ℝ) - (if pBits i then (1 : ℝ) else 0)) / 2)
            (fun x => levelPhase C_sym b c k d (fun i => 2 * x i + (if pBits i then 1 else 0)))
            (toComplex wQ) := by
        intro _
        have hih := ih (k + 1) dNext (by omega)
        have hm_eq : P_prec + (s + 6) * (k + 1) = m + s + 6 := by dsimp only [m]; ring
        have hq_eq : (fun y => matQuad ((levelQuadMat A k).map (Rat.cast : ℚ → ℝ)) (fun i => 2 * y i)) =
            matQuad ((levelQuadMat A (k + 1)).map (Rat.cast : ℚ → ℝ)) := by
          funext y; exact matQuad_levelQuadMat_child A k y
        rw [hq_eq, levelShift_child, levelPhase_child, ← hm_eq]
        exact hih
      have hre_eq : (diagC pBits).re = ((diagV pIdx).1 : ℝ) := by
        simp [diagC, hpIdx_eq, toComplex]
      have hcond_iff : (diagV pIdx).1 ≤ pivotThresh s m ↔
          (diagC pBits).re ≤ 4 * ((1 / (2 : ℝ) ^ m) / (16 * 2 ^ s)) ^ 2 := by
        rw [hre_eq, ← pivotThresh_cast s m]
        exact_mod_cast Iff.rfl
      change CertifiedRun h k m _ _ _
        (toComplex (if (diagV pIdx).1 ≤ pivotThresh s m then (0, 0) else bwdStep wQ (m, colSum)))
      refine CertifiedRun.step diagC colC pBits (toComplex wQ) _
        (levelQuadMat_dom hA k) hpiv hdiag_err hcol_err hrec ?_
      by_cases hsm : (diagV pIdx).1 ≤ pivotThresh s m
      · have hsmR := hcond_iff.mp hsm
        rw [if_pos hsmR, if_pos hsm]
        simp [toComplex]
      · have hsmR : ¬ ((diagC pBits).re ≤ 4 * ((1 / (2 : ℝ) ^ m) / (16 * 2 ^ s)) ^ 2) :=
          fun hle => hsm (hcond_iff.mpr hle)
        rw [if_neg hsmR, if_neg hsm]
        have hcolSumC : toComplex colSum = ∑ ε : Fin s → Bool, colC ε :=
          pivotColSum_toComplex A (qInv A) (qDet A) h a C_sym b c k d m pIdx
        have hdivC : toComplex (cDiv colSum (cConj wQ)) =
            (∑ ε : Fin s → Bool, colC ε) / conj (toComplex wQ) := by
          have hconj_ne : toComplex (cConj wQ) ≠ 0 := by
            rw [toComplex_cConj]
            have hlarge : 4 * ((1 / (2 : ℝ) ^ m) / (16 * 2 ^ s)) ^ 2 < (diagC pBits).re :=
              lt_of_not_ge hsmR
            have hτ_pos : (0 : ℝ) < (1 / (2 : ℝ) ^ m) / (16 * 2 ^ s) := by positivity
            have hbig := (ECIdentity.Gram.large_pivot hpiv (fun ε _ => hdiag_err ε) hlarge).1
            have hw_err : ‖toComplex wQ -
                childSum (matQuad ((levelQuadMat A k).map (Rat.cast : ℚ → ℝ)))
                  (fun i => (levelShift a k d i : ℝ)) (levelPhase C_sym b c k d) pBits‖ ≤
                ((1 / (2 : ℝ) ^ m) / (16 * 2 ^ s)) / 4 := by
              have hce := certifiedRun_error (hrec hlarge)
              rw [(ECIdentity.Gram.bit_allocation s m).1]
              simpa only [childSum, Nat.add_assoc] using hce
            have hden_lo := ECIdentity.Gram.denominator_lower hw_err
            exact norm_pos_iff.mp (by linarith)
          rw [toComplex_cDiv _ _ hconj_ne, toComplex_cConj, hcolSumC]
        rw [show bwdStep wQ (m, colSum) = dyadicRoundPair (cDiv colSum (cConj wQ)) (m + 4) from rfl,
          ← hdivC]
        refine (dyadicRoundPair_error (cDiv colSum (cConj wQ)) (m + 4)).trans ?_
        have hp : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        rw [pow_add]
        field_simp; norm_num

/-- Uniform norm & denominator bounds on every value produced by `quadGaussRec`. -/
theorem quadGaussRec_bounds {s : ℕ}
    {A : Matrix (Fin s) (Fin s) ℚ} (hA : (A.map (Rat.cast : ℚ → ℝ)).PosDef)
    (a : Fin s → ℚ) {C_sym : Matrix (Fin s) (Fin s) ℚ} (hCsym : ∀ i j, C_sym i j = C_sym j i)
    (b : Fin s → ℚ) (c : ℚ) (P_prec : ℕ) (fuel k : ℕ) (d : Fin s → ℤ)
    (hfk : fuel + k = quadGaussKMax (invNormExp A) P_prec s) :
    let h := invNormExp A
    let K_max := quadGaussKMax h P_prec s
    let m_max := P_prec + (s + 6) * K_max
    let v := quadGaussRec A (qInv A) (qDet A) h a C_sym b c P_prec fuel k d
    ‖toComplex v‖ ≤ (2 : ℝ) ^ (s * (h + 2)) + 1 ∧
    v.1.den ≤ 2 ^ (m_max + 6) ∧ v.2.den ≤ 2 ^ (m_max + 6) := by
  intro h K_max m_max v
  have hcert := quadGaussRec_certified hA a hCsym b c P_prec fuel k d hfk
  have herr := certifiedRun_error hcert
  have hnorm : ‖toComplex v‖ ≤ (2 : ℝ) ^ (s * (h + 2)) + 1 := by
    have hμ : (0 : ℝ) < 1 / (2 : ℝ) ^ h := by positivity
    have hdom1 : ∀ x : Fin s → ℝ, (1 / (2 : ℝ) ^ h) * ∑ i, (x i) ^ 2 ≤
        matQuad ((levelQuadMat A k).map (Rat.cast : ℚ → ℝ)) x := by
      intro x
      have hd := levelQuadMat_dom hA k x
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * k) := by exact_mod_cast Nat.one_le_two_pow
      have hsum_nn : 0 ≤ ∑ i : Fin s, (x i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact (by gcongr : (1 / (2 : ℝ) ^ h) * ∑ i, (x i) ^ 2 ≤
        ((2 : ℝ) ^ (2 * k) / (2 : ℝ) ^ h) * ∑ i, (x i) ^ 2).trans hd
    have hsum_le : ‖quadGaussSum (matQuad ((levelQuadMat A k).map (Rat.cast : ℚ → ℝ)))
        (fun i => (levelShift a k d i : ℝ)) (levelPhase C_sym b c k d)‖ ≤ (2 : ℝ) ^ (s * (h + 2)) := by
      refine (norm_quadGaussSum_le hμ _ _ _ hdom1).trans ?_
      rw [show (2 : ℝ) ^ (s * (h + 2)) = ((2 : ℝ) ^ (h + 2)) ^ s by rw [← pow_mul, mul_comm]]
      apply pow_le_pow_left₀ (by positivity)
      have hsq : 1 / Real.sqrt (1 / (2 : ℝ) ^ h) = Real.sqrt ((2 : ℝ) ^ h) := by
        rw [one_div, one_div, Real.sqrt_inv, inv_inv]
      rw [hsq]
      have hle : Real.sqrt ((2 : ℝ) ^ h) ≤ (2 : ℝ) ^ h := by
        have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ h := by exact_mod_cast Nat.one_le_two_pow
        have : (Real.sqrt ((2 : ℝ) ^ h)) ^ 2 ≤ ((2 : ℝ) ^ h) ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]; nlinarith
        nlinarith [Real.sqrt_nonneg ((2 : ℝ) ^ h)]
      have h2h : (2 : ℝ) ^ (h + 2) = 4 * (2 : ℝ) ^ h := by rw [pow_add]; ring
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ h := by exact_mod_cast Nat.one_le_two_pow
      linarith
    have herr1 : 1 / (2 : ℝ) ^ (P_prec + (s + 6) * k) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_two_pow
    have htri := norm_le_norm_sub_add (toComplex v)
      (quadGaussSum (matQuad ((levelQuadMat A k).map (Rat.cast : ℚ → ℝ)))
        (fun i => (levelShift a k d i : ℝ)) (levelPhase C_sym b c k d))
    linarith
  have hm_le : P_prec + (s + 6) * k ≤ m_max := by
    dsimp only [m_max, K_max, h] at hfk ⊢
    have : k ≤ quadGaussKMax (invNormExp A) P_prec s := by omega
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ this) _
  have hden : v.1.den ≤ 2 ^ (m_max + 6) ∧ v.2.den ≤ 2 ^ (m_max + 6) := by
    cases fuel with
    | zero =>
      have hd := levelBaseEval_den_le A a C_sym b c k d (P_prec + (s + 6) * k)
      exact ⟨hd.1.trans (Nat.pow_le_pow_right (by decide) (by omega)),
             hd.2.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
    | succ fuel' =>
      dsimp only [v, quadGaussRec]
      split_ifs with hst hsm
      · have hd := levelBaseEval_den_le A a C_sym b c k d (P_prec + (s + 6) * k)
        exact ⟨hd.1.trans (Nat.pow_le_pow_right (by decide) (by omega)),
               hd.2.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
      · exact ⟨Nat.one_le_two_pow, Nat.one_le_two_pow⟩
      · unfold bwdStep
        exact ⟨(dyadicRoundPair_den_le _ _).1.trans (Nat.pow_le_pow_right (by decide) (by omega)),
               (dyadicRoundPair_den_le _ _).2.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
  exact ⟨hnorm, hden.1, hden.2⟩

end RecursiveSpec

/-! ## Section 3: Two-Phase Forward-Loop + Backward-Fold Executable Solver (`quadGaussEval`) -/

section TwoPhaseEval

/-- State of the forward descent loop:
`(done, k, d, baseVal, stack)` where `stack` stores `(m, colSum)` frames deepest-first. -/
abbrev FwdState (s : ℕ) := Bool × ℕ × (Fin s → ℤ) × (ℚ × ℚ) × List (ℕ × (ℚ × ℚ))

/-- Initial forward state at root `(k = 0, d = 0)`. -/
def fwdInit (s : ℕ) : FwdState s :=
  (false, 0, fun _ => 0, (0, 0), [])

/-- One step of the forward descent along the unique pivot path. -/
def fwdStep {s : ℕ} (A Ainv : Matrix (Fin s) (Fin s) ℚ) (detA : ℚ) (h : ℕ)
    (a : Fin s → ℚ) (C_sym : Matrix (Fin s) (Fin s) ℚ) (b : Fin s → ℚ) (c : ℚ)
    (P_prec : ℕ) (st : FwdState s) : FwdState s :=
  if st.1 then st
  else
    let k := st.2.1
    let d := st.2.2.1
    let stack := st.2.2.2.2
    let m := P_prec + (s + 6) * k
    if stopCond s h k m then
      (true, k, d, levelBaseEval A a C_sym b c k d m, stack)
    else
      let diag := diagVec A Ainv detA h a C_sym b c k d m
      let pIdx := argmaxDiag diag
      if (diag pIdx).1 ≤ pivotThresh s m then
        (true, k, d, (0, 0), stack)
      else
        let colSum := pivotColSum A Ainv detA h a C_sym b c k d m pIdx
        let pBits := natToBits s pIdx.val
        let dNext : Fin s → ℤ := fun i => d i + ((2 ^ k : ℕ) : ℤ) * (if pBits i then 1 else 0)
        (false, k + 1, dNext, (0, 0), (m, colSum) :: stack)

/-- Run `fwdStep` for `t` iterations (left-to-right iteration so `P.loop` applies directly!). -/
def fwdLoop {s : ℕ} (A Ainv : Matrix (Fin s) (Fin s) ℚ) (detA : ℚ) (h : ℕ)
    (a : Fin s → ℚ) (C_sym : Matrix (Fin s) (Fin s) ℚ) (b : Fin s → ℚ) (c : ℚ)
    (P_prec : ℕ) (init : FwdState s) : ℕ → FwdState s
  | 0 => init
  | t + 1 => fwdStep A Ainv detA h a C_sym b c P_prec (fwdLoop A Ainv detA h a C_sym b c P_prec init t)

/-- Extract the leaf value after `fwdLoop` terminates. -/
def fwdLeafVal {s : ℕ} (A : Matrix (Fin s) (Fin s) ℚ) (a : Fin s → ℚ)
    (C_sym : Matrix (Fin s) (Fin s) ℚ) (b : Fin s → ℚ) (c : ℚ) (P_prec : ℕ)
    (st : FwdState s) : ℚ × ℚ :=
  if st.1 then st.2.2.2.1
  else levelBaseEval A a C_sym b c st.2.1 st.2.2.1 (P_prec + (s + 6) * st.2.1)

/-- **Main Executable Solver for Appendix A Theorem A.1 (`quadGaussEval`):**
Evaluates `∑' z : Fin s → ℤ, exp(-π ‖z - a‖_A^2) * ee(zᵀ C z + bᵀ z + c)` to absolute
complex error `≤ 2^(-P_prec)` in polynomial time (`BinaryPT.P`). -/
def quadGaussEval {s : ℕ} (A : Matrix (Fin s) (Fin s) ℚ) (a : Fin s → ℚ)
    (C : Matrix (Fin s) (Fin s) ℚ) (b : Fin s → ℚ) (c : ℚ) (P_prec : ℕ) : ℚ × ℚ :=
  let C_sym := symMat C
  let Ainv := qInv A
  let detA := qDet A
  let h := invNormExp A
  let K_max := quadGaussKMax h P_prec s
  let stFin := fwdLoop A Ainv detA h a C_sym b c P_prec (fwdInit s) K_max
  let leaf := fwdLeafVal A a C_sym b c P_prec stFin
  stFin.2.2.2.2.foldl bwdStep leaf

theorem fwdLoop_shift {s : ℕ} (A Ainv : Matrix (Fin s) (Fin s) ℚ) (detA : ℚ) (h : ℕ)
    (a : Fin s → ℚ) (C_sym : Matrix (Fin s) (Fin s) ℚ) (b : Fin s → ℚ) (c : ℚ)
    (P_prec : ℕ) (init : FwdState s) (t : ℕ) :
    fwdLoop A Ainv detA h a C_sym b c P_prec init (t + 1) =
      fwdLoop A Ainv detA h a C_sym b c P_prec
        (fwdStep A Ainv detA h a C_sym b c P_prec init) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [fwdLoop, ih, ← fwdLoop]

theorem fwdLoop_done {s : ℕ} (A Ainv : Matrix (Fin s) (Fin s) ℚ) (detA : ℚ) (h : ℕ)
    (a : Fin s → ℚ) (C_sym : Matrix (Fin s) (Fin s) ℚ) (b : Fin s → ℚ) (c : ℚ)
    (P_prec : ℕ) (k : ℕ) (d : Fin s → ℤ) (bv : ℚ × ℚ) (stack : List (ℕ × (ℚ × ℚ))) (t : ℕ) :
    fwdLoop A Ainv detA h a C_sym b c P_prec (true, k, d, bv, stack) t = (true, k, d, bv, stack) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [fwdLoop, ih, fwdStep, ↓reduceIte]

/-- Core equivalence between two-phase (`fwdLoop` + `foldl bwdStep`) and recursive `quadGaussRec`,
simultaneously tracking every prefix fold of the newly pushed stack frames! -/
theorem fwdLoop_eq_rec_and_prefixes {s : ℕ} (A Ainv : Matrix (Fin s) (Fin s) ℚ) (detA : ℚ) (h : ℕ)
    (a : Fin s → ℚ) (C_sym : Matrix (Fin s) (Fin s) ℚ) (b : Fin s → ℚ) (c : ℚ) (P_prec : ℕ) :
    ∀ (fuel k : ℕ) (d : Fin s → ℤ) (baseStack : List (ℕ × (ℚ × ℚ))),
      let stFin := fwdLoop A Ainv detA h a C_sym b c P_prec (false, k, d, (0, 0), baseStack) fuel
      let leaf := fwdLeafVal A a C_sym b c P_prec stFin
      ∃ newFrames : List (ℕ × (ℚ × ℚ)),
        stFin.2.2.2.2 = newFrames ++ baseStack ∧
        newFrames.foldl bwdStep leaf = quadGaussRec A Ainv detA h a C_sym b c P_prec fuel k d ∧
        ∀ j ≤ newFrames.length,
          ∃ fuel' k' d', fuel' + k' = fuel + k ∧
            (newFrames.take j).foldl bwdStep leaf =
              quadGaussRec A Ainv detA h a C_sym b c P_prec fuel' k' d' := by
  intro fuel
  induction fuel with
  | zero =>
    intro k d baseStack
    refine ⟨[], rfl, rfl, fun j hj => ?_⟩
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    exact ⟨0, k, d, rfl, rfl⟩
  | succ fuel ih =>
    intro k d baseStack
    dsimp only
    rw [fwdLoop_shift]
    set m := P_prec + (s + 6) * k
    have hstep_eq : fwdStep A Ainv detA h a C_sym b c P_prec (false, k, d, (0, 0), baseStack) =
        if stopCond s h k m then
          (true, k, d, levelBaseEval A a C_sym b c k d m, baseStack)
        else
          let diag := diagVec A Ainv detA h a C_sym b c k d m
          let pIdx := argmaxDiag diag
          if (diag pIdx).1 ≤ pivotThresh s m then
            (true, k, d, (0, 0), baseStack)
          else
            let colSum := pivotColSum A Ainv detA h a C_sym b c k d m pIdx
            let pBits := natToBits s pIdx.val
            let dNext : Fin s → ℤ := fun i => d i + ((2 ^ k : ℕ) : ℤ) * (if pBits i then 1 else 0)
            (false, k + 1, dNext, (0, 0), (m, colSum) :: baseStack) := rfl
    rw [hstep_eq]
    by_cases hst : stopCond s h k m = true
    · rw [if_pos hst, fwdLoop_done]
      refine ⟨[], rfl, ?_, fun j hj => ?_⟩
      · simp [fwdLeafVal, quadGaussRec, m, hst]
      · have hj0 : j = 0 := by simp at hj; omega
        subst hj0
        exact ⟨fuel + 1, k, d, rfl, by simp [fwdLeafVal, quadGaussRec, m, hst]⟩
    · rw [if_neg hst]
      set diag := diagVec A Ainv detA h a C_sym b c k d m
      set pIdx := argmaxDiag diag
      by_cases hsm : (diag pIdx).1 ≤ pivotThresh s m
      · rw [if_pos hsm, fwdLoop_done]
        refine ⟨[], rfl, ?_, fun j hj => ?_⟩
        · simp [fwdLeafVal, quadGaussRec, m, hst, diag, pIdx, hsm]
        · have hj0 : j = 0 := by simp at hj; omega
          subst hj0
          exact ⟨fuel + 1, k, d, rfl, by simp [fwdLeafVal, quadGaussRec, m, hst, diag, pIdx, hsm]⟩
      · rw [if_neg hsm]
        set colSum := pivotColSum A Ainv detA h a C_sym b c k d m pIdx
        set pBits := natToBits s pIdx.val
        set dNext : Fin s → ℤ := fun i => d i + ((2 ^ k : ℕ) : ℤ) * (if pBits i then 1 else 0)
        obtain ⟨childFrames, hstack_eq, hfold_eq, hpref⟩ :=
          ih (k + 1) dNext ((m, colSum) :: baseStack)
        have hrec_eq : bwdStep (quadGaussRec A Ainv detA h a C_sym b c P_prec fuel (k + 1) dNext) (m, colSum) =
            quadGaussRec A Ainv detA h a C_sym b c P_prec (fuel + 1) k d := by
          conv_rhs => unfold quadGaussRec
          dsimp only
          change bwdStep _ _ = if stopCond s h k m = true then _ else _
          rw [if_neg hst]
          change bwdStep _ _ = if (diag pIdx).1 ≤ pivotThresh s m then _ else _
          rw [if_neg hsm]
        refine ⟨childFrames ++ [(m, colSum)], ?_, ?_, ?_⟩
        · rw [hstack_eq, List.append_assoc]; rfl
        · rw [List.foldl_append, hfold_eq, List.foldl_cons, List.foldl_nil, hrec_eq]
        · intro j hj
          rw [List.length_append, List.length_singleton] at hj
          by_cases hjle : j ≤ childFrames.length
          · rw [List.take_append_of_le_length hjle]
            obtain ⟨fuel', k', d', hsum, hval⟩ := hpref j hjle
            exact ⟨fuel', k', d', by omega, hval⟩
          · have hj_eq : j = childFrames.length + 1 := by omega
            subst hj_eq
            have htake : (childFrames ++ [(m, colSum)]).take (childFrames.length + 1) =
                childFrames ++ [(m, colSum)] := by
              rw [List.take_of_length_le]; simp
            rw [htake, List.foldl_append, hfold_eq, List.foldl_cons, List.foldl_nil, hrec_eq]
            exact ⟨fuel + 1, k, d, rfl, rfl⟩

/-- `quadGaussEval` computes the exact same rational pair as `quadGaussRec` from root. -/
theorem quadGaussEval_eq_rec {s : ℕ} (A : Matrix (Fin s) (Fin s) ℚ) (a : Fin s → ℚ)
    (C : Matrix (Fin s) (Fin s) ℚ) (b : Fin s → ℚ) (c : ℚ) (P_prec : ℕ) :
    quadGaussEval A a C b c P_prec =
      quadGaussRec A (qInv A) (qDet A) (invNormExp A) a (symMat C) b c P_prec
        (quadGaussKMax (invNormExp A) P_prec s) 0 (fun _ => 0) := by
  unfold quadGaussEval fwdInit
  obtain ⟨newFrames, hst, hfold, _⟩ :=
    fwdLoop_eq_rec_and_prefixes A (qInv A) (qDet A) (invNormExp A) a (symMat C) b c P_prec
      (quadGaussKMax (invNormExp A) P_prec s) 0 (fun _ => 0) []
  dsimp only at hst hfold ⊢
  rw [hst, List.append_nil, hfold]

/-- **Main Accuracy Theorem for Part 3 (`quadGaussEval_correct` — Theorem A.1):**
For any rational SPD `A`, shift `a`, rational quadratic phase `Q(z) = zᵀ C z + bᵀ z + c`,
and precision `P_prec`, `quadGaussEval` approximates `quadGaussSum (matQuad A) a Q`
to complex absolute error `≤ 1 / 2^P_prec`! -/
theorem quadGaussEval_correct {s : ℕ}
    {A : Matrix (Fin s) (Fin s) ℚ} (hA : (A.map (Rat.cast : ℚ → ℝ)).PosDef)
    (a : Fin s → ℚ) (C : Matrix (Fin s) (Fin s) ℚ) (b : Fin s → ℚ) (c : ℚ) (P_prec : ℕ) :
    ‖toComplex (quadGaussEval A a C b c P_prec) -
      quadGaussSum (matQuad (A.map (Rat.cast : ℚ → ℝ))) (fun i => (a i : ℝ))
        (quadPhase C b c)‖ ≤ 1 / (2 : ℝ) ^ P_prec := by
  rw [quadGaussEval_eq_rec]
  have hcert := quadGaussRec_certified hA a (symMat_sym C) b c P_prec
    (quadGaussKMax (invNormExp A) P_prec s) 0 (fun _ => 0) (by omega)
  have herr := certifiedRun_error hcert
  have hm0 : P_prec + (s + 6) * 0 = P_prec := by omega
  have hq0 : matQuad ((levelQuadMat A 0).map (Rat.cast : ℚ → ℝ)) =
      matQuad (A.map (Rat.cast : ℚ → ℝ)) := by
    funext x; rw [matQuad_levelQuadMat]; simp
  have ha0 : (fun i => (levelShift a 0 (fun _ => 0) i : ℝ)) = fun i => (a i : ℝ) := by
    funext i; simp [levelShift]
  have hQ0 : levelPhase (symMat C) b c 0 (fun _ => 0) = quadPhase C b c := by
    funext z; unfold levelPhase
    simp only [pow_zero, Nat.cast_one, one_mul, add_zero]
    exact quadPhase_symMat C b c z
  rw [hm0, hq0, ha0, hQ0] at herr
  exact herr

end TwoPhaseEval

/-! ## Section 4: Width Bounds & Polynomial-Time Proof (`quadGaussEval_P`) -/

section QuadGaussPTProof

/-- Width bound for a rational `q` given `|(q : ℝ)| ≤ 2^M` and `q.den ≤ 2^D`. -/
theorem rat_width_of_abs_and_den {q : ℚ} {M D : ℕ}
    (habs : |(q : ℝ)| ≤ (2 : ℝ) ^ M) (hden : q.den ≤ 2 ^ D) :
    (encode q).width ≤ (M + D + 5) + (M + D + 2) + 1 := by
  have hnum : q.num.natAbs ≤ 2 ^ (M + D) := by
    have hq_eq : |(q.num : ℝ)| = |(q : ℝ)| * (q.den : ℝ) := by
      have h1 : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by exact_mod_cast (Rat.num_div_den q).symm
      have hden_pos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.den_pos
      rw [h1, abs_div, abs_of_pos hden_pos, div_mul_cancel₀ _ hden_pos.ne']
    have hden_r : (q.den : ℝ) ≤ (2 : ℝ) ^ D := by exact_mod_cast hden
    have hmul : |(q.num : ℝ)| ≤ (2 : ℝ) ^ (M + D) := by
      rw [hq_eq, pow_add]
      exact mul_le_mul habs hden_r (Nat.cast_nonneg _) (by positivity)
    have hcast : (q.num.natAbs : ℝ) = |(q.num : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
    rw [← hcast] at hmul
    exact_mod_cast hmul
  have hrb : RatBound q (M + D) :=
    ⟨hnum, hden.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
  exact hrb.width

/-- Width bound for a rational pair `z : ℚ × ℚ` given `‖toComplex z‖ ≤ 2^M` and `z.{1,2}.den ≤ 2^D`. -/
theorem pair_width_of_norm_and_den {z : ℚ × ℚ} {M D : ℕ}
    (hnorm : ‖toComplex z‖ ≤ (2 : ℝ) ^ M) (hd1 : z.1.den ≤ 2 ^ D) (hd2 : z.2.den ≤ 2 ^ D) :
    (encode z).width ≤ 2 * ((M + D + 5) + (M + D + 2) + 1) + 1 := by
  have h1 : |(z.1 : ℝ)| ≤ (2 : ℝ) ^ M := by
    have hre : |(toComplex z).re| ≤ ‖toComplex z‖ := Complex.abs_re_le_norm _
    simpa [toComplex] using hre.trans hnorm
  have h2 : |(z.2 : ℝ)| ≤ (2 : ℝ) ^ M := by
    have him : |(toComplex z).im| ≤ ‖toComplex z‖ := Complex.abs_im_le_norm _
    simpa [toComplex] using him.trans hnorm
  have hw1 := rat_width_of_abs_and_den h1 hd1
  have hw2 := rat_width_of_abs_and_den h2 hd2
  change (encode z.1).width + (encode z.2).width + 1 ≤ _
  omega

/-- Width bound for a list whose elements all have width `≤ H`. -/
theorem list_width_of_mem {α : Type} [Pack α] {xs : List α} {H : ℕ}
    (h : ∀ x ∈ xs, (encode x).width ≤ H) :
    (encode xs).width ≤ xs.length * (H + 1) + 1 := by
  rw [width_encode_list]
  have hsum : (xs.map fun x => (encode x).width).sum ≤ xs.length * H := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hx := h x (List.mem_cons_self ..)
      have hxs := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      nlinarith
  nlinarith

/-- Loop invariants maintained by `fwdLoop` for all `t ≤ K_max`. -/
def FwdInv {s : ℕ} (h P_prec : ℕ) (t : ℕ) (st : FwdState s) : Prop :=
  let K_max := quadGaussKMax h P_prec s
  let m_max := P_prec + (s + 6) * K_max
  st.2.1 ≤ t ∧
  (∀ i : Fin s, 0 ≤ st.2.2.1 i ∧ st.2.2.1 i < ((2 ^ st.2.1 : ℕ) : ℤ)) ∧
  ‖toComplex st.2.2.2.1‖ ≤ 2 ∧
  st.2.2.2.1.1.den ≤ 2 ^ (m_max + 6) ∧
  st.2.2.2.1.2.den ≤ 2 ^ (m_max + 6) ∧
  st.2.2.2.2.length ≤ t ∧
  ∀ frame ∈ st.2.2.2.2,
    frame.1 ≤ m_max ∧
    ‖toComplex frame.2‖ ≤ (2 : ℝ) ^ (s + 2 * s * (h + 2) + 1) ∧
    frame.2.1.den ≤ 2 ^ (2 * m_max + 2 * s + 13) ∧
    frame.2.2.den ≤ 2 ^ (2 * m_max + 2 * s + 13)

theorem fwdLoop_inv {s : ℕ}
    {A : Matrix (Fin s) (Fin s) ℚ} (hA : (A.map (Rat.cast : ℚ → ℝ)).PosDef)
    (a : Fin s → ℚ) {C_sym : Matrix (Fin s) (Fin s) ℚ} (hCsym : ∀ i j, C_sym i j = C_sym j i)
    (b : Fin s → ℚ) (c : ℚ) (P_prec : ℕ) :
    ∀ t ≤ quadGaussKMax (invNormExp A) P_prec s,
      FwdInv (invNormExp A) P_prec t
        (fwdLoop A (qInv A) (qDet A) (invNormExp A) a C_sym b c P_prec (fwdInit s) t) := by
  intro t ht
  set h := invNormExp A
  set K_max := quadGaussKMax h P_prec s
  set m_max := P_prec + (s + 6) * K_max
  induction t with
  | zero =>
    refine ⟨le_rfl, fun _ => ⟨le_rfl, by simp [fwdLoop, fwdInit]⟩, ?_, Nat.one_le_two_pow,
      Nat.one_le_two_pow, le_rfl, fun _ hm => nomatch hm⟩
    simp [fwdLoop, fwdInit, toComplex]
  | succ t ih =>
    obtain ⟨hk_le, hd_bnd, hbv_norm, hbv_d1, hbv_d2, hlen_le, hframes⟩ := ih (by omega)
    set st := fwdLoop A (qInv A) (qDet A) h a C_sym b c P_prec (fwdInit s) t
    change FwdInv h P_prec (t + 1) (fwdStep A (qInv A) (qDet A) h a C_sym b c P_prec st)
    by_cases hdone : st.1 = true
    · rw [show fwdStep A (qInv A) (qDet A) h a C_sym b c P_prec st = st by
        unfold fwdStep; simp [hdone]]
      exact ⟨by omega, hd_bnd, hbv_norm, hbv_d1, hbv_d2, by omega, hframes⟩
    · set k := st.2.1
      set d := st.2.2.1
      set m := P_prec + (s + 6) * k
      have hk_le' : k ≤ t := hk_le
      have hlen_le' : st.2.2.2.2.length ≤ t := hlen_le
      have hk_le_K : k ≤ K_max := le_trans hk_le' (by dsimp only [K_max]; omega)
      have hm_le : m ≤ m_max := by
        dsimp only [m, m_max]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hk_le_K) _
      have hstep_eq : fwdStep A (qInv A) (qDet A) h a C_sym b c P_prec st =
          if stopCond s h k m then
            (true, k, d, levelBaseEval A a C_sym b c k d m, st.2.2.2.2)
          else
            let diag := diagVec A (qInv A) (qDet A) h a C_sym b c k d m
            let pIdx := argmaxDiag diag
            if (diag pIdx).1 ≤ pivotThresh s m then
              (true, k, d, (0, 0), st.2.2.2.2)
            else
              let colSum := pivotColSum A (qInv A) (qDet A) h a C_sym b c k d m pIdx
              let pBits := natToBits s pIdx.val
              let dNext : Fin s → ℤ := fun i => d i + ((2 ^ k : ℕ) : ℤ) * (if pBits i then 1 else 0)
              (false, k + 1, dNext, (0, 0), (m, colSum) :: st.2.2.2.2) := by
        unfold fwdStep; rw [if_neg hdone]
      rw [hstep_eq]
      by_cases hst : stopCond s h k m = true
      · rw [if_pos hst]
        have hbn := levelBaseEval_norm_le hA a C_sym b c k d m
        have hbd := levelBaseEval_den_le A a C_sym b c k d m
        have hpow_le : m + 6 ≤ m_max + 6 := Nat.add_le_add_right hm_le 6
        exact ⟨show k ≤ t + 1 by omega, hd_bnd, hbn,
          hbd.1.trans (Nat.pow_le_pow_right (by decide) hpow_le),
          hbd.2.trans (Nat.pow_le_pow_right (by decide) hpow_le),
          show st.2.2.2.2.length ≤ t + 1 by omega, hframes⟩
      · rw [if_neg hst]
        set diag := diagVec A (qInv A) (qDet A) h a C_sym b c k d m
        set pIdx := argmaxDiag diag
        by_cases hsm : (diag pIdx).1 ≤ pivotThresh s m
        · rw [if_pos hsm]
          exact ⟨show k ≤ t + 1 by omega, hd_bnd, by simp [toComplex],
            Nat.one_le_two_pow, Nat.one_le_two_pow, show st.2.2.2.2.length ≤ t + 1 by omega, hframes⟩
        · rw [if_neg hsm]
          set colSum := pivotColSum A (qInv A) (qDet A) h a C_sym b c k d m pIdx
          set pBits := natToBits s pIdx.val
          refine ⟨show k + 1 ≤ t + 1 by omega, ?_, by simp [toComplex], Nat.one_le_two_pow,
            Nat.one_le_two_pow,
            show ((m, colSum) :: st.2.2.2.2).length ≤ t + 1 by simp only [List.length_cons]; omega, ?_⟩
          · intro i
            obtain ⟨h0, hlt⟩ := hd_bnd i
            have h2k : ((2 ^ (k + 1) : ℕ) : ℤ) = 2 * ((2 ^ k : ℕ) : ℤ) := by
              push_cast [pow_succ]; ring
            change 0 ≤ d i + ((2 ^ k : ℕ) : ℤ) * (if pBits i then 1 else 0) ∧
              d i + ((2 ^ k : ℕ) : ℤ) * (if pBits i then 1 else 0) < ((2 ^ (k + 1) : ℕ) : ℤ)
            rw [h2k]
            split_ifs <;> omega
          · intro frame hmem
            rcases List.mem_cons.mp hmem with rfl | htail
            · have hcn := pivotColSum_norm_le hA a hCsym b c k d m pIdx
              have hcd := pivotColSum_den_le A (qInv A) (qDet A) h a C_sym b c k d m pIdx
              have hpow_le : 2 * m + 2 * s + 13 ≤ 2 * m_max + 2 * s + 13 := by omega
              refine ⟨hm_le, ?_,
                hcd.1.trans (Nat.pow_le_pow_right (by decide) hpow_le),
                hcd.2.trans (Nat.pow_le_pow_right (by decide) hpow_le)⟩
              have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * s * (h + 2)) := by exact_mod_cast Nat.one_le_two_pow
              have hpow : (2 : ℝ) ^ (s + 2 * s * (h + 2) + 1) =
                  (2 : ℝ) ^ s * (2 * (2 : ℝ) ^ (2 * s * (h + 2))) := by
                rw [pow_add, pow_add, pow_one]; ring
              rw [hpow]
              exact hcn.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
            · exact hframes frame htail

/-- Width bound for any `FwdState` satisfying `FwdInv`. -/
theorem fwdState_width_le {s h P_prec t : ℕ} {st : FwdState s}
    (ht : t ≤ quadGaussKMax h P_prec s) (hinv : FwdInv h P_prec t st) :
    let K_max := quadGaussKMax h P_prec s
    let m_max := P_prec + (s + 6) * K_max
    let M_col := s + 2 * s * (h + 2) + 1
    let D_col := 2 * m_max + 2 * s + 13
    let H_frame := (m_max + 2) + (2 * ((M_col + D_col + 5) + (M_col + D_col + 2) + 1) + 1) + 1
    let H_bv := 2 * ((1 + (m_max + 6) + 5) + (1 + (m_max + 6) + 2) + 1) + 1
    (encode st).width ≤
      2 + (K_max + 2) + (s * (K_max + 6) + 1) + H_bv + (K_max * (H_frame + 1) + 1) + 10 := by
  intro K_max m_max M_col D_col H_frame H_bv
  obtain ⟨hk_le, hd_bnd, hbv_norm, hbv_d1, hbv_d2, hlen_le, hframes⟩ := hinv
  have h1 : (encode st.1).width ≤ 2 := by cases st.1 <;> decide
  have h2 : (encode st.2.1).width ≤ K_max + 2 :=
    (nat_width_le st.2.1).trans (by dsimp only [K_max]; omega)
  have h3 : (encode st.2.2.1).width ≤ s * (K_max + 6) + 1 := by
    have hfin := ECSolve.Integral.fin_width st.2.2.1 (H := K_max + 5) fun i => by
      obtain ⟨h0, hlt⟩ := hd_bnd i
      have habs : |st.2.2.1 i| ≤ (2 : ℤ) ^ K_max := by
        rw [abs_of_nonneg h0]
        have hle : (2 ^ st.2.1 : ℕ) ≤ 2 ^ K_max := Nat.pow_le_pow_right (by decide) (by dsimp only [K_max]; omega)
        have hlt' : st.2.2.1 i ≤ ((2 ^ K_max : ℕ) : ℤ) := le_trans hlt.le (by exact_mod_cast hle)
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hlt'
      exact width_int_of_bound habs
    dsimp only [vectorWidth] at hfin
    exact hfin
  have h4 : (encode st.2.2.2.1).width ≤ H_bv :=
    pair_width_of_norm_and_den (M := 1) (D := m_max + 6) (by simpa using hbv_norm) hbv_d1 hbv_d2
  have h5 : (encode st.2.2.2.2).width ≤ K_max * (H_frame + 1) + 1 := by
    have hlw := list_width_of_mem (xs := st.2.2.2.2) (H := H_frame) fun frame hmem => by
      obtain ⟨hmf, hnf, hd1f, hd2f⟩ := hframes frame hmem
      have hwm : (encode frame.1).width ≤ m_max + 2 :=
        (nat_width_le frame.1).trans (by dsimp only [m_max, K_max] at hmf ⊢; omega)
      have hwp : (encode frame.2).width ≤ 2 * ((M_col + D_col + 5) + (M_col + D_col + 2) + 1) + 1 :=
        pair_width_of_norm_and_den hnf hd1f hd2f
      change (encode frame.1).width + (encode frame.2).width + 1 ≤ H_frame
      dsimp only [H_frame]; omega
    exact hlw.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by dsimp only [K_max]; omega)) 1)
  change (encode st.1).width + ((encode st.2.1).width + ((encode st.2.2.1).width +
    ((encode st.2.2.2.1).width + (encode st.2.2.2.2).width + 1) + 1) + 1) + 1 ≤ _
  omega

section QuadGaussPTMain
variable {I : Type} {X : I → Tree}

theorem P_fwdStep {s : I → ℕ}
    {A : ∀ i, Matrix (Fin (s i)) (Fin (s i)) ℚ}
    {a : ∀ i, Fin (s i) → ℚ}
    {C_sym : ∀ i, Matrix (Fin (s i)) (Fin (s i)) ℚ}
    {b : ∀ i, Fin (s i) → ℚ} {c : I → ℚ}
    {P_prec : I → ℕ} {st : ∀ i, FwdState (s i)}
    (hs : P X s) (hs4 : Small X (fun i => 2 ^ (4 * s i)))
    (hA : P X A) (hApd : ∀ i, ((A i).map (Rat.cast : ℚ → ℝ)).PosDef)
    (ha : P X a) (hC : P X C_sym) (hb : P X b) (hc : P X c)
    (hP : P X P_prec) (hsP : Small X P_prec)
    (hst : P X st)
    (hsk : Small X (fun i => (st i).2.1)) :
    P X (fun i => fwdStep (A i) (qInv (A i)) (qDet (A i)) (invNormExp (A i))
      (a i) (C_sym i) (b i) (c i) (P_prec i) (st i)) := by
  have hss : Small X s := hs4.mono fun i =>
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hs2s : Small X (fun i => 2 ^ (s i)) :=
    hs4.mono fun i => Nat.pow_le_pow_right (by decide) (by omega)
  have h2s : P X (fun i => 2 ^ (s i)) := (P.const X 2).npow hs hss
  have hh := P_invNormExp hs hss hA
  have hsh := small_invNormExp hs hss hA
  have hdone := hst.fst
  have hk := hst.snd.fst
  have hd := hst.snd.snd.fst
  have hstack := hst.snd.snd.snd.snd
  have hm : P X (fun i => P_prec i + (s i + 6) * (st i).2.1) :=
    hP.nadd ((hs.nadd (P.const X 6)).nmul hk)
  have hsm : Small X (fun i => P_prec i + (s i + 6) * (st i).2.1) :=
    hsP.add ((hss.add (Small.const X 6)).mul hsk)
  -- Stopping test `stopCond s h k m`:
  have hstop : P X (fun i => stopCond (s i) (invNormExp (A i)) (st i).2.1
      (P_prec i + (s i + 6) * (st i).2.1)) := by
    have hsm1 := (hs.nadd hm).nadd (P.const X 1)
    have hlhs := ((P.const X 64).nmul (hsm1.nmul hsm1)).nmul ((P.const X 2).npow hh hsh)
    have hrhs := (P.const X 2).npow ((P.const X 2).nmul hk) ((Small.const X 2).mul hsk)
    exact (hlhs.nle hrhs).congr fun i => by simp [stopCond, sq]
  -- Base case state:
  have hbaseVal := P_levelBaseEval hs hss hA ha hC hb hc hk hsk hd hm hsm
  have hstStop : P X (fun i => ((true, (st i).2.1, (st i).2.2.1,
      levelBaseEval (A i) (a i) (C_sym i) (b i) (c i) (st i).2.1 (st i).2.2.1
        (P_prec i + (s i + 6) * (st i).2.1), (st i).2.2.2.2) : FwdState (s i))) :=
    (P.const X true).pair (hk.pair (hd.pair (hbaseVal.pair hstack)))
  -- Gram diagonal & pivot:
  have hdiag := P_diagVec hs hs4 hA hApd ha hC hb hc hk hsk hd hm hsm
  have hpIdx := P_argmaxDiag hs hs2s hdiag
  have hpVal := (Program.fin_entry hdiag hpIdx).fst
  have hthresh : P X (fun i => pivotThresh (s i) (P_prec i + (s i + 6) * (st i).2.1)) := by
    have h2m := (P.const X 2).npow hm hsm
    have hdenom := (((P.const X 16).nmul h2m).nmul h2s).qnat
    have hinv := (P.const X (1 : ℚ)).qdiv hdenom
    exact ((P.const X (4 : ℚ)).qmul (hinv.qmul hinv)).congr fun i => by
      simp [pivotThresh, sq]
  have hsmallCond := hpVal.qle hthresh
  have hstZero : P X (fun i => ((true, (st i).2.1, (st i).2.2.1,
      ((0 : ℚ), (0 : ℚ)), (st i).2.2.2.2) : FwdState (s i))) :=
    (P.const X true).pair (hk.pair (hd.pair ((P.const X ((0 : ℚ), (0 : ℚ))).pair hstack)))
  -- Recursive branch state:
  have hcolSum := P_pivotColSum hs hs4 hA hApd ha hC hb hc hk hsk hd hm hsm hpIdx
  have hpBits := P_natToBits hs hss hpIdx.finVal
  have h2k_int := ((P.const X 2).npow hk hsk).intCast
  have hdNext : P X (fun i => fun idx : Fin (s i) =>
      (st i).2.2.1 idx + ((2 ^ (st i).2.1 : ℕ) : ℤ) *
        (if natToBits (s i) (argmaxDiag (diagVec (A i) (qInv (A i)) (qDet (A i)) (invNormExp (A i))
          (a i) (C_sym i) (b i) (c i) (st i).2.1 (st i).2.2.1
          (P_prec i + (s i + 6) * (st i).2.1))).val idx then 1 else 0)) := by
    refine Program.fin_vec hs hss ?_
    intro J Y σ hσ idx hidx
    have hdi := Program.fin_entry (hd.pull hσ) hidx
    have hbit := (Program.fin_entry (hpBits.pull hσ) hidx).bite (P.const Y (1 : ℤ)) (P.const Y (0 : ℤ))
    exact hdi.iadd ((h2k_int.pull hσ).imul hbit)
  have hframe := hm.pair hcolSum
  have hstackNext := hframe.cons hstack
  have hstRec : P X (fun i => ((false, (st i).2.1 + 1,
      (fun idx : Fin (s i) => (st i).2.2.1 idx + ((2 ^ (st i).2.1 : ℕ) : ℤ) *
        (if natToBits (s i) (argmaxDiag (diagVec (A i) (qInv (A i)) (qDet (A i)) (invNormExp (A i))
          (a i) (C_sym i) (b i) (c i) (st i).2.1 (st i).2.2.1
          (P_prec i + (s i + 6) * (st i).2.1))).val idx then 1 else 0)),
      ((0 : ℚ), (0 : ℚ)),
      (P_prec i + (s i + 6) * (st i).2.1,
        pivotColSum (A i) (qInv (A i)) (qDet (A i)) (invNormExp (A i))
          (a i) (C_sym i) (b i) (c i) (st i).2.1 (st i).2.2.1
          (P_prec i + (s i + 6) * (st i).2.1)
          (argmaxDiag (diagVec (A i) (qInv (A i)) (qDet (A i)) (invNormExp (A i))
            (a i) (C_sym i) (b i) (c i) (st i).2.1 (st i).2.2.1
            (P_prec i + (s i + 6) * (st i).2.1)))) :: (st i).2.2.2.2) : FwdState (s i))) :=
    (P.const X false).pair (hk.succ.pair (hdNext.pair ((P.const X ((0 : ℚ), (0 : ℚ))).pair hstackNext)))
  have hbranch := hstop.bite hstStop (hsmallCond.ite hstZero hstRec)
  exact (hdone.bite hst hbranch).congr fun i => by
    unfold fwdStep; rfl

/-- **Main Polynomial-Time Theorem for Part 3 (`quadGaussEval_P` — Theorem A.1 in `BinaryPT.P`):**
`quadGaussEval` runs in polynomial time (`BinaryPT.P`) whenever `Small X (fun i => 2 ^ (4 * s i))`
and `Small X P_prec`! -/
theorem quadGaussEval_P {s : I → ℕ}
    {A : ∀ i, Matrix (Fin (s i)) (Fin (s i)) ℚ}
    {a : ∀ i, Fin (s i) → ℚ}
    {C : ∀ i, Matrix (Fin (s i)) (Fin (s i)) ℚ}
    {b : ∀ i, Fin (s i) → ℚ} {c : I → ℚ} {P_prec : I → ℕ}
    (hs : P X s) (hs4 : Small X (fun i => 2 ^ (4 * s i)))
    (hA : P X A) (hApd : ∀ i, ((A i).map (Rat.cast : ℚ → ℝ)).PosDef)
    (ha : P X a) (hC : P X C) (hb : P X b) (hc : P X c)
    (hP : P X P_prec) (hsP : Small X P_prec) :
    P X (fun i => quadGaussEval (A i) (a i) (C i) (b i) (c i) (P_prec i)) := by
  have hss : Small X s := hs4.mono fun i =>
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hCsym := P_symMat hs hss hC
  have hh := P_invNormExp hs hss hA
  have hsh := small_invNormExp hs hss hA
  have hH0 : P X (fun i => quadGaussH0 (invNormExp (A i)) (P_prec i) (s i)) :=
    ((hh.nadd hP).nadd hs).nadd (P.const X 8)
  have hsH0 : Small X (fun i => quadGaussH0 (invNormExp (A i)) (P_prec i) (s i)) :=
    ((hsh.add hsP).add hss).add (Small.const X 8)
  have hKmax : P X (fun i => quadGaussKMax (invNormExp (A i)) (P_prec i) (s i)) :=
    (P.const X 4).nmul hH0
  have hsKmax : Small X (fun i => quadGaussKMax (invNormExp (A i)) (P_prec i) (s i)) :=
    (Small.const X 4).mul hsH0
  have hsmMax : Small X (fun i => P_prec i + (s i + 6) * quadGaussKMax (invNormExp (A i)) (P_prec i) (s i)) :=
    hsP.add ((hss.add (Small.const X 6)).mul hsKmax)
  -- Phase 1: Forward loop `fwdLoop` via `P.loop`!
  have hInit : P X (fun i => fwdInit (s i)) :=
    (P.const X false).pair ((P.const X 0).pair
      ((Program.fin_vec hs hss fun {_ _ _} _ {_} _ => P.const _ (0 : ℤ)).pair
        ((P.const X ((0 : ℚ), (0 : ℚ))).pair (P.const X ([] : List (ℕ × (ℚ × ℚ)))))))
  have hw_fwd : ∃ k : ℕ, ∀ i t, t ≤ quadGaussKMax (invNormExp (A i)) (P_prec i) (s i) →
      (encode (fwdLoop (A i) (qInv (A i)) (qDet (A i)) (invNormExp (A i))
        (a i) (symMat (C i)) (b i) (c i) (P_prec i) (fwdInit (s i)) t)).width ≤
        ((X i).width + 2) ^ k := by
    have hsMcol : Small X (fun i => s i + 2 * s i * (invNormExp (A i) + 2) + 1) :=
      (hss.add (((Small.const X 2).mul hss).mul (hsh.add (Small.const X 2)))).add (Small.const X 1)
    have hsDcol : Small X (fun i => 2 * (P_prec i + (s i + 6) * quadGaussKMax (invNormExp (A i)) (P_prec i) (s i)) + 2 * s i + 13) :=
      (((Small.const X 2).mul hsmMax).add ((Small.const X 2).mul hss)).add (Small.const X 13)
    have hsHframe : Small X (fun i =>
        let m_max := P_prec i + (s i + 6) * quadGaussKMax (invNormExp (A i)) (P_prec i) (s i)
        let M_col := s i + 2 * s i * (invNormExp (A i) + 2) + 1
        let D_col := 2 * m_max + 2 * s i + 13
        (m_max + 2) + (2 * ((M_col + D_col + 5) + (M_col + D_col + 2) + 1) + 1) + 1) :=
      ((hsmMax.add (Small.const X 2)).add
        (((Small.const X 2).mul ((((hsMcol.add hsDcol).add (Small.const X 5)).add
          ((hsMcol.add hsDcol).add (Small.const X 2))).add (Small.const X 1))).add (Small.const X 1))).add
        (Small.const X 1)
    have hsHbv : Small X (fun i =>
        let m_max := P_prec i + (s i + 6) * quadGaussKMax (invNormExp (A i)) (P_prec i) (s i)
        2 * ((1 + (m_max + 6) + 5) + (1 + (m_max + 6) + 2) + 1) + 1) :=
      ((Small.const X 2).mul
        (((((Small.const X 1).add (hsmMax.add (Small.const X 6))).add (Small.const X 5)).add
          (((Small.const X 1).add (hsmMax.add (Small.const X 6))).add (Small.const X 2))).add
          (Small.const X 1))).add (Small.const X 1)
    have hsBound : Small X (fun i =>
        let K_max := quadGaussKMax (invNormExp (A i)) (P_prec i) (s i)
        let m_max := P_prec i + (s i + 6) * K_max
        let M_col := s i + 2 * s i * (invNormExp (A i) + 2) + 1
        let D_col := 2 * m_max + 2 * s i + 13
        let H_frame := (m_max + 2) + (2 * ((M_col + D_col + 5) + (M_col + D_col + 2) + 1) + 1) + 1
        let H_bv := 2 * ((1 + (m_max + 6) + 5) + (1 + (m_max + 6) + 2) + 1) + 1
        2 + (K_max + 2) + (s i * (K_max + 6) + 1) + H_bv + (K_max * (H_frame + 1) + 1) + 10) :=
      ((((((Small.const X 2).add (hsKmax.add (Small.const X 2))).add
        ((hss.mul (hsKmax.add (Small.const X 6))).add (Small.const X 1))).add
        hsHbv).add
        ((hsKmax.mul (hsHframe.add (Small.const X 1))).add (Small.const X 1))).add
        (Small.const X 10))
    obtain ⟨k0, hk0⟩ := hsBound
    exact ⟨k0, fun i t ht =>
      (fwdState_width_le ht (fwdLoop_inv (hApd i) (a i) (symMat_sym (C i)) (b i) (c i) (P_prec i) t ht)).trans
        (hk0 i)⟩
  have hStFin : P X (fun i => fwdLoop (A i) (qInv (A i)) (qDet (A i)) (invNormExp (A i))
      (a i) (symMat (C i)) (b i) (c i) (P_prec i) (fwdInit (s i))
      (quadGaussKMax (invNormExp (A i)) (P_prec i) (s i))) := by
    refine hKmax.loop (A := fun i _ => FwdState (s i)) hsKmax
      (fun i t => fwdLoop (A i) (qInv (A i)) (qDet (A i)) (invNormExp (A i))
        (a i) (symMat (C i)) (b i) (c i) (P_prec i) (fwdInit (s i)) t)
      hw_fwd hInit ?_
    intro J Y σ hσ t ht htp hst
    have hsk_t : Small Y (fun u => (fwdLoop (A (σ u)) (qInv (A (σ u))) (qDet (A (σ u)))
        (invNormExp (A (σ u))) (a (σ u)) (symMat (C (σ u))) (b (σ u)) (c (σ u))
        (P_prec (σ u)) (fwdInit (s (σ u))) (t u)).2.1) :=
      (hsKmax.pull hσ).mono fun u =>
        ((fwdLoop_inv (hApd (σ u)) (a (σ u)) (symMat_sym (C (σ u))) (b (σ u)) (c (σ u))
          (P_prec (σ u)) (t u) (ht u).le).1).trans (ht u).le
    exact P_fwdStep (hs.pull hσ) (hs4.pull hσ) (hA.pull hσ) (fun u => hApd (σ u))
      (ha.pull hσ) (hCsym.pull hσ) (hb.pull hσ) (hc.pull hσ)
      (hP.pull hσ) (hsP.pull hσ) hst hsk_t
  -- Phase 2: Leaf value & backward fold `stFin.stack.foldl bwdStep leaf` via `foldl_of_mem`!
  have hskFin : Small X (fun i => (fwdLoop (A i) (qInv (A i)) (qDet (A i)) (invNormExp (A i))
      (a i) (symMat (C i)) (b i) (c i) (P_prec i) (fwdInit (s i))
      (quadGaussKMax (invNormExp (A i)) (P_prec i) (s i))).2.1) :=
    hsKmax.mono fun i =>
      (fwdLoop_inv (hApd i) (a i) (symMat_sym (C i)) (b i) (c i) (P_prec i) _ le_rfl).1
  have hmFin : P X (fun i => P_prec i + (s i + 6) *
      (fwdLoop (A i) (qInv (A i)) (qDet (A i)) (invNormExp (A i))
        (a i) (symMat (C i)) (b i) (c i) (P_prec i) (fwdInit (s i))
        (quadGaussKMax (invNormExp (A i)) (P_prec i) (s i))).2.1) :=
    hP.nadd ((hs.nadd (P.const X 6)).nmul hStFin.snd.fst)
  have hsmFin : Small X (fun i => P_prec i + (s i + 6) *
      (fwdLoop (A i) (qInv (A i)) (qDet (A i)) (invNormExp (A i))
        (a i) (symMat (C i)) (b i) (c i) (P_prec i) (fwdInit (s i))
        (quadGaussKMax (invNormExp (A i)) (P_prec i) (s i))).2.1) :=
    hsP.add ((hss.add (Small.const X 6)).mul hskFin)
  have hLeaf : P X (fun i => fwdLeafVal (A i) (a i) (symMat (C i)) (b i) (c i) (P_prec i)
      (fwdLoop (A i) (qInv (A i)) (qDet (A i)) (invNormExp (A i))
        (a i) (symMat (C i)) (b i) (c i) (P_prec i) (fwdInit (s i))
        (quadGaussKMax (invNormExp (A i)) (P_prec i) (s i)))) :=
    hStFin.fst.bite hStFin.snd.snd.snd.fst
      (P_levelBaseEval hs hss hA ha hCsym hb hc hStFin.snd.fst hskFin hStFin.snd.snd.fst hmFin hsmFin)
  have hStack := hStFin.snd.snd.snd.snd
  have hw_bwd : ∃ k : ℕ, ∀ i j,
      j ≤ (fwdLoop (A i) (qInv (A i)) (qDet (A i)) (invNormExp (A i))
        (a i) (symMat (C i)) (b i) (c i) (P_prec i) (fwdInit (s i))
        (quadGaussKMax (invNormExp (A i)) (P_prec i) (s i))).2.2.2.2.length →
      (encode (((fwdLoop (A i) (qInv (A i)) (qDet (A i)) (invNormExp (A i))
          (a i) (symMat (C i)) (b i) (c i) (P_prec i) (fwdInit (s i))
          (quadGaussKMax (invNormExp (A i)) (P_prec i) (s i))).2.2.2.2.take j).foldl bwdStep
          (fwdLeafVal (A i) (a i) (symMat (C i)) (b i) (c i) (P_prec i)
            (fwdLoop (A i) (qInv (A i)) (qDet (A i)) (invNormExp (A i))
              (a i) (symMat (C i)) (b i) (c i) (P_prec i) (fwdInit (s i))
              (quadGaussKMax (invNormExp (A i)) (P_prec i) (s i)))))).width ≤
        ((X i).width + 2) ^ k := by
    have hsM : Small X (fun i => s i * (invNormExp (A i) + 2) + 1) :=
      (hss.mul (hsh.add (Small.const X 2))).add (Small.const X 1)
    have hsD : Small X (fun i => P_prec i + (s i + 6) * quadGaussKMax (invNormExp (A i)) (P_prec i) (s i) + 6) :=
      hsmMax.add (Small.const X 6)
    have hsW : Small X (fun i =>
        let M := s i * (invNormExp (A i) + 2) + 1
        let D := P_prec i + (s i + 6) * quadGaussKMax (invNormExp (A i)) (P_prec i) (s i) + 6
        2 * ((M + D + 5) + (M + D + 2) + 1) + 1) :=
      ((Small.const X 2).mul
        ((((hsM.add hsD).add (Small.const X 5)).add ((hsM.add hsD).add (Small.const X 2))).add
          (Small.const X 1))).add (Small.const X 1)
    obtain ⟨k0, hk0⟩ := hsW
    refine ⟨k0, fun i j hj => ?_⟩
    obtain ⟨newFrames, hst_eq, _, hpref⟩ :=
      fwdLoop_eq_rec_and_prefixes (A i) (qInv (A i)) (qDet (A i)) (invNormExp (A i))
        (a i) (symMat (C i)) (b i) (c i) (P_prec i)
        (quadGaussKMax (invNormExp (A i)) (P_prec i) (s i)) 0 (fun _ => 0) []
    rw [List.append_nil] at hst_eq
    have hj' : j ≤ newFrames.length := by rw [← hst_eq]; exact hj
    obtain ⟨fuel', k', d', hsum, hval⟩ := hpref j hj'
    have hrec_bnd := quadGaussRec_bounds (hApd i) (a i) (symMat_sym (C i)) (b i) (c i) (P_prec i)
      fuel' k' d' (by omega)
    have hnorm_pow : ‖toComplex (quadGaussRec (A i) (qInv (A i)) (qDet (A i)) (invNormExp (A i))
        (a i) (symMat (C i)) (b i) (c i) (P_prec i) fuel' k' d')‖ ≤
        (2 : ℝ) ^ (s i * (invNormExp (A i) + 2) + 1) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (s i * (invNormExp (A i) + 2)) := by
        exact_mod_cast Nat.one_le_two_pow
      rw [pow_succ]; linarith [hrec_bnd.1]
    have hpw := pair_width_of_norm_and_den hnorm_pow hrec_bnd.2.1 hrec_bnd.2.2
    change (encode (((fwdLoop (A i) (qInv (A i)) (qDet (A i)) (invNormExp (A i))
        (a i) (symMat (C i)) (b i) (c i) (P_prec i) (fwdInit (s i))
        (quadGaussKMax (invNormExp (A i)) (P_prec i) (s i))).2.2.2.2.take j).foldl bwdStep _)).width ≤ _
    unfold fwdInit
    rw [hst_eq, hval]
    exact hpw.trans (hk0 i)
  refine hStack.foldl_of_mem hLeaf ?_ hw_bwd
  intro J Y σ hσ w frame hw hframe hmem
  have hsm_frame : Small Y (fun t => (frame t).1 + 4) :=
    ((hsmMax.pull hσ).add (Small.const Y 4)).mono fun t => by
      have hinv := fwdLoop_inv (hApd (σ t)) (a (σ t)) (symMat_sym (C (σ t))) (b (σ t)) (c (σ t))
        (P_prec (σ t)) _ le_rfl
      have hfm := (hinv.2.2.2.2.2.2 (frame t) (hmem t)).1
      omega
  exact P_dyadicRoundPair (P_cDiv hframe.snd (P_cConj hw)) (hframe.fst.nadd (P.const Y 4)) hsm_frame

end QuadGaussPTMain

end QuadGaussPTProof

end Sqrt12.QuadGaussPT

#print axioms Sqrt12.QuadGaussPT.approxExpNegPi_error
#print axioms Sqrt12.QuadGaussPT.approxEE_error
#print axioms Sqrt12.QuadGaussPT.approxSqrt_error
#print axioms Sqrt12.QuadGaussPT.dyadicRound_error
#print axioms Sqrt12.QuadGaussPT.linearPhaseEval_correct
#print axioms Sqrt12.QuadGaussPT.linearPhaseEval_P
#print axioms Sqrt12.QuadGaussPT.quadGaussEval_correct
#print axioms Sqrt12.QuadGaussPT.quadGaussEval_P
