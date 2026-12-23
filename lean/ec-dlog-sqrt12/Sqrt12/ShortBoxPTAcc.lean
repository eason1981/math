import Sqrt12.ShortBoxPTCore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Sqrt12.ShortBoxPT

open Finset Complex Real Matrix
open ECSolve.TraceCRT.BinaryPT ECSolve.Integral ECSolve.Integral.Program
open ECIdentity.ShortWindow
open Sqrt12.PTKit Sqrt12.DampedFilter Sqrt12.ApproxPT Sqrt12.VoronoiCVPPT
open Sqrt12.GramEvalPT Sqrt12.QuadGaussPT Sqrt12.QuadraticGauss
open Sqrt12.ShellWeightPT Sqrt12.NodeTypes Sqrt12.DampedFilterPT Sqrt12.ShortBoxMath
open Sqrt12.ModularShell

/-! ## Section 3: Exact Mixed-Radix Cursor Bijection & Accumulator Invariant -/

/-- Decode linear step index `n < sbTotalSteps spec` into `(e0Mask, branchDigits, termVec, freqDigits)`. -/
noncomputable def sbDecodeStep (spec : ShortBoxSpec) (n : ℕ) : ℕ × List ℕ × List ℕ × List ℕ :=
  let Nf := (sbPeriodsList spec).prod
  let Nu := (terminalPoints (Fin spec.m_x) ((spec.m_x * spec.finalW ^ 2 : ℕ) : ℤ)).card
  let Nbr := 3 ^ (spec.depth * spec.m_x)
  let freqIdx := n % Nf
  let q1 := n / Nf
  let uIdx := q1 % Nu
  let q2 := q1 / Nu
  let brIdx := q2 % Nbr
  let e0 := q2 / Nbr
  (e0,
   odometerDecode (List.replicate (spec.depth * spec.m_x) 3) brIdx,
   termVecIter spec.m_x (spec.m_x * spec.finalW ^ 2) (List.replicate spec.m_x 0) uIdx,
   odometerDecode (sbPeriodsList spec) freqIdx)

/-- Exact leaf evaluated at step `n` of `sbCursorRun`. -/
noncomputable def sbLeafAt (spec : ShortBoxSpec) (n : ℕ) : ℚ × ℚ :=
  let (e0, br, u, fr) := sbDecodeStep spec n
  sbEvalLeaf spec e0 br u fr

set_option maxHeartbeats 600000 in
/-- Exact invariant of `sbCursorRun spec n` for every `0 ≤ n ≤ sbTotalSteps spec`:
1. `fst = decide (n < sbTotalSteps spec)`
2. For `n < sbTotalSteps spec`, the cursor coordinates equal `sbDecodeStep spec n` (and all
   frequency digits are strictly below their periods!).
3. Denominator of `acc` is `≤ 2 ^ (sbAccPrec spec + 1)` and accumulation rounding error is
   `≤ n / 2 ^ sbAccPrec spec`! -/
theorem sbCursorRun_spec (spec : ShortBoxSpec) :
    ∀ n ≤ sbTotalSteps spec,
      (sbCursorRun spec n).1 = decide (n < sbTotalSteps spec) ∧
      (n < sbTotalSteps spec →
        ((sbCursorRun spec n).2.e0Mask, (sbCursorRun spec n).2.branchDigits,
          (sbCursorRun spec n).2.termVec, (sbCursorRun spec n).2.freqDigits) = sbDecodeStep spec n) ∧
      (∀ j : Fin spec.numConstraints,
        (sbCursorRun spec n).2.freqDigits.getD j.val 0 <
          DampedFilter.period spec.numConstraints (sbCutoffAt spec) j) ∧
      (sbCursorRun spec n).2.acc.1.den ≤ 2 ^ (sbAccPrec spec + 1) ∧
      (sbCursorRun spec n).2.acc.2.den ≤ 2 ^ (sbAccPrec spec + 1) ∧
      ‖toComplex (sbCursorRun spec n).2.acc - ∑ k ∈ Finset.range n, toComplex (sbLeafAt spec k)‖ ≤
        (n : ℝ) / (2 : ℝ) ^ sbAccPrec spec := by
  set Nf := (sbPeriodsList spec).prod
  set D := spec.m_x * spec.finalW ^ 2
  set Nu := (terminalPoints (Fin spec.m_x) (D : ℤ)).card
  set Nbr := 3 ^ (spec.depth * spec.m_x)
  set Ne0 := 2 ^ spec.m_x
  have hNf_pos : 0 < Nf := sbPeriodsList_prod_pos spec
  have h0_mem : (fun _ : Fin spec.m_x => (0 : ℤ)) ∈ terminalPoints (Fin spec.m_x) (D : ℤ) :=
    mem_terminal.mpr ⟨fun _ => le_rfl, by simp⟩
  have hNu_pos : 0 < Nu := Finset.card_pos.mpr ⟨_, h0_mem⟩
  have hNbr_pos : 0 < Nbr := pow_pos (by decide) _
  have hNe0_pos : 0 < Ne0 := Nat.two_pow_pos _
  have hN_eq : sbTotalSteps spec = Ne0 * Nbr * Nu * Nf := rfl
  have hposF := sbPeriodsList_pos spec
  have hposBr : ∀ r ∈ List.replicate (spec.depth * spec.m_x) 3, 0 < r := fun r hr => by
    rw [(List.mem_replicate.mp hr).2]; decide
  have hprodBr : (List.replicate (spec.depth * spec.m_x) 3).prod = Nbr := by simp [Nbr]
  have hterm_bij := termVecIter_bijection spec.m_x D
  intro n
  induction n with
  | zero =>
    intro _
    have hpos := sbTotalSteps_pos (spec := spec)
    refine ⟨by simp [sbCursorRun, hpos], ?_, ?_, ?_, ?_, ?_⟩
    · intro _
      simp [sbCursorRun, sbCursorInit, sbDecodeStep, odometerDecode_zero, termVecIter,
        odometerZero]
    · intro j
      simp only [sbCursorRun, sbCursorInit, odometerZero]
      rw [List.getD_eq_getElem _ _ (by simp [sbPeriodsList_length, j.isLt]), List.getElem_replicate]
      exact DampedFilter.period_pos (by unfold ShortBoxSpec.numConstraints; omega) _ j
    · simp [sbCursorRun, sbCursorInit, cZero]; exact Nat.one_le_two_pow
    · simp [sbCursorRun, sbCursorInit, cZero]; exact Nat.one_le_two_pow
    · simp [sbCursorRun, sbCursorInit, cZero, toComplex]
  | succ n ih =>
    intro hle
    have hlt : n < sbTotalSteps spec := by omega
    obtain ⟨_, hdec, _, _, _, herr⟩ := ih hlt.le
    have hcoord := hdec hlt
    set cur := (sbCursorRun spec n).2
    set freqIdx := n % Nf
    set q1 := n / Nf
    set uIdx := q1 % Nu
    set q2 := q1 / Nu
    set brIdx := q2 % Nbr
    set e0 := q2 / Nbr
    have hfreq_lt : freqIdx < Nf := Nat.mod_lt n hNf_pos
    have hu_lt : uIdx < Nu := Nat.mod_lt q1 hNu_pos
    have hbr_lt : brIdx < Nbr := Nat.mod_lt q2 hNbr_pos
    have he0_lt : e0 < Ne0 := by
      have h1 : q1 < Ne0 * Nbr * Nu := Nat.div_lt_of_lt_mul (by rw [hN_eq, mul_comm] at hlt; exact hlt)
      have h2 : q2 < Ne0 * Nbr := Nat.div_lt_of_lt_mul (by rw [mul_comm] at h1; exact h1)
      exact Nat.div_lt_of_lt_mul (by rw [mul_comm] at h2; exact h2)
    have hce0 : cur.e0Mask = e0 := congrArg Prod.fst hcoord
    have hcbr : cur.branchDigits = odometerDecode (List.replicate (spec.depth * spec.m_x) 3) brIdx :=
      congrArg (fun p => p.2.1) hcoord
    have hcu : cur.termVec = termVecIter spec.m_x D (List.replicate spec.m_x 0) uIdx :=
      congrArg (fun p => p.2.2.1) hcoord
    have hcfr : cur.freqDigits = odometerDecode (sbPeriodsList spec) freqIdx :=
      congrArg (fun p => p.2.2.2) hcoord
    -- Accumulator step:
    set leaf := sbEvalLeaf spec cur.e0Mask cur.branchDigits cur.termVec cur.freqDigits
    have hleaf_eq : leaf = sbLeafAt spec n := by
      unfold leaf sbLeafAt sbDecodeStep
      rw [hce0, hcbr, hcu, hcfr]
    set acc' := dyadicRoundPair (cAdd cur.acc leaf) (sbAccPrec spec)
    have hacc'_den : acc'.1.den ≤ 2 ^ (sbAccPrec spec + 1) ∧ acc'.2.den ≤ 2 ^ (sbAccPrec spec + 1) :=
      dyadicRoundPair_den_le (cAdd cur.acc leaf) (sbAccPrec spec)
    have hacc'_err : ‖toComplex acc' - ∑ k ∈ Finset.range (n + 1), toComplex (sbLeafAt spec k)‖ ≤
        ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ sbAccPrec spec := by
      rw [Finset.sum_range_succ, ← hleaf_eq]
      have h1 := dyadicRoundPair_error (cAdd cur.acc leaf) (sbAccPrec spec)
      rw [toComplex_cAdd] at h1
      have hsplit : toComplex acc' - (∑ k ∈ Finset.range n, toComplex (sbLeafAt spec k) + toComplex leaf) =
          (toComplex acc' - (toComplex cur.acc + toComplex leaf)) +
          (toComplex cur.acc - ∑ k ∈ Finset.range n, toComplex (sbLeafAt spec k)) := by ring
      rw [hsplit]
      have htri := norm_add_le (toComplex acc' - (toComplex cur.acc + toComplex leaf))
        (toComplex cur.acc - ∑ k ∈ Finset.range n, toComplex (sbLeafAt spec k))
      push_cast
      have hadd : 1 / (2 : ℝ) ^ sbAccPrec spec + (n : ℝ) / (2 : ℝ) ^ sbAccPrec spec =
          ((n : ℝ) + 1) / (2 : ℝ) ^ sbAccPrec spec := by ring
      linarith
    -- Frequency digit bound helper for `odometerDecode` and `odometerZero`:
    have hfr_zero_lt : ∀ j : Fin spec.numConstraints,
        (odometerZero (sbPeriodsList spec)).getD j.val 0 <
          DampedFilter.period spec.numConstraints (sbCutoffAt spec) j := fun j => by
      simp only [odometerZero]
      rw [List.getD_eq_getElem _ _ (by simp [sbPeriodsList_length, j.isLt]), List.getElem_replicate]
      exact DampedFilter.period_pos (by unfold ShortBoxSpec.numConstraints; omega) _ j
    have hfr_dec_lt : ∀ idx (j : Fin spec.numConstraints),
        (odometerDecode (sbPeriodsList spec) idx).getD j.val 0 <
          DampedFilter.period spec.numConstraints (sbCutoffAt spec) j := fun idx j => by
      have h1 := odometerDecode_lt hposF idx ⟨j.val, by rw [sbPeriodsList_length]; exact j.isLt⟩
      have hget : (sbPeriodsList spec)[j.val]'(by rw [sbPeriodsList_length]; exact j.isLt) =
          DampedFilter.period spec.numConstraints (sbCutoffAt spec) j := by
        rw [← List.getD_eq_getElem _ 1, sbPeriodsList_getD]
      rwa [hget] at h1
    -- Case-split on the 4-level carry chain!
    have hnextF := odometerNext_decode hposF hfreq_lt
    have hrun_succ : sbCursorRun spec (n + 1) = sbCursorStep spec cur := rfl
    have hstep_def : sbCursorStep spec cur =
        (let pF := odometerNext (sbPeriodsList spec) cur.freqDigits
        if pF.1 then (true, { cur with freqDigits := pF.2, acc := acc' })
        else
          let freq0 := odometerZero (sbPeriodsList spec)
          let pU := termVecNext spec.m_x D cur.termVec
          if pU.1 then (true, { cur with termVec := pU.2, freqDigits := freq0, acc := acc' })
          else
            let u0 := List.replicate spec.m_x 0
            let pBr := odometerNext (List.replicate (spec.depth * spec.m_x) 3) cur.branchDigits
            if pBr.1 then (true, { cur with branchDigits := pBr.2, termVec := u0, freqDigits := freq0, acc := acc' })
            else
              let br0 := List.replicate (spec.depth * spec.m_x) 0
              if cur.e0Mask + 1 < Ne0 then
                (true, { cur with e0Mask := cur.e0Mask + 1, branchDigits := br0, termVec := u0,
                                  freqDigits := freq0, acc := acc' })
              else
                (false, { cur with e0Mask := 0, branchDigits := br0, termVec := u0,
                                   freqDigits := freq0, acc := acc' })) := rfl
    rw [hrun_succ, hstep_def]
    rw [hcfr, hnextF]
    have hdm1 : Nf * q1 + freqIdx = n := Nat.div_add_mod n Nf
    have hdm2 : Nu * q2 + uIdx = q1 := Nat.div_add_mod q1 Nu
    have hdm3 : Nbr * e0 + brIdx = q2 := Nat.div_add_mod q2 Nbr
    have hq1_lt : q1 < Ne0 * Nbr * Nu :=
      Nat.div_lt_of_lt_mul (by rw [hN_eq, mul_comm] at hlt; exact hlt)
    have hq2_lt : q2 < Ne0 * Nbr :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm] at hq1_lt; exact hq1_lt)
    by_cases hf : freqIdx + 1 < Nf
    · have hf' : freqIdx + 1 < (sbPeriodsList spec).prod := hf
      rw [if_pos hf']
      dsimp only
      rw [if_pos rfl]
      have hn1_lt : n + 1 < sbTotalSteps spec := by
        have h1 : n + 1 = Nf * q1 + (freqIdx + 1) := by omega
        have h2 : Nf * q1 + (freqIdx + 1) < Nf * (q1 + 1) := by rw [Nat.mul_add, mul_one]; omega
        have hmul : Nf * (q1 + 1) ≤ sbTotalSteps spec := by
          rw [hN_eq, mul_comm Nf]; exact Nat.mul_le_mul_right Nf (by omega)
        omega
      refine ⟨by simp [hn1_lt], fun _ => ?_, hfr_dec_lt _, hacc'_den.1, hacc'_den.2, hacc'_err⟩
      have hmod1 : (n + 1) % Nf = freqIdx + 1 := by
        have : n + 1 = freqIdx + 1 + Nf * q1 := by omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf]
      have hdiv1 : (n + 1) / Nf = q1 := by
        have : n + 1 = freqIdx + 1 + Nf * q1 := by omega
        rw [this, Nat.add_mul_div_left _ _ hNf_pos, Nat.div_eq_of_lt hf, zero_add]
      dsimp only [Nf] at hmod1 hdiv1
      unfold sbDecodeStep
      simp only [hmod1, hdiv1, hce0, hcbr, hcu, D, Nu, Nbr, q1, q2, uIdx, brIdx, e0]
    · have hf' : ¬ freqIdx + 1 < (sbPeriodsList spec).prod := hf
      rw [if_neg hf']
      dsimp only
      rw [if_neg (by decide)]
      have hmod1 : (n + 1) % Nf = 0 := by
        have : n + 1 = Nf * (q1 + 1) := by rw [Nat.mul_add, mul_one]; omega
        rw [this, Nat.mul_mod_right]
      have hdiv1 : (n + 1) / Nf = q1 + 1 := by
        have : n + 1 = Nf * (q1 + 1) := by rw [Nat.mul_add, mul_one]; omega
        rw [this, Nat.mul_div_right _ hNf_pos]
      rw [hcu]
      by_cases hu : uIdx + 1 < Nu
      · have htn_ok : (termVecNext spec.m_x D (termVecIter spec.m_x D (List.replicate spec.m_x 0) uIdx)).1 = true :=
          hterm_bij.2.1 uIdx (by omega)
        have htn_val : (termVecNext spec.m_x D (termVecIter spec.m_x D (List.replicate spec.m_x 0) uIdx)).2 =
            termVecIter spec.m_x D (List.replicate spec.m_x 0) (uIdx + 1) := rfl
        rw [htn_ok, if_pos rfl]
        have hn1_lt : n + 1 < sbTotalSteps spec := by
          have hq1_1 : q1 + 1 < Ne0 * Nbr * Nu := by
            have h1 : q1 + 1 = Nu * q2 + (uIdx + 1) := by omega
            have h2 : Nu * q2 + (uIdx + 1) < Nu * (q2 + 1) := by rw [Nat.mul_add, mul_one]; omega
            have h3 : Nu * (q2 + 1) ≤ Ne0 * Nbr * Nu := by
              rw [mul_comm Nu]; exact Nat.mul_le_mul_right Nu (by omega)
            omega
          have h1 : n + 1 = Nf * (q1 + 1) := by rw [Nat.mul_add, mul_one]; omega
          rw [h1, hN_eq, mul_comm Nf]
          exact Nat.mul_lt_mul_of_pos_right hq1_1 hNf_pos
        refine ⟨by simp [hn1_lt], fun _ => ?_, hfr_zero_lt, hacc'_den.1, hacc'_den.2, hacc'_err⟩
        have hmod2 : (q1 + 1) % Nu = uIdx + 1 := by
          have : q1 + 1 = uIdx + 1 + Nu * q2 := by omega
          rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
        have hdiv2 : (q1 + 1) / Nu = q2 := by
          have : q1 + 1 = uIdx + 1 + Nu * q2 := by omega
          rw [this, Nat.add_mul_div_left _ _ hNu_pos, Nat.div_eq_of_lt hu, zero_add]
        dsimp only [Nf, Nu, D] at hmod1 hdiv1 hmod2 hdiv2
        unfold sbDecodeStep
        simp only [hmod1, hdiv1, hmod2, hdiv2, hce0, hcbr, htn_val, odometerDecode_zero, D, Nu, Nbr, q2, brIdx, e0]
      · have htn_end : uIdx = Nu - 1 := by omega
        have htn_f : (termVecNext spec.m_x D (termVecIter spec.m_x D (List.replicate spec.m_x 0) uIdx)).1 = false := by
          rw [htn_end]; exact hterm_bij.2.2.1
        rw [htn_f, if_neg (by decide)]
        have hmod2 : (q1 + 1) % Nu = 0 := by
          have : q1 + 1 = Nu * (q2 + 1) := by rw [Nat.mul_add, mul_one]; omega
          rw [this, Nat.mul_mod_right]
        have hdiv2 : (q1 + 1) / Nu = q2 + 1 := by
          have : q1 + 1 = Nu * (q2 + 1) := by rw [Nat.mul_add, mul_one]; omega
          rw [this, Nat.mul_div_right _ hNu_pos]
        have hnextBr := odometerNext_decode hposBr (by rw [hprodBr]; exact hbr_lt)
        rw [hprodBr] at hnextBr
        rw [hcbr, hnextBr]
        by_cases hbr : brIdx + 1 < Nbr
        · rw [if_pos hbr]
          dsimp only
          rw [if_pos rfl]
          have hn1_lt : n + 1 < sbTotalSteps spec := by
            have hq2_1 : q2 + 1 < Ne0 * Nbr := by
              have h1 : q2 + 1 = Nbr * e0 + (brIdx + 1) := by omega
              have h2 : Nbr * e0 + (brIdx + 1) < Nbr * (e0 + 1) := by rw [Nat.mul_add, mul_one]; omega
              have h3 : Nbr * (e0 + 1) ≤ Ne0 * Nbr := by
                rw [mul_comm Nbr]; exact Nat.mul_le_mul_right Nbr (by omega)
              omega
            have h1 : n + 1 = Nf * (Nu * (q2 + 1)) := by
              have a1 : n + 1 = Nf * (q1 + 1) := by rw [Nat.mul_add, mul_one]; omega
              have a2 : q1 + 1 = Nu * (q2 + 1) := by rw [Nat.mul_add, mul_one]; omega
              rw [a1, a2]
            rw [h1, hN_eq]
            calc Nf * (Nu * (q2 + 1)) = (q2 + 1) * Nu * Nf := by ring
              _ < (Ne0 * Nbr) * Nu * Nf :=
                  Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hq2_1 hNu_pos) hNf_pos
          refine ⟨by simp [hn1_lt], fun _ => ?_, hfr_zero_lt, hacc'_den.1, hacc'_den.2, hacc'_err⟩
          have hmod3 : (q2 + 1) % Nbr = brIdx + 1 := by
            have : q2 + 1 = brIdx + 1 + Nbr * e0 := by omega
            rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbr]
          have hdiv3 : (q2 + 1) / Nbr = e0 := by
            have : q2 + 1 = brIdx + 1 + Nbr * e0 := by omega
            rw [this, Nat.add_mul_div_left _ _ hNbr_pos, Nat.div_eq_of_lt hbr, zero_add]
          dsimp only [Nf, Nu, Nbr, D] at hmod1 hdiv1 hmod2 hdiv2 hmod3 hdiv3
          unfold sbDecodeStep
          simp only [hmod1, hdiv1, hmod2, hdiv2, hmod3, hdiv3, hce0, odometerDecode_zero, termVecIter, e0]
        · rw [if_neg hbr]
          dsimp only
          rw [if_neg (by decide)]
          have hmod3 : (q2 + 1) % Nbr = 0 := by
            have : q2 + 1 = Nbr * (e0 + 1) := by rw [Nat.mul_add, mul_one]; omega
            rw [this, Nat.mul_mod_right]
          have hdiv3 : (q2 + 1) / Nbr = e0 + 1 := by
            have : q2 + 1 = Nbr * (e0 + 1) := by rw [Nat.mul_add, mul_one]; omega
            rw [this, Nat.mul_div_right _ hNbr_pos]
          rw [hce0]
          by_cases he : e0 + 1 < Ne0
          · rw [if_pos he]
            have hn1_lt : n + 1 < sbTotalSteps spec := by
              have h1 : n + 1 = (e0 + 1) * Nbr * Nu * Nf := by
                have a1 : n + 1 = Nf * (q1 + 1) := by rw [Nat.mul_add, mul_one]; omega
                have a2 : q1 + 1 = Nu * (q2 + 1) := by rw [Nat.mul_add, mul_one]; omega
                have a3 : q2 + 1 = Nbr * (e0 + 1) := by rw [Nat.mul_add, mul_one]; omega
                rw [a1, a2, a3]; ring
              rw [h1, hN_eq]
              exact Nat.mul_lt_mul_of_pos_right
                (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right he hNbr_pos) hNu_pos) hNf_pos
            refine ⟨by simp [hn1_lt], fun _ => ?_, hfr_zero_lt, hacc'_den.1, hacc'_den.2, hacc'_err⟩
            dsimp only [Nf, Nu, Nbr, D] at hmod1 hdiv1 hmod2 hdiv2 hmod3 hdiv3
            unfold sbDecodeStep
            simp only [hmod1, hdiv1, hmod2, hdiv2, hmod3, hdiv3, odometerDecode_zero, termVecIter,
              odometerZero, List.length_replicate]
          · rw [if_neg he]
            dsimp only
            have hn1_eq : n + 1 = sbTotalSteps spec := by
              have he_eq : e0 + 1 = Ne0 := by omega
              have a1 : n + 1 = Nf * (q1 + 1) := by rw [Nat.mul_add, mul_one]; omega
              have a2 : q1 + 1 = Nu * (q2 + 1) := by rw [Nat.mul_add, mul_one]; omega
              have a3 : q2 + 1 = Nbr * (e0 + 1) := by rw [Nat.mul_add, mul_one]; omega
              rw [a1, a2, a3, he_eq, hN_eq]; ring
            refine ⟨by simp [hn1_eq], fun h => absurd (hn1_eq ▸ h) (lt_irrefl _),
              hfr_zero_lt, hacc'_den.1, hacc'_den.2, hacc'_err⟩

/-! ## Section 4: Main Accuracy Theorem (`sbCursor_correct`) -/

private lemma exp_neg_three_pi_le_inv_two_pow (k : ℕ) :
    Real.exp (-3 * Real.pi * (k : ℝ)) ≤ 1 / (2 : ℝ) ^ (3 * k) := by
  rw [one_div]
  have h1 : Real.log 2 ≤ Real.pi := by
    have := Real.log_two_lt_d9
    have := Real.pi_gt_three
    linarith
  have h2 : (2 : ℝ) ^ (3 * k) = Real.exp ((3 * (k : ℝ)) * Real.log 2) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    push_cast; ring_nf
  rw [h2, ← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

/-- Exact sum of a single `(e0, br, u, freq)` leaf in `ℂ`. -/
noncomputable def sbExactLeaf (spec : ShortBoxSpec) (e0 : ℕ) (br u fr : List ℕ)
    (hfr : ∀ j : Fin spec.numConstraints,
      fr.getD j.val 0 < DampedFilter.period spec.numConstraints (sbCutoffAt spec) j) : ℂ :=
  (sbSignZ spec.m_x spec.depth e0 br : ℂ) *
    (DampedFilter.prodCoeff (sbPf spec : ℝ) (sbCutoffAt spec)
      (fun j v => (((sbWeightTables spec).getD j.val []).getD v 0 : ℝ))
      (fun j => ⟨fr.getD j.val 0, hfr j⟩)) *
    (∑' X : Fin spec.totalDim → ℤ,
      ((Real.exp (-Real.pi * affineQuadR (sbQuadMat spec (sbPf spec) e0 br u)
          (sbQuadLin spec (sbPf spec) e0 br u) (sbQuadConst spec (sbPf spec) e0 br u)
          (fun i => (X i : ℝ))) : ℝ) : ℂ) *
        ee (quadPhase (sbPhaseMat spec e0 br u fr) (sbPhaseLin spec e0 br u fr)
          (sbPhaseConst spec e0 br u fr) X))

set_option maxHeartbeats 800000 in
/-- Per-leaf approximation bound: `‖toComplex (sbEvalLeaf ...) - sbExactLeaf ...‖ ≤ 1 / 2^(M_sb + L_tot + 5)`! -/
theorem sbEvalLeaf_error {spec : ShortBoxSpec} (hv : spec.Valid)
    (e0 : ℕ) (br u fr : List ℕ)
    (hfr : ∀ j : Fin spec.numConstraints,
      fr.getD j.val 0 < DampedFilter.period spec.numConstraints (sbCutoffAt spec) j) :
    ‖toComplex (sbEvalLeaf spec e0 br u fr) - sbExactLeaf spec e0 br u fr hfr‖ ≤
      1 / (2 : ℝ) ^ (spec.M_sb + sbLogTotalSteps spec + 5) := by
  set Pf := sbPf spec
  set P_leaf := sbLeafPrec spec
  set cHat := approxProdCoeff Pf (sbPeriodsList spec) (sbCutoffsList spec)
    (sbWeightTables spec) fr (sbWeightBits spec) (sbLeafQAxis spec) P_leaf
  set gHat := evalQuadGaussAffine
    (sbQuadMat spec Pf e0 br u) (sbQuadLin spec Pf e0 br u) (sbQuadConst spec Pf e0 br u)
    (sbPhaseMat spec e0 br u fr) (sbPhaseLin spec e0 br u fr) (sbPhaseConst spec e0 br u fr)
    P_leaf
  set cEx : ℂ := DampedFilter.prodCoeff (Pf : ℝ) (sbCutoffAt spec)
    (fun j v => (((sbWeightTables spec).getD j.val []).getD v 0 : ℝ))
    (fun j => ⟨fr.getD j.val 0, hfr j⟩)
  set gEx : ℂ := ∑' X : Fin spec.totalDim → ℤ,
    ((Real.exp (-Real.pi * affineQuadR (sbQuadMat spec Pf e0 br u)
        (sbQuadLin spec Pf e0 br u) (sbQuadConst spec Pf e0 br u)
        (fun i => (X i : ℝ))) : ℝ) : ℂ) *
      ee (quadPhase (sbPhaseMat spec e0 br u fr) (sbPhaseLin spec e0 br u fr)
        (sbPhaseConst spec e0 br u fr) X)
  set sgn : ℤ := sbSignZ spec.m_x spec.depth e0 br
  have hsgn_abs : ‖(sgn : ℂ)‖ = 1 := by
    unfold sgn sbSignZ
    split_ifs <;> simp
  -- 1. Error of `cHat`:
  have hc_err : ‖toComplex cHat - cEx‖ ≤ 1 / (2 : ℝ) ^ P_leaf := by
    have h1 := approxProdCoeff_error (Pf := Pf) (Ls := sbPeriodsList spec) (ms := sbCutoffsList spec)
      (as := sbWeightTables spec) (bs := fr) (aBits := sbWeightBits spec)
      (q_axis := sbLeafQAxis spec) (q_out := P_leaf)
      (fun k => by
        have hk : k.val < spec.numConstraints := by rw [← sbCutoffsList_length]; exact k.isLt
        rw [sbCutoffsList_getD spec ⟨k.val, hk⟩, sbPeriodsList_getD spec ⟨k.val, hk⟩]
        exact DampedFilter.m_lt_period (by unfold ShortBoxSpec.numConstraints; omega) _ _)
      (fun k => by
        have hk : k.val < spec.numConstraints := by rw [← sbCutoffsList_length]; exact k.isLt
        rw [sbPeriodsList_getD spec ⟨k.val, hk⟩]
        exact hfr ⟨k.val, hk⟩)
      (fun k v _ => by
        have hk : k.val < spec.numConstraints := by rw [← sbCutoffsList_length]; exact k.isLt
        exact sbWeightTables_abs_le spec ⟨k.val, hk⟩ v)
      (by rw [sbCutoffsList_length]; exact le_rfl)
    have hprod_eq : (∏ i : Fin (sbCutoffsList spec).length,
        DampedFilter.axisCoeff (Pf : ℝ) ((sbPeriodsList spec).getD i.val 1)
          ((sbCutoffsList spec).getD i.val 0)
          (fun v => (((sbWeightTables spec).getD i.val []).getD v 0 : ℝ))
          ⟨fr.getD i.val 0, by
            have hk : i.val < spec.numConstraints := by rw [← sbCutoffsList_length]; exact i.isLt
            rw [sbPeriodsList_getD spec ⟨i.val, hk⟩]; exact hfr ⟨i.val, hk⟩⟩) = cEx := by
      unfold cEx DampedFilter.prodCoeff
      have heqLen : (sbCutoffsList spec).length = spec.numConstraints := sbCutoffsList_length spec
      refine Finset.prod_bij (fun (i : Fin (sbCutoffsList spec).length) _ => (⟨i.val, by omega⟩ : Fin spec.numConstraints))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun i _ => ?_)
      have hk : i.val < spec.numConstraints := by omega
      have hL : (sbPeriodsList spec).getD i.val 1 =
          DampedFilter.period spec.numConstraints (sbCutoffAt spec) ⟨i.val, hk⟩ :=
        sbPeriodsList_getD spec ⟨i.val, hk⟩
      have hm : (sbCutoffsList spec).getD i.val 0 = sbCutoffAt spec ⟨i.val, hk⟩ :=
        sbCutoffsList_getD spec ⟨i.val, hk⟩
      unfold DampedFilter.axisCoeff
      simp only [hL, hm]
    rwa [hprod_eq] at h1
  -- 2. Error of `gHat`:
  have hPf1 : 1 ≤ Pf := by unfold Pf sbPf; omega
  have hnn : ∀ X : Fin spec.totalDim → ℝ,
      0 ≤ affineQuadR (sbQuadMat spec Pf e0 br u) (sbQuadLin spec Pf e0 br u)
        (sbQuadConst spec Pf e0 br u) X := fun X => by
    rw [sbQuad_evalR_eq]
    have h1 := hv.G₀_nonneg (extractZ spec X)
    have h2 := hv.g1_nonneg (extractX spec X)
    have h3 : 0 ≤ ∑ j : Fin spec.numConstraints,
        sbConstraintEvalR spec e0 br u j X / ((sbCutoffAt spec j + 1 : ℕ) : ℝ) :=
      Finset.sum_nonneg fun j _ => div_nonneg (by
        unfold sbConstraintEvalR
        have : ∀ l : List (Aff3 spec.totalDim), 0 ≤ (l.map fun f => (f.evalR X) ^ 2).sum := by
          intro l; induction l with
          | nil => simp
          | cons a tl ih => simp [List.map_cons, List.sum_cons]; exact add_nonneg (sq_nonneg _) ih
        exact this _) (Nat.cast_nonneg _)
    have h4 : 0 ≤ (Pf : ℝ) * _ := mul_nonneg (Nat.cast_nonneg _) h3
    linarith
  have hg_err : ‖toComplex gHat - gEx‖ ≤ 1 / (2 : ℝ) ^ P_leaf :=
    evalQuadGaussAffine_correct (sbQuadMat_posDef hv hPf1 e0 br u) hnn _ _ _ P_leaf
  -- 3. Norm bounds on `cEx` and `gEx`:
  have hc_norm : ‖cEx‖ ≤ (2 : ℝ) ^ sbLogCoeffNorm spec := by
    unfold cEx DampedFilter.prodCoeff sbLogCoeffNorm
    rw [norm_prod]
    calc ∏ j : Fin spec.numConstraints,
          ‖DampedFilter.axisCoeff (Pf : ℝ) (DampedFilter.period spec.numConstraints (sbCutoffAt spec) j)
            (sbCutoffAt spec j) (fun v => (((sbWeightTables spec).getD j.val []).getD v 0 : ℝ))
            ⟨fr.getD j.val 0, hfr j⟩‖
        ≤ ∏ _j : Fin spec.numConstraints, (2 : ℝ) ^ (5 * Pf + sbWeightBits spec) := by
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
          have hLpos : 0 < DampedFilter.period spec.numConstraints (sbCutoffAt spec) j :=
            DampedFilter.period_pos (by unfold ShortBoxSpec.numConstraints; omega) _ j
          have hmL : sbCutoffAt spec j < DampedFilter.period spec.numConstraints (sbCutoffAt spec) j :=
            DampedFilter.m_lt_period (by unfold ShortBoxSpec.numConstraints; omega) _ j
          have h1 := DampedFilter.norm_axisCoeff_le (m := sbCutoffAt spec j)
            (Astar := (2 : ℝ) ^ sbWeightBits spec)
            hLpos (Nat.cast_nonneg Pf)
            (fun v => (((sbWeightTables spec).getD j.val []).getD v 0 : ℝ))
            (fun v _ => by
              have hab := sbWeightTables_abs_le spec j v
              have hcast : |(((sbWeightTables spec).getD j.val []).getD v 0 : ℝ)| =
                  ((|((sbWeightTables spec).getD j.val []).getD v 0| : ℤ) : ℝ) := by simp [Int.cast_abs]
              rw [hcast]; exact_mod_cast hab)
            ⟨fr.getD j.val 0, hfr j⟩
          have hexp := DampedFilter.exp_pi_le_two_pow_five (Pf := (Pf : ℝ)) (Nat.cast_nonneg Pf)
          rw [show (2 : ℝ) ^ (5 * (Pf : ℝ)) = (2 : ℝ) ^ (5 * Pf) by
            rw [← Real.rpow_natCast]; push_cast; rfl] at hexp
          have hrat : ((sbCutoffAt spec j + 1 : ℕ) : ℝ) /
              ((DampedFilter.period spec.numConstraints (sbCutoffAt spec) j : ℕ) : ℝ) ≤ 1 := by
            rw [div_le_one (by exact_mod_cast hLpos)]; exact_mod_cast hmL
          calc _ ≤ ((sbCutoffAt spec j + 1 : ℕ) : ℝ) * Real.exp (Real.pi * (Pf : ℝ)) *
                (2 : ℝ) ^ sbWeightBits spec /
                ((DampedFilter.period spec.numConstraints (sbCutoffAt spec) j : ℕ) : ℝ) := h1
            _ = (((sbCutoffAt spec j + 1 : ℕ) : ℝ) /
                ((DampedFilter.period spec.numConstraints (sbCutoffAt spec) j : ℕ) : ℝ)) *
                (Real.exp (Real.pi * (Pf : ℝ)) * (2 : ℝ) ^ sbWeightBits spec) := by ring
            _ ≤ 1 * ((2 : ℝ) ^ (5 * Pf) * (2 : ℝ) ^ sbWeightBits spec) :=
                mul_le_mul hrat (mul_le_mul_of_nonneg_right hexp (by positivity)) (by positivity) (by positivity)
            _ = (2 : ℝ) ^ (5 * Pf + sbWeightBits spec) := by rw [one_mul, ← pow_add]
      _ = (2 : ℝ) ^ (spec.numConstraints * (5 * Pf + sbWeightBits spec)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
  have hg_norm : ‖gEx‖ ≤ (2 : ℝ) ^ sbMassBits spec := by
    obtain ⟨hsum_m, hle_m⟩ := sbMass_le hv e0 br u
    have hpt : ∀ X : Fin spec.totalDim → ℤ,
        ‖((Real.exp (-Real.pi * affineQuadR (sbQuadMat spec Pf e0 br u)
            (sbQuadLin spec Pf e0 br u) (sbQuadConst spec Pf e0 br u) (fun i => (X i : ℝ))) : ℝ) : ℂ) *
          ee (quadPhase (sbPhaseMat spec e0 br u fr) (sbPhaseLin spec e0 br u fr)
            (sbPhaseConst spec e0 br u fr) X)‖ ≤
        Real.exp (-Real.pi * (affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => ((extractZ spec X i : ℤ) : ℝ)) +
          spec.g1R (fun q => ((extractX spec X q : ℤ) : ℝ)) +
          DampedFilter.potential (sbCutoffAt spec) (sbEvalJ spec e0 br u X) / 2)) := by
      intro X
      rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [sbQuad_evalR_eq]
      apply Real.exp_le_exp.mpr
      have hpot_eq : (∑ j : Fin spec.numConstraints,
          sbConstraintEvalR spec e0 br u j (fun i => (X i : ℝ)) / ((sbCutoffAt spec j + 1 : ℕ) : ℝ)) =
          DampedFilter.potential (sbCutoffAt spec) (sbEvalJ spec e0 br u X) := by
        unfold DampedFilter.potential
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [sbConstraintEvalR_int]
      have hz_eq : extractZ spec (fun i => (X i : ℝ)) = fun i => ((extractZ spec X i : ℤ) : ℝ) := rfl
      have hx_eq : extractX spec (fun i => (X i : ℝ)) = fun q => ((extractX spec X q : ℤ) : ℝ) := rfl
      rw [hpot_eq, hz_eq, hx_eq]
      have hpot_nn : 0 ≤ DampedFilter.potential (sbCutoffAt spec) (sbEvalJ spec e0 br u X) :=
        DampedFilter.potential_nonneg _ _
      have hPfr : (1 : ℝ) ≤ (Pf : ℝ) := by exact_mod_cast hPf1
      have hpi : 0 < Real.pi := Real.pi_pos
      have hpot_le : DampedFilter.potential (sbCutoffAt spec) (sbEvalJ spec e0 br u X) / 2 ≤
          (Pf : ℝ) * DampedFilter.potential (sbCutoffAt spec) (sbEvalJ spec e0 br u X) := by nlinarith only [hpot_nn, hPfr]
      nlinarith only [hpi, hpot_le]
    have hsum_g : Summable fun X : Fin spec.totalDim → ℤ =>
        ‖((Real.exp (-Real.pi * affineQuadR (sbQuadMat spec Pf e0 br u)
            (sbQuadLin spec Pf e0 br u) (sbQuadConst spec Pf e0 br u) (fun i => (X i : ℝ))) : ℝ) : ℂ) *
          ee (quadPhase (sbPhaseMat spec e0 br u fr) (sbPhaseLin spec e0 br u fr)
            (sbPhaseConst spec e0 br u fr) X)‖ :=
      hsum_m.of_nonneg_of_le (fun _ => norm_nonneg _) hpt
    exact (norm_tsum_le_tsum_norm hsum_g).trans ((hsum_g.tsum_le_tsum hpt hsum_m).trans hle_m)
  -- 4. Combine `cHat * gHat` error + `dyadicRoundPair` error:
  have hr_err := dyadicRoundPair_error (cScale (sgn : ℚ) (cMul cHat gHat)) (sbAccPrec spec)
  have hmul_err : ‖toComplex (cMul cHat gHat) - cEx * gEx‖ ≤
      1 / (2 : ℝ) ^ (spec.M_sb + sbLogTotalSteps spec + 6) := by
    rw [toComplex_cMul]
    have hsplit : toComplex cHat * toComplex gHat - cEx * gEx =
        (toComplex cHat - cEx) * gEx + (toComplex cHat - cEx) * (toComplex gHat - gEx) +
        cEx * (toComplex gHat - gEx) := by ring
    rw [hsplit]
    have h1 : ‖(toComplex cHat - cEx) * gEx + (toComplex cHat - cEx) * (toComplex gHat - gEx) +
        cEx * (toComplex gHat - gEx)‖ ≤
        (1 / (2 : ℝ) ^ P_leaf) * ((2 : ℝ) ^ sbMassBits spec + 1 / (2 : ℝ) ^ P_leaf +
          (2 : ℝ) ^ sbLogCoeffNorm spec) := by
      have ha := norm_add_le ((toComplex cHat - cEx) * gEx + (toComplex cHat - cEx) * (toComplex gHat - gEx))
        (cEx * (toComplex gHat - gEx))
      have hb := norm_add_le ((toComplex cHat - cEx) * gEx) ((toComplex cHat - cEx) * (toComplex gHat - gEx))
      simp only [norm_mul] at ha hb
      have m1 := mul_le_mul hc_err hg_norm (norm_nonneg _) (by positivity)
      have m2 := mul_le_mul hc_err hg_err (norm_nonneg _) (by positivity)
      have m3 := mul_le_mul hc_norm hg_err (norm_nonneg _) (by positivity)
      linarith
    have hM := le_max_left (sbMassBits spec) (sbLogCoeffNorm spec)
    have hC := le_max_right (sbMassBits spec) (sbLogCoeffNorm spec)
    set K := max (sbMassBits spec) (sbLogCoeffNorm spec)
    have hsum_le : (2 : ℝ) ^ sbMassBits spec + 1 / (2 : ℝ) ^ P_leaf + (2 : ℝ) ^ sbLogCoeffNorm spec ≤
        (2 : ℝ) ^ (K + 2) := by
      have a1 : (2 : ℝ) ^ sbMassBits spec ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hM
      have a2 : (2 : ℝ) ^ sbLogCoeffNorm spec ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hC
      have a3 : 1 / (2 : ℝ) ^ P_leaf ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_two_pow
      have a4 : (1 : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast Nat.one_le_two_pow
      have a5 : (2 : ℝ) ^ (K + 2) = 4 * (2 : ℝ) ^ K := by rw [pow_add]; norm_num; ring
      linarith
    refine h1.trans ?_
    calc (1 / (2 : ℝ) ^ P_leaf) * ((2 : ℝ) ^ sbMassBits spec + 1 / (2 : ℝ) ^ P_leaf + (2 : ℝ) ^ sbLogCoeffNorm spec)
        ≤ (1 / (2 : ℝ) ^ P_leaf) * (2 : ℝ) ^ (K + 2) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ 1 / (2 : ℝ) ^ (spec.M_sb + sbLogTotalSteps spec + 6) := by
          rw [one_div, inv_mul_le_iff₀ (by positivity), one_div, ← div_eq_mul_inv,
            le_div_iff₀ (by positivity), ← pow_add]
          exact pow_le_pow_right₀ (by norm_num) (by dsimp only [P_leaf, sbLeafPrec, K]; omega)
  have hsc_err : ‖toComplex (cScale (sgn : ℚ) (cMul cHat gHat)) - sbExactLeaf spec e0 br u fr hfr‖ ≤
      1 / (2 : ℝ) ^ (spec.M_sb + sbLogTotalSteps spec + 6) := by
    rw [toComplex_cScale]
    unfold sbExactLeaf
    have heq : ((sgn : ℚ) : ℂ) * toComplex (cMul cHat gHat) - (sgn : ℂ) * cEx * gEx =
        (sgn : ℂ) * (toComplex (cMul cHat gHat) - cEx * gEx) := by push_cast; ring
    rw [heq, norm_mul, hsgn_abs, one_mul]
    exact hmul_err
  change ‖toComplex (dyadicRoundPair (cScale (sgn : ℚ) (cMul cHat gHat)) (sbAccPrec spec)) -
      sbExactLeaf spec e0 br u fr hfr‖ ≤ _
  have htri := norm_add_le
    (toComplex (dyadicRoundPair (cScale (sgn : ℚ) (cMul cHat gHat)) (sbAccPrec spec)) -
      toComplex (cScale (sgn : ℚ) (cMul cHat gHat)))
    (toComplex (cScale (sgn : ℚ) (cMul cHat gHat)) - sbExactLeaf spec e0 br u fr hfr)
  rw [sub_add_sub_cancel] at htri
  have hacc_le : 1 / (2 : ℝ) ^ sbAccPrec spec ≤ 1 / (2 : ℝ) ^ (spec.M_sb + sbLogTotalSteps spec + 6) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by unfold sbAccPrec; omega)
  have htot : 1 / (2 : ℝ) ^ (spec.M_sb + sbLogTotalSteps spec + 6) +
      1 / (2 : ℝ) ^ (spec.M_sb + sbLogTotalSteps spec + 6) =
      1 / (2 : ℝ) ^ (spec.M_sb + sbLogTotalSteps spec + 5) := by
    rw [show spec.M_sb + sbLogTotalSteps spec + 6 = (spec.M_sb + sbLogTotalSteps spec + 5) + 1 by omega,
      pow_succ]
    field_simp; ring
  linarith

private noncomputable def sbExactBranchSum (spec : ShortBoxSpec) : ℂ :=
  ∑ e0 ∈ Finset.range (2 ^ spec.m_x),
    ∑ br ∈ allBranchDigits spec.depth spec.m_x,
      ∑ u ∈ terminalPoints (Fin spec.m_x) ((spec.m_x * spec.finalW ^ 2 : ℕ) : ℤ),
        (sbSignZ spec.m_x spec.depth e0 br : ℂ) *
          ∑' X : Fin spec.totalDim → ℤ,
            ((Real.exp (-Real.pi * (affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => ((extractZ spec X i : ℤ) : ℝ)) +
                spec.g1R (fun q => ((extractX spec X q : ℤ) : ℝ)))) : ℝ) : ℂ) *
              ee (quadPhase spec.C_zx spec.b_zx spec.c_zx (concatZX (extractZ spec X) (extractX spec X))) *
              (sbExactProdZ spec e0 br (finZToList spec.m_x u) X : ℂ)

set_option maxHeartbeats 1600000 in
private theorem sbExactBranchSum_eq {spec : ShortBoxSpec} (hv : spec.Valid) :
    sbExactBranchSum spec = (sbDenProd spec : ℂ) * shortBoxExactSum spec := by
  set Ne0 := 2 ^ spec.m_x
  set D := spec.m_x * spec.finalW ^ 2
  change (∑ e0 ∈ Finset.range Ne0, ∑ br ∈ allBranchDigits spec.depth spec.m_x,
    ∑ u ∈ terminalPoints (Fin spec.m_x) (D : ℤ),
      (sbSignZ spec.m_x spec.depth e0 br : ℂ) *
        ∑' X : Fin spec.totalDim → ℤ,
          ((Real.exp (-Real.pi * (affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => ((extractZ spec X i : ℤ) : ℝ)) +
              spec.g1R (fun q => ((extractX spec X q : ℤ) : ℝ)))) : ℝ) : ℂ) *
            ee (quadPhase spec.C_zx spec.b_zx spec.c_zx (concatZX (extractZ spec X) (extractX spec X))) *
            (sbExactProdZ spec e0 br (finZToList spec.m_x u) X : ℂ)) = _
  -- Reindex `X : Fin totalDim → ℤ` as `(z, x, vw)` via `eBlock` (same equivalence as `sbMass_le`!):
  let eBlock : (Fin spec.s → ℤ) × (Fin spec.m_x → ℤ) ×
      (Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ)) ≃ (Fin spec.totalDim → ℤ) :=
    { toFun := fun ⟨z, x, vw⟩ idx =>
        if h1 : idx.val < spec.s then z ⟨idx.val, h1⟩
        else if h2 : idx.val < spec.s + spec.m_x then x ⟨idx.val - spec.s, by omega⟩
        else
          let rem := idx.val - (spec.s + spec.m_x)
          let t := rem / (2 * spec.m_x)
          let off := rem % (2 * spec.m_x)
          if ht : t < spec.depth then
            if hq : off < spec.m_x then (vw ⟨t, ht⟩).1 ⟨off, hq⟩
            else (vw ⟨t, ht⟩).2 ⟨off - spec.m_x, by
              have hoff : off < 2 * spec.m_x := Nat.mod_lt _ (by have := hv.mx_pos; omega)
              omega⟩
          else 0
      invFun := fun X =>
        (extractZ spec X, extractX spec X, fun t => (extractV spec X t.val t.isLt, extractW spec X t.val t.isLt))
      left_inv := fun ⟨z, x, vw⟩ => by
        refine Prod.ext (funext fun i => by simp [extractZ, i.isLt]) (Prod.ext (funext fun q => by
          simp only [extractX, show ¬ spec.s + q.val < spec.s by omega, dite_false,
            show spec.s + q.val < spec.s + spec.m_x by omega, dite_true, Nat.add_sub_cancel_left])
          (funext fun t => Prod.ext (funext fun q => by
            simp only [extractV]
            have h1 : ¬ spec.s + spec.m_x * (2 * t.val + 1) + q.val < spec.s := by omega
            have h2 : ¬ spec.s + spec.m_x * (2 * t.val + 1) + q.val < spec.s + spec.m_x := by
              have : spec.m_x ≤ spec.m_x * (2 * t.val + 1) := Nat.le_mul_of_pos_right _ (by omega)
              omega
            have hrem : spec.s + spec.m_x * (2 * t.val + 1) + q.val - (spec.s + spec.m_x) =
                t.val * (2 * spec.m_x) + q.val := by
              have : spec.m_x * (2 * t.val + 1) = spec.m_x + t.val * (2 * spec.m_x) := by ring
              omega
            have hdiv : (t.val * (2 * spec.m_x) + q.val) / (2 * spec.m_x) = t.val := by
              rw [mul_comm, Nat.mul_add_div (by have := hv.mx_pos; omega), Nat.div_eq_of_lt (by omega), add_zero]
            have hmod : (t.val * (2 * spec.m_x) + q.val) % (2 * spec.m_x) = q.val := by
              rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            simp only [h1, h2, dite_false, hrem, hdiv, hmod, t.isLt, q.isLt, dite_true, Fin.eta])
          (funext fun q => by
            simp only [extractW]
            have h1 : ¬ spec.s + spec.m_x * (2 * t.val + 2) + q.val < spec.s := by omega
            have h2 : ¬ spec.s + spec.m_x * (2 * t.val + 2) + q.val < spec.s + spec.m_x := by
              have : spec.m_x ≤ spec.m_x * (2 * t.val + 2) := Nat.le_mul_of_pos_right _ (by omega)
              omega
            have hrem : spec.s + spec.m_x * (2 * t.val + 2) + q.val - (spec.s + spec.m_x) =
                t.val * (2 * spec.m_x) + (spec.m_x + q.val) := by
              have : spec.m_x * (2 * t.val + 2) = spec.m_x + (t.val * (2 * spec.m_x) + spec.m_x) := by ring
              omega
            have hdiv : (t.val * (2 * spec.m_x) + (spec.m_x + q.val)) / (2 * spec.m_x) = t.val := by
              rw [mul_comm, Nat.mul_add_div (by have := hv.mx_pos; omega), Nat.div_eq_of_lt (by omega), add_zero]
            have hmod : (t.val * (2 * spec.m_x) + (spec.m_x + q.val)) % (2 * spec.m_x) = spec.m_x + q.val := by
              rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            simp only [h1, h2, dite_false, hrem, hdiv, hmod, t.isLt, dite_true,
              show ¬ spec.m_x + q.val < spec.m_x by omega, Nat.add_sub_cancel_left, Fin.eta])))
      right_inv := fun X => funext fun idx => by
        by_cases h1 : idx.val < spec.s
        · simp [h1, extractZ]
        · by_cases h2 : idx.val < spec.s + spec.m_x
          · simp only [h1, h2, dite_false, dite_true, extractX]
            exact congrArg X (Fin.ext (by dsimp only; omega))
          · simp only [h1, h2, dite_false]
            set rem := idx.val - (spec.s + spec.m_x)
            have hrem_lt : rem < spec.depth * (2 * spec.m_x) := by
              have := idx.isLt; unfold ShortBoxSpec.totalDim at this
              have : spec.m_x * (2 * spec.depth + 1) = spec.m_x + spec.depth * (2 * spec.m_x) := by ring
              omega
            have ht : rem / (2 * spec.m_x) < spec.depth :=
              Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hrem_lt)
            rw [dif_pos ht]
            have hdm := Nat.div_add_mod rem (2 * spec.m_x)
            by_cases hq : rem % (2 * spec.m_x) < spec.m_x
            · rw [dif_pos hq]; simp only [extractV]
              exact congrArg X (Fin.ext (by
                dsimp only
                have hmul : spec.m_x * (2 * (rem / (2 * spec.m_x)) + 1) =
                    spec.m_x + 2 * spec.m_x * (rem / (2 * spec.m_x)) := by ring
                dsimp only [rem] at hdm hmul
                omega))
            · rw [dif_neg hq]; simp only [extractW]
              exact congrArg X (Fin.ext (by
                dsimp only
                have hmul : spec.m_x * (2 * (rem / (2 * spec.m_x)) + 2) =
                    2 * spec.m_x + 2 * spec.m_x * (rem / (2 * spec.m_x)) := by ring
                dsimp only [rem] at hdm hmul hq
                omega)) }
  have hX_z : ∀ z x vw, extractZ spec (eBlock (z, x, vw)) = z := fun z x vw =>
    congrArg Prod.fst (eBlock.left_inv (z, x, vw))
  have hX_x : ∀ z x vw, extractX spec (eBlock (z, x, vw)) = x := fun z x vw =>
    congrArg (fun p => p.2.1) (eBlock.left_inv (z, x, vw))
  have hX_v : ∀ z x vw t (ht : t < spec.depth),
      extractV spec (eBlock (z, x, vw)) t ht = (vw ⟨t, ht⟩).1 := fun z x vw t ht =>
    congrArg Prod.fst (congrFun (congrArg
      (fun p : (Fin spec.s → ℤ) × (Fin spec.m_x → ℤ) ×
        (Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ)) => p.2.2)
      (eBlock.left_inv (z, x, vw))) ⟨t, ht⟩)
  have hX_w : ∀ z x vw t (ht : t < spec.depth),
      extractW spec (eBlock (z, x, vw)) t ht = (vw ⟨t, ht⟩).2 := fun z x vw t ht =>
    congrArg Prod.snd (congrFun (congrArg
      (fun p : (Fin spec.s → ℤ) × (Fin spec.m_x → ℤ) ×
        (Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ)) => p.2.2)
      (eBlock.left_inv (z, x, vw))) ⟨t, ht⟩)
  -- Note for every branch `(e0, br, u)`, the exact summand is `0` outside the finite ball `∑ x_q^2 ≤ m_x * B₀^2`!
  let ballX : Finset (Fin spec.m_x → ℤ) :=
    Fintype.piFinset fun _ : Fin spec.m_x => Finset.Icc (-(spec.m_x * spec.B₀ : ℤ)) (spec.m_x * spec.B₀ : ℤ)
  have hball_sub : ∀ x : Fin spec.m_x → ℤ,
      (∑ q : Fin spec.m_x, (x q) ^ 2) ≤ ((spec.m_x * spec.B₀ ^ 2 : ℕ) : ℤ) → x ∈ ballX := by
    intro x hx
    simp only [ballX, Fintype.mem_piFinset, Finset.mem_Icc]
    intro q
    have hsq : (x q) ^ 2 ≤ ((spec.m_x * spec.B₀ ^ 2 : ℕ) : ℤ) :=
      (Finset.single_le_sum (f := fun i => (x i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ q)).trans hx
    have hmx1 : (1 : ℤ) ≤ (spec.m_x : ℤ) := by exact_mod_cast hv.mx_pos
    have hle_sq : (x q) ^ 2 ≤ ((spec.m_x * spec.B₀ : ℤ)) ^ 2 := by
      push_cast at hsq
      rw [mul_pow]
      have hmx_sq : (spec.m_x : ℤ) ≤ (spec.m_x : ℤ) ^ 2 := by
        rw [sq]; exact le_mul_of_one_le_right (Int.natCast_nonneg _) hmx1
      exact hsq.trans (mul_le_mul_of_nonneg_right hmx_sq (sq_nonneg _))
    have habs : |x q| ≤ (spec.m_x * spec.B₀ : ℤ) := by
      have hsq_abs : |x q| ^ 2 ≤ (spec.m_x * spec.B₀ : ℤ) ^ 2 := by rwa [sq_abs]
      have hnn : 0 ≤ (spec.m_x * spec.B₀ : ℤ) := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      by_contra hgt
      push Not at hgt
      have hlt2 := mul_lt_mul'' hgt hgt hnn hnn
      rw [← sq, ← sq] at hlt2
      omega
    exact abs_le.mp habs
  have hbox_sub : Fintype.piFinset (fun q : Fin spec.m_x => Finset.Ico (spec.lo q) (spec.hi q)) ⊆ ballX := by
    intro x hx
    apply hball_sub
    simp only [Fintype.mem_piFinset, Finset.mem_Ico] at hx
    calc ∑ q : Fin spec.m_x, (x q) ^ 2
        ≤ ∑ _q : Fin spec.m_x, (spec.B₀ : ℤ) ^ 2 := Finset.sum_le_sum fun q _ => by
          have hq := hx q
          have hlo := abs_le.mp (hv.lo_bound q)
          have hhi := abs_le.mp (hv.hi_bound q)
          have habs : |x q| ≤ (spec.B₀ : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
          rw [← sq_abs (x q)]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = ((spec.m_x * spec.B₀ ^ 2 : ℕ) : ℤ) := by simp
  -- For each `(e0, br, u)`, peel `X = eBlock (z, x, vw)` using `sbMass_le`!
  let baseW (z : Fin spec.s → ℤ) (x : Fin spec.m_x → ℤ) : ℂ :=
    ((Real.exp (-Real.pi * (affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => (z i : ℝ)) +
        spec.g1R (fun q => (x q : ℝ)))) : ℝ) : ℂ) *
      ee (quadPhase spec.C_zx spec.b_zx spec.c_zx (concatZX z x))
  have hpeel_branch : ∀ e0 br u,
      (∑' X : Fin spec.totalDim → ℤ,
        baseW (extractZ spec X) (extractX spec X) *
          (sbExactProdZ spec e0 br (finZToList spec.m_x u) X : ℂ)) =
      ∑ x ∈ ballX, ∑' z : Fin spec.s → ℤ,
        baseW z x *
          (∑' vw : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ),
            (sbExactProdZ spec e0 br (finZToList spec.m_x u) (eBlock (z, x, vw)) : ℂ)) := by
    intro e0 br u
    set u_l := finZToList spec.m_x u
    obtain ⟨hsum_m, _⟩ := sbMass_le hv e0 br u_l
    have hsum_X : Summable fun X : Fin spec.totalDim → ℤ =>
        baseW (extractZ spec X) (extractX spec X) * (sbExactProdZ spec e0 br u_l X : ℂ) := by
      refine Summable.of_norm_bounded
        (hsum_m.mul_left (((2 : ℝ) ^ sbWeightBits spec) ^ spec.numConstraints *
          Real.exp (Real.pi * (spec.numConstraints : ℝ) / 2))) fun X => ?_
      rw [norm_mul, show ‖baseW (extractZ spec X) (extractX spec X)‖ =
          Real.exp (-Real.pi * (affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => ((extractZ spec X i : ℤ) : ℝ)) +
            spec.g1R (fun q => ((extractX spec X q : ℤ) : ℝ)))) by
          unfold baseW; rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _)]]
      by_cases hin : ∀ j : Fin spec.numConstraints, sbEvalJ spec e0 br u_l X j ≤ sbCutoffAt spec j
      · have hVle : DampedFilter.potential (sbCutoffAt spec) (sbEvalJ spec e0 br u_l X) ≤
            (spec.numConstraints : ℝ) := by
          unfold DampedFilter.potential
          calc _ ≤ ∑ _j : Fin spec.numConstraints, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
                rw [div_le_one (by positivity)]; exact_mod_cast (by have := hin j; omega : sbEvalJ spec e0 br u_l X j ≤ sbCutoffAt spec j + 1)
            _ = _ := by simp
        have hex_bd : ‖(sbExactProdZ spec e0 br u_l X : ℂ)‖ ≤ ((2 : ℝ) ^ sbWeightBits spec) ^ spec.numConstraints := by
          unfold sbExactProdZ
          rw [Complex.norm_intCast, Int.cast_prod, Finset.abs_prod]
          calc _ ≤ ∏ _j : Fin spec.numConstraints, (2 : ℝ) ^ sbWeightBits spec :=
                Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => by
                  rw [if_pos (hin j)]
                  have hab := sbWeightTables_abs_le spec j (sbEvalJ spec e0 br u_l X j)
                  have hcast : |(((sbWeightTables spec).getD j.val []).getD (sbEvalJ spec e0 br u_l X j) 0 : ℝ)| =
                      ((|((sbWeightTables spec).getD j.val []).getD (sbEvalJ spec e0 br u_l X j) 0| : ℤ) : ℝ) := by simp [Int.cast_abs]
                  rw [hcast]; exact_mod_cast hab
            _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have h1 : (1 : ℝ) ≤ Real.exp (Real.pi * (spec.numConstraints : ℝ) / 2) *
            Real.exp (-Real.pi * DampedFilter.potential (sbCutoffAt spec) (sbEvalJ spec e0 br u_l X) / 2) := by
          rw [← Real.exp_add]
          have hpos : ∀ a b : ℝ, a ≤ b → 0 ≤ Real.pi * b / 2 + -Real.pi * a / 2 := fun a b hab => by
            rw [show Real.pi * b / 2 + -Real.pi * a / 2 = Real.pi / 2 * (b - a) by ring]
            exact mul_nonneg (by positivity) (sub_nonneg.mpr hab)
          exact Real.one_le_exp (hpos _ _ hVle)
        calc Real.exp (-Real.pi * (affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => ((extractZ spec X i : ℤ) : ℝ)) +
                spec.g1R (fun q => ((extractX spec X q : ℤ) : ℝ)))) * ‖(sbExactProdZ spec e0 br u_l X : ℂ)‖
            ≤ Real.exp (-Real.pi * (affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => ((extractZ spec X i : ℤ) : ℝ)) +
                spec.g1R (fun q => ((extractX spec X q : ℤ) : ℝ)))) *
              (((2 : ℝ) ^ sbWeightBits spec) ^ spec.numConstraints *
                (Real.exp (Real.pi * (spec.numConstraints : ℝ) / 2) *
                  Real.exp (-Real.pi * DampedFilter.potential (sbCutoffAt spec) (sbEvalJ spec e0 br u_l X) / 2))) :=
              mul_le_mul_of_nonneg_left (hex_bd.trans (le_mul_of_one_le_right (by positivity) h1)) (Real.exp_pos _).le
          _ = (((2 : ℝ) ^ sbWeightBits spec) ^ spec.numConstraints *
                Real.exp (Real.pi * (spec.numConstraints : ℝ) / 2)) *
              Real.exp (-Real.pi * (affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => ((extractZ spec X i : ℤ) : ℝ)) +
                spec.g1R (fun q => ((extractX spec X q : ℤ) : ℝ)) +
                DampedFilter.potential (sbCutoffAt spec) (sbEvalJ spec e0 br u_l X) / 2)) := by
              have hmul4 : ∀ a b c d : ℝ, a * (b * (c * d)) = b * c * (a * d) := fun a b c d => by ring
              have hlin : ∀ a b c : ℝ,
                  -Real.pi * (a + b) + -Real.pi * c / 2 = -Real.pi * (a + b + c / 2) := fun a b c => by ring
              rw [hmul4, ← Real.exp_add, hlin]
      · push Not at hin; obtain ⟨j₀, hj₀⟩ := hin
        have hz : sbExactProdZ spec e0 br u_l X = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [if_neg (by omega)])
        rw [hz, Int.cast_zero, norm_zero, mul_zero]; positivity
    have hsum_eb : Summable fun p : (Fin spec.s → ℤ) × (Fin spec.m_x → ℤ) ×
        (Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ)) =>
        baseW p.1 p.2.1 * (sbExactProdZ spec e0 br u_l (eBlock p) : ℂ) := by
      have h1 := hsum_X.comp_injective eBlock.injective
      refine h1.congr fun ⟨z, x, vw⟩ => by simp [hX_z, hX_x]
    -- Swap `(z, (x, vw))` to `(x, (z, vw))`:
    let eSwap : (Fin spec.m_x → ℤ) × ((Fin spec.s → ℤ) ×
        (Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ))) ≃
        (Fin spec.s → ℤ) × (Fin spec.m_x → ℤ) ×
        (Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ)) :=
      { toFun := fun p => (p.2.1, p.1, p.2.2)
        invFun := fun p => (p.2.1, p.1, p.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hsum_sw : Summable fun p : (Fin spec.m_x → ℤ) × ((Fin spec.s → ℤ) ×
        (Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ))) =>
        baseW p.2.1 p.1 * (sbExactProdZ spec e0 br u_l (eBlock (p.2.1, p.1, p.2.2)) : ℂ) :=
      (hsum_eb.comp_injective eSwap.injective).congr fun _ => rfl
    rw [← eBlock.tsum_eq]
    have hts1 : (∑' p, baseW (extractZ spec (eBlock p)) (extractX spec (eBlock p)) *
        (sbExactProdZ spec e0 br u_l (eBlock p) : ℂ)) =
        ∑' p, baseW p.1 p.2.1 * (sbExactProdZ spec e0 br u_l (eBlock p) : ℂ) :=
      tsum_congr fun ⟨z, x, vw⟩ => by rw [hX_z, hX_x]
    rw [hts1, ← eSwap.tsum_eq]
    simp only [eSwap, Equiv.coe_fn_mk]
    rw [hsum_sw.tsum_prod]
    rw [tsum_eq_sum (s := ballX)]
    · refine Finset.sum_congr rfl fun x _ => ?_
      have hsum_zvw : Summable fun p : (Fin spec.s → ℤ) ×
          (Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ)) =>
          baseW p.1 x * (sbExactProdZ spec e0 br u_l (eBlock (p.1, x, p.2)) : ℂ) :=
        (hsum_sw.comp_injective (i := Prod.mk x) (fun _ _ h => (Prod.mk.inj h).2)).congr fun _ => rfl
      rw [hsum_zvw.tsum_prod]
      refine tsum_congr fun z => by dsimp only; rw [tsum_mul_left]
    · intro x hx_not
      have hall0 : (fun p : (Fin spec.s → ℤ) ×
          (Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ)) =>
          baseW p.1 x * (sbExactProdZ spec e0 br u_l (eBlock (p.1, x, p.2)) : ℂ)) = fun _ => 0 := by
        funext ⟨z, vw⟩
        have hgt : ¬ (sbEvalJ spec e0 br u_l (eBlock (z, x, vw))
            ⟨0, by unfold ShortBoxSpec.numConstraints; omega⟩ ≤
            sbCutoffAt spec ⟨0, by unfold ShortBoxSpec.numConstraints; omega⟩) := by
          rw [sbCutoffAt_zero]
          have hcast := sbEvalJ_cast_zero spec e0 br u_l (eBlock (z, x, vw))
          rw [hX_x] at hcast
          intro hle
          exact hx_not (hball_sub x (by omega))
        have hp0 : sbExactProdZ spec e0 br u_l (eBlock (z, x, vw)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ ⟨0, by unfold ShortBoxSpec.numConstraints; omega⟩)
            (by rw [if_neg hgt])
        simp [hp0]
      rw [hall0, tsum_zero]
  -- Now push the finite `(e0, br, u)` sums inside `∑ x ∈ ballX, ∑' z`,
  -- and apply `shortBox_pointwise_identity`!
  simp_rw [show ∀ e0 br u,
      (∑' X : Fin spec.totalDim → ℤ,
        ((Real.exp (-Real.pi * (affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => ((extractZ spec X i : ℤ) : ℝ)) +
            spec.g1R (fun q => ((extractX spec X q : ℤ) : ℝ)))) : ℝ) : ℂ) *
          ee (quadPhase spec.C_zx spec.b_zx spec.c_zx (concatZX (extractZ spec X) (extractX spec X))) *
          (sbExactProdZ spec e0 br (finZToList spec.m_x u) X : ℂ)) =
      ∑ x ∈ ballX, ∑' z : Fin spec.s → ℤ,
        baseW z x *
          (∑' vw : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ),
            (sbExactProdZ spec e0 br (finZToList spec.m_x u) (eBlock (z, x, vw)) : ℂ))
    from fun e0 br u => hpeel_branch e0 br u]
  -- First pull `∑ x ∈ ballX` out of `∑ e0, ∑ br, ∑ u`:
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap1 : (∑ e0 ∈ Finset.range Ne0, ∑ br ∈ allBranchDigits spec.depth spec.m_x,
      ∑ x ∈ ballX, ∑ u ∈ terminalPoints (Fin spec.m_x) (D : ℤ),
        (sbSignZ spec.m_x spec.depth e0 br : ℂ) *
          ∑' z : Fin spec.s → ℤ, baseW z x *
            ∑' vw : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ),
              (sbExactProdZ spec e0 br (finZToList spec.m_x u) (eBlock (z, x, vw)) : ℂ)) =
      ∑ x ∈ ballX, ∑ e0 ∈ Finset.range Ne0, ∑ br ∈ allBranchDigits spec.depth spec.m_x,
        ∑ u ∈ terminalPoints (Fin spec.m_x) (D : ℤ),
          (sbSignZ spec.m_x spec.depth e0 br : ℂ) *
            ∑' z : Fin spec.s → ℤ, baseW z x *
              ∑' vw : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ),
                (sbExactProdZ spec e0 br (finZToList spec.m_x u) (eBlock (z, x, vw)) : ℂ) := by
    have h1 : ∀ e0, (∑ br ∈ allBranchDigits spec.depth spec.m_x, ∑ x ∈ ballX,
        ∑ u ∈ terminalPoints (Fin spec.m_x) (D : ℤ),
          (sbSignZ spec.m_x spec.depth e0 br : ℂ) *
            ∑' z : Fin spec.s → ℤ, baseW z x *
              ∑' vw : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ),
                (sbExactProdZ spec e0 br (finZToList spec.m_x u) (eBlock (z, x, vw)) : ℂ)) =
        ∑ x ∈ ballX, ∑ br ∈ allBranchDigits spec.depth spec.m_x,
          ∑ u ∈ terminalPoints (Fin spec.m_x) (D : ℤ),
            (sbSignZ spec.m_x spec.depth e0 br : ℂ) *
              ∑' z : Fin spec.s → ℤ, baseW z x *
                ∑' vw : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ),
                  (sbExactProdZ spec e0 br (finZToList spec.m_x u) (eBlock (z, x, vw)) : ℂ) :=
      fun _ => Finset.sum_comm
    simp_rw [h1]; exact Finset.sum_comm
  -- Wait: commute `∑ u` and `∑ x` first!
  have hcomm_ux : (∑ br ∈ allBranchDigits spec.depth spec.m_x, ∑ e0 ∈ Finset.range Ne0,
      ∑ u ∈ terminalPoints (Fin spec.m_x) (D : ℤ), ∑ x ∈ ballX,
        (sbSignZ spec.m_x spec.depth e0 br : ℂ) *
          ∑' z : Fin spec.s → ℤ, baseW z x *
            ∑' vw : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ),
              (sbExactProdZ spec e0 br (finZToList spec.m_x u) (eBlock (z, x, vw)) : ℂ)) =
      ∑ x ∈ ballX, ∑ e0 ∈ Finset.range Ne0, ∑ br ∈ allBranchDigits spec.depth spec.m_x,
        ∑ u ∈ terminalPoints (Fin spec.m_x) (D : ℤ),
          (sbSignZ spec.m_x spec.depth e0 br : ℂ) *
            ∑' z : Fin spec.s → ℤ, baseW z x *
              ∑' vw : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ),
                (sbExactProdZ spec e0 br (finZToList spec.m_x u) (eBlock (z, x, vw)) : ℂ) := by
    rw [Finset.sum_comm]
    have hu1 : ∀ e0 br, (∑ u ∈ terminalPoints (Fin spec.m_x) (D : ℤ), ∑ x ∈ ballX,
        (sbSignZ spec.m_x spec.depth e0 br : ℂ) *
          ∑' z : Fin spec.s → ℤ, baseW z x *
            ∑' vw : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ),
              (sbExactProdZ spec e0 br (finZToList spec.m_x u) (eBlock (z, x, vw)) : ℂ)) =
        ∑ x ∈ ballX, ∑ u ∈ terminalPoints (Fin spec.m_x) (D : ℤ),
          (sbSignZ spec.m_x spec.depth e0 br : ℂ) *
            ∑' z : Fin spec.s → ℤ, baseW z x *
              ∑' vw : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ),
                (sbExactProdZ spec e0 br (finZToList spec.m_x u) (eBlock (z, x, vw)) : ℂ) :=
      fun _ _ => Finset.sum_comm
    simp_rw [hu1]
    exact hswap1
  rw [hcomm_ux]
  -- Summability in `z` for EVERY `x`, `e0`, `br`, `u` (since `sbExactProdZ` is independent of `z`):
  have hsum_z_all : ∀ (x : Fin spec.m_x → ℤ) e0 br u, Summable fun z : Fin spec.s → ℤ =>
      (sbSignZ spec.m_x spec.depth e0 br : ℂ) *
        (baseW z x *
          ∑' vw : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ),
            (sbExactProdZ spec e0 br (finZToList spec.m_x u) (eBlock (z, x, vw)) : ℂ)) := by
    intro x e0 br u
    have hind : ∀ z : Fin spec.s → ℤ,
        (∑' vw : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ),
          (sbExactProdZ spec e0 br (finZToList spec.m_x u) (eBlock (z, x, vw)) : ℂ)) =
        (∑' vw : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ),
          (sbExactProdZ spec e0 br (finZToList spec.m_x u) (eBlock (0, x, vw)) : ℂ)) := by
      intro z
      refine tsum_congr fun vw => ?_
      refine congrArg (Int.cast : ℤ → ℂ) ?_
      unfold sbExactProdZ
      refine Finset.prod_congr rfl fun j _ => ?_
      have hJeq : sbEvalJ spec e0 br (finZToList spec.m_x u) (eBlock (z, x, vw)) j =
          sbEvalJ spec e0 br (finZToList spec.m_x u) (eBlock (0, x, vw)) j := by
        have hy_ind : ∀ (t : ℕ) (ht : t ≤ spec.depth),
            evalY spec e0 br ht (eBlock (z, x, vw)) = evalY spec e0 br ht (eBlock (0, x, vw)) := by
          intro t ht; induction t with
          | zero =>
            funext q; simp only [evalY, yVar]
            change extractX spec (eBlock (z, x, vw)) q + _ = extractX spec (eBlock (0, x, vw)) q + _
            rw [hX_x, hX_x]
          | succ t iht =>
            funext q; simp only [evalY, yVar]
            split_ifs with h1
            · exact congrFun (iht (by omega)) q
            · change extractV spec (eBlock (z, x, vw)) t (by omega) q + 0 =
                  extractV spec (eBlock (0, x, vw)) t (by omega) q + 0
              rw [hX_v, hX_v]
        unfold sbEvalJ
        by_cases h0 : j.val = 0
        · rw [if_pos h0, if_pos h0]; simp only [hX_x]
        · rw [if_neg h0, if_neg h0]
          by_cases hl : j.val = 2 * spec.depth + 1
          · rw [if_pos hl, if_pos hl, hy_ind spec.depth le_rfl]
          · rw [if_neg hl, if_neg hl]
            dsimp only
            by_cases ht : (j.val - 1) / 2 < spec.depth
            · rw [dif_pos ht, dif_pos ht]
              split_ifs
              · simp only [hy_ind _ ht.le, hX_v, hX_w]
              · simp only [hy_ind _ ht.le]
            · rw [dif_neg ht, dif_neg ht]
      rw [hJeq]
    simp_rw [hind]
    set C_const := (sbSignZ spec.m_x spec.depth e0 br : ℂ) *
        ∑' vw : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ),
          (sbExactProdZ spec e0 br (finZToList spec.m_x u) (eBlock (0, x, vw)) : ℂ)
    have hbase_sum : Summable fun z : Fin spec.s → ℤ => baseW z x := by
      refine Summable.of_norm_bounded (hv.G₀_summable.mul_right (Real.exp (-Real.pi * spec.g1R (fun q => (x q : ℝ))))) fun z => ?_
      unfold baseW
      rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        mul_add, Real.exp_add]
    exact (hbase_sum.mul_left C_const).congr fun z => by dsimp only [C_const]; ring
  have hpull_x : ∀ x : Fin spec.m_x → ℤ,
      (∑ e0 ∈ Finset.range Ne0, ∑ br ∈ allBranchDigits spec.depth spec.m_x,
        ∑ u ∈ terminalPoints (Fin spec.m_x) (D : ℤ),
          (sbSignZ spec.m_x spec.depth e0 br : ℂ) *
            ∑' z : Fin spec.s → ℤ, baseW z x *
              ∑' vw : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ),
                (sbExactProdZ spec e0 br (finZToList spec.m_x u) (eBlock (z, x, vw)) : ℂ)) =
      ∑' z : Fin spec.s → ℤ,
        baseW z x *
        (∑ e0 ∈ Finset.range Ne0, ∑ br ∈ allBranchDigits spec.depth spec.m_x,
          ∑ u ∈ terminalPoints (Fin spec.m_x) (D : ℤ),
            (sbSignZ spec.m_x spec.depth e0 br : ℂ) *
              ∑' vw : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ),
                (sbExactProdZ spec e0 br (finZToList spec.m_x u) (eBlock (z, x, vw)) : ℂ)) := by
    intro x
    have hpush : (∑ e0 ∈ Finset.range Ne0, ∑ br ∈ allBranchDigits spec.depth spec.m_x,
        ∑ u ∈ terminalPoints (Fin spec.m_x) (D : ℤ),
          (sbSignZ spec.m_x spec.depth e0 br : ℂ) *
            ∑' z : Fin spec.s → ℤ, baseW z x *
              ∑' vw : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ),
                (sbExactProdZ spec e0 br (finZToList spec.m_x u) (eBlock (z, x, vw)) : ℂ)) =
        ∑ e0 ∈ Finset.range Ne0, ∑ br ∈ allBranchDigits spec.depth spec.m_x,
          ∑ u ∈ terminalPoints (Fin spec.m_x) (D : ℤ),
            ∑' z : Fin spec.s → ℤ, (sbSignZ spec.m_x spec.depth e0 br : ℂ) *
              (baseW z x *
                ∑' vw : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ),
                  (sbExactProdZ spec e0 br (finZToList spec.m_x u) (eBlock (z, x, vw)) : ℂ)) :=
      Finset.sum_congr rfl fun e0 _ => Finset.sum_congr rfl fun br _ =>
        Finset.sum_congr rfl fun u _ => tsum_mul_left.symm
    rw [hpush]
    have hstep3 : ∀ e0 br, (∑ u ∈ terminalPoints (Fin spec.m_x) (D : ℤ),
        ∑' z : Fin spec.s → ℤ, (sbSignZ spec.m_x spec.depth e0 br : ℂ) *
          (baseW z x *
            ∑' vw : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ),
              (sbExactProdZ spec e0 br (finZToList spec.m_x u) (eBlock (z, x, vw)) : ℂ))) =
        ∑' z : Fin spec.s → ℤ, ∑ u ∈ terminalPoints (Fin spec.m_x) (D : ℤ),
          (sbSignZ spec.m_x spec.depth e0 br : ℂ) *
            (baseW z x *
              ∑' vw : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ),
                (sbExactProdZ spec e0 br (finZToList spec.m_x u) (eBlock (z, x, vw)) : ℂ)) :=
      fun e0 br => (Summable.tsum_finsetSum fun u _ => hsum_z_all x e0 br u).symm
    simp_rw [hstep3]
    have hstep2 : ∀ e0, (∑ br ∈ allBranchDigits spec.depth spec.m_x,
        ∑' z : Fin spec.s → ℤ, ∑ u ∈ terminalPoints (Fin spec.m_x) (D : ℤ),
          (sbSignZ spec.m_x spec.depth e0 br : ℂ) *
            (baseW z x *
              ∑' vw : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ),
                (sbExactProdZ spec e0 br (finZToList spec.m_x u) (eBlock (z, x, vw)) : ℂ))) =
        ∑' z : Fin spec.s → ℤ, ∑ br ∈ allBranchDigits spec.depth spec.m_x,
          ∑ u ∈ terminalPoints (Fin spec.m_x) (D : ℤ),
            (sbSignZ spec.m_x spec.depth e0 br : ℂ) *
              (baseW z x *
                ∑' vw : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ),
                  (sbExactProdZ spec e0 br (finZToList spec.m_x u) (eBlock (z, x, vw)) : ℂ)) :=
      fun e0 => (Summable.tsum_finsetSum fun br _ =>
        summable_sum fun u _ => hsum_z_all x e0 br u).symm
    simp_rw [hstep2]
    rw [← Summable.tsum_finsetSum (fun e0 _ =>
      summable_sum fun br _ => summable_sum fun u _ => hsum_z_all x e0 br u)]
    refine tsum_congr fun z => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e0 _ => Finset.sum_congr rfl fun br _ =>
      Finset.sum_congr rfl fun u _ => by rw [mul_left_comm]
  -- Now for each fixed `x ∈ ballX`, apply `hpull_x` and `shortBox_pointwise_identity`!
  unfold shortBoxExactSum
  rw [Finset.mul_sum]
  rw [← Finset.sum_subset hbox_sub]
  · refine Finset.sum_congr rfl fun x hx => ?_
    have hx_box : ∀ q : Fin spec.m_x, spec.lo q ≤ x q ∧ x q < spec.hi q := by
      simpa [Fintype.mem_piFinset, Finset.mem_Ico] using hx
    rw [hpull_x x, ← tsum_mul_left]
    refine tsum_congr fun z => ?_
    have hpt := shortBox_pointwise_identity hv z x
    rw [if_pos hx_box, mul_one] at hpt
    change (∑ e0 ∈ Finset.range Ne0, ∑ br ∈ allBranchDigits spec.depth spec.m_x,
      ∑ u ∈ terminalPoints (Fin spec.m_x) (D : ℤ),
        (sbSignZ spec.m_x spec.depth e0 br : ℂ) *
          ∑' vw : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ),
            (sbExactProdZ spec e0 br (finZToList spec.m_x u) (eBlock (z, x, vw)) : ℂ)) = _ at hpt
    change baseW z x * _ = (sbDenProd spec : ℂ) * baseW z x
    rw [hpt, mul_comm]
    push_cast
    rfl
  · -- For `x ∈ ballX \ box`, `shortBox_pointwise_identity` gives `0`!
    intro x _ hx_not
    have hnot_box : ¬ (∀ q : Fin spec.m_x, spec.lo q ≤ x q ∧ x q < spec.hi q) := by
      simpa [Fintype.mem_piFinset, Finset.mem_Ico] using hx_not
    rw [hpull_x x]
    have hall0 : (fun z : Fin spec.s → ℤ =>
        baseW z x *
        (∑ e0 ∈ Finset.range Ne0, ∑ br ∈ allBranchDigits spec.depth spec.m_x,
          ∑ u ∈ terminalPoints (Fin spec.m_x) (D : ℤ),
            (sbSignZ spec.m_x spec.depth e0 br : ℂ) *
              ∑' vw : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ),
                (sbExactProdZ spec e0 br (finZToList spec.m_x u) (eBlock (z, x, vw)) : ℂ))) = fun _ => 0 := by
      funext z
      have hpt := shortBox_pointwise_identity hv z x
      rw [if_neg hnot_box, mul_zero] at hpt
      change (∑ e0 ∈ Finset.range Ne0, ∑ br ∈ allBranchDigits spec.depth spec.m_x,
        ∑ u ∈ terminalPoints (Fin spec.m_x) (D : ℤ),
          (sbSignZ spec.m_x spec.depth e0 br : ℂ) *
            ∑' vw : Fin spec.depth → (Fin spec.m_x → ℤ) × (Fin spec.m_x → ℤ),
              (sbExactProdZ spec e0 br (finZToList spec.m_x u) (eBlock (z, x, vw)) : ℂ)) = 0 at hpt
      rw [hpt, mul_zero]
    rw [hall0, tsum_zero]

private lemma sb_inv_two_pow_sum_le (M : ℕ) :
    1 / (2 : ℝ) ^ (M + 3) +
      (1 / (2 : ℝ) ^ (M + 8) + 1 / (2 : ℝ) ^ (M + 5) + 1 / (2 : ℝ) ^ (M + 4)) ≤
      1 / (2 : ℝ) ^ M := by
  rw [pow_add (2 : ℝ) M 3, pow_add (2 : ℝ) M 8, pow_add (2 : ℝ) M 5, pow_add (2 : ℝ) M 4]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  field_simp [hpos.ne']; norm_num

private theorem sum_range_odometer_bij {n : ℕ} {m : List ℕ} {p : Fin n → ℕ}
    (hlen : m.length = n) (hpos : ∀ r ∈ m, 0 < r)
    (hget : ∀ j : Fin n, m.getD j.val 1 = p j)
    (hdec_lt : ∀ idx (j : Fin n), (odometerDecode m idx).getD j.val 0 < p j)
    (g : (∀ j : Fin n, Fin (p j)) → ℂ) :
    (∑ frIdx ∈ Finset.range m.prod,
      g (fun j => ⟨(odometerDecode m frIdx).getD j.val 0, hdec_lt frIdx j⟩)) =
    ∑ b : (∀ j : Fin n, Fin (p j)), g b := by
  let toB (frIdx : ℕ) : ∀ j : Fin n, Fin (p j) :=
    fun j => ⟨(odometerDecode m frIdx).getD j.val 0, hdec_lt frIdx j⟩
  refine Finset.sum_bij (fun frIdx _ => toB frIdx) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb hEq
    have ha' : a < m.prod := Finset.mem_range.mp ha
    have hb' : b < m.prod := Finset.mem_range.mp hb
    have hlist : odometerDecode m a = odometerDecode m b := by
      refine List.ext_getElem (by rw [odometerDecode_length, odometerDecode_length]) fun i h1 h2 => ?_
      have hi : i < n := by rw [odometerDecode_length, hlen] at h1; exact h1
      rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2]
      have hval := congrArg Fin.val (congrFun hEq ⟨i, hi⟩)
      dsimp only [toB] at hval
      exact hval
    rw [← odometerEncode_decode hpos ha', ← odometerEncode_decode hpos hb', hlist]
  · intro b _
    let bl : List ℕ := List.ofFn fun j : Fin n => (b j).val
    have hbl_len : bl.length = m.length := by simp [bl, hlen]
    have hbl_lt : ∀ i : Fin m.length, bl.getD i.val 0 < m[i.val] := by
      intro i
      have hi : i.val < n := hlen ▸ i.isLt
      have hbl_i : i.val < bl.length := by rw [hbl_len]; exact i.isLt
      rw [List.getD_eq_getElem _ _ hbl_i]
      have hbl_get : bl[i.val]'hbl_i = (b ⟨i.val, hi⟩).val := by simp [bl]
      rw [hbl_get]
      have hmi : m[i.val]'i.isLt = p ⟨i.val, hi⟩ := by
        rw [← List.getD_eq_getElem _ 1 i.isLt]
        exact hget ⟨i.val, hi⟩
      rw [hmi]
      exact (b ⟨i.val, hi⟩).isLt
    obtain ⟨hdec_bl, hlt_bl⟩ := odometerDecode_encode hbl_len hbl_lt
    refine ⟨odometerEncode m bl, Finset.mem_range.mpr hlt_bl, ?_⟩
    funext j
    apply Fin.ext
    dsimp only [toB]
    rw [hdec_bl, List.getD_eq_getElem _ _ (by simp [bl, j.isLt])]
    simp [bl]

private theorem sbExactLeaf_eq (spec : ShortBoxSpec) (e0 : ℕ) (br u_l fr : List ℕ)
    (hfr : ∀ j : Fin spec.numConstraints,
      fr.getD j.val 0 < DampedFilter.period spec.numConstraints (sbCutoffAt spec) j) :
    sbExactLeaf spec e0 br u_l fr hfr =
      (sbSignZ spec.m_x spec.depth e0 br : ℂ) *
      (DampedFilter.prodCoeff (sbPf spec : ℝ) (sbCutoffAt spec)
        (fun j v => (((sbWeightTables spec).getD j.val []).getD v 0 : ℝ))
        (fun j => ⟨fr.getD j.val 0, hfr j⟩) *
      ∑' X : Fin spec.totalDim → ℤ,
        ((Real.exp (-Real.pi * (affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => ((extractZ spec X i : ℤ) : ℝ)) +
            spec.g1R (fun q => ((extractX spec X q : ℤ) : ℝ)) +
            (sbPf spec : ℝ) * DampedFilter.potential (sbCutoffAt spec) (sbEvalJ spec e0 br u_l X))) : ℝ) : ℂ) *
          ee (quadPhase spec.C_zx spec.b_zx spec.c_zx (concatZX (extractZ spec X) (extractX spec X)) +
            ∑ j : Fin spec.numConstraints, (((⟨fr.getD j.val 0, hfr j⟩ :
              Fin (DampedFilter.period spec.numConstraints (sbCutoffAt spec) j)).val : ℕ) : ℝ) *
              (sbEvalJ spec e0 br u_l X j : ℝ) /
              ((DampedFilter.period spec.numConstraints (sbCutoffAt spec) j : ℕ) : ℝ))) := by
  unfold sbExactLeaf
  rw [mul_assoc]
  refine congrArg _ (congrArg _ (tsum_congr fun X => ?_))
  rw [sbQuad_evalR_eq, sbPhase_eval_eq]
  have hpot : (∑ j : Fin spec.numConstraints,
      sbConstraintEvalR spec e0 br u_l j (fun i => (X i : ℝ)) / ((sbCutoffAt spec j + 1 : ℕ) : ℝ)) =
      DampedFilter.potential (sbCutoffAt spec) (sbEvalJ spec e0 br u_l X) := by
    unfold DampedFilter.potential
    exact Finset.sum_congr rfl fun j _ => by rw [sbConstraintEvalR_int]
  rw [hpot]
  rfl

set_option maxHeartbeats 600000 in
private theorem sbExactLeaf_sum_freq {spec : ShortBoxSpec} (hv : spec.Valid)
    (e0 : ℕ) (br u_l : List ℕ)
    (hfr_dec_lt : ∀ idx (j : Fin spec.numConstraints),
      (odometerDecode (sbPeriodsList spec) idx).getD j.val 0 <
        DampedFilter.period spec.numConstraints (sbCutoffAt spec) j) :
    (∑ frIdx ∈ Finset.range (sbPeriodsList spec).prod,
      sbExactLeaf spec e0 br u_l (odometerDecode (sbPeriodsList spec) frIdx) (hfr_dec_lt frIdx)) =
      (sbSignZ spec.m_x spec.depth e0 br : ℂ) *
        ∑' X : Fin spec.totalDim → ℤ,
          ((Real.exp (-Real.pi * (affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => ((extractZ spec X i : ℤ) : ℝ)) +
              spec.g1R (fun q => ((extractX spec X q : ℤ) : ℝ)))) : ℝ) : ℂ) *
            ee (quadPhase spec.C_zx spec.b_zx spec.c_zx (concatZX (extractZ spec X) (extractX spec X))) *
            (DampedFilter.dampedProd (sbPf spec : ℝ) (sbCutoffAt spec)
              (fun j v => (((sbWeightTables spec).getD j.val []).getD v 0 : ℝ))
              (sbEvalJ spec e0 br u_l X) : ℂ) := by
  let termOfB (b : ∀ j : Fin spec.numConstraints,
      Fin (DampedFilter.period spec.numConstraints (sbCutoffAt spec) j)) : ℂ :=
    DampedFilter.prodCoeff (sbPf spec : ℝ) (sbCutoffAt spec)
      (fun j v => (((sbWeightTables spec).getD j.val []).getD v 0 : ℝ)) b *
    ∑' X : Fin spec.totalDim → ℤ,
      ((Real.exp (-Real.pi * (affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => ((extractZ spec X i : ℤ) : ℝ)) +
          spec.g1R (fun q => ((extractX spec X q : ℤ) : ℝ)) +
          (sbPf spec : ℝ) * DampedFilter.potential (sbCutoffAt spec) (sbEvalJ spec e0 br u_l X))) : ℝ) : ℂ) *
        ee (quadPhase spec.C_zx spec.b_zx spec.c_zx (concatZX (extractZ spec X) (extractX spec X)) +
          ∑ j : Fin spec.numConstraints, ((b j).val : ℝ) * (sbEvalJ spec e0 br u_l X j : ℝ) /
            ((DampedFilter.period spec.numConstraints (sbCutoffAt spec) j : ℕ) : ℝ))
  have hsum_b : (∑ frIdx ∈ Finset.range (sbPeriodsList spec).prod,
      sbExactLeaf spec e0 br u_l (odometerDecode (sbPeriodsList spec) frIdx) (hfr_dec_lt frIdx)) =
      (sbSignZ spec.m_x spec.depth e0 br : ℂ) *
      ∑ b : (∀ j : Fin spec.numConstraints,
          Fin (DampedFilter.period spec.numConstraints (sbCutoffAt spec) j)), termOfB b := by
    rw [Finset.mul_sum]
    rw [← sum_range_odometer_bij (sbPeriodsList_length spec) (sbPeriodsList_pos spec)
      (sbPeriodsList_getD spec) hfr_dec_lt (fun b => (sbSignZ spec.m_x spec.depth e0 br : ℂ) * termOfB b)]
    exact Finset.sum_congr rfl fun frIdx _ =>
      sbExactLeaf_eq spec e0 br u_l (odometerDecode (sbPeriodsList spec) frIdx) (hfr_dec_lt frIdx)
  rw [hsum_b]
  refine congrArg ((sbSignZ spec.m_x spec.depth e0 br : ℂ) * ·) ?_
  dsimp only [termOfB]
  obtain ⟨hsum_m, _⟩ := sbMass_le hv e0 br u_l
  have hPf1 : 1 ≤ sbPf spec := by unfold sbPf; omega
  have hterm_sum : ∀ b : (∀ j : Fin spec.numConstraints,
      Fin (DampedFilter.period spec.numConstraints (sbCutoffAt spec) j)),
      Summable fun X : Fin spec.totalDim → ℤ =>
        DampedFilter.prodCoeff (sbPf spec : ℝ) (sbCutoffAt spec)
          (fun j v => (((sbWeightTables spec).getD j.val []).getD v 0 : ℝ)) b *
        (((Real.exp (-Real.pi * (affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => ((extractZ spec X i : ℤ) : ℝ)) +
            spec.g1R (fun q => ((extractX spec X q : ℤ) : ℝ)) +
            (sbPf spec : ℝ) * DampedFilter.potential (sbCutoffAt spec) (sbEvalJ spec e0 br u_l X))) : ℝ) : ℂ) *
          ee (quadPhase spec.C_zx spec.b_zx spec.c_zx (concatZX (extractZ spec X) (extractX spec X)) +
            ∑ j : Fin spec.numConstraints, ((b j).val : ℝ) * (sbEvalJ spec e0 br u_l X j : ℝ) /
              ((DampedFilter.period spec.numConstraints (sbCutoffAt spec) j : ℕ) : ℝ))) := fun b => by
    refine Summable.of_norm_bounded (hsum_m.mul_left ‖DampedFilter.prodCoeff (sbPf spec : ℝ) (sbCutoffAt spec)
      (fun j v => (((sbWeightTables spec).getD j.val []).getD v 0 : ℝ)) b‖) fun X => ?_
    rw [norm_mul, norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    set pot := DampedFilter.potential (sbCutoffAt spec) (sbEvalJ spec e0 br u_l X)
    have hpot_nn : 0 ≤ pot := DampedFilter.potential_nonneg (sbCutoffAt spec) (sbEvalJ spec e0 br u_l X)
    have hPfr : (1 : ℝ) ≤ (sbPf spec : ℝ) := by exact_mod_cast hPf1
    have hhalf : (1 / 2 : ℝ) ≤ (sbPf spec : ℝ) := by linarith
    have hpot_le : pot / 2 ≤ (sbPf spec : ℝ) * pot := by
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right (by norm_num at hhalf ⊢; exact hhalf) hpot_nn
    exact mul_le_mul_of_nonpos_left (add_le_add le_rfl hpot_le) (neg_nonpos.mpr Real.pi_pos.le)
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun b _ => hterm_sum b)]
  refine tsum_congr fun X => ?_
  rw [DampedFilter.dampedProd_eq_fourier (by unfold ShortBoxSpec.numConstraints; omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [ee_add, mul_add (-Real.pi), Real.exp_add, Complex.ofReal_mul]
  rw [show -Real.pi * ((sbPf spec : ℝ) * DampedFilter.potential (sbCutoffAt spec) (sbEvalJ spec e0 br u_l X)) =
      -Real.pi * (sbPf spec : ℝ) * DampedFilter.potential (sbCutoffAt spec) (sbEvalJ spec e0 br u_l X) from
    (mul_assoc (-Real.pi) (sbPf spec : ℝ) _).symm]
  have hmul5 : ∀ x1 x2 x3 x4 x5 : ℂ, x1 * (x2 * x3 * (x4 * x5)) = x2 * x4 * (x1 * x3 * x5) :=
    fun x1 x2 x3 x4 x5 => by ring
  exact hmul5 _ _ _ _ _

set_option maxHeartbeats 600000 in
private theorem sbCursor_reindex {spec : ShortBoxSpec} (hv : spec.Valid)
    (hfr_dec_lt : ∀ idx (j : Fin spec.numConstraints),
      (odometerDecode (sbPeriodsList spec) idx).getD j.val 0 <
        DampedFilter.period spec.numConstraints (sbCutoffAt spec) j) :
    let N := sbTotalSteps spec
    let Nf := (sbPeriodsList spec).prod
    let D := spec.m_x * spec.finalW ^ 2
    let Ne0 := 2 ^ spec.m_x
    (∑ k ∈ Finset.range N,
      let p := sbDecodeStep spec k
      sbExactLeaf spec p.1 p.2.1 p.2.2.1 p.2.2.2 (hfr_dec_lt (k % Nf))) =
      ∑ e0 ∈ Finset.range Ne0,
        ∑ br ∈ allBranchDigits spec.depth spec.m_x,
          ∑ u ∈ terminalPoints (Fin spec.m_x) (D : ℤ),
            (sbSignZ spec.m_x spec.depth e0 br : ℂ) *
              ∑' X : Fin spec.totalDim → ℤ,
                ((Real.exp (-Real.pi * (affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => ((extractZ spec X i : ℤ) : ℝ)) +
                    spec.g1R (fun q => ((extractX spec X q : ℤ) : ℝ)))) : ℝ) : ℂ) *
                  ee (quadPhase spec.C_zx spec.b_zx spec.c_zx (concatZX (extractZ spec X) (extractX spec X))) *
                  (DampedFilter.dampedProd (sbPf spec : ℝ) (sbCutoffAt spec)
                    (fun j v => (((sbWeightTables spec).getD j.val []).getD v 0 : ℝ))
                    (sbEvalJ spec e0 br (finZToList spec.m_x u) X) : ℂ) := by
  intro N Nf D Ne0
  let Nu := (terminalPoints (Fin spec.m_x) (D : ℤ)).card
  let Nbr := 3 ^ (spec.depth * spec.m_x)
  have hNf_pos : 0 < Nf := sbPeriodsList_prod_pos spec
  have h0_mem : (fun _ : Fin spec.m_x => (0 : ℤ)) ∈ terminalPoints (Fin spec.m_x) (D : ℤ) :=
    mem_terminal.mpr ⟨fun _ => le_rfl, by simp⟩
  have hNu_pos : 0 < Nu := Finset.card_pos.mpr ⟨_, h0_mem⟩
  have hNbr_pos : 0 < Nbr := pow_pos (by decide) _
  have hposBr : ∀ r ∈ List.replicate (spec.depth * spec.m_x) 3, 0 < r := fun r hr => by
    rw [(List.mem_replicate.mp hr).2]; decide
  have hprodBr : (List.replicate (spec.depth * spec.m_x) 3).prod = Nbr := by simp [Nbr]
  have hterm_bij := termVecIter_bijection spec.m_x D
  let exLeafAt (k : ℕ) : ℂ :=
    let p := sbDecodeStep spec k
    sbExactLeaf spec p.1 p.2.1 p.2.2.1 p.2.2.2 (hfr_dec_lt (k % Nf))
  have hsplit_mul : ∀ (a b : ℕ) (f : ℕ → ℂ),
      ∑ k ∈ Finset.range (a * b), f k =
      ∑ q ∈ Finset.range a, ∑ r ∈ Finset.range b, f (q * b + r) := fun a b f => by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
  change ∑ k ∈ Finset.range (((Ne0 * Nbr) * Nu) * Nf), exLeafAt k = _
  rw [hsplit_mul, hsplit_mul, hsplit_mul]
  refine Finset.sum_congr rfl fun e0 he0 => ?_
  have hbr_sum : ∀ g : List ℕ → ℂ,
      (∑ brIdx ∈ Finset.range Nbr, g (odometerDecode (List.replicate (spec.depth * spec.m_x) 3) brIdx)) =
      ∑ br ∈ allBranchDigits spec.depth spec.m_x, g br := fun g => by
    unfold allBranchDigits
    rw [Finset.sum_image]
    intro a ha b hb hEq
    have ha' : a < (List.replicate (spec.depth * spec.m_x) 3).prod := by rw [hprodBr]; exact Finset.mem_range.mp ha
    have hb' : b < (List.replicate (spec.depth * spec.m_x) 3).prod := by rw [hprodBr]; exact Finset.mem_range.mp hb
    have h1 := odometerEncode_decode hposBr ha'
    have h2 := odometerEncode_decode hposBr hb'
    rw [← h1, ← h2, hEq]
  rw [← hbr_sum]
  refine Finset.sum_congr rfl fun brIdx hbrIdx => ?_
  let br := odometerDecode (List.replicate (spec.depth * spec.m_x) 3) brIdx
  have hu_sum : ∀ g : List ℕ → ℂ,
      (∑ uIdx ∈ Finset.range Nu, g (termVecIter spec.m_x D (List.replicate spec.m_x 0) uIdx)) =
      ∑ u ∈ terminalPoints (Fin spec.m_x) (D : ℤ), g (finZToList spec.m_x u) := fun g => by
    refine Finset.sum_bij (fun uIdx _ => listToFinZ spec.m_x (termVecIter spec.m_x D (List.replicate spec.m_x 0) uIdx))
      (fun uIdx hu => by
        rw [← hterm_bij.2.2.2.2.2]
        exact Finset.mem_image.mpr ⟨uIdx, hu, rfl⟩)
      (fun a ha b hb hEq => hterm_bij.2.2.2.2.1 a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) hEq)
      (fun u hu => by
        rw [← hterm_bij.2.2.2.2.2] at hu
        obtain ⟨uIdx, huIdx, hEq⟩ := Finset.mem_image.mp hu
        exact ⟨uIdx, huIdx, hEq⟩)
      (fun uIdx hu => ?_)
    have hlen_u : (termVecIter spec.m_x D (List.replicate spec.m_x 0) uIdx).length = spec.m_x :=
      (hterm_bij.2.2.2.1 uIdx (Finset.mem_range.mp hu)).1
    congr 1
    refine List.ext_getElem (by simp [finZToList, hlen_u]) fun i h1 h2 => ?_
    rw [← List.getD_eq_getElem _ 0 h1]
    simp [finZToList, listToFinZ]
  rw [← hu_sum (fun u_l =>
    (sbSignZ spec.m_x spec.depth e0 br : ℂ) *
      ∑' X : Fin spec.totalDim → ℤ,
        ((Real.exp (-Real.pi * (affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => ((extractZ spec X i : ℤ) : ℝ)) +
            spec.g1R (fun q => ((extractX spec X q : ℤ) : ℝ)))) : ℝ) : ℂ) *
          ee (quadPhase spec.C_zx spec.b_zx spec.c_zx (concatZX (extractZ spec X) (extractX spec X))) *
          (DampedFilter.dampedProd (sbPf spec : ℝ) (sbCutoffAt spec)
            (fun j v => (((sbWeightTables spec).getD j.val []).getD v 0 : ℝ))
            (sbEvalJ spec e0 br u_l X) : ℂ))]
  refine Finset.sum_congr rfl fun uIdx huIdx => ?_
  let u_l := termVecIter spec.m_x D (List.replicate spec.m_x 0) uIdx
  have hbrIdx_lt : brIdx < Nbr := Finset.mem_range.mp hbrIdx
  have huIdx_lt : uIdx < Nu := Finset.mem_range.mp huIdx
  have hdec_eq : ∀ frIdx ∈ Finset.range Nf,
      exLeafAt (((e0 * Nbr + brIdx) * Nu + uIdx) * Nf + frIdx) =
      sbExactLeaf spec e0 br u_l (odometerDecode (sbPeriodsList spec) frIdx) (hfr_dec_lt frIdx) := by
    intro frIdx hfrIdx
    have hfrIdx_lt : frIdx < Nf := Finset.mem_range.mp hfrIdx
    let k := ((e0 * Nbr + brIdx) * Nu + uIdx) * Nf + frIdx
    have hm1 : k % Nf = frIdx := by
      have hk : k = frIdx + Nf * ((e0 * Nbr + brIdx) * Nu + uIdx) := by dsimp [k]; ring
      rw [hk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hfrIdx_lt]
    have hd1 : k / Nf = (e0 * Nbr + brIdx) * Nu + uIdx := by
      have hk : k = frIdx + Nf * ((e0 * Nbr + brIdx) * Nu + uIdx) := by dsimp [k]; ring
      rw [hk, Nat.add_mul_div_left _ _ hNf_pos, Nat.div_eq_of_lt hfrIdx_lt, zero_add]
    have hm2 : ((e0 * Nbr + brIdx) * Nu + uIdx) % Nu = uIdx := by
      have h2 : (e0 * Nbr + brIdx) * Nu + uIdx = uIdx + Nu * (e0 * Nbr + brIdx) := by ring
      rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt huIdx_lt]
    have hd2 : ((e0 * Nbr + brIdx) * Nu + uIdx) / Nu = e0 * Nbr + brIdx := by
      have h2 : (e0 * Nbr + brIdx) * Nu + uIdx = uIdx + Nu * (e0 * Nbr + brIdx) := by ring
      rw [h2, Nat.add_mul_div_left _ _ hNu_pos, Nat.div_eq_of_lt huIdx_lt, zero_add]
    have hm3 : (e0 * Nbr + brIdx) % Nbr = brIdx := by
      have h3 : e0 * Nbr + brIdx = brIdx + Nbr * e0 := by ring
      rw [h3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbrIdx_lt]
    have hd3 : (e0 * Nbr + brIdx) / Nbr = e0 := by
      have h3 : e0 * Nbr + brIdx = brIdx + Nbr * e0 := by ring
      rw [h3, Nat.add_mul_div_left _ _ hNbr_pos, Nat.div_eq_of_lt hbrIdx_lt, zero_add]
    change exLeafAt k = _
    dsimp only [exLeafAt, sbDecodeStep]
    rw [hm1, hd1, hm2, hd2, hm3, hd3]
  rw [Finset.sum_congr rfl hdec_eq]
  exact sbExactLeaf_sum_freq hv e0 br u_l hfr_dec_lt

set_option maxHeartbeats 1200000 in
/-- **Main Accuracy Theorem (`sbCursor_correct`):**
After `sbTotalSteps spec` ticks of `sbCursorStep`, `sbCursorResult spec finalCur`
approximates `shortBoxExactSum spec` to complex absolute error `≤ 1 / 2 ^ spec.M_sb`! -/
theorem sbCursor_correct {spec : ShortBoxSpec} (hv : spec.Valid) :
    let finalCur := (sbCursorRun spec (sbTotalSteps spec)).2
    ‖toComplex (sbCursorResult spec finalCur) - shortBoxExactSum spec‖ ≤
      1 / (2 : ℝ) ^ spec.M_sb := by
  intro finalCur
  set N := sbTotalSteps spec
  set Nf := (sbPeriodsList spec).prod
  set D := spec.m_x * spec.finalW ^ 2
  set Nu := (terminalPoints (Fin spec.m_x) (D : ℤ)).card
  set Ne0 := 2 ^ spec.m_x
  have hposF := sbPeriodsList_pos spec
  -- Step 1: Accumulation rounding error from `sbCursorRun_spec`:
  have hrun := sbCursorRun_spec spec N le_rfl
  have hacc_err : ‖toComplex finalCur.acc - ∑ k ∈ Finset.range N, toComplex (sbLeafAt spec k)‖ ≤
      (N : ℝ) / (2 : ℝ) ^ sbAccPrec spec := hrun.2.2.2.2.2
  have hfr_dec_lt : ∀ idx (j : Fin spec.numConstraints),
      (odometerDecode (sbPeriodsList spec) idx).getD j.val 0 <
        DampedFilter.period spec.numConstraints (sbCutoffAt spec) j := fun idx j => by
    have h1 := odometerDecode_lt hposF idx ⟨j.val, by rw [sbPeriodsList_length]; exact j.isLt⟩
    have hget : (sbPeriodsList spec)[j.val]'(by rw [sbPeriodsList_length]; exact j.isLt) =
        DampedFilter.period spec.numConstraints (sbCutoffAt spec) j := by
      rw [← List.getD_eq_getElem _ 1, sbPeriodsList_getD]
    rwa [hget] at h1
  -- Step 2: Leaf approximation error over all `N` steps:
  let exLeafAt (k : ℕ) : ℂ :=
    let p := sbDecodeStep spec k
    sbExactLeaf spec p.1 p.2.1 p.2.2.1 p.2.2.2 (hfr_dec_lt (k % Nf))
  have hleaf_sum_err :
      ‖(∑ k ∈ Finset.range N, toComplex (sbLeafAt spec k)) - ∑ k ∈ Finset.range N, exLeafAt k‖ ≤
        (N : ℝ) / (2 : ℝ) ^ (spec.M_sb + sbLogTotalSteps spec + 5) := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range N, ‖toComplex (sbLeafAt spec k) - exLeafAt k‖
        ≤ ∑ _k ∈ Finset.range N, (1 / (2 : ℝ) ^ (spec.M_sb + sbLogTotalSteps spec + 5)) :=
          Finset.sum_le_sum fun k _ => by
            dsimp only [sbLeafAt, exLeafAt]
            exact sbEvalLeaf_error hv (sbDecodeStep spec k).1 (sbDecodeStep spec k).2.1
              (sbDecodeStep spec k).2.2.1 (sbDecodeStep spec k).2.2.2 (hfr_dec_lt (k % Nf))
      _ = (N : ℝ) / (2 : ℝ) ^ (spec.M_sb + sbLogTotalSteps spec + 5) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]
  -- Step 3: Re-index `∑ k < N, exLeafAt k` via `sbCursor_reindex`!
  have hreindex := sbCursor_reindex hv hfr_dec_lt
  -- Step 4: Aliasing error between damped sum and exact-indicator sum:
  let exactBranchSum : ℂ :=
    ∑ e0 ∈ Finset.range Ne0,
      ∑ br ∈ allBranchDigits spec.depth spec.m_x,
        ∑ u ∈ terminalPoints (Fin spec.m_x) (D : ℤ),
          (sbSignZ spec.m_x spec.depth e0 br : ℂ) *
            ∑' X : Fin spec.totalDim → ℤ,
              ((Real.exp (-Real.pi * (affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => ((extractZ spec X i : ℤ) : ℝ)) +
                  spec.g1R (fun q => ((extractX spec X q : ℤ) : ℝ)))) : ℝ) : ℂ) *
                ee (quadPhase spec.C_zx spec.b_zx spec.c_zx (concatZX (extractZ spec X) (extractX spec X))) *
                (sbExactProdZ spec e0 br (finZToList spec.m_x u) X : ℂ)
  have halias_err : ‖(∑ k ∈ Finset.range N, exLeafAt k) - exactBranchSum‖ ≤
      1 / (2 : ℝ) ^ (spec.M_sb + 4) := by
    rw [hreindex]
    dsimp only [exactBranchSum]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hbranch : ∀ e0 ∈ Finset.range Ne0, ∀ br ∈ allBranchDigits spec.depth spec.m_x,
        ∀ u ∈ terminalPoints (Fin spec.m_x) (D : ℤ),
        ‖(sbSignZ spec.m_x spec.depth e0 br : ℂ) *
          (∑' X : Fin spec.totalDim → ℤ,
            ((Real.exp (-Real.pi * (affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => ((extractZ spec X i : ℤ) : ℝ)) +
                spec.g1R (fun q => ((extractX spec X q : ℤ) : ℝ)))) : ℝ) : ℂ) *
              ee (quadPhase spec.C_zx spec.b_zx spec.c_zx (concatZX (extractZ spec X) (extractX spec X))) *
              (DampedFilter.dampedProd (sbPf spec : ℝ) (sbCutoffAt spec)
                (fun j v => (((sbWeightTables spec).getD j.val []).getD v 0 : ℝ))
                (sbEvalJ spec e0 br (finZToList spec.m_x u) X) : ℂ)) -
          (sbSignZ spec.m_x spec.depth e0 br : ℂ) *
          (∑' X : Fin spec.totalDim → ℤ,
            ((Real.exp (-Real.pi * (affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => ((extractZ spec X i : ℤ) : ℝ)) +
                spec.g1R (fun q => ((extractX spec X q : ℤ) : ℝ)))) : ℝ) : ℂ) *
              ee (quadPhase spec.C_zx spec.b_zx spec.c_zx (concatZX (extractZ spec X) (extractX spec X))) *
              (sbExactProdZ spec e0 br (finZToList spec.m_x u) X : ℂ))‖ ≤
        1 / (2 : ℝ) ^ (spec.M_sb + sbLogNumBranches spec + 4) := by
      intro e0 _ br _ u _
      set u_l := finZToList spec.m_x u
      have hsgn : ‖(sbSignZ spec.m_x spec.depth e0 br : ℂ)‖ = 1 := by
        unfold sbSignZ; split_ifs <;> simp
      rw [← mul_sub, norm_mul, hsgn, one_mul]
      obtain ⟨hsum_m, hle_m⟩ := sbMass_le hv e0 br u_l
      have hex_eq : ∀ X : Fin spec.totalDim → ℤ,
          (sbExactProdZ spec e0 br u_l X : ℂ) =
          (DampedFilter.exactProd (sbCutoffAt spec)
            (fun j v => (((sbWeightTables spec).getD j.val []).getD v 0 : ℝ))
            (sbEvalJ spec e0 br u_l X) : ℂ) := fun X => by
        unfold sbExactProdZ DampedFilter.exactProd DampedFilter.exactAxis
        push_cast
        refine Finset.prod_congr rfl fun j _ => by split_ifs <;> simp
      simp_rw [hex_eq]
      have hPf1 : (1 : ℝ) ≤ (sbPf spec : ℝ) := by exact_mod_cast (by unfold sbPf; omega : 1 ≤ sbPf spec)
      have ha_bd : ∀ j : Fin spec.numConstraints, ∀ v ≤ sbCutoffAt spec j,
          |(((sbWeightTables spec).getD j.val []).getD v 0 : ℝ)| ≤ (2 : ℝ) ^ sbWeightBits spec := fun j v _ => by
        have hab := sbWeightTables_abs_le spec j v
        have hcast : |(((sbWeightTables spec).getD j.val []).getD v 0 : ℝ)| =
            ((|((sbWeightTables spec).getD j.val []).getD v 0| : ℤ) : ℝ) := by simp [Int.cast_abs]
        rw [hcast]; exact_mod_cast hab
      set C_al : ℝ := ((2 : ℝ) ^ sbWeightBits spec) ^ spec.numConstraints *
          Real.exp (-3 * Real.pi * (sbPf spec : ℝ) * (spec.numConstraints : ℝ))
      have hC_nn : 0 ≤ C_al := by unfold C_al; positivity
      have hdiff_pt : ∀ X : Fin spec.totalDim → ℤ,
          ‖((Real.exp (-Real.pi * (affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => ((extractZ spec X i : ℤ) : ℝ)) +
              spec.g1R (fun q => ((extractX spec X q : ℤ) : ℝ)))) : ℝ) : ℂ) *
            ee (quadPhase spec.C_zx spec.b_zx spec.c_zx (concatZX (extractZ spec X) (extractX spec X))) *
            ((DampedFilter.dampedProd (sbPf spec : ℝ) (sbCutoffAt spec)
              (fun j v => (((sbWeightTables spec).getD j.val []).getD v 0 : ℝ))
              (sbEvalJ spec e0 br u_l X) : ℂ) -
             (DampedFilter.exactProd (sbCutoffAt spec)
              (fun j v => (((sbWeightTables spec).getD j.val []).getD v 0 : ℝ))
              (sbEvalJ spec e0 br u_l X) : ℂ))‖ ≤
          C_al * Real.exp (-Real.pi * (affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => ((extractZ spec X i : ℤ) : ℝ)) +
            spec.g1R (fun q => ((extractX spec X q : ℤ) : ℝ)) +
            DampedFilter.potential (sbCutoffAt spec) (sbEvalJ spec e0 br u_l X) / 2)) := by
        intro X
        rw [norm_mul, norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _), ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have hal := DampedFilter.alias_pointwise_bound (by unfold ShortBoxSpec.numConstraints; omega)
          hPf1 (by positivity) (sbCutoffAt spec)
          (fun j v => (((sbWeightTables spec).getD j.val []).getD v 0 : ℝ))
          ha_bd (sbEvalJ spec e0 br u_l X)
        calc Real.exp (-Real.pi * (affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => ((extractZ spec X i : ℤ) : ℝ)) +
                spec.g1R (fun q => ((extractX spec X q : ℤ) : ℝ)))) *
              |DampedFilter.dampedProd (sbPf spec : ℝ) (sbCutoffAt spec)
                (fun j v => (((sbWeightTables spec).getD j.val []).getD v 0 : ℝ)) (sbEvalJ spec e0 br u_l X) -
               DampedFilter.exactProd (sbCutoffAt spec)
                (fun j v => (((sbWeightTables spec).getD j.val []).getD v 0 : ℝ)) (sbEvalJ spec e0 br u_l X)|
            ≤ Real.exp (-Real.pi * (affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => ((extractZ spec X i : ℤ) : ℝ)) +
                spec.g1R (fun q => ((extractX spec X q : ℤ) : ℝ)))) *
              (C_al * Real.exp (-Real.pi * DampedFilter.potential (sbCutoffAt spec) (sbEvalJ spec e0 br u_l X) / 2)) :=
                mul_le_mul_of_nonneg_left hal (Real.exp_pos _).le
          _ = C_al * Real.exp (-Real.pi * (affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => ((extractZ spec X i : ℤ) : ℝ)) +
                spec.g1R (fun q => ((extractX spec X q : ℤ) : ℝ)) +
                DampedFilter.potential (sbCutoffAt spec) (sbEvalJ spec e0 br u_l X) / 2)) := by
                rw [mul_left_comm, ← Real.exp_add]
                refine congrArg (C_al * Real.exp ·) ?_
                have hlin : ∀ a b c : ℝ,
                    -Real.pi * (a + b) + -Real.pi * c / 2 = -Real.pi * (a + b + c / 2) := fun a b c => by ring
                exact hlin _ _ _
      -- Summability of both damped and exact sums:
      have hsum_exact : Summable fun X : Fin spec.totalDim → ℤ =>
          ((Real.exp (-Real.pi * (affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => ((extractZ spec X i : ℤ) : ℝ)) +
              spec.g1R (fun q => ((extractX spec X q : ℤ) : ℝ)))) : ℝ) : ℂ) *
            ee (quadPhase spec.C_zx spec.b_zx spec.c_zx (concatZX (extractZ spec X) (extractX spec X))) *
            (DampedFilter.exactProd (sbCutoffAt spec)
              (fun j v => (((sbWeightTables spec).getD j.val []).getD v 0 : ℝ))
              (sbEvalJ spec e0 br u_l X) : ℂ) := by
        -- Inside constraints `V(X) ≤ numConstraints`, so `exactProd` is bounded by `2^(h*wB) * exp(π*h/2) * exp(-π*V/2)`!
        refine Summable.of_norm_bounded
          (hsum_m.mul_left (((2 : ℝ) ^ sbWeightBits spec) ^ spec.numConstraints *
            Real.exp (Real.pi * (spec.numConstraints : ℝ) / 2))) fun X => ?_
        rw [norm_mul, norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _), Complex.norm_real, Real.norm_eq_abs]
        by_cases hin : ∀ j : Fin spec.numConstraints, sbEvalJ spec e0 br u_l X j ≤ sbCutoffAt spec j
        · have hVle : DampedFilter.potential (sbCutoffAt spec) (sbEvalJ spec e0 br u_l X) ≤
              (spec.numConstraints : ℝ) := by
            unfold DampedFilter.potential
            calc ∑ j : Fin spec.numConstraints, (sbEvalJ spec e0 br u_l X j : ℝ) / ((sbCutoffAt spec j + 1 : ℕ) : ℝ)
                ≤ ∑ _j : Fin spec.numConstraints, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
                  rw [div_le_one (by positivity)]; exact_mod_cast (by have := hin j; omega : sbEvalJ spec e0 br u_l X j ≤ sbCutoffAt spec j + 1)
              _ = (spec.numConstraints : ℝ) := by simp
          have hex_bd : |DampedFilter.exactProd (sbCutoffAt spec)
              (fun j v => (((sbWeightTables spec).getD j.val []).getD v 0 : ℝ)) (sbEvalJ spec e0 br u_l X)| ≤
              ((2 : ℝ) ^ sbWeightBits spec) ^ spec.numConstraints := by
            unfold DampedFilter.exactProd DampedFilter.exactAxis
            rw [Finset.abs_prod]
            calc ∏ j : Fin spec.numConstraints, _
                ≤ ∏ _j : Fin spec.numConstraints, (2 : ℝ) ^ sbWeightBits spec :=
                  Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => by rw [if_pos (hin j)]; exact ha_bd j _ (hin j)
              _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have h1 : (1 : ℝ) ≤ Real.exp (Real.pi * (spec.numConstraints : ℝ) / 2) *
              Real.exp (-Real.pi * DampedFilter.potential (sbCutoffAt spec) (sbEvalJ spec e0 br u_l X) / 2) := by
            rw [← Real.exp_add]
            have hpos : ∀ a b : ℝ, a ≤ b → 0 ≤ Real.pi * b / 2 + -Real.pi * a / 2 := fun a b hab => by
              rw [show Real.pi * b / 2 + -Real.pi * a / 2 = Real.pi / 2 * (b - a) by ring]
              exact mul_nonneg (by positivity) (sub_nonneg.mpr hab)
            exact Real.one_le_exp (hpos _ _ hVle)
          calc Real.exp (-Real.pi * (affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => ((extractZ spec X i : ℤ) : ℝ)) +
                  spec.g1R (fun q => ((extractX spec X q : ℤ) : ℝ)))) *
                |DampedFilter.exactProd (sbCutoffAt spec) _ (sbEvalJ spec e0 br u_l X)|
              ≤ Real.exp (-Real.pi * (affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => ((extractZ spec X i : ℤ) : ℝ)) +
                  spec.g1R (fun q => ((extractX spec X q : ℤ) : ℝ)))) *
                (((2 : ℝ) ^ sbWeightBits spec) ^ spec.numConstraints *
                  (Real.exp (Real.pi * (spec.numConstraints : ℝ) / 2) *
                    Real.exp (-Real.pi * DampedFilter.potential (sbCutoffAt spec) (sbEvalJ spec e0 br u_l X) / 2))) := by
                refine mul_le_mul_of_nonneg_left (hex_bd.trans ?_) (Real.exp_pos _).le
                exact le_mul_of_one_le_right (by positivity) h1
            _ = (((2 : ℝ) ^ sbWeightBits spec) ^ spec.numConstraints *
                  Real.exp (Real.pi * (spec.numConstraints : ℝ) / 2)) *
                Real.exp (-Real.pi * (affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => ((extractZ spec X i : ℤ) : ℝ)) +
                  spec.g1R (fun q => ((extractX spec X q : ℤ) : ℝ)) +
                  DampedFilter.potential (sbCutoffAt spec) (sbEvalJ spec e0 br u_l X) / 2)) := by
                have hmul4 : ∀ a b c d : ℝ, a * (b * (c * d)) = b * c * (a * d) := fun a b c d => by ring
                have hlin : ∀ a b c : ℝ,
                    -Real.pi * (a + b) + -Real.pi * c / 2 = -Real.pi * (a + b + c / 2) := fun a b c => by ring
                rw [hmul4, ← Real.exp_add, hlin]
        · push Not at hin; obtain ⟨j₀, hj₀⟩ := hin
          have hz : DampedFilter.exactProd (sbCutoffAt spec)
              (fun j v => (((sbWeightTables spec).getD j.val []).getD v 0 : ℝ)) (sbEvalJ spec e0 br u_l X) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j₀) (by unfold DampedFilter.exactAxis; rw [if_neg (by omega)])
          rw [hz, abs_zero, mul_zero]; positivity
      have hsum_diff : Summable fun X : Fin spec.totalDim → ℤ =>
          ‖((Real.exp (-Real.pi * (affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => ((extractZ spec X i : ℤ) : ℝ)) +
              spec.g1R (fun q => ((extractX spec X q : ℤ) : ℝ)))) : ℝ) : ℂ) *
            ee (quadPhase spec.C_zx spec.b_zx spec.c_zx (concatZX (extractZ spec X) (extractX spec X))) *
            ((DampedFilter.dampedProd (sbPf spec : ℝ) (sbCutoffAt spec)
              (fun j v => (((sbWeightTables spec).getD j.val []).getD v 0 : ℝ))
              (sbEvalJ spec e0 br u_l X) : ℂ) -
             (DampedFilter.exactProd (sbCutoffAt spec)
              (fun j v => (((sbWeightTables spec).getD j.val []).getD v 0 : ℝ))
              (sbEvalJ spec e0 br u_l X) : ℂ))‖ :=
        (hsum_m.mul_left C_al).of_nonneg_of_le (fun _ => norm_nonneg _) hdiff_pt
      have hsum_damp : Summable fun X : Fin spec.totalDim → ℤ =>
          ((Real.exp (-Real.pi * (affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => ((extractZ spec X i : ℤ) : ℝ)) +
              spec.g1R (fun q => ((extractX spec X q : ℤ) : ℝ)))) : ℝ) : ℂ) *
            ee (quadPhase spec.C_zx spec.b_zx spec.c_zx (concatZX (extractZ spec X) (extractX spec X))) *
            (DampedFilter.dampedProd (sbPf spec : ℝ) (sbCutoffAt spec)
              (fun j v => (((sbWeightTables spec).getD j.val []).getD v 0 : ℝ))
              (sbEvalJ spec e0 br u_l X) : ℂ) := by
        have h1 := hsum_diff.of_norm.add hsum_exact
        refine h1.congr fun X => by simp only [mul_sub, sub_add_cancel]
      rw [← hsum_damp.tsum_sub hsum_exact]
      simp_rw [← mul_sub]
      refine (norm_tsum_le_tsum_norm hsum_diff).trans ?_
      refine (hsum_diff.tsum_le_tsum hdiff_pt (hsum_m.mul_left C_al)).trans ?_
      rw [tsum_mul_left]
      calc C_al * (∑' X, Real.exp (-Real.pi * (affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => ((extractZ spec X i : ℤ) : ℝ)) +
              spec.g1R (fun q => ((extractX spec X q : ℤ) : ℝ)) +
              DampedFilter.potential (sbCutoffAt spec) (sbEvalJ spec e0 br u_l X) / 2)))
          ≤ C_al * (2 : ℝ) ^ sbMassBits spec := mul_le_mul_of_nonneg_left hle_m hC_nn
        _ ≤ 1 / (2 : ℝ) ^ (spec.M_sb + sbLogNumBranches spec + 4) := by
            unfold C_al
            have hexp_le := exp_neg_three_pi_le_inv_two_pow (sbPf spec * spec.numConstraints)
            have hexp_eq : Real.exp (-3 * Real.pi * (sbPf spec : ℝ) * (spec.numConstraints : ℝ)) =
                Real.exp (-3 * Real.pi * ((sbPf spec * spec.numConstraints : ℕ) : ℝ)) := by
              push_cast; rw [mul_assoc]
            rw [hexp_eq, ← pow_mul]
            have h1 : (2 : ℝ) ^ (sbWeightBits spec * spec.numConstraints) *
                Real.exp (-3 * Real.pi * ((sbPf spec * spec.numConstraints : ℕ) : ℝ)) *
                (2 : ℝ) ^ sbMassBits spec ≤
                (2 : ℝ) ^ (sbWeightBits spec * spec.numConstraints) *
                (1 / (2 : ℝ) ^ (3 * (sbPf spec * spec.numConstraints))) *
                (2 : ℝ) ^ sbMassBits spec :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (by positivity)
            refine h1.trans ?_
            rw [mul_one_div, div_mul_eq_mul_div, ← pow_add,
              div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
            apply pow_le_pow_right₀ (by norm_num)
            have hnc : 2 ≤ spec.numConstraints := by unfold ShortBoxSpec.numConstraints; omega
            have hpf : spec.M_sb + sbLogNumBranches spec + sbMassBits spec + sbWeightBits spec + 5 ≤ sbPf spec := by
              unfold sbPf; omega
            have h3 : ∀ a b c d e f : ℕ, 2 ≤ f → a + b + c + d + 5 ≤ e →
                d * f + c + (a + b + 4) ≤ 3 * (e * f) := fun a b c d e f hf he => by
              have h1 : d * f + (a + b + c + 5) * f ≤ e * f := by
                rw [← Nat.add_mul]; exact Nat.mul_le_mul_right f (by omega)
              have h2 : c + (a + b + 4) ≤ (a + b + c + 5) * f :=
                (by omega : c + (a + b + 4) ≤ a + b + c + 5).trans (Nat.le_mul_of_pos_right _ (by omega))
              omega
            exact h3 spec.M_sb (sbLogNumBranches spec) (sbMassBits spec) (sbWeightBits spec)
              (sbPf spec) spec.numConstraints hnc hpf
    calc ∑ e0 ∈ Finset.range Ne0,
          ‖∑ br ∈ allBranchDigits spec.depth spec.m_x,
            ∑ u ∈ terminalPoints (Fin spec.m_x) (D : ℤ), _ -
           ∑ br ∈ allBranchDigits spec.depth spec.m_x,
            ∑ u ∈ terminalPoints (Fin spec.m_x) (D : ℤ), _‖
        ≤ ∑ e0 ∈ Finset.range Ne0, ∑ br ∈ allBranchDigits spec.depth spec.m_x,
            ∑ u ∈ terminalPoints (Fin spec.m_x) (D : ℤ),
              (1 / (2 : ℝ) ^ (spec.M_sb + sbLogNumBranches spec + 4)) := by
          refine Finset.sum_le_sum fun e0 he0 => ?_
          rw [← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun br hbr => ?_)
          rw [← Finset.sum_sub_distrib]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun u hu => hbranch e0 he0 br hbr u hu)
      _ = ((Ne0 * (allBranchDigits spec.depth spec.m_x).card * Nu : ℕ) : ℝ) *
            (1 / (2 : ℝ) ^ (spec.M_sb + sbLogNumBranches spec + 4)) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast
          rw [mul_assoc, mul_assoc]
      _ ≤ (2 : ℝ) ^ sbLogNumBranches spec * (1 / (2 : ℝ) ^ (spec.M_sb + sbLogNumBranches spec + 4)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast card_branches_le_two_pow hv
      _ = 1 / (2 : ℝ) ^ (spec.M_sb + 4) := by
          rw [show spec.M_sb + sbLogNumBranches spec + 4 = (spec.M_sb + 4) + sbLogNumBranches spec by omega,
            pow_add]
          field_simp
  -- Step 5: Exact identity `exactBranchSum = (sbDenProd spec : ℂ) * shortBoxExactSum spec`!
  have hexact_eq : exactBranchSum = (sbDenProd spec : ℂ) * shortBoxExactSum spec :=
    sbExactBranchSum_eq hv
  -- Step 6: Combine all errors and divide by `sbDenProd spec ≥ 1`!
  have hN_le : (N : ℝ) ≤ (2 : ℝ) ^ sbLogTotalSteps spec := by
    exact_mod_cast sbTotalSteps_le_two_pow hv
  have hacc_le : (N : ℝ) / (2 : ℝ) ^ sbAccPrec spec ≤ 1 / (2 : ℝ) ^ (spec.M_sb + 8) := by
    unfold sbAccPrec
    rw [show spec.M_sb + sbLogTotalSteps spec + 8 = (spec.M_sb + 8) + sbLogTotalSteps spec by omega,
      pow_add, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc (N : ℝ) * (2 : ℝ) ^ (spec.M_sb + 8)
        ≤ (2 : ℝ) ^ sbLogTotalSteps spec * (2 : ℝ) ^ (spec.M_sb + 8) :=
          mul_le_mul_of_nonneg_right hN_le (by positivity)
      _ = (2 : ℝ) ^ (spec.M_sb + 8) * (2 : ℝ) ^ sbLogTotalSteps spec := mul_comm _ _
  have hleaf_le : (N : ℝ) / (2 : ℝ) ^ (spec.M_sb + sbLogTotalSteps spec + 5) ≤ 1 / (2 : ℝ) ^ (spec.M_sb + 5) := by
    rw [show spec.M_sb + sbLogTotalSteps spec + 5 = (spec.M_sb + 5) + sbLogTotalSteps spec by omega,
      pow_add, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc (N : ℝ) * (2 : ℝ) ^ (spec.M_sb + 5)
        ≤ (2 : ℝ) ^ sbLogTotalSteps spec * (2 : ℝ) ^ (spec.M_sb + 5) :=
          mul_le_mul_of_nonneg_right hN_le (by positivity)
      _ = (2 : ℝ) ^ (spec.M_sb + 5) * (2 : ℝ) ^ sbLogTotalSteps spec := mul_comm _ _
  have htot_num : ‖toComplex finalCur.acc - (sbDenProd spec : ℂ) * shortBoxExactSum spec‖ ≤
      1 / (2 : ℝ) ^ (spec.M_sb + 8) + 1 / (2 : ℝ) ^ (spec.M_sb + 5) + 1 / (2 : ℝ) ^ (spec.M_sb + 4) := by
    rw [← hexact_eq]
    have h1 := norm_add_le
      (toComplex finalCur.acc - ∑ k ∈ Finset.range N, toComplex (sbLeafAt spec k))
      ((∑ k ∈ Finset.range N, toComplex (sbLeafAt spec k)) - exactBranchSum)
    rw [sub_add_sub_cancel] at h1
    have h2 := norm_add_le
      ((∑ k ∈ Finset.range N, toComplex (sbLeafAt spec k)) - ∑ k ∈ Finset.range N, exLeafAt k)
      ((∑ k ∈ Finset.range N, exLeafAt k) - exactBranchSum)
    rw [sub_add_sub_cancel] at h2
    linarith
  have hden_pos : (0 : ℝ) < (sbDenProd spec : ℝ) := by exact_mod_cast sbDenProd_pos hv
  have hden_ge1 : (1 : ℝ) ≤ (sbDenProd spec : ℝ) := by exact_mod_cast sbDenProd_pos hv
  have hdiv_err : ‖toComplex (cDivReal finalCur.acc (sbDenProd spec : ℚ)) - shortBoxExactSum spec‖ ≤
      1 / (2 : ℝ) ^ (spec.M_sb + 8) + 1 / (2 : ℝ) ^ (spec.M_sb + 5) + 1 / (2 : ℝ) ^ (spec.M_sb + 4) := by
    rw [toComplex_cDivReal]
    have hne : (sbDenProd spec : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (sbDenProd_pos hv).ne'
    have heq : toComplex finalCur.acc / ((sbDenProd spec : ℚ) : ℂ) - shortBoxExactSum spec =
        (toComplex finalCur.acc - (sbDenProd spec : ℂ) * shortBoxExactSum spec) / (sbDenProd spec : ℂ) := by
      push_cast; field_simp [hne]
    rw [heq, norm_div, Complex.norm_natCast]
    exact (div_le_self (norm_nonneg _) hden_ge1).trans htot_num
  have hr_fin : ‖toComplex (sbCursorResult spec finalCur) -
      toComplex (cDivReal finalCur.acc (sbDenProd spec : ℚ))‖ ≤ 1 / (2 : ℝ) ^ (spec.M_sb + 3) :=
    dyadicRoundPair_error _ _
  have htri := norm_add_le
    (toComplex (sbCursorResult spec finalCur) - toComplex (cDivReal finalCur.acc (sbDenProd spec : ℚ)))
    (toComplex (cDivReal finalCur.acc (sbDenProd spec : ℚ)) - shortBoxExactSum spec)
  rw [sub_add_sub_cancel] at htri
  have hfinal_sum := sb_inv_two_pow_sum_le spec.M_sb
  linarith


end Sqrt12.ShortBoxPT
