import Sqrt12.InnerStepPT
import Sqrt12.ArrayScanVM
import Sqrt12.TwoZoneDSL
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Certified Left-Zone Inner Machine (`InnerMachine`)

Assembles `innerMachine : StackVM.Machine` via `ArrayScanVM.ctrlWhile` on the certified
`BinaryPT.P` single-tick transition `InnerStepPT.innerStep`, and proves:

1. **Exactness:** Starting from `encode inp` (for any `inp.Valid`), `innerMachine` halts with
   `encode (nodeTargetRem inp)` on `main` (and empty `aux`).
2. **Polynomial Left-Zone Space:** `innerSpace inp ≤ ((encode inp).width + 2) ^ K` uniformly
   across all valid `NodeInput`s.
3. **Time Bound:** `innerTime inp ≤ ((encode inp).width + 2) ^ K * (innerFreqRadices inp).prod * (jwScaleRadices inp).prod`.
-/

namespace Sqrt12.InnerMachine

open Finset Complex Real Matrix Polynomial
open ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT ECSolve.TraceCRT.BinaryPT.StackVM
open ECIdentity.Fourier
open Sqrt12.PTKit Sqrt12.DampedFilter Sqrt12.ApproxPT Sqrt12.VoronoiCVPPT
open Sqrt12.GramEvalPT Sqrt12.QuadGaussPT Sqrt12.QuadraticGauss Sqrt12.QuadraticGaussFull
open Sqrt12.NodeTypes Sqrt12.NodeEval Sqrt12.DampedFilterPT Sqrt12.JointWindowPT
open Sqrt12.InnerMath hiding innerFreqRadices innerFreqRadices_length
open Sqrt12.InnerStepPT Sqrt12.TwoZoneTape Sqrt12.TwoZoneDSL Sqrt12.ArrayScanVM

/-! ## Section 1: Odometer, Dyadic-Accumulator, & State Width Cap Helpers -/

section Helpers

private lemma list_prod_le_two_pow_sum_size (l : List ℕ) :
    l.prod ≤ 2 ^ (l.map Nat.size).sum := by
  induction l with
  | nil => simp
  | cons r rs ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons, pow_add]
    exact Nat.mul_le_mul (Nat.lt_size_self r).le ih

theorem jwScaleRadices_prod_le (inp : NodeInput) :
    (jwScaleRadices inp).prod ≤ 2 ^ jwLogNG inp := by
  have h := list_prod_le_two_pow_sum_size (jwScaleRadices inp)
  have hsum : ((jwScaleRadices inp).map Nat.size).sum = jwLogNG inp := by
    unfold jwScaleRadices jwLogNG
    rw [List.map_map]; rfl
  rwa [hsum] at h

theorem jwScaleRadices_prod_pos (inp : NodeInput) :
    0 < (jwScaleRadices inp).prod :=
  List.prod_pos (jwScaleRadices_pos inp)

theorem innerFreqRadices_pos {inp : NodeInput} (hV : inp.Valid) :
    ∀ r ∈ innerFreqRadices inp, 0 < r := by
  intro r hr
  unfold innerFreqRadices at hr
  rw [List.mem_map] at hr
  obtain ⟨q, _, rfl⟩ := hr
  have hh := hV.tables_nonempty
  nlinarith only [hh]

theorem innerFreqRadices_prod_pos {inp : NodeInput} (hV : inp.Valid) :
    0 < (innerFreqRadices inp).prod :=
  List.prod_pos (innerFreqRadices_pos hV)

theorem innerFreqRadices_prod_le (inp : NodeInput) :
    (innerFreqRadices inp).prod ≤ 2 ^ inp.outerLogNf := by
  have h := list_prod_le_two_pow_sum_size (innerFreqRadices inp)
  have hsum : ((innerFreqRadices inp).map Nat.size).sum = inp.outerLogNf := by
    unfold innerFreqRadices NodeInput.outerLogNf
    rw [List.map_map]; rfl
  rwa [hsum] at h

theorem auxPrimes_nonempty (inp : NodeInput) : 0 < (auxPrimes inp).length := by
  have hcb : 1 ≤ inp.coeffBound := by
    unfold NodeInput.coeffBound
    have h1 : 1 ≤ (2 * inp.boundC + 1) ^ inp.dim := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ (max inp.M₀ 1) ^ inp.quadTables.length := Nat.one_le_pow _ _ (by omega)
    have h3 : 1 ≤ (max (inp.m * inp.M₀) 1) ^ inp.totalExpBound := Nat.one_le_pow _ _ (by omega)
    exact Nat.mul_pos (Nat.mul_pos h1 h2) h3
  have hgt := auxPrimes_prod_gt inp
  by_contra h0
  have hnil : auxPrimes inp = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [hnil, List.prod_nil] at hgt
  omega

theorem auxPrimes_length_le (inp : NodeInput) : (auxPrimes inp).length ≤ inp.primeSearchLimit + 1 := by
  unfold auxPrimes
  exact (List.length_filter_le _ _).trans (by simp)

/-- Bijection summing over `Finset.range (innerFreqRadices inp).prod` vs the product `Fin` type
`∀ j : Fin inp.quadTables.length, Fin (DampedFilter.period ...)`. -/
theorem sum_range_innerFreq_bij {inp : NodeInput} (hV : inp.Valid) {α : Type*} [AddCommMonoid α]
    (g : List ℕ → α) :
    (∑ fIdx ∈ Finset.range (innerFreqRadices inp).prod,
        g (odometerDecode (innerFreqRadices inp) fIdx)) =
      ∑ b : (∀ j : Fin inp.quadTables.length,
          Fin (DampedFilter.period inp.quadTables.length
            (fun j => (inp.quadTables[j.val]'j.isLt).cutoff) j)),
        g (List.ofFn fun j : Fin inp.quadTables.length => (b j).val) := by
  let rads := innerFreqRadices inp
  have hpos := innerFreqRadices_pos hV
  let h := inp.quadTables.length
  let cut : Fin h → ℕ := fun j => (inp.quadTables[j.val]'j.isLt).cutoff
  let BType := ∀ j : Fin h, Fin (DampedFilter.period h cut j)
  have hrads_len : rads.length = h := innerFreqRadices_length inp
  have hrads_get : ∀ j : Fin h, rads[j.val]'(by omega) = DampedFilter.period h cut j := fun j => by
    simp only [rads, innerFreqRadices, List.getElem_map, DampedFilter.period, h, cut]
  let toB : ℕ → BType := fun fIdx j =>
    ⟨(odometerDecode rads fIdx).getD j.val 0, by
      have hlt := odometerDecode_lt hpos fIdx ⟨j.val, by rw [hrads_len]; exact j.isLt⟩
      rwa [hrads_get j] at hlt⟩
  let ofB : BType → ℕ := fun b =>
    odometerEncode rads (List.ofFn fun j : Fin h => (b j).val)
  refine Finset.sum_nbij' (fun fIdx => toB fIdx) (fun b => ofB b) ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro b _
    rw [Finset.mem_range]
    have hlen : (List.ofFn fun j : Fin h => (b j).val).length = rads.length := by
      simp [hrads_len]
    have hlt : ∀ i : Fin rads.length, (List.ofFn fun j : Fin h => (b j).val).getD i.val 0 < rads[i.val] := by
      intro i
      have hi : i.val < h := by omega
      rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn, hrads_get ⟨i.val, hi⟩]
      exact (b ⟨i.val, hi⟩).isLt
    exact (odometerDecode_encode hlen hlt).2
  · intro fIdx hfIdx
    rw [Finset.mem_range] at hfIdx
    dsimp only [ofB, toB]
    have hlist : (List.ofFn fun j : Fin h => (odometerDecode rads fIdx).getD j.val 0) =
        odometerDecode rads fIdx := by
      apply List.ext_getElem
      · simp [odometerDecode_length, hrads_len]
      · intro i hi1 hi2
        rw [List.getElem_ofFn, List.getD_eq_getElem _ _ hi2]
    rw [hlist, odometerEncode_decode hpos hfIdx]
  · intro b _
    dsimp only [toB, ofB]
    have hlen : (List.ofFn fun j : Fin h => (b j).val).length = rads.length := by
      simp [hrads_len]
    have hlt : ∀ i : Fin rads.length, (List.ofFn fun j : Fin h => (b j).val).getD i.val 0 < rads[i.val] := by
      intro i
      have hi : i.val < h := by omega
      rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn, hrads_get ⟨i.val, hi⟩]
      exact (b ⟨i.val, hi⟩).isLt
    have hdec := (odometerDecode_encode hlen hlt).1
    funext j
    apply Fin.ext
    dsimp only
    rw [hdec, List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_ofFn]
  · intro fIdx _
    congr 1
    apply List.ext_getElem
    · simp only [odometerDecode_length, List.length_ofFn, innerFreqRadices_length]
    · intro i hi1 hi2
      rw [List.getElem_ofFn]
      dsimp only [toB]
      rw [List.getD_eq_getElem _ _ hi1]

/-- Exact dyadic-rounded accumulator matching `scaleAcc`, `freqAcc`, and `cAcc` in `innerStep`. -/
def dyadicAccum (f : ℕ → ℚ × ℚ) (prec : ℕ) : ℕ → ℚ × ℚ
  | 0 => cZero
  | k + 1 => dyadicRoundPair (cAdd (dyadicAccum f prec k) (f k)) prec

theorem dyadicAccum_error (f : ℕ → ℚ × ℚ) (prec n : ℕ) :
    ‖toComplex (dyadicAccum f prec n) - ∑ k ∈ Finset.range n, toComplex (f k)‖ ≤
      (n : ℝ) / (2 : ℝ) ^ prec := by
  induction n with
  | zero =>
    simp [dyadicAccum, cZero, toComplex]
  | succ k ih =>
    rw [dyadicAccum, Finset.sum_range_succ]
    have h1 := dyadicRoundPair_error (cAdd (dyadicAccum f prec k) (f k)) prec
    rw [toComplex_cAdd] at h1
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (toComplex (dyadicRoundPair (cAdd (dyadicAccum f prec k) (f k)) prec))
      (toComplex (dyadicAccum f prec k) + toComplex (f k))
      ((∑ i ∈ Finset.range k, toComplex (f i)) + toComplex (f k))
    have hcancel : (toComplex (dyadicAccum f prec k) + toComplex (f k)) -
        ((∑ i ∈ Finset.range k, toComplex (f i)) + toComplex (f k)) =
        toComplex (dyadicAccum f prec k) - ∑ i ∈ Finset.range k, toComplex (f i) := by ring
    rw [hcancel] at htri
    push_cast
    rw [add_div]
    linarith only [htri, h1, ih]

private lemma width_encode_cZero : (encode cZero).width ≤ 17 := by
  decide

theorem dyadicAccum_spec {f : ℕ → ℚ × ℚ} {prec n E nBits : ℕ}
    (hE : ∀ k < n, |((f k).1 : ℝ)| ≤ (2 : ℝ) ^ E ∧ |((f k).2 : ℝ)| ≤ (2 : ℝ) ^ E)
    (hn : n ≤ 2 ^ nBits) :
    ∀ k ≤ n,
      |((dyadicAccum f prec k).1 : ℝ)| ≤ (2 : ℝ) ^ (E + nBits + 1) ∧
      |((dyadicAccum f prec k).2 : ℝ)| ≤ (2 : ℝ) ^ (E + nBits + 1) ∧
      (encode (dyadicAccum f prec k)).width ≤ 4 * (E + nBits + 2 + prec + 2) + 17 := by
  have hlin : ∀ k ≤ n,
      |((dyadicAccum f prec k).1 : ℝ)| ≤ (k : ℝ) * ((2 : ℝ) ^ E + 1) ∧
      |((dyadicAccum f prec k).2 : ℝ)| ≤ (k : ℝ) * ((2 : ℝ) ^ E + 1) := by
    intro k hk
    induction k with
    | zero =>
      simp [dyadicAccum, cZero]
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨hf1, hf2⟩ := hE k (by omega)
      rw [dyadicAccum]
      have r1 := dyadicRound_add_abs_le (dyadicAccum f prec k).1 (f k).1 (prec + 1)
      have r2 := dyadicRound_add_abs_le (dyadicAccum f prec k).2 (f k).2 (prec + 1)
      refine ⟨?_, ?_⟩
      · dsimp only [dyadicRoundPair, cAdd]; push_cast; linarith only [r1, h1, hf1]
      · dsimp only [dyadicRoundPair, cAdd]; push_cast; linarith only [r2, h2, hf2]
  have hpow_bd : ∀ k ≤ n, (k : ℝ) * ((2 : ℝ) ^ E + 1) ≤ (2 : ℝ) ^ (E + nBits + 1) := by
    intro k hk
    have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ nBits := by exact_mod_cast (hk.trans hn)
    have h2E : (2 : ℝ) ^ E + 1 ≤ (2 : ℝ) ^ (E + 1) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ E := one_le_pow₀ (by norm_num)
      rw [pow_succ]; linarith only [h1]
    calc (k : ℝ) * ((2 : ℝ) ^ E + 1)
        ≤ (2 : ℝ) ^ nBits * (2 : ℝ) ^ (E + 1) :=
          mul_le_mul hk_le h2E (by linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) E])
            (pow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ (E + nBits + 1) := by rw [← pow_add]; congr 1; omega
  intro k hk
  obtain ⟨hl1, hl2⟩ := hlin k hk
  refine ⟨hl1.trans (hpow_bd k hk), hl2.trans (hpow_bd k hk), ?_⟩
  cases k with
  | zero =>
    have hw0 := width_encode_cZero
    dsimp only [dyadicAccum]
    omega
  | succ k =>
    obtain ⟨hp1, hp2⟩ := hlin k (by omega)
    obtain ⟨hf1, hf2⟩ := hE k (by omega)
    let z := cAdd (dyadicAccum f prec k) (f k)
    have hz1 : |(z.1 : ℝ)| ≤ ((2 ^ (E + nBits + 1) : ℕ) : ℝ) := by
      have htri : |((dyadicAccum f prec k).1 + (f k).1 : ℝ)| ≤
          |((dyadicAccum f prec k).1 : ℝ)| + |((f k).1 : ℝ)| := abs_add_le _ _
      have hstep : (k : ℝ) * ((2 : ℝ) ^ E + 1) + (2 : ℝ) ^ E ≤ ((k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ E + 1) := by
        push_cast; linarith
      have hfin := hpow_bd (k + 1) hk
      simp only [z, cAdd, Rat.cast_add]
      push_cast
      linarith only [htri, hp1, hf1, hstep, hfin]
    have hz2 : |(z.2 : ℝ)| ≤ ((2 ^ (E + nBits + 1) : ℕ) : ℝ) := by
      have htri : |((dyadicAccum f prec k).2 + (f k).2 : ℝ)| ≤
          |((dyadicAccum f prec k).2 : ℝ)| + |((f k).2 : ℝ)| := abs_add_le _ _
      have hstep : (k : ℝ) * ((2 : ℝ) ^ E + 1) + (2 : ℝ) ^ E ≤ ((k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ E + 1) := by
        push_cast; linarith
      have hfin := hpow_bd (k + 1) hk
      simp only [z, cAdd, Rat.cast_add]
      push_cast
      linarith only [htri, hp2, hf2, hstep, hfin]
    have hq1 : |z.1| ≤ ((2 ^ (E + nBits + 1) : ℕ) : ℚ) := by exact_mod_cast hz1
    have hq2 : |z.2| ≤ ((2 ^ (E + nBits + 1) : ℕ) : ℚ) := by exact_mod_cast hz2
    have hw := dyadicRoundPair_width_le hq1 hq2 prec
    have hsz : (2 ^ (E + nBits + 1)).size ≤ E + nBits + 2 := by
      rw [Nat.size_le]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    dsimp only [dyadicAccum, z] at hw ⊢
    omega

theorem cMul_coords_le {a b : ℚ × ℚ} {Ea Eb : ℕ}
    (ha : |(a.1 : ℝ)| ≤ (2 : ℝ) ^ Ea ∧ |(a.2 : ℝ)| ≤ (2 : ℝ) ^ Ea)
    (hb : |(b.1 : ℝ)| ≤ (2 : ℝ) ^ Eb ∧ |(b.2 : ℝ)| ≤ (2 : ℝ) ^ Eb) :
    |((cMul a b).1 : ℝ)| ≤ (2 : ℝ) ^ (Ea + Eb + 1) ∧
    |((cMul a b).2 : ℝ)| ≤ (2 : ℝ) ^ (Ea + Eb + 1) := by
  have h1 : |(a.1 : ℝ) * (b.1 : ℝ)| ≤ (2 : ℝ) ^ (Ea + Eb) := by
    rw [abs_mul, pow_add]
    exact mul_le_mul ha.1 hb.1 (abs_nonneg _) (pow_nonneg (by norm_num) _)
  have h2 : |(a.2 : ℝ) * (b.2 : ℝ)| ≤ (2 : ℝ) ^ (Ea + Eb) := by
    rw [abs_mul, pow_add]
    exact mul_le_mul ha.2 hb.2 (abs_nonneg _) (pow_nonneg (by norm_num) _)
  have h3 : |(a.1 : ℝ) * (b.2 : ℝ)| ≤ (2 : ℝ) ^ (Ea + Eb) := by
    rw [abs_mul, pow_add]
    exact mul_le_mul ha.1 hb.2 (abs_nonneg _) (pow_nonneg (by norm_num) _)
  have h4 : |(a.2 : ℝ) * (b.1 : ℝ)| ≤ (2 : ℝ) ^ (Ea + Eb) := by
    rw [abs_mul, pow_add]
    exact mul_le_mul ha.2 hb.1 (abs_nonneg _) (pow_nonneg (by norm_num) _)
  constructor
  · simp only [cMul, Rat.cast_sub, Rat.cast_mul]
    have ht := abs_sub ((a.1 : ℝ) * (b.1 : ℝ)) ((a.2 : ℝ) * (b.2 : ℝ))
    rw [pow_succ]; linarith only [ht, h1, h2]
  · simp only [cMul, Rat.cast_add, Rat.cast_mul]
    have ht := abs_add_le ((a.1 : ℝ) * (b.2 : ℝ)) ((a.2 : ℝ) * (b.1 : ℝ))
    rw [pow_succ]; linarith only [ht, h3, h4]

private lemma list_nat_width_le (l : List ℕ) (M : ℕ) (hM : ∀ x ∈ l, x ≤ M) :
    (encode l).width ≤ l.length * (M.size + 2) + 1 := by
  induction l with
  | nil =>
    have h0 : (encode ([] : List ℕ)).width = 1 := rfl
    simp only [List.length_nil, zero_mul, zero_add, h0, le_refl]
  | cons a as ih =>
    have ha : a ≤ M := hM a List.mem_cons_self
    have has := ih fun x hx => hM x (List.mem_cons_of_mem _ hx)
    have hwa : (encode a).width ≤ M.size + 1 := by
      rw [width_encode_nat]; exact Nat.succ_le_succ (Nat.size_le_size ha)
    have hcons : (encode (a :: as)).width = (encode a).width + (encode as).width + 1 := rfl
    simp only [List.length_cons]
    have : (as.length + 1) * (M.size + 2) = as.length * (M.size + 2) + M.size + 2 := by ring
    omega

private lemma list_digits_width_le (l1 l2 : List ℕ) (hlen : l1.length = l2.length)
    (hlt : ∀ j : Fin l2.length, l1.getD j.val 0 < l2[j.val]'j.isLt) :
    (encode l1).width ≤ (l2.map Nat.size).sum + 2 * l2.length + 1 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => change (1 : ℕ) ≤ 0 + 0 + 1; omega
    | cons _ _ => simp at hlen
  | cons a as ih =>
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

private lemma nat_size_prod_le (l : List ℕ) (M : ℕ) (hM : ∀ x ∈ l, x ≤ M) :
    l.prod.size ≤ l.length * M.size + 1 := by
  rw [Nat.size_le]
  have h1 : l.prod < 2 ^ (l.length * M.size) + 1 := by
    have hle : l.prod ≤ 2 ^ (l.length * M.size) := by
      induction l with
      | nil => simp
      | cons a as ih =>
        have ha : a < 2 ^ M.size := (hM a List.mem_cons_self).trans_lt (Nat.lt_size_self M)
        have has := ih fun x hx => hM x (List.mem_cons_of_mem _ hx)
        simp only [List.prod_cons, List.length_cons]
        rw [show (as.length + 1) * M.size = M.size + as.length * M.size by ring, pow_add]
        exact Nat.mul_le_mul ha.le has
    omega
  calc l.prod ≤ 2 ^ (l.length * M.size) := by omega
    _ < 2 ^ (l.length * M.size + 1) := Nat.pow_lt_pow_right (by decide) (by omega)

/-- Explicit polynomial upper bound on `(encode st).width` across the entire `innerRun` execution. -/
def stateWidthCap (inp : NodeInput) (W_L : ℕ) : ℕ :=
  let P := inp.primeSearchLimit + 1
  let D := inp.degBound + 1
  let logNf := inp.outerLogNf
  let logNG := jwLogNG inp
  let E_scale := W_L + logNG + 1
  let E_freq := (W_L + E_scale + 1) + logNf + 1
  let E_c := (W_L + E_freq + 1) + P.size + 1
  let M_bits := P * (P.size + 1) + 1
  (encode inp).width +
    P * (P.size + 2) +
    3 * (P.size + 2) +
    (logNf + 2 * inp.quadTables.length + 2) +
    (logNG + 2 * inp.affIntervals.length + 2) +
    (4 * (E_scale + 1 + innerScalePrec inp + 2) + 17) +
    (4 * (E_freq + 1 + innerFreqPrec inp + 2) + 17) +
    (4 * (E_c + 1 + innerCPrec + 2) + 17) +
    (D * (P.size + 2) + 2) +
    (M_bits + 2) +
    (D * (M_bits + 2) + 2) + 40

/-- Any `st : InnerState` with valid structural fields and bounded accumulators/lists satisfies
`(encode st).width ≤ stateWidthCap inp W_L`. -/
theorem innerState_width_le_cap {inp : NodeInput} {W_L : ℕ} {st : InnerState}
    (hV : st.Valid) (hinp : st.inp = inp)
    (hxIdx_le : st.xIdx ≤ inp.primeSearchLimit + 1)
    (hcIdx_le : st.cIdx ≤ inp.primeSearchLimit + 1)
    (hw_sc : (encode st.scaleAcc).width ≤ 4 * ((W_L + jwLogNG inp + 1) + 1 + innerScalePrec inp + 2) + 17)
    (hw_fr : (encode st.freqAcc).width ≤
      4 * (((W_L + (W_L + jwLogNG inp + 1) + 1) + inp.outerLogNf + 1) + 1 + innerFreqPrec inp + 2) + 17)
    (hw_c : (encode st.cAcc).width ≤
      4 * (((W_L + ((W_L + (W_L + jwLogNG inp + 1) + 1) + inp.outerLogNf + 1) + 1) +
        (inp.primeSearchLimit + 1).size + 1) + 1 + innerCPrec + 2) + 17)
    (hys_len : st.ys.length ≤ inp.degBound + 1)
    (hys_lt : ∀ y ∈ st.ys, y ≤ inp.primeSearchLimit + 1)
    (hM_sz : st.M_crt.size ≤ (inp.primeSearchLimit + 1) * ((inp.primeSearchLimit + 1).size + 1) + 1)
    (hcs_len : st.coeffs_crt.length = inp.degBound + 1)
    (hcs_le : ∀ r ∈ st.coeffs_crt, r ≤ st.M_crt) :
    (encode st).width ≤ stateWidthCap inp W_L := by
  have hdone : (encode st.done).width ≤ 3 := by cases st.done <;> decide
  have hpr_w : (encode st.primes).width ≤ (inp.primeSearchLimit + 1) * ((inp.primeSearchLimit + 1).size + 2) + 1 := by
    have hmem : ∀ ℓ ∈ st.primes, ℓ ≤ inp.primeSearchLimit + 1 := fun ℓ hℓ => by
      rw [hV.primes_eq, hinp] at hℓ
      have := ((mem_auxPrimes_iff inp ℓ).mp hℓ).2.1
      omega
    have hlen : st.primes.length ≤ inp.primeSearchLimit + 1 := by
      rw [hV.primes_eq, hinp]; exact auxPrimes_length_le inp
    exact (list_nat_width_le st.primes _ hmem).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) 1)
  have hpIdx_w : (encode st.pIdx).width ≤ (inp.primeSearchLimit + 1).size + 1 := by
    rw [width_encode_nat]
    have hlen : st.primes.length ≤ inp.primeSearchLimit + 1 := by
      rw [hV.primes_eq, hinp]; exact auxPrimes_length_le inp
    exact Nat.succ_le_succ (Nat.size_le_size (hV.pIdx_le.trans hlen))
  have hxIdx_w : (encode st.xIdx).width ≤ (inp.primeSearchLimit + 1).size + 1 := by
    rw [width_encode_nat]; exact Nat.succ_le_succ (Nat.size_le_size hxIdx_le)
  have hcIdx_w : (encode st.cIdx).width ≤ (inp.primeSearchLimit + 1).size + 1 := by
    rw [width_encode_nat]; exact Nat.succ_le_succ (Nat.size_le_size hcIdx_le)
  have hfr_w : (encode st.freqDigits).width ≤ inp.outerLogNf + 2 * inp.quadTables.length + 1 := by
    have hlen : st.freqDigits.length = (innerFreqRadices inp).length := by
      rw [hV.freq_len, hinp, innerFreqRadices_length]
    have hlt : ∀ j : Fin (innerFreqRadices inp).length,
        st.freqDigits.getD j.val 0 < (innerFreqRadices inp)[j.val]'j.isLt := fun j => by
      have hj : j.val < inp.quadTables.length := by simpa only [innerFreqRadices, List.length_map] using j.isLt
      have h := hV.freq_lt ⟨j.val, by rw [hinp]; exact hj⟩
      simp only [innerFreqRadices, List.getElem_map]
      simpa only [hinp] using h
    have hb := list_digits_width_le st.freqDigits (innerFreqRadices inp) hlen hlt
    have hsum : ((innerFreqRadices inp).map Nat.size).sum = inp.outerLogNf := by
      unfold innerFreqRadices NodeInput.outerLogNf; rw [List.map_map]; rfl
    rw [hsum, innerFreqRadices_length] at hb
    exact hb
  have hsc_w : (encode st.scaleDigits).width ≤ jwLogNG inp + 2 * inp.affIntervals.length + 1 := by
    have hlen : st.scaleDigits.length = (jwScaleRadices inp).length := by
      rw [hV.scale_len, hinp, jwScaleRadices_length]
    have hlt : ∀ j : Fin (jwScaleRadices inp).length,
        st.scaleDigits.getD j.val 0 < (jwScaleRadices inp)[j.val]'j.isLt := fun j => by
      have hj : j.val < inp.affIntervals.length := by simpa only [jwScaleRadices, List.length_map] using j.isLt
      have h := hV.scale_lt ⟨j.val, by rw [hinp]; exact hj⟩
      simp only [jwScaleRadices, List.getElem_map]
      simpa only [hinp, jwLevels] using h
    have hb := list_digits_width_le st.scaleDigits (jwScaleRadices inp) hlen hlt
    have hsum : ((jwScaleRadices inp).map Nat.size).sum = jwLogNG inp := by
      unfold jwScaleRadices jwLogNG; rw [List.map_map]; rfl
    rw [hsum, jwScaleRadices_length] at hb
    exact hb
  have hys_w : (encode st.ys).width ≤ (inp.degBound + 1) * ((inp.primeSearchLimit + 1).size + 2) + 1 :=
    (list_nat_width_le st.ys _ hys_lt).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hys_len) 1)
  have hM_w : (encode st.M_crt).width ≤ (inp.primeSearchLimit + 1) * ((inp.primeSearchLimit + 1).size + 1) + 2 := by
    rw [width_encode_nat]; omega
  have hcs_w : (encode st.coeffs_crt).width ≤
      (inp.degBound + 1) * (((inp.primeSearchLimit + 1) * ((inp.primeSearchLimit + 1).size + 1) + 1) + 2) + 1 := by
    have h1 := list_nat_width_le st.coeffs_crt st.M_crt hcs_le
    rw [hcs_len] at h1
    exact h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1)
  have hexp : (encode st).width =
      (((encode st.done).width + ((encode st.inp).width + ((encode st.primes).width + (encode st.pIdx).width + 1) + 1) + 1) +
       ((encode st.xIdx).width + ((encode st.cIdx).width + ((encode st.freqDigits).width + (encode st.scaleDigits).width + 1) + 1) + 1) + 1) +
      (((encode st.scaleAcc).width + ((encode st.freqAcc).width + (encode st.cAcc).width + 1) + 1) +
       ((encode st.ys).width + ((encode st.M_crt).width + (encode st.coeffs_crt).width + 1) + 1) + 1) + 1 := rfl
  rw [hexp, hinp]
  unfold stateWidthCap
  dsimp only
  omega

private lemma innerFreqRadices_getElem (inp : NodeInput) (j : Fin inp.quadTables.length) :
    (innerFreqRadices inp)[j.val]'(by rw [innerFreqRadices_length]; exact j.isLt) =
      8 * inp.quadTables.length * ((inp.quadTables[j.val]'j.isLt).cutoff + 1) := by
  simp only [innerFreqRadices, List.getElem_map]

/-- Helper: validity of an odometer-decoded state with fixed outer fields. -/
private lemma valid_of_fields_aux {inp : NodeInput} (hV : inp.Valid)
    {primes : List ℕ} (hpr : primes = auxPrimes inp)
    {pIdx ℓ xIdx cIdx : ℕ} (hp : pIdx < primes.length)
    (hℓ_eq : primes.getD pIdx 3 = ℓ)
    (hx : xIdx < inp.degBound + 1)
    (hc : cIdx < ℓ - 1)
    {fIdx sIdx : ℕ}
    (sA fA cA : ℚ × ℚ) (ys : List ℕ) (M_crt : ℕ) (coeffs_crt : List ℕ) :
    (InnerState.mk false inp primes pIdx xIdx cIdx
      (odometerDecode (innerFreqRadices inp) fIdx)
      (odometerDecode (jwScaleRadices inp) sIdx)
      sA fA cA ys M_crt coeffs_crt).Valid where
  inp_valid := hV
  primes_eq := hpr
  pIdx_le := hp.le
  done_iff := (decide_eq_false (Nat.ne_of_lt hp)).symm
  xIdx_lt := fun _ => hx
  cIdx_lt := fun _ => by dsimp only; rw [hℓ_eq]; exact hc
  freq_len := by dsimp only; rw [odometerDecode_length, innerFreqRadices_length]
  freq_lt := fun j => by
    dsimp only
    have hlt := odometerDecode_lt (innerFreqRadices_pos hV) fIdx ⟨j.val, by rw [innerFreqRadices_length]; exact j.isLt⟩
    rw [innerFreqRadices_getElem] at hlt
    exact hlt
  scale_len := by dsimp only; rw [odometerDecode_length, jwScaleRadices_length]
  scale_lt := fun q => by
    dsimp only
    have hlt := odometerDecode_lt (jwScaleRadices_pos inp) sIdx ⟨q.val, by rw [jwScaleRadices_length]; exact q.isLt⟩
    have hget : (jwScaleRadices inp)[q.val]'(by rw [jwScaleRadices_length]; exact q.isLt) = 1 + 2 * jwLevels inp q := by
      rw [← List.getD_eq_getElem (jwScaleRadices inp) 1, jwScaleRadices_getD]
    rw [hget] at hlt
    exact hlt

private lemma valid_of_fields {inp : NodeInput} (hV : inp.Valid)
    {pIdx ℓ xIdx cIdx : ℕ} (hp : pIdx < (auxPrimes inp).length)
    (hℓ_eq : (auxPrimes inp).getD pIdx 3 = ℓ)
    (hx : xIdx < inp.degBound + 1)
    (hc : cIdx < ℓ - 1)
    {fIdx sIdx : ℕ}
    (sA fA cA : ℚ × ℚ) (ys : List ℕ) (M_crt : ℕ) (coeffs_crt : List ℕ) :
    (InnerState.mk false inp (auxPrimes inp) pIdx xIdx cIdx
      (odometerDecode (innerFreqRadices inp) fIdx)
      (odometerDecode (jwScaleRadices inp) sIdx)
      sA fA cA ys M_crt coeffs_crt).Valid :=
  valid_of_fields_aux hV rfl hp hℓ_eq hx hc sA fA cA ys M_crt coeffs_crt

private lemma list_length_le_width {α : Type} [Pack α] (l : List α) :
    l.length ≤ (encode l).width := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have hcons : (encode (a :: as)).width = (encode a).width + (encode as).width + 1 := rfl
    simp only [List.length_cons]
    omega

/-- Opaque 1-step reduction lemmas for `innerStep` (prevent `whnf` from unfolding `st0` or `auxPrimes`!). -/
private lemma innerStep_anyBaseZero {st : InnerState} {ℓ : ℕ}
    (hdone : st.done = false)
    (hℓ : st.primes.getD st.pIdx 3 = ℓ)
    (hzb : anyBaseZeroMod st.inp ℓ st.xIdx = true) :
    innerStep st = innerFinishPoint st ℓ 0 := by
  unfold innerStep
  simp only [hdone, Bool.false_eq_true, ↓reduceIte, hℓ, hzb]

private lemma innerStep_scaleNext {st : InnerState} {ℓ : ℕ} {nextDigits : List ℕ}
    (hdone : st.done = false)
    (hℓ : st.primes.getD st.pIdx 3 = ℓ)
    (hnb : anyBaseZeroMod st.inp ℓ st.xIdx = false)
    (hsc : odometerNext (jwScaleRadices st.inp) st.scaleDigits = (true, nextDigits)) :
    let alphas := baseDlogs st.inp ℓ (findPrimRoot ℓ) st.xIdx
    let leaf := innerLeafTerm st.inp ℓ st.cIdx alphas st.freqDigits st.scaleDigits
    innerStep st =
      { st with
        scaleDigits := nextDigits
        scaleAcc := dyadicRoundPair (cAdd st.scaleAcc leaf) (innerScalePrec st.inp) } := by
  unfold innerStep
  simp only [hdone, Bool.false_eq_true, ↓reduceIte, hℓ, hnb, hsc]

private lemma innerStep_freqNext {st : InnerState} {ℓ : ℕ} {scZero nextFreq : List ℕ}
    (hdone : st.done = false)
    (hℓ : st.primes.getD st.pIdx 3 = ℓ)
    (hnb : anyBaseZeroMod st.inp ℓ st.xIdx = false)
    (hsc : odometerNext (jwScaleRadices st.inp) st.scaleDigits = (false, scZero))
    (hfr : odometerNext (innerFreqRadices st.inp) st.freqDigits = (true, nextFreq)) :
    let alphas := baseDlogs st.inp ℓ (findPrimRoot ℓ) st.xIdx
    let leaf := innerLeafTerm st.inp ℓ st.cIdx alphas st.freqDigits st.scaleDigits
    let scaleAcc1 := dyadicRoundPair (cAdd st.scaleAcc leaf) (innerScalePrec st.inp)
    let cHat := innerProdCoeff st.inp ℓ st.freqDigits
    innerStep st =
      { st with
        freqDigits := nextFreq
        scaleDigits := odometerZero (jwScaleRadices st.inp)
        scaleAcc := cZero
        freqAcc := dyadicRoundPair (cAdd st.freqAcc (cMul cHat scaleAcc1)) (innerFreqPrec st.inp) } := by
  unfold innerStep
  simp only [hdone, Bool.false_eq_true, ↓reduceIte, hℓ, hnb, hsc, hfr]

private lemma innerStep_cNext {st : InnerState} {ℓ : ℕ} {scZero frZero : List ℕ}
    (hdone : st.done = false)
    (hℓ : st.primes.getD st.pIdx 3 = ℓ)
    (hnb : anyBaseZeroMod st.inp ℓ st.xIdx = false)
    (hsc : odometerNext (jwScaleRadices st.inp) st.scaleDigits = (false, scZero))
    (hfr : odometerNext (innerFreqRadices st.inp) st.freqDigits = (false, frZero))
    (hc : st.cIdx + 1 < ℓ - 1) :
    let g := findPrimRoot ℓ
    let alphas := baseDlogs st.inp ℓ g st.xIdx
    let leaf := innerLeafTerm st.inp ℓ st.cIdx alphas st.freqDigits st.scaleDigits
    let scaleAcc1 := dyadicRoundPair (cAdd st.scaleAcc leaf) (innerScalePrec st.inp)
    let cHat := innerProdCoeff st.inp ℓ st.freqDigits
    let freqAcc1 := dyadicRoundPair (cAdd st.freqAcc (cMul cHat scaleAcc1)) (innerFreqPrec st.inp)
    let wHat := approxFourierWeight ℓ g st.cIdx st.inp.windowPrecM
    innerStep st =
      { st with
        cIdx := st.cIdx + 1
        freqDigits := odometerZero (innerFreqRadices st.inp)
        scaleDigits := odometerZero (jwScaleRadices st.inp)
        scaleAcc := cZero
        freqAcc := cZero
        cAcc := dyadicRoundPair (cAdd st.cAcc (cMul wHat freqAcc1)) innerCPrec } := by
  unfold innerStep
  simp only [hdone, Bool.false_eq_true, ↓reduceIte, hℓ, hnb, hsc, hfr, hc]

private lemma innerStep_cEnd {st : InnerState} {ℓ : ℕ} {scZero frZero : List ℕ}
    (hdone : st.done = false)
    (hℓ : st.primes.getD st.pIdx 3 = ℓ)
    (hnb : anyBaseZeroMod st.inp ℓ st.xIdx = false)
    (hsc : odometerNext (jwScaleRadices st.inp) st.scaleDigits = (false, scZero))
    (hfr : odometerNext (innerFreqRadices st.inp) st.freqDigits = (false, frZero))
    (hc : ¬ (st.cIdx + 1 < ℓ - 1)) :
    let g := findPrimRoot ℓ
    let alphas := baseDlogs st.inp ℓ g st.xIdx
    let leaf := innerLeafTerm st.inp ℓ st.cIdx alphas st.freqDigits st.scaleDigits
    let scaleAcc1 := dyadicRoundPair (cAdd st.scaleAcc leaf) (innerScalePrec st.inp)
    let cHat := innerProdCoeff st.inp ℓ st.freqDigits
    let freqAcc1 := dyadicRoundPair (cAdd st.freqAcc (cMul cHat scaleAcc1)) (innerFreqPrec st.inp)
    let wHat := approxFourierWeight ℓ g st.cIdx st.inp.windowPrecM
    let cAcc1 := dyadicRoundPair (cAdd st.cAcc (cMul wHat freqAcc1)) innerCPrec
    let avgRe := cAcc1.1 / ((ℓ - 1 : ℕ) : ℚ)
    let y := ((roundQToInt avgRe) % (ℓ : ℤ)).toNat
    innerStep st = innerFinishPoint st ℓ y := by
  unfold innerStep
  simp only [hdone, Bool.false_eq_true, ↓reduceIte, hℓ, hnb, hsc, hfr, hc]

end Helpers

/-! ## Section 2: Accuracy & Exactness of One `(pIdx, xIdx)` Point -/

section InnerLoops

open Classical

/-- Uniform bound hypothesis on `(leaf, prodCoeff, fourierWeight)` encoding widths for `inp`. -/
def WidthBoundFor (inp : NodeInput) (W_L : ℕ) : Prop :=
  ∀ ℓ ∈ auxPrimes inp, ∀ x c : ℕ, x ≤ inp.degBound → c < ℓ - 1 →
    ∀ freqDigits scaleDigits : List ℕ,
      freqDigits.length = inp.quadTables.length →
      (∀ j : Fin inp.quadTables.length,
        freqDigits.getD j.val 0 < 8 * inp.quadTables.length * ((inp.quadTables[j.val]'j.isLt).cutoff + 1)) →
      scaleDigits.length = inp.affIntervals.length →
      (∀ q : Fin inp.affIntervals.length, scaleDigits.getD q.val 0 < 1 + 2 * jwLevels inp q) →
      (encode (innerLeafTerm inp ℓ c (baseDlogs inp ℓ (findPrimRoot ℓ) x) freqDigits scaleDigits)).width ≤ W_L ∧
      (encode (innerProdCoeff inp ℓ freqDigits)).width ≤ W_L ∧
      (encode (approxFourierWeight ℓ (findPrimRoot ℓ) c inp.windowPrecM)).width ≤ W_L

private lemma prime_mem_at {inp : NodeInput} {pIdx : ℕ} (hp : pIdx < (auxPrimes inp).length) :
    (auxPrimes inp).getD pIdx 3 ∈ auxPrimes inp := by
  rw [List.getD_eq_getElem _ _ hp]
  exact List.getElem_mem hp

private lemma degBound_lt_prime {inp : NodeInput} {ℓ : ℕ} (hℓ : ℓ ∈ auxPrimes inp) :
    inp.degBound + 1 ≤ ℓ ∧ 2 < ℓ ∧ ℓ ≤ inp.primeSearchLimit ∧ ℓ.Prime := by
  obtain ⟨h1, h2, h3⟩ := (mem_auxPrimes_iff inp ℓ).mp hℓ
  have h1a : inp.degBound < ℓ := lt_of_le_of_lt (le_max_left _ _) h1
  have h1b : 2 < ℓ := lt_of_le_of_lt (le_max_right _ _) h1
  exact ⟨by omega, h1b, h2, h3⟩

/-- **Level 1 (Scale Loop):**
Runs `N_scale - 1` internal scale ticks starting from `scaleDigits = 0, scaleAcc = cZero`,
reaching `scaleDigits = odometerDecode (jwScaleRadices inp) (N_scale - 1)` with `scaleAcc`
equal to `dyadicAccum leafFn (innerScalePrec inp) (N_scale - 1)`.
Also proves `scaleAccFinal := dyadicAccum leafFn (innerScalePrec inp) N_scale` satisfies the
exact `1 / 2 ^ inp.windowPrecM` approximation error bound and coordinate/width bounds! -/
theorem scaleLoop_run {inp : NodeInput} (hV : inp.Valid) {W_L : ℕ} (hWL : WidthBoundFor inp W_L)
    {pIdx ℓ xIdx cIdx fIdx : ℕ}
    (hp : pIdx < (auxPrimes inp).length)
    (hℓ_eq : (auxPrimes inp).getD pIdx 3 = ℓ)
    (hx : xIdx < inp.degBound + 1)
    (hc : cIdx < ℓ - 1)
    (hnb : anyBaseZeroMod inp ℓ xIdx = false)
    {freqAcc cAcc : ℚ × ℚ} {ys : List ℕ} {M_crt : ℕ} {coeffs_crt : List ℕ}
    (hw_fr : (encode freqAcc).width ≤
      4 * (((W_L + (W_L + jwLogNG inp + 1) + 1) + inp.outerLogNf + 1) + 1 + innerFreqPrec inp + 2) + 17)
    (hw_c : (encode cAcc).width ≤
      4 * (((W_L + ((W_L + (W_L + jwLogNG inp + 1) + 1) + inp.outerLogNf + 1) + 1) +
        (inp.primeSearchLimit + 1).size + 1) + 1 + innerCPrec + 2) + 17)
    (hys_len : ys.length ≤ inp.degBound + 1)
    (hys_lt : ∀ y ∈ ys, y ≤ inp.primeSearchLimit + 1)
    (hM_sz : M_crt.size ≤ (inp.primeSearchLimit + 1) * ((inp.primeSearchLimit + 1).size + 1) + 1)
    (hcs_len : coeffs_crt.length = inp.degBound + 1)
    (hcs_le : ∀ r ∈ coeffs_crt, r ≤ M_crt) :
    let alphas := baseDlogs inp ℓ (findPrimRoot ℓ) xIdx
    let fDigits := odometerDecode (innerFreqRadices inp) fIdx
    let N_scale := (jwScaleRadices inp).prod
    let leafFn : ℕ → ℚ × ℚ := fun sIdx =>
      innerLeafTerm inp ℓ cIdx alphas fDigits (odometerDecode (jwScaleRadices inp) sIdx)
    let st0 : InnerState :=
      ⟨false, inp, auxPrimes inp, pIdx, xIdx, cIdx, fDigits, odometerZero (jwScaleRadices inp),
        cZero, freqAcc, cAcc, ys, M_crt, coeffs_crt⟩
    let scaleFinal := dyadicAccum leafFn (innerScalePrec inp) N_scale
    (∀ k < N_scale,
      innerStep^[k] st0 =
        { st0 with
          scaleDigits := odometerDecode (jwScaleRadices inp) k
          scaleAcc := dyadicAccum leafFn (innerScalePrec inp) k } ∧
      (innerStep^[k] st0).done = false ∧
      (innerStep^[k] st0).Valid ∧
      (encode (innerStep^[k] st0)).width ≤ stateWidthCap inp W_L) ∧
    (|(scaleFinal.1 : ℝ)| ≤ (2 : ℝ) ^ (W_L + jwLogNG inp + 1) ∧
     |(scaleFinal.2 : ℝ)| ≤ (2 : ℝ) ^ (W_L + jwLogNG inp + 1)) ∧
    ‖toComplex scaleFinal -
      ∑' z : Fin inp.dim → ℤ,
        if inp.inAffRegion z then
          ECIdentity.HalfGrid.packet
            (affineQuadR (innerGaussA inp) (innerGaussBeta inp) (innerGaussGamma inp) (fun r => (z r : ℝ)))
            (quadPhase (innerPhaseMat inp ℓ cIdx alphas fDigits)
              (innerPhaseLin inp ℓ cIdx alphas fDigits)
              (innerPhaseConst inp ℓ cIdx alphas fDigits) z)
        else 0‖ ≤ 1 / (2 : ℝ) ^ inp.windowPrecM := by
  intro alphas fDigits N_scale leafFn st0 scaleFinal
  have hℓ_mem : ℓ ∈ auxPrimes inp := hℓ_eq ▸ prime_mem_at hp
  obtain ⟨hdeg_le, hℓ_gt2, hℓ_psl, _⟩ := degBound_lt_prime hℓ_mem
  have hN_pos : 0 < N_scale := jwScaleRadices_prod_pos inp
  have hN_le : N_scale ≤ 2 ^ jwLogNG inp := jwScaleRadices_prod_le inp
  have hleaf_coords : ∀ k < N_scale, |((leafFn k).1 : ℝ)| ≤ (2 : ℝ) ^ W_L ∧ |((leafFn k).2 : ℝ)| ≤ (2 : ℝ) ^ W_L := by
    intro k _
    have hbd := hWL ℓ hℓ_mem xIdx cIdx (by omega) hc fDigits (odometerDecode (jwScaleRadices inp) k)
      (by rw [odometerDecode_length, innerFreqRadices_length])
      (fun j => by
        have hlt := odometerDecode_lt (innerFreqRadices_pos hV) fIdx ⟨j.val, by rw [innerFreqRadices_length]; exact j.isLt⟩
        simpa only [innerFreqRadices, List.getElem_map, fDigits] using hlt)
      (by rw [odometerDecode_length, jwScaleRadices_length])
      (fun q => by
        have hlt := odometerDecode_lt (jwScaleRadices_pos inp) k ⟨q.val, by rw [jwScaleRadices_length]; exact q.isLt⟩
        simpa only [jwScaleRadices, List.getElem_map, jwLevels] using hlt)
    have hq := qpair_coords_le_two_pow_width (leafFn k)
    exact ⟨hq.1.trans (pow_le_pow_right₀ (by norm_num) hbd.1),
           hq.2.trans (pow_le_pow_right₀ (by norm_num) hbd.1)⟩
  have hacc_spec := dyadicAccum_spec (prec := innerScalePrec inp) hleaf_coords hN_le
  -- 1. State evolution for `k < N_scale`
  have hevol : ∀ k < N_scale,
      innerStep^[k] st0 =
        { st0 with
          scaleDigits := odometerDecode (jwScaleRadices inp) k
          scaleAcc := dyadicAccum leafFn (innerScalePrec inp) k } := by
    intro k hk
    induction k with
    | zero =>
      simp [st0, odometerDecode_zero, dyadicAccum]
    | succ k ih =>
      have hk' : k < N_scale := by omega
      rw [Function.iterate_succ_apply', ih hk']
      have hnext := odometerNext_decode (jwScaleRadices_pos inp) hk'
      rw [if_pos hk] at hnext
      rw [innerStep_scaleNext (ℓ := ℓ) (nextDigits := odometerDecode (jwScaleRadices inp) (k + 1))]
      · rfl
      · rfl
      · dsimp only [st0]; exact hℓ_eq
      · exact hnb
      · exact hnext
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    have heq := hevol k hk
    rw [heq]
    have hval : ({ st0 with
        scaleDigits := odometerDecode (jwScaleRadices inp) k
        scaleAcc := dyadicAccum leafFn (innerScalePrec inp) k }).Valid :=
      valid_of_fields hV hp hℓ_eq hx hc _ _ _ _ _ _
    refine ⟨rfl, rfl, hval, ?_⟩
    exact innerState_width_le_cap hval rfl (by dsimp only [st0]; omega) (by dsimp only [st0]; omega)
      (by have h := (hacc_spec k hk.le).2.2; omega)
      hw_fr hw_c hys_len hys_lt hM_sz hcs_len hcs_le
  · exact ⟨(hacc_spec N_scale le_rfl).1, (hacc_spec N_scale le_rfl).2.1⟩
  · -- 3. Analytic error bound on `scaleFinal`
    have hacc_err : ‖toComplex scaleFinal - ∑ sIdx ∈ Finset.range N_scale, toComplex (leafFn sIdx)‖ ≤
        1 / (2 : ℝ) ^ (inp.windowPrecM + 5) := by
      have h1 := dyadicAccum_error leafFn (innerScalePrec inp) N_scale
      have hN_r : (N_scale : ℝ) ≤ (2 : ℝ) ^ jwLogNG inp := by exact_mod_cast hN_le
      have h2 : (N_scale : ℝ) / (2 : ℝ) ^ innerScalePrec inp ≤ 1 / (2 : ℝ) ^ (inp.windowPrecM + 5) := by
        unfold innerScalePrec
        rw [div_le_div_iff₀ (pow_pos (by norm_num) _) (pow_pos (by norm_num) _), one_mul]
        rw [show inp.windowPrecM + jwLogNG inp + 5 = jwLogNG inp + (inp.windowPrecM + 5) by omega,
          pow_add (2 : ℝ) (jwLogNG inp) (inp.windowPrecM + 5)]
        exact mul_le_mul_of_nonneg_right hN_r (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (inp.windowPrecM + 5))
      exact h1.trans h2
    obtain ⟨hA_pd, hG_nn, hG_sum, hG_mass⟩ := innerGauss_valid hV
    by_cases haff : inp.affIntervals.length = 0
    · -- Case `d' = 0`: `N_scale = 1`, `leafFn 0 = evalQuadGaussAffine ... (windowPrecM + 1)`
      have hN1 : N_scale = 1 := by
        have hnil : inp.affIntervals = [] := List.eq_nil_of_length_eq_zero haff
        simp [N_scale, jwScaleRadices, hnil]
      have hsum1 : (∑ sIdx ∈ Finset.range N_scale, toComplex (leafFn sIdx)) =
          toComplex (evalQuadGaussAffine (innerGaussA inp) (innerGaussBeta inp) (innerGaussGamma inp)
            (innerPhaseMat inp ℓ cIdx alphas fDigits) (innerPhaseLin inp ℓ cIdx alphas fDigits)
            (innerPhaseConst inp ℓ cIdx alphas fDigits) (inp.windowPrecM + 1)) := by
        rw [hN1, Finset.sum_range_one]
        unfold leafFn innerLeafTerm
        rw [if_pos haff]
      have htsum_eq : (∑' z : Fin inp.dim → ℤ,
          if inp.inAffRegion z then
            ECIdentity.HalfGrid.packet
              (affineQuadR (innerGaussA inp) (innerGaussBeta inp) (innerGaussGamma inp) (fun r => (z r : ℝ)))
              (quadPhase (innerPhaseMat inp ℓ cIdx alphas fDigits)
                (innerPhaseLin inp ℓ cIdx alphas fDigits)
                (innerPhaseConst inp ℓ cIdx alphas fDigits) z)
          else 0) =
        ∑' z : Fin inp.dim → ℤ,
          ((Real.exp (-Real.pi * affineQuadR (innerGaussA inp) (innerGaussBeta inp) (innerGaussGamma inp)
              (fun i => (z i : ℝ))) : ℝ) : ℂ) *
            ee (quadPhase (innerPhaseMat inp ℓ cIdx alphas fDigits)
              (innerPhaseLin inp ℓ cIdx alphas fDigits)
              (innerPhaseConst inp ℓ cIdx alphas fDigits) z) := by
        refine tsum_congr fun z => ?_
        have hin : inp.inAffRegion z := by
          unfold NodeInput.inAffRegion
          intro iv hiv
          have : inp.affIntervals = [] := List.eq_nil_of_length_eq_zero haff
          rw [this] at hiv; exact absurd hiv (List.not_mem_nil)
        rw [if_pos hin]
        simp only [ECIdentity.HalfGrid.packet, ee, neg_mul]
      rw [htsum_eq]
      rw [hsum1] at hacc_err
      have heval := evalQuadGaussAffine_correct hA_pd hG_nn
        (innerPhaseMat inp ℓ cIdx alphas fDigits) (innerPhaseLin inp ℓ cIdx alphas fDigits)
        (innerPhaseConst inp ℓ cIdx alphas fDigits) (inp.windowPrecM + 1)
      have htri := norm_sub_le_norm_sub_add_norm_sub (toComplex scaleFinal)
        (toComplex (evalQuadGaussAffine (innerGaussA inp) (innerGaussBeta inp) (innerGaussGamma inp)
          (innerPhaseMat inp ℓ cIdx alphas fDigits) (innerPhaseLin inp ℓ cIdx alphas fDigits)
          (innerPhaseConst inp ℓ cIdx alphas fDigits) (inp.windowPrecM + 1)))
        (∑' z : Fin inp.dim → ℤ,
          ((Real.exp (-Real.pi * affineQuadR (innerGaussA inp) (innerGaussBeta inp) (innerGaussGamma inp)
              (fun i => (z i : ℝ))) : ℝ) : ℂ) *
            ee (quadPhase (innerPhaseMat inp ℓ cIdx alphas fDigits)
              (innerPhaseLin inp ℓ cIdx alphas fDigits)
              (innerPhaseConst inp ℓ cIdx alphas fDigits) z))
      have hfrac : 1 / (2 : ℝ) ^ (inp.windowPrecM + 5) + 1 / (2 : ℝ) ^ (inp.windowPrecM + 1) ≤
          1 / (2 : ℝ) ^ inp.windowPrecM := by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ inp.windowPrecM := pow_pos (by norm_num) _
        rw [pow_add, pow_add]
        norm_num
        field_simp [hpos.ne']
        norm_num
      linarith only [htri, hacc_err, heval, hfrac]
    · -- Case `d' > 0`: `approxDoubleExt_sum_error`!
      have haff_pos : 0 < inp.affIntervals.length := Nat.pos_of_ne_zero haff
      have hleaf_eq : (∑ sIdx ∈ Finset.range N_scale, toComplex (leafFn sIdx)) =
          ∑ mIdx ∈ Finset.range (jwScaleRadices inp).prod,
            toComplex (approxDoubleExt inp (innerGaussA inp) (innerGaussBeta inp) (innerGaussGamma inp)
              (innerPhaseMat inp ℓ cIdx alphas fDigits) (innerPhaseLin inp ℓ cIdx alphas fDigits)
              (innerPhaseConst inp ℓ cIdx alphas fDigits) (odometerDecode (jwScaleRadices inp) mIdx)) := by
        refine Finset.sum_congr rfl fun sIdx _ => ?_
        unfold leafFn innerLeafTerm
        rw [if_neg haff]
      rw [hleaf_eq] at hacc_err
      have h53 : 1 / (2 : ℝ) ^ (inp.windowPrecM + 5) ≤ 1 / (2 : ℝ) ^ (inp.windowPrecM + 3) :=
        one_div_le_one_div_of_le (pow_pos (by norm_num) _) (pow_le_pow_right₀ (by norm_num) (by omega))
      exact (approxDoubleExt_sum_error hV haff_pos hA_pd hG_nn hG_sum hG_mass
        (innerPhaseMat inp ℓ cIdx alphas fDigits) (innerPhaseLin inp ℓ cIdx alphas fDigits)
        (innerPhaseConst inp ℓ cIdx alphas fDigits) (hacc_err.trans h53)).le

/-- **Level 2 (Frequency Loop):**
Runs `N_freq * N_scale - 1` ticks from `freqDigits = 0, scaleDigits = 0, scaleAcc = 0, freqAcc = 0`,
reaching the final `(fIdx = N_freq - 1, sIdx = N_scale - 1)` tick right before the `cAcc` update,
and proves the resulting `freqFinal` matches `∑ b, C_hat b * S_hat c b` within `1 / 2 ^ (outerP0 + 10)`! -/
theorem freqLoop_run {inp : NodeInput} (hV : inp.Valid) {W_L : ℕ} (hWL : WidthBoundFor inp W_L)
    {pIdx ℓ xIdx cIdx : ℕ}
    (hp : pIdx < (auxPrimes inp).length)
    (hℓ_eq : (auxPrimes inp).getD pIdx 3 = ℓ)
    (hx : xIdx < inp.degBound + 1)
    (hc : cIdx < ℓ - 1)
    (hnb : anyBaseZeroMod inp ℓ xIdx = false)
    {cAcc : ℚ × ℚ} {ys : List ℕ} {M_crt : ℕ} {coeffs_crt : List ℕ}
    (hw_c : (encode cAcc).width ≤
      4 * (((W_L + ((W_L + (W_L + jwLogNG inp + 1) + 1) + inp.outerLogNf + 1) + 1) +
        (inp.primeSearchLimit + 1).size + 1) + 1 + innerCPrec + 2) + 17)
    (hys_len : ys.length ≤ inp.degBound + 1)
    (hys_lt : ∀ y ∈ ys, y ≤ inp.primeSearchLimit + 1)
    (hM_sz : M_crt.size ≤ (inp.primeSearchLimit + 1) * ((inp.primeSearchLimit + 1).size + 1) + 1)
    (hcs_len : coeffs_crt.length = inp.degBound + 1)
    (hcs_le : ∀ r ∈ coeffs_crt, r ≤ M_crt) :
    let alphas := baseDlogs inp ℓ (findPrimRoot ℓ) xIdx
    let N_scale := (jwScaleRadices inp).prod
    let N_freq := (innerFreqRadices inp).prod
    let scaleFinalFn : List ℕ → ℚ × ℚ := fun fDigits =>
      dyadicAccum (fun sIdx => innerLeafTerm inp ℓ cIdx alphas fDigits (odometerDecode (jwScaleRadices inp) sIdx))
        (innerScalePrec inp) N_scale
    let freqTermFn : ℕ → ℚ × ℚ := fun fIdx =>
      let fDigits := odometerDecode (innerFreqRadices inp) fIdx
      cMul (innerProdCoeff inp ℓ fDigits) (scaleFinalFn fDigits)
    let st0 : InnerState :=
      ⟨false, inp, auxPrimes inp, pIdx, xIdx, cIdx,
        odometerZero (innerFreqRadices inp), odometerZero (jwScaleRadices inp),
        cZero, cZero, cAcc, ys, M_crt, coeffs_crt⟩
    let freqFinal := dyadicAccum freqTermFn (innerFreqPrec inp) N_freq
    (∀ f < N_freq,
      innerStep^[f * N_scale] st0 =
        { st0 with
          freqDigits := odometerDecode (innerFreqRadices inp) f
          freqAcc := dyadicAccum freqTermFn (innerFreqPrec inp) f }) ∧
    (∀ t < N_freq * N_scale,
      (innerStep^[t] st0).done = false ∧
      (innerStep^[t] st0).Valid ∧
      (encode (innerStep^[t] st0)).width ≤ stateWidthCap inp W_L) ∧
    (innerStep^[N_freq * N_scale - 1] st0 =
      { st0 with
        freqDigits := odometerDecode (innerFreqRadices inp) (N_freq - 1)
        scaleDigits := odometerDecode (jwScaleRadices inp) (N_scale - 1)
        scaleAcc := dyadicAccum
          (fun sIdx => innerLeafTerm inp ℓ cIdx alphas (odometerDecode (innerFreqRadices inp) (N_freq - 1))
            (odometerDecode (jwScaleRadices inp) sIdx))
          (innerScalePrec inp) (N_scale - 1)
        freqAcc := dyadicAccum freqTermFn (innerFreqPrec inp) (N_freq - 1) }) ∧
    (|(freqFinal.1 : ℝ)| ≤ (2 : ℝ) ^ ((W_L + (W_L + jwLogNG inp + 1) + 1) + inp.outerLogNf + 1) ∧
     |(freqFinal.2 : ℝ)| ≤ (2 : ℝ) ^ ((W_L + (W_L + jwLogNG inp + 1) + 1) + inp.outerLogNf + 1)) ∧
    ‖toComplex freqFinal -
      ∑ b : (∀ j : Fin inp.quadTables.length,
          Fin (DampedFilter.period inp.quadTables.length
            (fun j => (inp.quadTables[j.val]'j.isLt).cutoff) j)),
        toComplex (innerProdCoeff inp ℓ (List.ofFn fun j => (b j).val)) *
          toComplex (scaleFinalFn (List.ofFn fun j => (b j).val))‖ ≤
      1 / (2 : ℝ) ^ (inp.outerP0 + 10) := by
  intro alphas N_scale N_freq scaleFinalFn freqTermFn st0 freqFinal
  have hℓ_mem : ℓ ∈ auxPrimes inp := hℓ_eq ▸ prime_mem_at hp
  obtain ⟨hdeg_le, hℓ_gt2, hℓ_psl, _⟩ := degBound_lt_prime hℓ_mem
  have hNs_pos : 0 < N_scale := jwScaleRadices_prod_pos inp
  have hNf_pos : 0 < N_freq := innerFreqRadices_prod_pos hV
  have hNf_le : N_freq ≤ 2 ^ inp.outerLogNf := innerFreqRadices_prod_le inp
  have hscale_coords : ∀ fIdx < N_freq,
      |((scaleFinalFn (odometerDecode (innerFreqRadices inp) fIdx)).1 : ℝ)| ≤ (2 : ℝ) ^ (W_L + jwLogNG inp + 1) ∧
      |((scaleFinalFn (odometerDecode (innerFreqRadices inp) fIdx)).2 : ℝ)| ≤ (2 : ℝ) ^ (W_L + jwLogNG inp + 1) := by
    intro fIdx _
    have hsc := scaleLoop_run hV hWL hp hℓ_eq hx hc hnb (fIdx := fIdx)
      (freqAcc := cZero) (cAcc := cAcc) (ys := ys) (M_crt := M_crt) (coeffs_crt := coeffs_crt)
      (by have := width_encode_cZero; omega) hw_c hys_len hys_lt hM_sz hcs_len hcs_le
    exact hsc.2.1
  have hterm_coords : ∀ fIdx < N_freq,
      |((freqTermFn fIdx).1 : ℝ)| ≤ (2 : ℝ) ^ (W_L + (W_L + jwLogNG inp + 1) + 1) ∧
      |((freqTermFn fIdx).2 : ℝ)| ≤ (2 : ℝ) ^ (W_L + (W_L + jwLogNG inp + 1) + 1) := by
    intro fIdx hfIdx
    have hbd := hWL ℓ hℓ_mem xIdx cIdx (by omega) hc
      (odometerDecode (innerFreqRadices inp) fIdx) (odometerZero (jwScaleRadices inp))
      (by rw [odometerDecode_length, innerFreqRadices_length])
      (fun j => by
        have hlt := odometerDecode_lt (innerFreqRadices_pos hV) fIdx ⟨j.val, by rw [innerFreqRadices_length]; exact j.isLt⟩
        simpa only [innerFreqRadices, List.getElem_map] using hlt)
      (by simp [odometerZero, jwScaleRadices_length])
      (fun q => by
        have hlt := odometerDecode_lt (jwScaleRadices_pos inp) 0 ⟨q.val, by rw [jwScaleRadices_length]; exact q.isLt⟩
        rw [odometerDecode_zero] at hlt
        simpa only [jwScaleRadices, List.getElem_map, jwLevels] using hlt)
    have hq := qpair_coords_le_two_pow_width (innerProdCoeff inp ℓ (odometerDecode (innerFreqRadices inp) fIdx))
    have hc_bd : |((innerProdCoeff inp ℓ (odometerDecode (innerFreqRadices inp) fIdx)).1 : ℝ)| ≤ (2 : ℝ) ^ W_L ∧
        |((innerProdCoeff inp ℓ (odometerDecode (innerFreqRadices inp) fIdx)).2 : ℝ)| ≤ (2 : ℝ) ^ W_L :=
      ⟨hq.1.trans (pow_le_pow_right₀ (by norm_num) hbd.2.1),
       hq.2.trans (pow_le_pow_right₀ (by norm_num) hbd.2.1)⟩
    exact cMul_coords_le hc_bd (hscale_coords fIdx hfIdx)
  have hfacc_spec := dyadicAccum_spec (prec := innerFreqPrec inp) hterm_coords hNf_le
  -- 1. Block-start evolution `f * N_scale` + interior ticks `[f * N_scale, (f + 1) * N_scale)`
  have hevol : ∀ f < N_freq,
      innerStep^[f * N_scale] st0 =
        { st0 with
          freqDigits := odometerDecode (innerFreqRadices inp) f
          freqAcc := dyadicAccum freqTermFn (innerFreqPrec inp) f } := by
    intro f hf
    induction f with
    | zero =>
      simp [st0, odometerDecode_zero, dyadicAccum]
    | succ f ih =>
      have hf' : f < N_freq := by omega
      have hstf := ih hf'
      have hw_frf : (encode (dyadicAccum freqTermFn (innerFreqPrec inp) f)).width ≤
          4 * (((W_L + (W_L + jwLogNG inp + 1) + 1) + inp.outerLogNf + 1) + 1 + innerFreqPrec inp + 2) + 17 := by
        have h := (hfacc_spec f hf'.le).2.2; omega
      have hsc := scaleLoop_run hV hWL hp hℓ_eq hx hc hnb (fIdx := f)
        (freqAcc := dyadicAccum freqTermFn (innerFreqPrec inp) f)
        (cAcc := cAcc) (ys := ys) (M_crt := M_crt) (coeffs_crt := coeffs_crt)
        hw_frf hw_c hys_len hys_lt hM_sz hcs_len hcs_le
      have hlast := (hsc.1 (N_scale - 1) (by omega)).1
      have hsplit : (f + 1) * N_scale = 1 + ((N_scale - 1) + f * N_scale) := by
        have : (f + 1) * N_scale = f * N_scale + N_scale := by ring
        omega
      rw [hsplit, Function.iterate_add_apply, Function.iterate_add_apply, hstf]
      change innerStep (innerStep^[N_scale - 1] _) = _
      rw [hlast]
      -- Now apply the single tick at `(f, N_scale - 1)` where `scaleStep.1 = false` and `freqStep.1 = true`!
      have hsc_next := odometerNext_decode (jwScaleRadices_pos inp) (idx := N_scale - 1) (by omega)
      have hfr_next := odometerNext_decode (innerFreqRadices_pos hV) hf'
      have hsc_end : ¬ (N_scale - 1 + 1 < N_scale) := by omega
      have hfr_go : f + 1 < N_freq := hf
      rw [if_neg hsc_end] at hsc_next
      rw [if_pos hfr_go] at hfr_next
      have hacc_eq : dyadicRoundPair
          (cAdd (dyadicAccum (fun sIdx => innerLeafTerm inp ℓ cIdx alphas (odometerDecode (innerFreqRadices inp) f)
            (odometerDecode (jwScaleRadices inp) sIdx)) (innerScalePrec inp) (N_scale - 1))
            (innerLeafTerm inp ℓ cIdx alphas (odometerDecode (innerFreqRadices inp) f)
              (odometerDecode (jwScaleRadices inp) (N_scale - 1))))
          (innerScalePrec inp) = scaleFinalFn (odometerDecode (innerFreqRadices inp) f) := by
        have hNs1 : N_scale = (N_scale - 1) + 1 := by omega
        conv_rhs => unfold scaleFinalFn; rw [hNs1, dyadicAccum]
      rw [innerStep_freqNext (ℓ := ℓ) (scZero := odometerZero (jwScaleRadices inp))
        (nextFreq := odometerDecode (innerFreqRadices inp) (f + 1))]
      · dsimp only; rw [hacc_eq]; rfl
      · rfl
      · dsimp only [st0]; exact hℓ_eq
      · exact hnb
      · exact hsc_next
      · exact hfr_next
  refine ⟨hevol, ?_, ?_, ?_, ?_⟩
  · -- 2. Validity & width bound for all `t < N_freq * N_scale`
    intro t ht
    let f := t / N_scale
    let s := t % N_scale
    have hf : f < N_freq := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hs : s < N_scale := Nat.mod_lt t hNs_pos
    have ht_eq : t = s + f * N_scale := by
      have hdm := Nat.div_add_mod t N_scale
      dsimp only [f, s]
      rw [mul_comm (t / N_scale)]
      omega
    have hw_frf : (encode (dyadicAccum freqTermFn (innerFreqPrec inp) f)).width ≤
        4 * (((W_L + (W_L + jwLogNG inp + 1) + 1) + inp.outerLogNf + 1) + 1 + innerFreqPrec inp + 2) + 17 := by
      have h := (hfacc_spec f hf.le).2.2; omega
    have hsc := scaleLoop_run hV hWL hp hℓ_eq hx hc hnb (fIdx := f)
      (freqAcc := dyadicAccum freqTermFn (innerFreqPrec inp) f)
      (cAcc := cAcc) (ys := ys) (M_crt := M_crt) (coeffs_crt := coeffs_crt)
      hw_frf hw_c hys_len hys_lt hM_sz hcs_len hcs_le
    rw [ht_eq, Function.iterate_add_apply, hevol f hf]
    exact (hsc.1 s hs).2
  · -- 3. Exact state at `N_freq * N_scale - 1`
    have hsplit : N_freq * N_scale - 1 = (N_scale - 1) + (N_freq - 1) * N_scale := by
      have hmul : N_freq * N_scale = (N_freq - 1) * N_scale + N_scale := by
        conv_lhs => rw [show N_freq = (N_freq - 1) + 1 by omega, add_mul, one_mul]
      omega
    have hw_frf : (encode (dyadicAccum freqTermFn (innerFreqPrec inp) (N_freq - 1))).width ≤
        4 * (((W_L + (W_L + jwLogNG inp + 1) + 1) + inp.outerLogNf + 1) + 1 + innerFreqPrec inp + 2) + 17 := by
      have h := (hfacc_spec (N_freq - 1) (by omega)).2.2; omega
    have hsc := scaleLoop_run hV hWL hp hℓ_eq hx hc hnb (fIdx := N_freq - 1)
      (freqAcc := dyadicAccum freqTermFn (innerFreqPrec inp) (N_freq - 1))
      (cAcc := cAcc) (ys := ys) (M_crt := M_crt) (coeffs_crt := coeffs_crt)
      hw_frf hw_c hys_len hys_lt hM_sz hcs_len hcs_le
    rw [hsplit, Function.iterate_add_apply, hevol (N_freq - 1) (by omega)]
    have hlast := (hsc.1 (N_scale - 1) (by omega)).1
    dsimp only [st0] at hlast ⊢
    exact hlast
  · exact ⟨(hfacc_spec N_freq le_rfl).1, (hfacc_spec N_freq le_rfl).2.1⟩
  · -- 5. Accuracy of `freqFinal`
    have h1 := dyadicAccum_error freqTermFn (innerFreqPrec inp) N_freq
    have hbij' : (∑ fIdx ∈ Finset.range N_freq, toComplex (freqTermFn fIdx)) =
        ∑ b : (∀ j : Fin inp.quadTables.length,
            Fin (DampedFilter.period inp.quadTables.length
              (fun j => (inp.quadTables[j.val]'j.isLt).cutoff) j)),
          toComplex (innerProdCoeff inp ℓ (List.ofFn fun j => (b j).val)) *
            toComplex (scaleFinalFn (List.ofFn fun j => (b j).val)) := by
      have h := sum_range_innerFreq_bij hV (fun fDigits =>
        toComplex (innerProdCoeff inp ℓ fDigits) * toComplex (scaleFinalFn fDigits))
      rw [← h]
      refine Finset.sum_congr rfl fun fIdx _ => by
        dsimp only [freqTermFn]
        exact toComplex_cMul _ _
    rw [← hbij']
    have hNf_r : (N_freq : ℝ) ≤ (2 : ℝ) ^ inp.outerLogNf := by exact_mod_cast hNf_le
    have h2 : (N_freq : ℝ) / (2 : ℝ) ^ innerFreqPrec inp ≤ 1 / (2 : ℝ) ^ (inp.outerP0 + 10) := by
      unfold innerFreqPrec
      rw [div_le_div_iff₀ (pow_pos (by norm_num) _) (pow_pos (by norm_num) _), one_mul]
      rw [show inp.outerP0 + inp.outerLogNf + 10 = inp.outerLogNf + (inp.outerP0 + 10) by omega,
        pow_add (2 : ℝ) inp.outerLogNf (inp.outerP0 + 10)]
      exact mul_le_mul_of_nonneg_right hNf_r (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (inp.outerP0 + 10))
    exact h1.trans h2

/-- **Level 3 (`c` Loop — Nonzero Base Point):**
Runs `(ℓ - 1) * N_freq * N_scale` ticks when `anyBaseZeroMod inp ℓ xIdx = false`, finishing with
`innerFinishPoint st0 ℓ y` where `y < ℓ` and `(y : ZMod ℓ) = ((nodeTargetPoly inp).map _).eval (xIdx : ZMod ℓ)`! -/
theorem cLoop_run {inp : NodeInput} (hV : inp.Valid) {W_L : ℕ} (hWL : WidthBoundFor inp W_L)
    {pIdx ℓ xIdx : ℕ}
    (hp : pIdx < (auxPrimes inp).length)
    (hℓ_eq : (auxPrimes inp).getD pIdx 3 = ℓ)
    (hx : xIdx < inp.degBound + 1)
    (hnb : anyBaseZeroMod inp ℓ xIdx = false)
    {ys : List ℕ} {M_crt : ℕ} {coeffs_crt : List ℕ}
    (hys_len : ys.length ≤ inp.degBound + 1)
    (hys_lt : ∀ y ∈ ys, y ≤ inp.primeSearchLimit + 1)
    (hM_sz : M_crt.size ≤ (inp.primeSearchLimit + 1) * ((inp.primeSearchLimit + 1).size + 1) + 1)
    (hcs_len : coeffs_crt.length = inp.degBound + 1)
    (hcs_le : ∀ r ∈ coeffs_crt, r ≤ M_crt) :
    let N_scale := (jwScaleRadices inp).prod
    let N_freq := (innerFreqRadices inp).prod
    let T_x := (ℓ - 1) * (N_freq * N_scale)
    let st0 : InnerState :=
      ⟨false, inp, auxPrimes inp, pIdx, xIdx, 0,
        odometerZero (innerFreqRadices inp), odometerZero (jwScaleRadices inp),
        cZero, cZero, cZero, ys, M_crt, coeffs_crt⟩
    ∃ y < ℓ,
      ((y : ℕ) : ZMod ℓ) = ((nodeTargetPoly inp).map (Int.castRingHom (ZMod ℓ))).eval (xIdx : ZMod ℓ) ∧
      innerStep^[T_x] st0 = innerFinishPoint st0 ℓ y ∧
      (∀ t < T_x,
        (innerStep^[t] st0).done = false ∧
        (innerStep^[t] st0).Valid ∧
        (encode (innerStep^[t] st0)).width ≤ stateWidthCap inp W_L) := by
  intro N_scale N_freq T_x st0
  have hℓ_mem : ℓ ∈ auxPrimes inp := hℓ_eq ▸ prime_mem_at hp
  obtain ⟨hdeg_le, hℓ_gt2, hℓ_psl, hℓ_pr⟩ := degBound_lt_prime hℓ_mem
  have hm : 0 < ℓ - 1 := by omega
  have hNs_pos : 0 < N_scale := jwScaleRadices_prod_pos inp
  have hNf_pos : 0 < N_freq := innerFreqRadices_prod_pos hV
  have hB_pos : 0 < N_freq * N_scale := Nat.mul_pos hNf_pos hNs_pos
  let g := findPrimRoot ℓ
  let alphas := baseDlogs inp ℓ g xIdx
  let scaleFinalFn : ℕ → List ℕ → ℚ × ℚ := fun c fDigits =>
    dyadicAccum (fun sIdx => innerLeafTerm inp ℓ c alphas fDigits (odometerDecode (jwScaleRadices inp) sIdx))
      (innerScalePrec inp) N_scale
  let freqFinalFn : ℕ → ℚ × ℚ := fun c =>
    dyadicAccum (fun fIdx =>
      let fDigits := odometerDecode (innerFreqRadices inp) fIdx
      cMul (innerProdCoeff inp ℓ fDigits) (scaleFinalFn c fDigits)) (innerFreqPrec inp) N_freq
  let cTermFn : ℕ → ℚ × ℚ := fun c =>
    cMul (approxFourierWeight ℓ g c inp.windowPrecM) (freqFinalFn c)
  let cFinal := dyadicAccum cTermFn innerCPrec (ℓ - 1)
  have hM_le_pow : ℓ - 1 ≤ 2 ^ (inp.primeSearchLimit + 1).size :=
    ((by omega : ℓ - 1 < inp.primeSearchLimit + 1).trans (Nat.lt_size_self _)).le
  have hterm_coords : ∀ c < ℓ - 1,
      |((cTermFn c).1 : ℝ)| ≤ (2 : ℝ) ^ (W_L + ((W_L + (W_L + jwLogNG inp + 1) + 1) + inp.outerLogNf + 1) + 1) ∧
      |((cTermFn c).2 : ℝ)| ≤ (2 : ℝ) ^ (W_L + ((W_L + (W_L + jwLogNG inp + 1) + 1) + inp.outerLogNf + 1) + 1) := by
    intro c hc
    have hfr := freqLoop_run hV hWL hp hℓ_eq hx hc hnb (cAcc := cZero) (ys := ys) (M_crt := M_crt) (coeffs_crt := coeffs_crt)
      (by have := width_encode_cZero; omega) hys_len hys_lt hM_sz hcs_len hcs_le
    have hbd := hWL ℓ hℓ_mem xIdx c (by omega) hc
      (odometerZero (innerFreqRadices inp)) (odometerZero (jwScaleRadices inp))
      (by simp [odometerZero, innerFreqRadices_length])
      (fun j => by
        have hlt := odometerDecode_lt (innerFreqRadices_pos hV) 0 ⟨j.val, by rw [innerFreqRadices_length]; exact j.isLt⟩
        rw [odometerDecode_zero] at hlt
        simpa only [innerFreqRadices, List.getElem_map] using hlt)
      (by simp [odometerZero, jwScaleRadices_length])
      (fun q => by
        have hlt := odometerDecode_lt (jwScaleRadices_pos inp) 0 ⟨q.val, by rw [jwScaleRadices_length]; exact q.isLt⟩
        rw [odometerDecode_zero] at hlt
        simpa only [jwScaleRadices, List.getElem_map, jwLevels] using hlt)
    have hq := qpair_coords_le_two_pow_width (approxFourierWeight ℓ g c inp.windowPrecM)
    have hw_bd : |((approxFourierWeight ℓ g c inp.windowPrecM).1 : ℝ)| ≤ (2 : ℝ) ^ W_L ∧
        |((approxFourierWeight ℓ g c inp.windowPrecM).2 : ℝ)| ≤ (2 : ℝ) ^ W_L :=
      ⟨hq.1.trans (pow_le_pow_right₀ (by norm_num) hbd.2.2),
       hq.2.trans (pow_le_pow_right₀ (by norm_num) hbd.2.2)⟩
    exact cMul_coords_le hw_bd hfr.2.2.2.1
  have hcacc_spec := dyadicAccum_spec (prec := innerCPrec) hterm_coords hM_le_pow
  -- 1. Block-start evolution `c * (N_freq * N_scale)`
  have hevol : ∀ c < ℓ - 1,
      innerStep^[c * (N_freq * N_scale)] st0 =
        { st0 with cIdx := c, cAcc := dyadicAccum cTermFn innerCPrec c } := by
    intro c hc
    induction c with
    | zero =>
      simp [st0, dyadicAccum]
    | succ c ih =>
      have hc' : c < ℓ - 1 := by omega
      have hstc := ih hc'
      have hw_cc : (encode (dyadicAccum cTermFn innerCPrec c)).width ≤
          4 * (((W_L + ((W_L + (W_L + jwLogNG inp + 1) + 1) + inp.outerLogNf + 1) + 1) +
            (inp.primeSearchLimit + 1).size + 1) + 1 + innerCPrec + 2) + 17 := by
        have h := (hcacc_spec c hc'.le).2.2; omega
      have hfr := freqLoop_run hV hWL hp hℓ_eq hx hc' hnb
        (cAcc := dyadicAccum cTermFn innerCPrec c) (ys := ys) (M_crt := M_crt) (coeffs_crt := coeffs_crt)
        hw_cc hys_len hys_lt hM_sz hcs_len hcs_le
      have hlast := hfr.2.2.1
      have hsplit : (c + 1) * (N_freq * N_scale) = 1 + ((N_freq * N_scale - 1) + c * (N_freq * N_scale)) := by
        have : (c + 1) * (N_freq * N_scale) = c * (N_freq * N_scale) + N_freq * N_scale := by ring
        omega
      rw [hsplit, Function.iterate_add_apply, Function.iterate_add_apply, hstc]
      change innerStep (innerStep^[N_freq * N_scale - 1] _) = _
      rw [hlast]
      have hsc_next := odometerNext_decode (jwScaleRadices_pos inp) (idx := N_scale - 1) (by omega)
      have hfr_next := odometerNext_decode (innerFreqRadices_pos hV) (idx := N_freq - 1) (by omega)
      rw [if_neg (by omega)] at hsc_next
      rw [if_neg (by omega)] at hfr_next
      have hsc_eq : dyadicRoundPair
          (cAdd (dyadicAccum (fun sIdx => innerLeafTerm inp ℓ c alphas
            (odometerDecode (innerFreqRadices inp) (N_freq - 1))
            (odometerDecode (jwScaleRadices inp) sIdx)) (innerScalePrec inp) (N_scale - 1))
            (innerLeafTerm inp ℓ c alphas (odometerDecode (innerFreqRadices inp) (N_freq - 1))
              (odometerDecode (jwScaleRadices inp) (N_scale - 1))))
          (innerScalePrec inp) = scaleFinalFn c (odometerDecode (innerFreqRadices inp) (N_freq - 1)) := by
        have hNs1 : N_scale = (N_scale - 1) + 1 := by omega
        conv_rhs => unfold scaleFinalFn; rw [hNs1, dyadicAccum]
      have hfr_eq : dyadicRoundPair
          (cAdd (dyadicAccum (fun fIdx =>
            let fDigits := odometerDecode (innerFreqRadices inp) fIdx
            cMul (innerProdCoeff inp ℓ fDigits) (scaleFinalFn c fDigits)) (innerFreqPrec inp) (N_freq - 1))
            (cMul (innerProdCoeff inp ℓ (odometerDecode (innerFreqRadices inp) (N_freq - 1)))
              (scaleFinalFn c (odometerDecode (innerFreqRadices inp) (N_freq - 1)))))
          (innerFreqPrec inp) = freqFinalFn c := by
        have hNf1 : N_freq = (N_freq - 1) + 1 := by omega
        conv_rhs => unfold freqFinalFn; rw [hNf1, dyadicAccum]
      rw [innerStep_cNext (ℓ := ℓ) (scZero := odometerZero (jwScaleRadices inp))
        (frZero := odometerZero (innerFreqRadices inp))]
      · dsimp only; rw [hsc_eq, hfr_eq]; rfl
      · rfl
      · dsimp only [st0]; exact hℓ_eq
      · exact hnb
      · exact hsc_next
      · exact hfr_next
      · exact hc
  -- 2. Final tick at `(ℓ - 1) * (N_freq * N_scale)`
  let avgRe : ℚ := cFinal.1 / ((ℓ - 1 : ℕ) : ℚ)
  let y : ℕ := (roundQToInt avgRe % (ℓ : ℤ)).toNat
  have hy_lt : y < ℓ := by
    have hℓ_posZ : (0 : ℤ) < (ℓ : ℤ) := Nat.cast_pos.mpr hℓ_pr.pos
    have hlt := Int.emod_lt_of_pos (roundQToInt avgRe) hℓ_posZ
    have hnn := Int.emod_nonneg (roundQToInt avgRe) hℓ_posZ.ne'
    dsimp only [y]; omega
  have hfinal_state : innerStep^[T_x] st0 = innerFinishPoint st0 ℓ y := by
    have hsplit : T_x = 1 + ((N_freq * N_scale - 1) + (ℓ - 1 - 1) * (N_freq * N_scale)) := by
      have : T_x = (ℓ - 1 - 1) * (N_freq * N_scale) + N_freq * N_scale := by
        dsimp only [T_x]
        conv_lhs => rw [show ℓ - 1 = (ℓ - 1 - 1) + 1 by omega, add_mul, one_mul]
      omega
    have hw_cc : (encode (dyadicAccum cTermFn innerCPrec (ℓ - 1 - 1))).width ≤
        4 * (((W_L + ((W_L + (W_L + jwLogNG inp + 1) + 1) + inp.outerLogNf + 1) + 1) +
          (inp.primeSearchLimit + 1).size + 1) + 1 + innerCPrec + 2) + 17 := by
      have h := (hcacc_spec (ℓ - 1 - 1) (by omega)).2.2; omega
    have hfr := freqLoop_run hV hWL hp hℓ_eq hx (cIdx := ℓ - 1 - 1) (by omega) hnb
      (cAcc := dyadicAccum cTermFn innerCPrec (ℓ - 1 - 1))
      (ys := ys) (M_crt := M_crt) (coeffs_crt := coeffs_crt)
      hw_cc hys_len hys_lt hM_sz hcs_len hcs_le
    rw [hsplit, Function.iterate_add_apply, Function.iterate_add_apply, hevol (ℓ - 1 - 1) (by omega)]
    change innerStep (innerStep^[N_freq * N_scale - 1] _) = _
    rw [hfr.2.2.1]
    have hsc_next := odometerNext_decode (jwScaleRadices_pos inp) (idx := N_scale - 1) (by omega)
    have hfr_next := odometerNext_decode (innerFreqRadices_pos hV) (idx := N_freq - 1) (by omega)
    rw [if_neg (by omega)] at hsc_next
    rw [if_neg (by omega)] at hfr_next
    have hsc_eq : dyadicRoundPair
        (cAdd (dyadicAccum (fun sIdx => innerLeafTerm inp ℓ (ℓ - 1 - 1) alphas
          (odometerDecode (innerFreqRadices inp) (N_freq - 1))
          (odometerDecode (jwScaleRadices inp) sIdx)) (innerScalePrec inp) (N_scale - 1))
          (innerLeafTerm inp ℓ (ℓ - 1 - 1) alphas (odometerDecode (innerFreqRadices inp) (N_freq - 1))
            (odometerDecode (jwScaleRadices inp) (N_scale - 1))))
        (innerScalePrec inp) = scaleFinalFn (ℓ - 1 - 1) (odometerDecode (innerFreqRadices inp) (N_freq - 1)) := by
      have hNs1 : N_scale = (N_scale - 1) + 1 := by omega
      conv_rhs => unfold scaleFinalFn; rw [hNs1, dyadicAccum]
    have hfr_eq : dyadicRoundPair
        (cAdd (dyadicAccum (fun fIdx =>
          let fDigits := odometerDecode (innerFreqRadices inp) fIdx
          cMul (innerProdCoeff inp ℓ fDigits) (scaleFinalFn (ℓ - 1 - 1) fDigits)) (innerFreqPrec inp) (N_freq - 1))
          (cMul (innerProdCoeff inp ℓ (odometerDecode (innerFreqRadices inp) (N_freq - 1)))
            (scaleFinalFn (ℓ - 1 - 1) (odometerDecode (innerFreqRadices inp) (N_freq - 1)))))
        (innerFreqPrec inp) = freqFinalFn (ℓ - 1 - 1) := by
      have hNf1 : N_freq = (N_freq - 1) + 1 := by omega
      conv_rhs => unfold freqFinalFn; rw [hNf1, dyadicAccum]
    have hc_eq : dyadicRoundPair
        (cAdd (dyadicAccum cTermFn innerCPrec (ℓ - 1 - 1)) (cTermFn (ℓ - 1 - 1))) innerCPrec = cFinal := by
      have hm1 : ℓ - 1 = (ℓ - 1 - 1) + 1 := by omega
      conv_rhs => dsimp only [cFinal]; rw [hm1, dyadicAccum]
    have hnot : ¬ (ℓ - 1 - 1 + 1 < ℓ - 1) := by omega
    rw [innerStep_cEnd (ℓ := ℓ) (scZero := odometerZero (jwScaleRadices inp))
      (frZero := odometerZero (innerFreqRadices inp))]
    swap; · rfl
    swap; · dsimp only [st0]; exact hℓ_eq
    swap; · exact hnb
    swap; · exact hsc_next
    swap; · exact hfr_next
    swap; · exact hnot
    dsimp only
    rw [hsc_eq, hfr_eq]
    have hfinish_eq : ∀ s1 s2 : InnerState,
        s1.inp = s2.inp → s1.primes = s2.primes → s1.pIdx = s2.pIdx → s1.xIdx = s2.xIdx →
        s1.ys = s2.ys → s1.M_crt = s2.M_crt → s1.coeffs_crt = s2.coeffs_crt →
        s1.done = s2.done →
        innerFinishPoint s1 ℓ y = innerFinishPoint s2 ℓ y := by
      intro s1 s2 h1 h2 h3 h4 h5 h6 h7 h8
      unfold innerFinishPoint
      dsimp only
      split_ifs <;> simp_all
    change innerFinishPoint _ ℓ (((roundQToInt ((dyadicRoundPair
      (cAdd (dyadicAccum cTermFn innerCPrec (ℓ - 1 - 1)) (cTermFn (ℓ - 1 - 1))) innerCPrec).1 /
      ((ℓ - 1 : ℕ) : ℚ))) % (ℓ : ℤ)).toNat) = innerFinishPoint st0 ℓ y
    rw [hc_eq]
    exact hfinish_eq _ st0 rfl rfl rfl rfl rfl rfl rfl rfl
  -- 3. Exactness of `y` via `InnerMath.innerEvalAtX_exact`!
  have hy_exact : ((y : ℕ) : ZMod ℓ) = ((nodeTargetPoly inp).map (Int.castRingHom (ZMod ℓ))).eval (xIdx : ZMod ℓ) := by
    let BType := ∀ j : Fin inp.quadTables.length,
      Fin (DampedFilter.period inp.quadTables.length (fun j => (inp.quadTables[j.val]'j.isLt).cutoff) j)
    let S_hat : ℕ → BType → ℂ := fun c b =>
      toComplex (scaleFinalFn c (List.ofFn fun j => (b j).val))
    let C_hat : BType → ℂ := fun b =>
      toComplex (innerProdCoeff inp ℓ (List.ofFn fun j => (b j).val))
    let W_hat : ℕ → ℂ := fun c =>
      toComplex (approxFourierWeight ℓ g c inp.windowPrecM)
    let finalAvg : ℂ := toComplex cFinal / ((ℓ - 1 : ℕ) : ℂ)
    have hW_err : ∀ c < ℓ - 1,
        ‖W_hat c - ECIdentity.Fourier.weight (ℓ - 1) (ee (1 / ((ℓ - 1 : ℕ) : ℝ)))
          (ECIdentity.Fourier.representatives ((findPrimRoot ℓ : ℕ) : ZMod ℓ)) c‖ ≤
          1 / (2 : ℝ) ^ inp.windowPrecM := fun c _ =>
      approxFourierWeight_error hℓ_pr c inp.windowPrecM
    have hC_err : ∀ b : BType,
        ‖C_hat b - DampedFilter.prodCoeff (inp.outerPf : ℝ)
          (fun j : Fin inp.quadTables.length => (inp.quadTables[j.val]'j.isLt).cutoff)
          (fun j v => ((((inp.quadTables[j.val]'j.isLt).weights.getD v 0 % (ℓ : ℤ)).toNat : ℕ) : ℝ)) b‖ ≤
          1 / (2 : ℝ) ^ inp.windowPrecM := by
      intro b
      let bs : List ℕ := List.ofFn fun j : Fin inp.quadTables.length => (b j).val
      have hlen_c : (innerCutoffs inp).length = inp.quadTables.length := by simp [innerCutoffs]
      have hhmL : ∀ i : Fin (innerCutoffs inp).length,
          (innerCutoffs inp).getD i.val 0 < (innerFreqRadices inp).getD i.val 1 := by
        intro i
        have hi : i.val < inp.quadTables.length := by omega
        rw [List.getD_eq_getElem (innerCutoffs inp) _ (by simp [innerCutoffs, hi]),
          List.getD_eq_getElem (innerFreqRadices inp) _ (by simp [innerFreqRadices, hi])]
        simp only [innerCutoffs, innerFreqRadices, List.getElem_map]
        have hh := hV.tables_nonempty
        nlinarith only [hh]
      have hhbL : ∀ i : Fin (innerCutoffs inp).length,
          bs.getD i.val 0 < (innerFreqRadices inp).getD i.val 1 := by
        intro i
        have hi : i.val < inp.quadTables.length := by omega
        rw [List.getD_eq_getElem bs _ (by simp [bs, hi]),
          List.getD_eq_getElem (innerFreqRadices inp) _ (by simp [innerFreqRadices, hi])]
        simp only [bs, List.getElem_ofFn, innerFreqRadices, List.getElem_map]
        exact (b ⟨i.val, hi⟩).isLt
      have hha : ∀ i : Fin (innerCutoffs inp).length, ∀ j ≤ (innerCutoffs inp).getD i.val 0,
          |((innerModWeights inp ℓ).getD i.val []).getD j 0| ≤ (2 : ℤ) ^ (inp.primeSearchLimit + 1).size := by
        intro i j _
        have hi : i.val < inp.quadTables.length := by omega
        rw [List.getD_eq_getElem (innerModWeights inp ℓ) _ (by simp [innerModWeights, hi])]
        simp only [innerModWeights, List.getElem_map]
        by_cases hj : j < (inp.quadTables[i.val]'hi).weights.length
        · rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, abs_of_nonneg (Nat.cast_nonneg _)]
          have hℓ_posZ : (0 : ℤ) < (ℓ : ℤ) := Nat.cast_pos.mpr hℓ_pr.pos
          have hlt := Int.emod_lt_of_pos ((inp.quadTables[i.val]'hi).weights[j]'hj) hℓ_posZ
          have hnn := Int.emod_nonneg ((inp.quadTables[i.val]'hi).weights[j]'hj) hℓ_posZ.ne'
          have h1 : (((inp.quadTables[i.val]'hi).weights[j]'hj % (ℓ : ℤ)).toNat : ℕ) < ℓ := by omega
          have h2 : ℓ < 2 ^ (inp.primeSearchLimit + 1).size :=
            (Nat.lt_succ_of_le hℓ_psl).trans (Nat.lt_size_self _)
          exact_mod_cast (h1.trans h2).le
        · rw [List.getD_eq_default _ _ (by simp only [List.length_map]; exact Nat.le_of_not_lt hj)]
          simp only [abs_zero]
          exact pow_nonneg (by norm_num) _
      have hhq : inp.windowPrecM + (innerCutoffs inp).length * (5 * inp.outerPf + (inp.primeSearchLimit + 1).size + 2) +
          (innerCutoffs inp).length.size + 4 ≤ innerAxisPrec inp := by
        simp only [innerCutoffs, innerAxisPrec, List.length_map]; omega
      have herr := approxProdCoeff_error hhmL hhbL hha hhq
      have hprod_eq : (∏ i : Fin (innerCutoffs inp).length,
          DampedFilter.axisCoeff (inp.outerPf : ℝ) ((innerFreqRadices inp).getD i.val 1)
            ((innerCutoffs inp).getD i.val 0)
            (fun j => (((innerModWeights inp ℓ).getD i.val []).getD j 0 : ℝ)) ⟨bs.getD i.val 0, hhbL i⟩) =
        DampedFilter.prodCoeff (inp.outerPf : ℝ)
          (fun j : Fin inp.quadTables.length => (inp.quadTables[j.val]'j.isLt).cutoff)
          (fun j v => ((((inp.quadTables[j.val]'j.isLt).weights.getD v 0 % (ℓ : ℤ)).toNat : ℕ) : ℝ)) b := by
        unfold DampedFilter.prodCoeff
        refine Fintype.prod_equiv (finCongr hlen_c) _ _ fun i => ?_
        have hi : i.val < inp.quadTables.length := by omega
        have h1 : (innerFreqRadices inp).getD i.val 1 =
            DampedFilter.period inp.quadTables.length (fun j => (inp.quadTables[j.val]'j.isLt).cutoff) (finCongr hlen_c i) := by
          rw [List.getD_eq_getElem (innerFreqRadices inp) _ (by simp [innerFreqRadices, hi])]
          simp [innerFreqRadices, DampedFilter.period]
        have h2 : (innerCutoffs inp).getD i.val 0 = (inp.quadTables[i.val]'hi).cutoff := by
          rw [List.getD_eq_getElem (innerCutoffs inp) _ (by simp [innerCutoffs, hi])]
          simp [innerCutoffs]
        have h3 : ∀ v : ℕ, (((innerModWeights inp ℓ).getD i.val []).getD v 0 : ℝ) =
            ((((inp.quadTables[i.val]'hi).weights.getD v 0 % (ℓ : ℤ)).toNat : ℕ) : ℝ) := by
          intro v
          rw [List.getD_eq_getElem (innerModWeights inp ℓ) _ (by simp [innerModWeights, hi])]
          simp only [innerModWeights, List.getElem_map]
          by_cases hv : v < (inp.quadTables[i.val]'hi).weights.length
          · rw [List.getD_eq_getElem ((inp.quadTables[i.val]'hi).weights.map _) _ (by simp [hv]),
                List.getD_eq_getElem (inp.quadTables[i.val]'hi).weights _ hv, List.getElem_map]
            exact Int.cast_natCast _
          · rw [List.getD_eq_default ((inp.quadTables[i.val]'hi).weights.map _) _ (by simp; omega),
                List.getD_eq_default (inp.quadTables[i.val]'hi).weights _ (by omega)]
            simp
        have h4 : bs.getD i.val 0 = (b (finCongr hlen_c i)).val := by
          rw [List.getD_eq_getElem bs _ (by simp [bs, hi])]
          simp only [bs, List.getElem_ofFn]; rfl
        unfold DampedFilter.axisCoeff
        simp only [h1, h2, h4]
        apply congrArg (fun s : ℂ => s / _)
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [h3 x]
        simp only [finCongr_apply, Fin.val_cast]
      rw [hprod_eq] at herr
      exact herr
    have hS_err : ∀ c < ℓ - 1, ∀ b : BType,
        let fDigits := List.ofFn fun j : Fin inp.quadTables.length => (b j).val
        ‖S_hat c b - ∑' z : Fin inp.dim → ℤ,
          if inp.inAffRegion z then
            ECIdentity.HalfGrid.packet
              (affineQuadR (innerGaussA inp) (innerGaussBeta inp) (innerGaussGamma inp) (fun r => (z r : ℝ)))
              (quadPhase (innerPhaseMat inp ℓ c alphas fDigits)
                (innerPhaseLin inp ℓ c alphas fDigits)
                (innerPhaseConst inp ℓ c alphas fDigits) z)
          else 0‖ ≤ 1 / (2 : ℝ) ^ inp.windowPrecM := by
      intro c hc b
      let fDigits := List.ofFn fun j : Fin inp.quadTables.length => (b j).val
      have hlen : fDigits.length = (innerFreqRadices inp).length := by
        simp [fDigits, innerFreqRadices_length]
      have hlt : ∀ i : Fin (innerFreqRadices inp).length, fDigits.getD i.val 0 < (innerFreqRadices inp)[i.val]'i.isLt := by
        intro i
        have hi : i.val < inp.quadTables.length := by simpa only [innerFreqRadices, List.length_map] using i.isLt
        rw [List.getD_eq_getElem fDigits _ (by simp [fDigits, hi])]
        simp only [fDigits, List.getElem_ofFn, innerFreqRadices, List.getElem_map]
        exact (b ⟨i.val, hi⟩).isLt
      let fIdx := odometerEncode (innerFreqRadices inp) fDigits
      have hfdec : odometerDecode (innerFreqRadices inp) fIdx = fDigits :=
        (odometerDecode_encode hlen hlt).1
      have hsc := scaleLoop_run hV hWL hp hℓ_eq hx hc hnb (fIdx := fIdx)
        (freqAcc := cZero) (cAcc := cZero) (ys := ys) (M_crt := M_crt) (coeffs_crt := coeffs_crt)
        (by have := width_encode_cZero; omega) (by have := width_encode_cZero; omega)
        hys_len hys_lt hM_sz hcs_len hcs_le
      simpa only [S_hat, scaleFinalFn, hfdec] using hsc.2.2
    have hAvg_err : ‖finalAvg - (∑ c ∈ Finset.range (ℓ - 1),
        W_hat c * ∑ b : BType, C_hat b * S_hat c b) / ((ℓ - 1 : ℕ) : ℂ)‖ ≤ 1 / 16 := by
      -- Compare `toComplex cFinal` with `∑ c, W_hat c * toComplex (freqFinalFn c)` (err ≤ (ℓ-1)/2^10)
      -- and each `W_hat c * (toComplex (freqFinalFn c) - ∑ b, C_hat b * S_hat c b)` (err ≤ 1/2^10)!
      have hc_acc_err : ‖toComplex cFinal - ∑ c ∈ Finset.range (ℓ - 1), W_hat c * toComplex (freqFinalFn c)‖ ≤
          ((ℓ - 1 : ℕ) : ℝ) / (2 : ℝ) ^ innerCPrec := by
        have h1 := dyadicAccum_error cTermFn innerCPrec (ℓ - 1)
        have hsum_eq : (∑ c ∈ Finset.range (ℓ - 1), toComplex (cTermFn c)) =
            ∑ c ∈ Finset.range (ℓ - 1), W_hat c * toComplex (freqFinalFn c) :=
          Finset.sum_congr rfl fun c _ => toComplex_cMul _ _
        rwa [hsum_eq] at h1
      have hW_norm : ∀ c < ℓ - 1, ‖W_hat c‖ ≤ (2 : ℝ) ^ inp.outerP0 := by
        intro c hc
        haveI : NeZero ℓ := ⟨hℓ_pr.ne_zero⟩
        have hζ := ee_inv_root_prim hm
        have hWe : ‖ECIdentity.Fourier.weight (ℓ - 1) (ee (1 / ((ℓ - 1 : ℕ) : ℝ)))
            (ECIdentity.Fourier.representatives ((g : ℕ) : ZMod ℓ)) c‖ ≤ (ℓ : ℝ) ^ 2 :=
          ECIdentity.Fourier.norm_weight hm hζ (Nat.sub_le _ _) (fun j _ => by
            unfold ECIdentity.Fourier.representatives
            rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast (ZMod.val_lt _).le) c
        have hℓ2 : (ℓ : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * (inp.primeSearchLimit + 1).size) := by
          rw [mul_comm 2, pow_mul]
          refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 2
          exact_mod_cast ((by omega : ℓ < inp.primeSearchLimit + 1).trans (Nat.lt_size_self _)).le
        have hw1 := hW_err c hc
        have htri := norm_sub_norm_le (W_hat c) (ECIdentity.Fourier.weight (ℓ - 1) (ee (1 / ((ℓ - 1 : ℕ) : ℝ)))
            (ECIdentity.Fourier.representatives ((g : ℕ) : ZMod ℓ)) c)
        have hle1 : 1 / (2 : ℝ) ^ inp.windowPrecM ≤ 1 :=
          (div_le_one (pow_pos (by norm_num) _)).mpr (one_le_pow₀ (by norm_num))
        have h2p : (2 : ℝ) ^ (2 * (inp.primeSearchLimit + 1).size) + 1 ≤ (2 : ℝ) ^ inp.outerP0 := by
          unfold NodeInput.outerP0
          rw [pow_add]
          have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * (inp.primeSearchLimit + 1).size) := one_le_pow₀ (by norm_num)
          norm_num; linarith only [hge1]
        linarith only [htri, hw1, hWe, hℓ2, hle1, h2p]
      have hfreq_sum_err : ‖(∑ c ∈ Finset.range (ℓ - 1), W_hat c * toComplex (freqFinalFn c)) -
          (∑ c ∈ Finset.range (ℓ - 1), W_hat c * ∑ b : BType, C_hat b * S_hat c b)‖ ≤
          ((ℓ - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 10 := by
        rw [← Finset.sum_sub_distrib]
        calc ‖∑ c ∈ Finset.range (ℓ - 1),
              (W_hat c * toComplex (freqFinalFn c) - W_hat c * ∑ b : BType, C_hat b * S_hat c b)‖
            ≤ ∑ c ∈ Finset.range (ℓ - 1),
              ‖W_hat c * (toComplex (freqFinalFn c) - ∑ b : BType, C_hat b * S_hat c b)‖ := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
                rw [mul_sub]
          _ ≤ ∑ _c ∈ Finset.range (ℓ - 1), (1 / (2 : ℝ) ^ 10) := by
                refine Finset.sum_le_sum fun c hc => ?_
                have hclt := Finset.mem_range.mp hc
                rw [norm_mul]
                have hfr := freqLoop_run hV hWL hp hℓ_eq hx hclt hnb (cAcc := cZero)
                  (ys := ys) (M_crt := M_crt) (coeffs_crt := coeffs_crt)
                  (by have := width_encode_cZero; omega) hys_len hys_lt hM_sz hcs_len hcs_le
                have hferr := hfr.2.2.2.2
                have hmul := mul_le_mul (hW_norm c hclt) hferr (norm_nonneg _) (pow_nonneg (by norm_num) _)
                have hsimp : (2 : ℝ) ^ inp.outerP0 * (1 / (2 : ℝ) ^ (inp.outerP0 + 10)) = 1 / (2 : ℝ) ^ 10 := by
                  rw [pow_add]
                  have hp0 : (2 : ℝ) ^ inp.outerP0 ≠ 0 := by positivity
                  field_simp [hp0]
                linarith only [hmul, hsimp]
          _ = ((ℓ - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 10 := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]
      have htot := (norm_sub_le_norm_sub_add_norm_sub (toComplex cFinal)
        (∑ c ∈ Finset.range (ℓ - 1), W_hat c * toComplex (freqFinalFn c))
        (∑ c ∈ Finset.range (ℓ - 1), W_hat c * ∑ b : BType, C_hat b * S_hat c b)).trans
        (add_le_add hc_acc_err hfreq_sum_err)
      dsimp only [finalAvg]
      rw [← sub_div, norm_div, Complex.norm_natCast]
      rw [div_le_iff₀ (by exact_mod_cast hm : (0 : ℝ) < (ℓ - 1 : ℕ))]
      have hinner10 : innerCPrec = 10 := rfl
      rw [hinner10] at htot
      have hm_nn : (0 : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith only [htot, hm_nn]
    have hex := innerEvalAtX_exact hV hℓ_mem hnb hW_err hC_err hS_err hAvg_err
    have hre : finalAvg.re = (avgRe : ℝ) := by
      dsimp only [finalAvg, avgRe, toComplex]
      rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]
      simp [Rat.cast_div]
    rw [hre, ← roundQToInt_eq_round avgRe] at hex
    have hℓ_posZ : (0 : ℤ) < (ℓ : ℤ) := Nat.cast_pos.mpr hℓ_pr.pos
    have hy_z : ((y : ℕ) : ZMod ℓ) = ((roundQToInt avgRe : ℤ) : ZMod ℓ) := by
      dsimp only [y]
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ hℓ_posZ.ne'), ZMod.intCast_mod]
    rw [hy_z, hex]
  refine ⟨y, hy_lt, hy_exact, hfinal_state, ?_⟩
  -- 4. All intermediate ticks `t < T_x` are non-done, valid, and width-bounded!
  intro t ht
  let c := t / (N_freq * N_scale)
  let r := t % (N_freq * N_scale)
  have hc : c < ℓ - 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hr : r < N_freq * N_scale := Nat.mod_lt t hB_pos
  have ht_eq : t = r + c * (N_freq * N_scale) := by
    have hdm := Nat.div_add_mod t (N_freq * N_scale)
    dsimp only [c, r]
    rw [mul_comm (t / (N_freq * N_scale))]
    omega
  have hw_cc : (encode (dyadicAccum cTermFn innerCPrec c)).width ≤
      4 * (((W_L + ((W_L + (W_L + jwLogNG inp + 1) + 1) + inp.outerLogNf + 1) + 1) +
        (inp.primeSearchLimit + 1).size + 1) + 1 + innerCPrec + 2) + 17 := by
    have h := (hcacc_spec c hc.le).2.2; omega
  have hfr := freqLoop_run hV hWL hp hℓ_eq hx hc hnb
    (cAcc := dyadicAccum cTermFn innerCPrec c) (ys := ys) (M_crt := M_crt) (coeffs_crt := coeffs_crt)
    hw_cc hys_len hys_lt hM_sz hcs_len hcs_le
  rw [ht_eq, Function.iterate_add_apply, hevol c hc]
  dsimp only [st0]
  exact hfr.2.1 r hr

end InnerLoops

/-! ## Section 3: Prime Loop (`xLoop_run`) & Full CRT Recovery (`pLoop_run`, `innerRun_complete`) -/

section OuterLoops

private lemma coprime_take_prod_getD {l : List ℕ} (hnd : l.Nodup) (hpr : ∀ q ∈ l, q.Prime)
    {pIdx ℓ : ℕ} (hp : pIdx < l.length) (hℓ_eq : l.getD pIdx 3 = ℓ) :
    Nat.Coprime (l.take pIdx).prod ℓ := by
  have hℓ_get : ℓ = l[pIdx]'hp := hℓ_eq.symm.trans (List.getD_eq_getElem l 3 hp)
  have hℓ_pr : ℓ.Prime := hℓ_get ▸ hpr _ (List.getElem_mem hp)
  have hcop_list : ∀ xs : List ℕ, (∀ q ∈ xs, Nat.Coprime q ℓ) → Nat.Coprime xs.prod ℓ := fun xs => by
    induction xs with
    | nil => intro _; exact Nat.coprime_one_left _
    | cons a as ih =>
      intro h
      rw [List.prod_cons]
      exact (h a List.mem_cons_self).mul_left (ih fun q hq => h q (List.mem_cons_of_mem _ hq))
  refine hcop_list _ fun q hq => ?_
  have hq_pr : q.Prime := hpr q (List.mem_of_mem_take hq)
  refine (Nat.coprime_primes hq_pr hℓ_pr).mpr ?_
  intro heq
  rw [List.mem_iff_getElem] at hq
  obtain ⟨i, hi, hi_eq⟩ := hq
  have hi_lt : i < pIdx := by simp at hi; omega
  rw [List.getElem_take, heq, hℓ_get] at hi_eq
  have hidx_eq := (List.Nodup.getElem_inj_iff hnd).mp hi_eq
  omega

private lemma innerFinishPoint_last_eq (inp : NodeInput) (primes : List ℕ)
    (pIdx ℓ y M_crt : ℕ) (ys coeffs_crt : List ℕ)
    (hmerged1 : (crtMerge M_crt ℓ coeffs_crt (lagrangePolyMod ℓ (ys ++ [y]))).1 = M_crt * ℓ) :
    innerFinishPoint
      ⟨false, inp, primes, pIdx, inp.degBound, 0,
        odometerZero (innerFreqRadices inp), odometerZero (jwScaleRadices inp),
        cZero, cZero, cZero, ys, M_crt, coeffs_crt⟩ ℓ y =
      ⟨decide (pIdx + 1 = primes.length), inp, primes, pIdx + 1, 0, 0,
        odometerZero (innerFreqRadices inp), odometerZero (jwScaleRadices inp),
        cZero, cZero, cZero, [], M_crt * ℓ,
        (crtMerge M_crt ℓ coeffs_crt (lagrangePolyMod ℓ (ys ++ [y]))).2⟩ := by
  unfold innerFinishPoint
  dsimp only
  rw [if_neg (by omega : ¬ (inp.degBound + 1 < inp.degBound + 1)), hmerged1]

/-- **Level 4 (`x` Loop — One Prime `ℓ`):**
Starting at `xIdx = 0, ys = []`, runs `T_p ≤ (degBound + 1) * (ℓ - 1) * N_freq * N_scale` ticks,
interpolates `lagrangePolyMod ℓ ys'`, merges via `crtMerge`, and advances `pIdx` to `pIdx + 1`! -/
theorem xLoop_run {inp : NodeInput} (hV : inp.Valid) {W_L : ℕ} (hWL : WidthBoundFor inp W_L)
    {pIdx ℓ : ℕ} (hp : pIdx < (auxPrimes inp).length)
    (hℓ_eq : (auxPrimes inp).getD pIdx 3 = ℓ)
    {M_crt : ℕ} {coeffs_crt : List ℕ}
    (hM_eq : M_crt = ((auxPrimes inp).take pIdx).prod)
    (hcs_len : coeffs_crt.length = inp.degBound + 1)
    (hcs_lt : ∀ k < inp.degBound + 1, coeffs_crt.getD k 0 < M_crt)
    (hcs_mod : ∀ k < inp.degBound + 1,
      ((coeffs_crt.getD k 0 : ℕ) : ZMod M_crt) = ((nodeTargetPoly inp).coeff k : ZMod M_crt)) :
    let N_scale := (jwScaleRadices inp).prod
    let N_freq := (innerFreqRadices inp).prod
    let st0 : InnerState :=
      ⟨false, inp, auxPrimes inp, pIdx, 0, 0,
        odometerZero (innerFreqRadices inp), odometerZero (jwScaleRadices inp),
        cZero, cZero, cZero, [], M_crt, coeffs_crt⟩
    ∃ T_p : ℕ, ∃ coeffs_next : List ℕ,
      0 < T_p ∧
      T_p ≤ (inp.degBound + 1) * (ℓ - 1) * N_freq * N_scale ∧
      coeffs_next.length = inp.degBound + 1 ∧
      (∀ k < inp.degBound + 1, coeffs_next.getD k 0 < M_crt * ℓ) ∧
      (∀ k < inp.degBound + 1,
        ((coeffs_next.getD k 0 : ℕ) : ZMod (M_crt * ℓ)) = ((nodeTargetPoly inp).coeff k : ZMod (M_crt * ℓ))) ∧
      innerStep^[T_p] st0 =
        { st0 with
          done := decide (pIdx + 1 = (auxPrimes inp).length)
          pIdx := pIdx + 1
          M_crt := M_crt * ℓ
          coeffs_crt := coeffs_next } ∧
      (∀ t < T_p,
        (innerStep^[t] st0).done = false ∧
        (innerStep^[t] st0).Valid ∧
        (encode (innerStep^[t] st0)).width ≤ stateWidthCap inp W_L) := by
  intro N_scale N_freq st0
  have hℓ_mem : ℓ ∈ auxPrimes inp := hℓ_eq ▸ prime_mem_at hp
  obtain ⟨hdeg_le, hℓ_gt2, hℓ_psl, hℓ_pr⟩ := degBound_lt_prime hℓ_mem
  have hNs_pos : 0 < N_scale := jwScaleRadices_prod_pos inp
  have hNf_pos : 0 < N_freq := innerFreqRadices_prod_pos hV
  have hM_sz : M_crt.size ≤ (inp.primeSearchLimit + 1) * ((inp.primeSearchLimit + 1).size + 1) + 1 := by
    rw [hM_eq]
    have hmem : ∀ q ∈ (auxPrimes inp).take pIdx, q ≤ inp.primeSearchLimit + 1 := fun q hq => by
      have h := ((mem_auxPrimes_iff inp q).mp (List.mem_of_mem_take hq)).2.1
      omega
    have hsz := nat_size_prod_le ((auxPrimes inp).take pIdx) (inp.primeSearchLimit + 1) hmem
    have hlen : ((auxPrimes inp).take pIdx).length ≤ inp.primeSearchLimit + 1 := by
      have := auxPrimes_length_le inp; simp; omega
    have hmul : ((auxPrimes inp).take pIdx).length * (inp.primeSearchLimit + 1).size ≤
        (inp.primeSearchLimit + 1) * ((inp.primeSearchLimit + 1).size + 1) :=
      Nat.mul_le_mul hlen (Nat.le_succ _)
    omega
  have hcs_le : ∀ r ∈ coeffs_crt, r ≤ M_crt := by
    intro r hr
    rw [List.mem_iff_getElem] at hr
    obtain ⟨k, hk, rfl⟩ := hr
    have hk' : k < inp.degBound + 1 := by omega
    have h := hcs_lt k hk'
    rw [List.getD_eq_getElem _ _ hk] at h
    omega
  -- Induct on `x ≤ inp.degBound` to reach `xIdx = x` with `ys.length = x`!
  have hprefix : ∀ x ≤ inp.degBound,
      ∃ Tx : ℕ, ∃ ys : List ℕ,
        Tx ≤ x * ((ℓ - 1) * N_freq * N_scale) ∧
        ys.length = x ∧
        (∀ r < x, ys.getD r 0 < ℓ) ∧
        (∀ r < x, ((ys.getD r 0 : ℕ) : ZMod ℓ) =
          ((nodeTargetPoly inp).map (Int.castRingHom (ZMod ℓ))).eval (r : ZMod ℓ)) ∧
        innerStep^[Tx] st0 = { st0 with xIdx := x, ys := ys } ∧
        (∀ t < Tx,
          (innerStep^[t] st0).done = false ∧
          (innerStep^[t] st0).Valid ∧
          (encode (innerStep^[t] st0)).width ≤ stateWidthCap inp W_L) := by
    intro x hx
    induction x with
    | zero =>
      exact ⟨0, [], by simp, rfl, fun _ h => by omega, fun _ h => by omega, rfl, fun _ h => by omega⟩
    | succ x ih =>
      obtain ⟨Tx, ys, hTx, hys_len, hys_lt, hys_ev, hstx, hokx⟩ := ih (by omega)
      have hys_psl : ∀ y ∈ ys, y ≤ inp.primeSearchLimit + 1 := by
        intro y hy
        rw [List.mem_iff_getElem] at hy
        obtain ⟨r, hr, rfl⟩ := hy
        have h := hys_lt r (by omega)
        rw [List.getD_eq_getElem _ _ hr] at h
        omega
      -- Step from `x` to `x + 1` (either 1 tick if `anyBaseZeroMod = true`, or `(ℓ-1)*N_freq*N_scale` ticks!)
      by_cases hzb : anyBaseZeroMod inp ℓ x = true
      · refine ⟨Tx + 1, ys ++ [0], ?_, by simp [hys_len], ?_, ?_, ?_, ?_⟩
        · have h1 : 1 ≤ (ℓ - 1) * N_freq * N_scale := by
            have : 1 ≤ ℓ - 1 := by omega
            have : 1 ≤ N_freq * N_scale := Nat.mul_pos hNf_pos hNs_pos
            nlinarith
          have : (x + 1) * ((ℓ - 1) * N_freq * N_scale) =
              x * ((ℓ - 1) * N_freq * N_scale) + (ℓ - 1) * N_freq * N_scale := by ring
          omega
        · intro r hr
          by_cases hrx : r < x
          · rw [List.getD_eq_getElem _ _ (by simp [hys_len]; omega),
                List.getElem_append_left (by omega)]
            have h := hys_lt r hrx
            rwa [List.getD_eq_getElem _ _ (by omega)] at h
          · have hr_eq : r = x := by omega
            subst hr_eq
            rw [List.getD_eq_getElem _ _ (by simp [hys_len]),
                List.getElem_append_right (by omega)]
            simp [hys_len]; exact hℓ_pr.pos
        · intro r hr
          by_cases hrx : r < x
          · rw [List.getD_eq_getElem _ _ (by simp [hys_len]; omega),
                List.getElem_append_left (by omega)]
            have h := hys_ev r hrx
            rwa [List.getD_eq_getElem _ _ (by omega)] at h
          · have hr_eq : r = x := by omega
            subst hr_eq
            rw [List.getD_eq_getElem _ _ (by simp [hys_len]),
                List.getElem_append_right (by omega)]
            simp only [hys_len, Nat.sub_self, List.getElem_cons_zero, Nat.cast_zero]
            exact (innerAnyBaseZero_eval_eq_zero hV hℓ_pr hzb).symm
        · rw [Nat.add_comm, Function.iterate_add_apply, hstx]
          change innerStep { st0 with xIdx := x, ys := ys } = _
          rw [innerStep_anyBaseZero (ℓ := ℓ)]
          · unfold innerFinishPoint
            rw [if_pos (by omega : x + 1 < inp.degBound + 1)]
          · rfl
          · dsimp only [st0]; exact hℓ_eq
          · exact hzb
        · intro t ht
          by_cases hlt : t < Tx
          · exact hokx t hlt
          · have ht_eq : t = Tx := by omega
            subst ht_eq
            rw [hstx]
            have hval : ({ st0 with xIdx := x, ys := ys }).Valid := by
              dsimp only [st0]
              rw [← odometerDecode_zero (innerFreqRadices inp), ← odometerDecode_zero (jwScaleRadices inp)]
              exact valid_of_fields hV hp hℓ_eq (by omega) (by omega) _ _ _ _ _ _
            refine ⟨rfl, hval, innerState_width_le_cap hval rfl (by dsimp only [st0]; omega) (by dsimp only [st0]; omega)
              (by dsimp only [st0]; have := width_encode_cZero; omega) (by dsimp only [st0]; have := width_encode_cZero; omega)
              (by dsimp only [st0]; have := width_encode_cZero; omega) (by dsimp only [st0]; omega) hys_psl hM_sz hcs_len hcs_le⟩
      · have hnb : anyBaseZeroMod inp ℓ x = false := Bool.eq_false_iff.mpr hzb
        obtain ⟨y, hy_lt, hy_ev, hstep_y, hok_y⟩ := cLoop_run hV hWL hp hℓ_eq (xIdx := x) (by omega) hnb
          (ys := ys) (M_crt := M_crt) (coeffs_crt := coeffs_crt)
          (by omega) hys_psl hM_sz hcs_len hcs_le
        refine ⟨Tx + (ℓ - 1) * (N_freq * N_scale), ys ++ [y], ?_, by simp [hys_len], ?_, ?_, ?_, ?_⟩
        · have : (x + 1) * ((ℓ - 1) * N_freq * N_scale) =
              x * ((ℓ - 1) * N_freq * N_scale) + (ℓ - 1) * (N_freq * N_scale) := by ring
          omega
        · intro r hr
          by_cases hrx : r < x
          · rw [List.getD_eq_getElem _ _ (by simp [hys_len]; omega),
                List.getElem_append_left (by omega)]
            have h := hys_lt r hrx
            rwa [List.getD_eq_getElem _ _ (by omega)] at h
          · have hr_eq : r = x := by omega
            subst hr_eq
            rw [List.getD_eq_getElem _ _ (by simp [hys_len]),
                List.getElem_append_right (by omega)]
            simp [hys_len]; exact hy_lt
        · intro r hr
          by_cases hrx : r < x
          · rw [List.getD_eq_getElem _ _ (by simp [hys_len]; omega),
                List.getElem_append_left (by omega)]
            have h := hys_ev r hrx
            rwa [List.getD_eq_getElem _ _ (by omega)] at h
          · have hr_eq : r = x := by omega
            subst hr_eq
            rw [List.getD_eq_getElem _ _ (by simp [hys_len]),
                List.getElem_append_right (by omega)]
            simp only [hys_len, Nat.sub_self, List.getElem_cons_zero]; exact hy_ev
        · rw [Nat.add_comm, Function.iterate_add_apply, hstx]
          dsimp only [st0]
          rw [hstep_y]
          unfold innerFinishPoint
          rw [if_pos (by omega : x + 1 < inp.degBound + 1)]
        · intro t ht
          by_cases hlt : t < Tx
          · exact hokx t hlt
          · have ht_eq : t = (t - Tx) + Tx := by omega
            rw [ht_eq, Function.iterate_add_apply, hstx]
            dsimp only [st0]
            exact hok_y (t - Tx) (by dsimp only [N_freq, N_scale] at ht; omega)
  -- Now execute the final point `x = inp.degBound` (triggers `lagrangePolyMod` + `crtMerge`)!
  obtain ⟨Td, ys, hTd, hys_len, hys_lt, hys_ev, hstd, hokd⟩ := hprefix inp.degBound le_rfl
  have hys_psl : ∀ y ∈ ys, y ≤ inp.primeSearchLimit + 1 := by
    intro y hy
    rw [List.mem_iff_getElem] at hy
    obtain ⟨r, hr, rfl⟩ := hy
    have h := hys_lt r (by omega)
    rw [List.getD_eq_getElem _ _ hr] at h
    omega
  -- Common CRT merge correctness given final `y_last < ℓ` matching `eval degBound`!
  have hmerge_ok : ∀ (y_last : ℕ), y_last < ℓ →
      ((y_last : ℕ) : ZMod ℓ) = ((nodeTargetPoly inp).map (Int.castRingHom (ZMod ℓ))).eval (inp.degBound : ZMod ℓ) →
      let ys' := ys ++ [y_last]
      let cℓ := lagrangePolyMod ℓ ys'
      let merged := crtMerge M_crt ℓ coeffs_crt cℓ
      merged.1 = M_crt * ℓ ∧
      merged.2.length = inp.degBound + 1 ∧
      (∀ k < inp.degBound + 1, merged.2.getD k 0 < M_crt * ℓ) ∧
      (∀ k < inp.degBound + 1,
        ((merged.2.getD k 0 : ℕ) : ZMod (M_crt * ℓ)) = ((nodeTargetPoly inp).coeff k : ZMod (M_crt * ℓ))) := by
    intro y_last hy_last_lt hy_last_ev ys' cℓ merged
    have hys'_len : ys'.length = inp.degBound + 1 := by simp [ys', hys_len]
    have hdeg_map : ((nodeTargetPoly inp).map (Int.castRingHom (ZMod ℓ))).natDegree < ys'.length := by
      have h1 : ((nodeTargetPoly inp).map (Int.castRingHom (ZMod ℓ))).natDegree ≤ (nodeTargetPoly inp).natDegree :=
        Polynomial.natDegree_map_le
      have h2 := nodeTargetPoly_natDegree_le hV
      omega
    have hys'_ev : ∀ r < ys'.length,
        ((ys'.getD r 0 : ℕ) : ZMod ℓ) = ((nodeTargetPoly inp).map (Int.castRingHom (ZMod ℓ))).eval (r : ZMod ℓ) := by
      intro r hr
      by_cases hrd : r < inp.degBound
      · rw [List.getD_eq_getElem ys' _ hr]
        dsimp only [ys']
        rw [List.getElem_append_left (by omega)]
        have h := hys_ev r hrd
        rwa [List.getD_eq_getElem _ _ (by omega)] at h
      · have hr_eq : r = inp.degBound := by omega
        subst hr_eq
        rw [List.getD_eq_getElem ys' _ hr]
        dsimp only [ys']
        rw [List.getElem_append_right (by omega)]
        simp only [hys_len, Nat.sub_self, List.getElem_cons_zero]; exact hy_last_ev
    have hlag := lagrangePolyMod_spec hℓ_pr (ys := ys') (by omega) (Or.inl hdeg_map)
      (fun r hr => (hys'_ev r hr).symm)
    have hcop : Nat.Coprime M_crt ℓ := by
      rw [hM_eq]
      exact coprime_take_prod_getD (auxPrimes_nodup inp)
        (fun q hq => ((mem_auxPrimes_iff inp q).mp hq).2.2) hp hℓ_eq
    have hcrt := crtMerge_spec hℓ_pr hcop (cs := coeffs_crt) (cℓ := cℓ)
      (by rw [hcs_len, lagrangePolyMod_length, hys'_len])
      (fun k hk => hcs_lt k (by omega))
      (target := fun k => (nodeTargetPoly inp).coeff k)
      (fun k hk => hcs_mod k (by omega))
      (fun k hk => by
        have hk' : k < ys'.length := by omega
        have h := hlag k hk'
        simpa only [Polynomial.coeff_map, Int.coe_castRingHom] using h)
    exact ⟨hcrt.1, by rw [hcrt.2.1, hcs_len],
      fun k hk => hcrt.2.2.1 k (by omega), fun k hk => hcrt.2.2.2 k (by omega)⟩
  -- Split on `anyBaseZeroMod inp ℓ inp.degBound`!
  by_cases hzb : anyBaseZeroMod inp ℓ inp.degBound = true
  · have hmg := hmerge_ok 0 hℓ_pr.pos (by
      rw [Nat.cast_zero]; exact (innerAnyBaseZero_eval_eq_zero hV hℓ_pr hzb).symm)
    let merged := crtMerge M_crt ℓ coeffs_crt (lagrangePolyMod ℓ (ys ++ [0]))
    refine ⟨Td + 1, merged.2, by omega, ?_, hmg.2.1, hmg.2.2.1, hmg.2.2.2, ?_, ?_⟩
    · have h1 : 1 ≤ (ℓ - 1) * N_freq * N_scale := by
        have : 1 ≤ ℓ - 1 := by omega
        have : 1 ≤ N_freq * N_scale := Nat.mul_pos hNf_pos hNs_pos
        nlinarith
      have : (inp.degBound + 1) * (ℓ - 1) * N_freq * N_scale =
          inp.degBound * ((ℓ - 1) * N_freq * N_scale) + (ℓ - 1) * N_freq * N_scale := by ring
      omega
    · rw [Nat.add_comm, Function.iterate_add_apply, hstd]
      change innerStep { st0 with xIdx := inp.degBound, ys := ys } = _
      rw [innerStep_anyBaseZero (ℓ := ℓ)]
      · dsimp only [st0]
        exact innerFinishPoint_last_eq inp (auxPrimes inp) pIdx ℓ 0 M_crt ys coeffs_crt hmg.1
      · rfl
      · dsimp only [st0]; exact hℓ_eq
      · exact hzb
    · intro t ht
      by_cases hlt : t < Td
      · exact hokd t hlt
      · have ht_eq : t = Td := by omega
        subst ht_eq
        rw [hstd]
        have hval : ({ st0 with xIdx := inp.degBound, ys := ys }).Valid := by
          dsimp only [st0]
          rw [← odometerDecode_zero (innerFreqRadices inp), ← odometerDecode_zero (jwScaleRadices inp)]
          exact valid_of_fields hV hp hℓ_eq (by omega) (by omega) _ _ _ _ _ _
        refine ⟨rfl, hval, innerState_width_le_cap hval rfl (by dsimp only [st0]; omega) (by dsimp only [st0]; omega)
          (by dsimp only [st0]; have := width_encode_cZero; omega) (by dsimp only [st0]; have := width_encode_cZero; omega)
          (by dsimp only [st0]; have := width_encode_cZero; omega) (by dsimp only [st0]; omega) hys_psl hM_sz hcs_len hcs_le⟩
  · have hnb : anyBaseZeroMod inp ℓ inp.degBound = false := Bool.eq_false_iff.mpr hzb
    obtain ⟨y_last, hy_lt, hy_ev, hstep_y, hok_y⟩ := cLoop_run hV hWL hp hℓ_eq (xIdx := inp.degBound) (by omega) hnb
      (ys := ys) (M_crt := M_crt) (coeffs_crt := coeffs_crt)
      (by omega) hys_psl hM_sz hcs_len hcs_le
    have hmg := hmerge_ok y_last hy_lt hy_ev
    let merged := crtMerge M_crt ℓ coeffs_crt (lagrangePolyMod ℓ (ys ++ [y_last]))
    refine ⟨Td + (ℓ - 1) * (N_freq * N_scale), merged.2, ?_, ?_, hmg.2.1, hmg.2.2.1, hmg.2.2.2, ?_, ?_⟩
    · have : 0 < (ℓ - 1) * (N_freq * N_scale) := Nat.mul_pos (by omega) (Nat.mul_pos hNf_pos hNs_pos)
      omega
    · have : (inp.degBound + 1) * (ℓ - 1) * N_freq * N_scale =
          inp.degBound * ((ℓ - 1) * N_freq * N_scale) + (ℓ - 1) * (N_freq * N_scale) := by ring
      omega
    · rw [Nat.add_comm, Function.iterate_add_apply, hstd]
      dsimp only [st0]
      rw [hstep_y]
      exact innerFinishPoint_last_eq inp (auxPrimes inp) pIdx ℓ y_last M_crt ys coeffs_crt hmg.1
    · intro t ht
      by_cases hlt : t < Td
      · exact hokd t hlt
      · have ht_eq : t = (t - Td) + Td := by omega
        rw [ht_eq, Function.iterate_add_apply, hstd]
        dsimp only [st0]
        exact hok_y (t - Td) (by dsimp only [N_freq, N_scale] at ht; omega)

/-- Running `innerStep` for `t` ticks from `innerInit inp`. -/
def innerRun (inp : NodeInput) (t : ℕ) : InnerState :=
  innerStep^[t] (innerInit inp)

/-- **Master Execution Theorem (`innerRun_complete`):**
For any valid `NodeInput`, `innerRun inp` halts at some tick `N` bounded by
`(auxPrimes inp).length * (degBound + 1) * primeSearchLimit * N_freq * N_scale`,
every visited state `t ≤ N` is `Valid` with encoding width `≤ stateWidthCap inp W_L`,
and `innerFinalize (innerRun inp N) = nodeTargetRem inp` EXACTLY! -/
theorem innerRun_complete {inp : NodeInput} (hV : inp.Valid) {W_L : ℕ} (hWL : WidthBoundFor inp W_L) :
    ∃ N : ℕ,
      N ≤ (auxPrimes inp).length * ((inp.degBound + 1) * inp.primeSearchLimit *
        (innerFreqRadices inp).prod * (jwScaleRadices inp).prod) ∧
      (∀ t < N, (innerRun inp t).done = false) ∧
      (innerRun inp N).done = true ∧
      (∀ t ≤ N, (innerRun inp t).Valid ∧ (encode (innerRun inp t)).width ≤ stateWidthCap inp W_L) ∧
      innerFinalize (innerRun inp N) = nodeTargetRem inp := by
  let primes := auxPrimes inp
  let N_scale := (jwScaleRadices inp).prod
  let N_freq := (innerFreqRadices inp).prod
  have hpr_pos : 0 < primes.length := auxPrimes_nonempty inp
  have hloop : ∀ p ≤ primes.length,
      ∃ Np : ℕ, ∃ coeffs_p : List ℕ,
        Np ≤ p * ((inp.degBound + 1) * inp.primeSearchLimit * N_freq * N_scale) ∧
        coeffs_p.length = inp.degBound + 1 ∧
        (∀ k < inp.degBound + 1, coeffs_p.getD k 0 < (primes.take p).prod) ∧
        (∀ k < inp.degBound + 1,
          ((coeffs_p.getD k 0 : ℕ) : ZMod (primes.take p).prod) =
            ((nodeTargetPoly inp).coeff k : ZMod (primes.take p).prod)) ∧
        innerRun inp Np =
          ⟨decide (p = primes.length), inp, primes, p, 0, 0,
            odometerZero (innerFreqRadices inp), odometerZero (jwScaleRadices inp),
            cZero, cZero, cZero, [], (primes.take p).prod, coeffs_p⟩ ∧
        (∀ t < Np,
          (innerRun inp t).done = false ∧
          (innerRun inp t).Valid ∧
          (encode (innerRun inp t)).width ≤ stateWidthCap inp W_L) := by
    intro p hp
    induction p with
    | zero =>
      refine ⟨0, List.replicate (inp.degBound + 1) 0, by simp, by simp, ?_, ?_, ?_, fun _ h => by omega⟩
      · intro k hk
        rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_replicate]
        simp
      · intro k _
        simp only [List.take_zero, List.prod_nil]
        exact Subsingleton.elim _ _
      · unfold innerRun innerInit
        simp [primes, Nat.ne_of_lt hpr_pos, (Nat.ne_of_lt hpr_pos).symm]
    | succ p ih =>
      obtain ⟨Np, cs_p, hNp, hcs_len, hcs_lt, hcs_mod, hstp, hokp⟩ := ih (by omega)
      have hp_lt : p < primes.length := by omega
      have hnot_done : decide (p = primes.length) = false := by simp [Nat.ne_of_lt hp_lt]
      rw [hnot_done] at hstp
      obtain ⟨Tp, cs_next, _, hTp, hcsn_len, hcsn_lt, hcsn_mod, hstep_p, hok_p⟩ :=
        xLoop_run hV hWL hp_lt (ℓ := primes.getD p 3) rfl (M_crt := (primes.take p).prod) (coeffs_crt := cs_p)
          rfl hcs_len hcs_lt hcs_mod
      have hℓ_mem : primes.getD p 3 ∈ auxPrimes inp := prime_mem_at hp_lt
      have hℓ_le : primes.getD p 3 - 1 ≤ inp.primeSearchLimit := by
        have := ((mem_auxPrimes_iff inp _).mp hℓ_mem).2.1; omega
      have htake_succ : (primes.take (p + 1)).prod = (primes.take p).prod * primes.getD p 3 := by
        rw [List.take_succ_eq_append_getElem hp_lt, List.prod_append, List.prod_singleton,
          List.getD_eq_getElem _ _ hp_lt]
      refine ⟨Np + Tp, cs_next, ?_, hcsn_len, ?_, ?_, ?_, ?_⟩
      · have hTp' : Tp ≤ (inp.degBound + 1) * inp.primeSearchLimit * N_freq * N_scale := by
          refine hTp.trans ?_
          have h1 : (inp.degBound + 1) * (primes.getD p 3 - 1) ≤ (inp.degBound + 1) * inp.primeSearchLimit :=
            Nat.mul_le_mul_left _ hℓ_le
          have h2 := Nat.mul_le_mul_right N_freq h1
          exact Nat.mul_le_mul_right N_scale h2
        have : (p + 1) * ((inp.degBound + 1) * inp.primeSearchLimit * N_freq * N_scale) =
            p * ((inp.degBound + 1) * inp.primeSearchLimit * N_freq * N_scale) +
              (inp.degBound + 1) * inp.primeSearchLimit * N_freq * N_scale := by ring
        omega
      · rw [htake_succ]; exact hcsn_lt
      · rw [htake_succ]; exact hcsn_mod
      · unfold innerRun at hstp ⊢
        rw [Nat.add_comm, Function.iterate_add_apply, hstp, hstep_p, ← htake_succ]
      · intro t ht
        by_cases hlt : t < Np
        · exact hokp t hlt
        · unfold innerRun at hstp ⊢
          have ht_eq : t = (t - Np) + Np := by omega
          rw [ht_eq, Function.iterate_add_apply, hstp]
          exact hok_p (t - Np) (by omega)
  obtain ⟨N, cs_fin, hN_le, hcs_len, hcs_lt, hcs_mod, hstN, hokN⟩ := hloop primes.length le_rfl
  rw [List.take_length] at hstN hcs_lt hcs_mod
  rw [decide_eq_true rfl] at hstN
  -- Final state `innerRun inp N` is also `Valid` and width-bounded!
  have hfin_valid : (innerRun inp N).Valid := by
    rw [hstN]
    have haux : ∀ (pr : List ℕ), pr = auxPrimes inp →
        (InnerState.mk true inp pr pr.length 0 0
          (odometerZero (innerFreqRadices inp)) (odometerZero (jwScaleRadices inp))
          cZero cZero cZero [] pr.prod cs_fin).Valid := fun pr hpr => {
      inp_valid := hV
      primes_eq := hpr
      pIdx_le := le_rfl
      done_iff := (decide_eq_true rfl).symm
      xIdx_lt := fun h => absurd h (lt_irrefl _)
      cIdx_lt := fun h => absurd h (lt_irrefl _)
      freq_len := by simp [odometerZero, innerFreqRadices_length]
      freq_lt := fun j => by
        have hlt := odometerDecode_lt (innerFreqRadices_pos hV) 0 ⟨j.val, by rw [innerFreqRadices_length]; exact j.isLt⟩
        rw [odometerDecode_zero, innerFreqRadices_getElem] at hlt
        exact hlt
      scale_len := by simp [odometerZero, jwScaleRadices_length]
      scale_lt := fun q => by
        have hlt := odometerDecode_lt (jwScaleRadices_pos inp) 0 ⟨q.val, by rw [jwScaleRadices_length]; exact q.isLt⟩
        have hget : (jwScaleRadices inp)[q.val]'(by rw [jwScaleRadices_length]; exact q.isLt) = 1 + 2 * jwLevels inp q := by
          rw [← List.getD_eq_getElem (jwScaleRadices inp) 1, jwScaleRadices_getD]
        rw [odometerDecode_zero, hget] at hlt
        exact hlt
    }
    exact haux primes rfl
  have hfin_width : (encode (innerRun inp N)).width ≤ stateWidthCap inp W_L := by
    have hM_sz : primes.prod.size ≤ (inp.primeSearchLimit + 1) * ((inp.primeSearchLimit + 1).size + 1) + 1 := by
      have hmem : ∀ q ∈ primes, q ≤ inp.primeSearchLimit + 1 := fun q hq => by
        have := ((mem_auxPrimes_iff inp q).mp hq).2.1; omega
      have hsz := nat_size_prod_le primes (inp.primeSearchLimit + 1) hmem
      have hlen := auxPrimes_length_le inp
      have hmul : primes.length * (inp.primeSearchLimit + 1).size ≤
          (inp.primeSearchLimit + 1) * ((inp.primeSearchLimit + 1).size + 1) :=
        Nat.mul_le_mul hlen (Nat.le_succ _)
      omega
    have hcs_le : ∀ r ∈ cs_fin, r ≤ primes.prod := by
      intro r hr
      rw [List.mem_iff_getElem] at hr
      obtain ⟨k, hk, rfl⟩ := hr
      have h := hcs_lt k (by omega)
      rw [List.getD_eq_getElem _ _ hk] at h
      omega
    rw [hstN]
    exact innerState_width_le_cap (by rwa [← hstN]) rfl (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; have := width_encode_cZero; omega) (by dsimp only; have := width_encode_cZero; omega)
      (by dsimp only; have := width_encode_cZero; omega) (by simp) (by simp)
      (by dsimp only; exact hM_sz) (by dsimp only; exact hcs_len) (by dsimp only; exact hcs_le)
  -- Finalization recovers `nodeTargetRem inp` EXACTLY!
  have hfin_eq : innerFinalize (innerRun inp N) = nodeTargetRem inp := by
    have hcoeff_lift : ∀ M_all : ℕ, 2 * inp.coeffBound < M_all →
        (∀ k < inp.degBound + 1, cs_fin.getD k 0 < M_all) →
        (∀ k < inp.degBound + 1, ((cs_fin.getD k 0 : ℕ) : ZMod M_all) = ((nodeTargetPoly inp).coeff k : ZMod M_all)) →
        cs_fin.map (centeredLift M_all) =
          List.ofFn fun k : Fin (inp.degBound + 1) => (nodeTargetPoly inp).coeff k.val := by
      intro M_all hM_gt hlt_all hmod_all
      apply List.ext_getElem
      · simp [hcs_len]
      · intro k hk1 hk2
        rw [List.getElem_map, List.getElem_ofFn]
        have hk : k < inp.degBound + 1 := by simpa [hcs_len] using hk1
        have hr_lt : cs_fin[k] < M_all := by
          have h := hlt_all k hk
          rwa [List.getD_eq_getElem _ _ (by omega)] at h
        have hcong : ((nodeTargetPoly inp).coeff k : ZMod M_all) = ((cs_fin[k] : ℕ) : ZMod M_all) := by
          have h := hmod_all k hk
          rw [List.getD_eq_getElem _ _ (by omega)] at h
          exact h.symm
        exact centeredLift_exact hM_gt (nodeTargetPoly_coeff_bound hV k) hr_lt hcong
    rw [hstN]
    unfold innerFinalize nodeTargetRem
    dsimp only
    rw [hcoeff_lift primes.prod (auxPrimes_prod_gt inp) hcs_lt hcs_mod]
  refine ⟨N, hN_le, fun t ht => (hokN t ht).1, by rw [hstN], ?_, hfin_eq⟩
  intro t ht
  by_cases hlt : t < N
  · exact (hokN t hlt).2
  · have ht_eq : t = N := by omega
    subst ht_eq
    exact ⟨hfin_valid, hfin_width⟩

end OuterLoops

/-! ## Section 4: Uniform Polynomial Bounds on `stateWidthCap` and Tick Prefix -/

section UniformPolyBounds

/-- Uniform polynomial bound on `W_L`, `stateWidthCap inp W_L`, and the outer loop prefix
`(auxPrimes inp).length * (degBound + 1) * primeSearchLimit`. -/
theorem uniform_inner_poly_bounds :
    ∃ K_L K_cap K_pre : ℕ,
      (∀ inp : NodeInput, inp.Valid → WidthBoundFor inp (((encode inp).width + 2) ^ K_L)) ∧
      (∀ inp : NodeInput, inp.Valid →
        stateWidthCap inp (((encode inp).width + 2) ^ K_L) ≤ ((encode inp).width + 2) ^ K_cap) ∧
      (∀ inp : NodeInput, inp.Valid →
        (auxPrimes inp).length * ((inp.degBound + 1) * inp.primeSearchLimit) ≤
          ((encode inp).width + 2) ^ K_pre) := by
  obtain ⟨K_L, hKL⟩ := leaf_prod_weight_width_poly
  let Idx0 := { inp : NodeInput // inp.Valid }
  let X0 : Idx0 → Tree := fun s => encode s.val
  have hself0 : P X0 (fun s : Idx0 => s.val) := P.of_raw (P.input X0)
  have hV0 : ∀ s : Idx0, s.val.Valid := fun s => s.property
  obtain ⟨_, _, _, _, _, _, _, _, _, hspsl, _, hswinM, hsscP, hsfrP, _⟩ :=
    P.nodeInputParams hself0 hV0
  have hlogNG_S : Small X0 (fun s : Idx0 => jwLogNG s.val) :=
    (P.jwParams hself0 hV0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hlogNf_S : Small X0 (fun s : Idx0 => s.val.outerLogNf) :=
    hswinM.mono fun s => by unfold NodeInput.windowPrecM; omega
  obtain ⟨kP, hkP⟩ := hspsl
  obtain ⟨kNG, hkNG⟩ := hlogNG_S
  obtain ⟨kNf, hkNf⟩ := hlogNf_S
  obtain ⟨kSP, hkSP⟩ := hsscP
  obtain ⟨kFP, hkFP⟩ := hsfrP
  let m := max K_L (max kP (max kNG (max kNf (max kSP kFP)))) + 2
  refine ⟨K_L, 3 * m + 9, 3 * m + 3, ?_, ?_, ?_⟩
  · intro inp hV ℓ hℓ x c hx hc fD sD hfl hflt hsl hslt
    exact hKL inp hV ℓ hℓ x c hx hc fD sD hfl hflt hsl hslt
  · intro inp hV
    let W := (encode inp).width + 2
    have hW2 : 2 ≤ W := by omega
    have hpow_mono : ∀ {a b : ℕ}, a ≤ b → W ^ a ≤ W ^ b := fun hab => Nat.pow_le_pow_right (by omega) hab
    have hWL_le : W ^ K_L ≤ W ^ m := hpow_mono (by omega)
    have hpsl_le : inp.primeSearchLimit ≤ W ^ kP := hkP ⟨inp, hV⟩
    have hpsl_m : inp.primeSearchLimit + 1 ≤ W ^ m := by
      have h1 : W ^ kP ≤ W ^ (m - 1) := hpow_mono (by omega)
      have hge1 : 1 ≤ W ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
      have h2 : W ^ (m - 1) + 1 ≤ W ^ m := by
        conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
        nlinarith only [hge1, hW2]
      omega
    have hdeg_m : inp.degBound + 1 ≤ W ^ m := by
      have hdeg_psl : inp.degBound + 1 ≤ inp.primeSearchLimit + 1 := by
        unfold NodeInput.primeSearchLimit
        have h1 : inp.degBound ≤ max inp.degBound 2 := le_max_left _ _
        have h2 : 1 ≤ 1 + (max inp.degBound 2 + 1 + (inp.coeffBoundBits + 1)).size := by omega
        nlinarith only [h1, h2]
      exact hdeg_psl.trans hpsl_m
    have hlogNG_m : jwLogNG inp ≤ W ^ m := (hkNG ⟨inp, hV⟩).trans (hpow_mono (by omega))
    have hlogNf_m : inp.outerLogNf ≤ W ^ m := (hkNf ⟨inp, hV⟩).trans (hpow_mono (by omega))
    have hscP_m : innerScalePrec inp ≤ W ^ m := (hkSP ⟨inp, hV⟩).trans (hpow_mono (by omega))
    have hfrP_m : innerFreqPrec inp ≤ W ^ m := (hkFP ⟨inp, hV⟩).trans (hpow_mono (by omega))
    have hW_m : (encode inp).width ≤ W ^ m := by
      have h1 : W ≤ W ^ m := by
        calc W = W ^ 1 := (pow_one W).symm
          _ ≤ W ^ m := hpow_mono (by omega)
      omega
    have hqt_m : inp.quadTables.length ≤ W ^ m := by
      have h1 := list_length_le_width inp.quadTables
      have h2 : (encode inp.quadTables).width ≤ (encode inp).width := by
        simp only [encode, Tree.width]; omega
      omega
    have haff_m : inp.affIntervals.length ≤ W ^ m := by
      have h1 := list_length_le_width inp.affIntervals
      have h2 : (encode inp.affIntervals).width ≤ (encode inp).width := by
        simp only [encode, Tree.width]; omega
      omega
    have hPsz_m : (inp.primeSearchLimit + 1).size ≤ W ^ m :=
      (ShortBoxPT.nat_size_le_self _).trans hpsl_m
    have hge1 : 1 ≤ W ^ m := Nat.one_le_pow _ _ (by omega)
    have hWm_2 : W ^ m ≤ W ^ (2 * m) := hpow_mono (by omega)
    have hW2m_3 : W ^ (2 * m) ≤ W ^ (3 * m) := hpow_mono (by omega)
    have hWm_3 : W ^ m ≤ W ^ (3 * m) := hWm_2.trans hW2m_3
    have hPmul : (inp.primeSearchLimit + 1) * ((inp.primeSearchLimit + 1).size + 2) ≤ 3 * W ^ (2 * m) := by
      have h1 : (inp.primeSearchLimit + 1).size + 2 ≤ 3 * W ^ m := by omega
      have h2 := Nat.mul_le_mul hpsl_m h1
      rw [show W ^ m * (3 * W ^ m) = 3 * (W ^ m * W ^ m) by ring, ← pow_add, show m + m = 2 * m by omega] at h2
      exact h2
    have hPmul1 : (inp.primeSearchLimit + 1) * ((inp.primeSearchLimit + 1).size + 1) ≤ 2 * W ^ (2 * m) := by
      have h1 : (inp.primeSearchLimit + 1).size + 1 ≤ 2 * W ^ m := by omega
      have h2 := Nat.mul_le_mul hpsl_m h1
      rw [show W ^ m * (2 * W ^ m) = 2 * (W ^ m * W ^ m) by ring, ← pow_add, show m + m = 2 * m by omega] at h2
      exact h2
    have hDmulP : (inp.degBound + 1) * ((inp.primeSearchLimit + 1).size + 2) ≤ 3 * W ^ (2 * m) := by
      have h1 : (inp.primeSearchLimit + 1).size + 2 ≤ 3 * W ^ m := by omega
      have h2 := Nat.mul_le_mul hdeg_m h1
      rw [show W ^ m * (3 * W ^ m) = 3 * (W ^ m * W ^ m) by ring, ← pow_add, show m + m = 2 * m by omega] at h2
      exact h2
    have hDmulM : (inp.degBound + 1) * (((inp.primeSearchLimit + 1) * ((inp.primeSearchLimit + 1).size + 1) + 1) + 2) ≤
        5 * W ^ (3 * m) := by
      have h1 : (inp.primeSearchLimit + 1) * ((inp.primeSearchLimit + 1).size + 1) + 1 + 2 ≤ 5 * W ^ (2 * m) := by
        omega
      have h2 := Nat.mul_le_mul hdeg_m h1
      rw [show W ^ m * (5 * W ^ (2 * m)) = 5 * (W ^ m * W ^ (2 * m)) by ring, ← pow_add,
        show m + 2 * m = 3 * m by omega] at h2
      exact h2
    have htot : stateWidthCap inp (W ^ K_L) ≤ 512 * W ^ (3 * m) := by
      unfold stateWidthCap innerCPrec
      dsimp only
      omega
    have h512 : 512 * W ^ (3 * m) ≤ W ^ (3 * m + 9) := by
      rw [pow_add, mul_comm 512]
      have h512' : 512 ≤ W ^ 9 := by
        calc 512 = 2 ^ 9 := by decide
          _ ≤ W ^ 9 := Nat.pow_le_pow_left hW2 9
      exact Nat.mul_le_mul_left _ h512'
    exact htot.trans h512
  · intro inp hV
    let W := (encode inp).width + 2
    have hW2 : 2 ≤ W := by omega
    have hpow_mono : ∀ {a b : ℕ}, a ≤ b → W ^ a ≤ W ^ b := fun hab => Nat.pow_le_pow_right (by omega) hab
    have hpsl_le : inp.primeSearchLimit ≤ W ^ kP := hkP ⟨inp, hV⟩
    have hpsl_m : inp.primeSearchLimit + 1 ≤ W ^ m := by
      have h1 : W ^ kP ≤ W ^ (m - 1) := hpow_mono (by omega)
      have hge1 : 1 ≤ W ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
      have h2 : W ^ (m - 1) + 1 ≤ W ^ m := by
        conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
        nlinarith only [hge1, hW2]
      omega
    have hpr_m : (auxPrimes inp).length ≤ W ^ m := (auxPrimes_length_le inp).trans hpsl_m
    have hdeg_m : inp.degBound + 1 ≤ W ^ m := by
      have hdeg_psl : inp.degBound + 1 ≤ inp.primeSearchLimit + 1 := by
        unfold NodeInput.primeSearchLimit
        have h1 : inp.degBound ≤ max inp.degBound 2 := le_max_left _ _
        have h2 : 1 ≤ 1 + (max inp.degBound 2 + 1 + (inp.coeffBoundBits + 1)).size := by omega
        nlinarith only [h1, h2]
      exact hdeg_psl.trans hpsl_m
    have h1 := Nat.mul_le_mul hpr_m (Nat.mul_le_mul hdeg_m (by omega : inp.primeSearchLimit ≤ W ^ m))
    rw [show W ^ m * (W ^ m * W ^ m) = W ^ (3 * m) by
      rw [← pow_add, ← pow_add]; congr 1; omega] at h1
    exact h1.trans (hpow_mono (by omega))

end UniformPolyBounds

/-! ## Section 5: `innerMachine : StackVM.Machine` & Exported Resource Theorems -/

section MachineAssembly

private noncomputable def innerPolyExponents : ℕ × ℕ × ℕ :=
  let K_L := Classical.choose uniform_inner_poly_bounds
  let h1 := Classical.choose_spec uniform_inner_poly_bounds
  let K_cap := Classical.choose h1
  let h2 := Classical.choose_spec h1
  let K_pre := Classical.choose h2
  (K_L, K_cap, K_pre)

private lemma innerPolyExponents_spec :
    let (K_L, K_cap, K_pre) := innerPolyExponents
    (∀ inp : NodeInput, inp.Valid → WidthBoundFor inp (((encode inp).width + 2) ^ K_L)) ∧
    (∀ inp : NodeInput, inp.Valid →
      stateWidthCap inp (((encode inp).width + 2) ^ K_L) ≤ ((encode inp).width + 2) ^ K_cap) ∧
    (∀ inp : NodeInput, inp.Valid →
      (auxPrimes inp).length * ((inp.degBound + 1) * inp.primeSearchLimit) ≤
        ((encode inp).width + 2) ^ K_pre) := by
  dsimp only [innerPolyExponents]
  exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec uniform_inner_poly_bounds))

private lemma initMachine_exists :
    ∃ M : StackVM.Machine, ∃ k : ℕ, ∀ inp : NodeInput, inp.Valid → ∀ s u : Word,
      SpaceRuns M (io ((encode inp).bits ++ s) u) (io ((encode (innerInit inp)).bits ++ s) u)
        (((encode inp).width + 2) ^ k)
        ((encode inp).width + s.length + u.length + ((encode inp).width + 2) ^ k) := by
  let Idx := { inp : NodeInput // inp.Valid }
  let X : Idx → Tree := fun i => encode i.val
  have hself : P X (fun i : Idx => i.val) := P.of_raw (P.input X)
  have hP := P.innerInit hself (fun i => i.property)
  obtain ⟨M, k, hM⟩ := P_spaceRuns hP
  exact ⟨M, k, fun inp hV s u => hM ⟨inp, hV⟩ s u⟩

private lemma condMachine_exists :
    ∃ M : StackVM.Machine, ∃ k : ℕ, ∀ st : InnerState, st.Valid → ∀ s u : Word,
      SpaceRuns M (io ((encode st).bits ++ s) u) (io ((encode (!st.done, st)).bits ++ s) u)
        (((encode st).width + 2) ^ k)
        ((encode st).width + s.length + u.length + ((encode st).width + 2) ^ k) := by
  let Idx := { st : InnerState // st.Valid }
  let X : Idx → Tree := fun i => encode i.val
  have hself : P X (fun i : Idx => i.val) := P.of_raw (P.input X)
  have hP : P X (fun i : Idx => (!(i.val.done), i.val)) := (P.st_done hself).bnot.pair hself
  obtain ⟨M, k, hM⟩ := P_spaceRuns hP
  exact ⟨M, k, fun st hV s u => hM ⟨st, hV⟩ s u⟩

private lemma stepMachine_exists :
    ∃ M : StackVM.Machine, ∃ k : ℕ, ∀ st : InnerState, st.Valid → ∀ s u : Word,
      SpaceRuns M (io ((encode st).bits ++ s) u) (io ((encode (innerStep st)).bits ++ s) u)
        (((encode st).width + 2) ^ k)
        ((encode st).width + s.length + u.length + ((encode st).width + 2) ^ k) := by
  let Idx := { st : InnerState // st.Valid }
  let X : Idx → Tree := fun i => encode i.val
  have hself : P X (fun i : Idx => i.val) := P.of_raw (P.input X)
  have hP := P.innerStep hself (fun i => i.property)
  obtain ⟨M, k, hM⟩ := P_spaceRuns hP
  exact ⟨M, k, fun st hV s u => hM ⟨st, hV⟩ s u⟩

private lemma finalMachine_exists :
    ∃ M : StackVM.Machine, ∃ k : ℕ, ∀ st : InnerState, st.Valid → ∀ s u : Word,
      SpaceRuns M (io ((encode st).bits ++ s) u) (io ((encode (innerFinalize st)).bits ++ s) u)
        (((encode st).width + 2) ^ k)
        ((encode st).width + s.length + u.length + ((encode st).width + 2) ^ k) := by
  let Idx := { st : InnerState // st.Valid }
  let X : Idx → Tree := fun i => encode i.val
  have hself : P X (fun i : Idx => i.val) := P.of_raw (P.input X)
  have hP := P.innerFinalize hself (fun i => i.property)
  obtain ⟨M, k, hM⟩ := P_spaceRuns hP
  exact ⟨M, k, fun st hV s u => hM ⟨st, hV⟩ s u⟩

private noncomputable def initM : StackVM.Machine := Classical.choose initMachine_exists
private noncomputable def kInit : ℕ := Classical.choose (Classical.choose_spec initMachine_exists)
private noncomputable def condM : StackVM.Machine := Classical.choose condMachine_exists
private noncomputable def kCond : ℕ := Classical.choose (Classical.choose_spec condMachine_exists)
private noncomputable def stepM : StackVM.Machine := Classical.choose stepMachine_exists
private noncomputable def kStep : ℕ := Classical.choose (Classical.choose_spec stepMachine_exists)
private noncomputable def finalM : StackVM.Machine := Classical.choose finalMachine_exists
private noncomputable def kFinal : ℕ := Classical.choose (Classical.choose_spec finalMachine_exists)

/-- The fixed left-zone `StackVM.Machine` evaluating any valid `NodeInput` to `nodeTargetRem inp`. -/
noncomputable def innerMachine : StackVM.Machine :=
  (initM.seq (ArrayScanVM.ctrlWhile condM stepM)).seq finalM

/-- Certified left-zone space bound for `innerMachine` on `inp`. -/
noncomputable def innerSpace (inp : NodeInput) : ℕ :=
  let (_, K_cap, _) := innerPolyExponents
  let W_in := (encode inp).width
  let W_cap := (W_in + 2) ^ K_cap
  W_in + (W_in + 2) ^ kInit + W_cap +
    (W_cap + 2) ^ kCond + (W_cap + 2) ^ kStep + (W_cap + 2) ^ kFinal + 8

/-- Certified left-zone time bound for `innerMachine` on `inp`. -/
noncomputable def innerTime (inp : NodeInput) : ℕ :=
  let (_, K_cap, K_pre) := innerPolyExponents
  let W_in := (encode inp).width
  let W_cap := (W_in + 2) ^ K_cap
  let N_max := (W_in + 2) ^ K_pre * (innerFreqRadices inp).prod * (jwScaleRadices inp).prod
  (W_in + 2) ^ kInit +
    (N_max * ((W_cap + 2) ^ kStep + (W_cap + 2) ^ kCond + 6) + (W_cap + 2) ^ kCond + 4) +
    (W_cap + 2) ^ kFinal

/-- **Main Operational Semantics Theorem for `innerMachine`:**
For every valid `NodeInput`, `innerMachine` transforms `encode inp` into `encode (nodeTargetRem inp)`
on `main` (with empty `aux`) within `innerTime inp` steps and `innerSpace inp` bits of space! -/
theorem innerMachine_runs {inp : NodeInput} (hV : inp.Valid) :
    SpaceRuns innerMachine
      (io (encode inp).bits [])
      (io (encode (nodeTargetRem inp)).bits [])
      (innerTime inp) (innerSpace inp) := by
  obtain ⟨hWL_all, hcap_all, hpre_all⟩ := innerPolyExponents_spec
  let K_L := innerPolyExponents.1
  let K_cap := innerPolyExponents.2.1
  let K_pre := innerPolyExponents.2.2
  have hWL : WidthBoundFor inp (((encode inp).width + 2) ^ K_L) := hWL_all inp hV
  have hcap : stateWidthCap inp (((encode inp).width + 2) ^ K_L) ≤ ((encode inp).width + 2) ^ K_cap :=
    hcap_all inp hV
  have hpre : (auxPrimes inp).length * ((inp.degBound + 1) * inp.primeSearchLimit) ≤
      ((encode inp).width + 2) ^ K_pre := hpre_all inp hV
  obtain ⟨N, hN_le, hnot_done, hdone, hok, hfin_eq⟩ := innerRun_complete hV hWL
  let W_in := (encode inp).width
  let W_cap := (W_in + 2) ^ K_cap
  let W_loop := W_cap + (W_cap + 2) ^ kCond + (W_cap + 2) ^ kStep
  have hinit_spec := Classical.choose_spec (Classical.choose_spec initMachine_exists)
  have hcond_spec := Classical.choose_spec (Classical.choose_spec condMachine_exists)
  have hstep_spec := Classical.choose_spec (Classical.choose_spec stepMachine_exists)
  have hfinal_spec := Classical.choose_spec (Classical.choose_spec finalMachine_exists)
  have hinit : SpaceRuns initM (io (encode inp).bits []) (io (encode (innerRun inp 0)).bits [])
      ((W_in + 2) ^ kInit) (W_in + (W_in + 2) ^ kInit) := by
    have h := hinit_spec inp hV [] []
    simpa [initM, kInit, innerRun, W_in] using h
  have hwhile : SpaceRuns (ArrayScanVM.ctrlWhile condM stepM)
      (io (encode (innerRun inp 0)).bits [])
      (io (encode (innerRun inp N)).bits [])
      (N * ((W_cap + 2) ^ kStep + (W_cap + 2) ^ kCond + 6) + (W_cap + 2) ^ kCond + 4)
      (W_loop + 4) := by
    have h := ArrayScanVM.ctrlWhile_space condM stepM (fun st : InnerState => !st.done)
      (innerRun inp) (fun _ => []) [] N ((W_cap + 2) ^ kCond) ((W_cap + 2) ^ kStep) W_loop
      (fun j hj => by rw [hnot_done j hj]; rfl)
      (by rw [hdone]; rfl)
      (fun j hj => by
        obtain ⟨hVj, hwj⟩ := hok j hj
        have hwj' : (encode (innerRun inp j)).width ≤ W_cap := hwj.trans hcap
        have hc : SpaceRuns condM (io ((encode (innerRun inp j)).bits ++ []) [])
            (io ((encode (!(innerRun inp j).done, innerRun inp j)).bits ++ []) [])
            (((encode (innerRun inp j)).width + 2) ^ kCond)
            ((encode (innerRun inp j)).width + ([] : Word).length + ([] : Word).length +
              ((encode (innerRun inp j)).width + 2) ^ kCond) := hcond_spec (innerRun inp j) hVj [] []
        have hp := Nat.pow_le_pow_left (by omega : (encode (innerRun inp j)).width + 2 ≤ W_cap + 2) kCond
        exact hc.mono hp (by dsimp only [W_loop]; simp only [List.length_nil, Nat.add_zero]; omega))
      (fun j hj => by
        obtain ⟨hVj, hwj⟩ := hok j hj.le
        have hwj' : (encode (innerRun inp j)).width ≤ W_cap := hwj.trans hcap
        have hs : SpaceRuns stepM (io ((encode (innerRun inp j)).bits ++ []) [])
            (io ((encode (innerStep (innerRun inp j))).bits ++ []) [])
            (((encode (innerRun inp j)).width + 2) ^ kStep)
            ((encode (innerRun inp j)).width + ([] : Word).length + ([] : Word).length +
              ((encode (innerRun inp j)).width + 2) ^ kStep) := hstep_spec (innerRun inp j) hVj [] []
        have hp := Nat.pow_le_pow_left (by omega : (encode (innerRun inp j)).width + 2 ≤ W_cap + 2) kStep
        have hsucc : innerRun inp (j + 1) = innerStep (innerRun inp j) :=
          Function.iterate_succ_apply' innerStep j (innerInit inp)
        rw [hsucc]
        exact hs.mono hp (by dsimp only [W_loop]; simp only [List.length_nil, Nat.add_zero]; omega))
    simpa using h
  have hfinal : SpaceRuns finalM
      (io (encode (innerRun inp N)).bits [])
      (io (encode (nodeTargetRem inp)).bits [])
      ((W_cap + 2) ^ kFinal)
      (W_cap + (W_cap + 2) ^ kFinal) := by
    obtain ⟨hVN, hwN⟩ := hok N le_rfl
    have hwN' : (encode (innerRun inp N)).width ≤ W_cap := hwN.trans hcap
    have hf : SpaceRuns finalM (io ((encode (innerRun inp N)).bits ++ []) [])
        (io ((encode (innerFinalize (innerRun inp N))).bits ++ []) [])
        (((encode (innerRun inp N)).width + 2) ^ kFinal)
        ((encode (innerRun inp N)).width + ([] : Word).length + ([] : Word).length +
          ((encode (innerRun inp N)).width + 2) ^ kFinal) := hfinal_spec (innerRun inp N) hVN [] []
    have hp := Nat.pow_le_pow_left (by omega : (encode (innerRun inp N)).width + 2 ≤ W_cap + 2) kFinal
    rw [← hfin_eq]
    simpa only [List.append_nil] using hf.mono hp (by simp only [List.length_nil, Nat.add_zero]; omega)
  have hseq := seq_space (seq_space hinit hwhile) hfinal
  have hN_bound : N ≤ (W_in + 2) ^ K_pre * (innerFreqRadices inp).prod * (jwScaleRadices inp).prod := by
    refine hN_le.trans ?_
    have hmul : (auxPrimes inp).length * ((inp.degBound + 1) * inp.primeSearchLimit *
        (innerFreqRadices inp).prod * (jwScaleRadices inp).prod) =
        ((auxPrimes inp).length * ((inp.degBound + 1) * inp.primeSearchLimit)) *
          (innerFreqRadices inp).prod * (jwScaleRadices inp).prod := by ring
    rw [hmul]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpre)
  refine hseq.mono ?_ ?_
  · have hmul := Nat.mul_le_mul_right ((W_cap + 2) ^ kStep + (W_cap + 2) ^ kCond + 6) hN_bound
    change (W_in + 2) ^ kInit + (N * ((W_cap + 2) ^ kStep + (W_cap + 2) ^ kCond + 6) +
        (W_cap + 2) ^ kCond + 4) + (W_cap + 2) ^ kFinal ≤
      (W_in + 2) ^ kInit + (((W_in + 2) ^ K_pre * (innerFreqRadices inp).prod * (jwScaleRadices inp).prod) *
        ((W_cap + 2) ^ kStep + (W_cap + 2) ^ kCond + 6) + (W_cap + 2) ^ kCond + 4) + (W_cap + 2) ^ kFinal
    omega
  · change max (max (W_in + (W_in + 2) ^ kInit) (W_loop + 4)) (W_cap + (W_cap + 2) ^ kFinal) ≤
      W_in + (W_in + 2) ^ kInit + W_cap + (W_cap + 2) ^ kCond + (W_cap + 2) ^ kStep + (W_cap + 2) ^ kFinal + 8
    dsimp only [W_loop]
    omega

/-- **Polynomial Left-Zone Space Bound (`innerSpace_poly`):** -/
theorem innerSpace_poly :
    ∃ K : ℕ, ∀ inp : NodeInput, inp.Valid → innerSpace inp ≤ ((encode inp).width + 2) ^ K := by
  let K_cap := innerPolyExponents.2.1
  let kMax := max kInit (max kCond (max kStep kFinal))
  let M := (K_cap + 2) * kMax + K_cap + 1
  refine ⟨M + 4, fun inp _ => ?_⟩
  let W := (encode inp).width + 2
  have hW2 : 2 ≤ W := by omega
  have hWcap_le : W ^ K_cap + 2 ≤ W ^ (K_cap + 2) := by
    have hge1 : 1 ≤ W ^ K_cap := Nat.one_le_pow _ _ (by omega)
    have h4 : 4 * W ^ K_cap ≤ W ^ (K_cap + 2) := by
      rw [pow_add W K_cap 2, mul_comm 4]
      exact Nat.mul_le_mul_left (W ^ K_cap) (by nlinarith only [hW2])
    omega
  have hpow_cap : ∀ k ≤ kMax, (W ^ K_cap + 2) ^ k ≤ W ^ ((K_cap + 2) * kMax) := by
    intro k hk
    calc (W ^ K_cap + 2) ^ k
        ≤ (W ^ (K_cap + 2)) ^ k := Nat.pow_le_pow_left hWcap_le k
      _ = W ^ ((K_cap + 2) * k) := (pow_mul _ _ _).symm
      _ ≤ W ^ ((K_cap + 2) * kMax) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hk)
  have hmono : ∀ {a : ℕ}, a ≤ M → W ^ a ≤ W ^ M := fun ha => Nat.pow_le_pow_right (by omega) ha
  have hge1 : 1 ≤ W ^ M := Nat.one_le_pow _ _ (by omega)
  have hWin : (encode inp).width ≤ W ^ M := by
    have : W ≤ W ^ M := by calc W = W ^ 1 := (pow_one W).symm
      _ ≤ W ^ M := hmono (by omega)
    omega
  have hInit : W ^ kInit ≤ W ^ M := by
    refine hmono ?_
    have : kInit ≤ kMax := le_max_left _ _
    have : 1 * kMax ≤ (K_cap + 2) * kMax := Nat.mul_le_mul_right kMax (by omega)
    omega
  have hCap : W ^ K_cap ≤ W ^ M := hmono (by omega)
  have hCond : (W ^ K_cap + 2) ^ kCond ≤ W ^ M :=
    (hpow_cap kCond ((le_max_left _ _).trans (le_max_right _ _))).trans (hmono (by omega))
  have hStep : (W ^ K_cap + 2) ^ kStep ≤ W ^ M :=
    (hpow_cap kStep (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))).trans (hmono (by omega))
  have hFin : (W ^ K_cap + 2) ^ kFinal ≤ W ^ M :=
    (hpow_cap kFinal (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))).trans (hmono (by omega))
  have hsum : innerSpace inp ≤ 16 * W ^ M := by
    change (encode inp).width + W ^ kInit + W ^ K_cap +
      (W ^ K_cap + 2) ^ kCond + (W ^ K_cap + 2) ^ kStep + (W ^ K_cap + 2) ^ kFinal + 8 ≤ 16 * W ^ M
    omega
  have h16 : 16 * W ^ M ≤ W ^ (M + 4) := by
    rw [pow_add W M 4, mul_comm 16]
    have h16' : 16 ≤ W ^ 4 := by
      have : 2 ^ 4 ≤ W ^ 4 := Nat.pow_le_pow_left hW2 4
      omega
    exact Nat.mul_le_mul_left (W ^ M) h16'
  exact hsum.trans h16

/-- **Time Bound for `innerMachine` (`innerTime_bound`):** -/
theorem innerTime_bound :
    ∃ K : ℕ, ∀ inp : NodeInput, inp.Valid →
      innerTime inp ≤ ((encode inp).width + 2) ^ K * (innerFreqRadices inp).prod * (jwScaleRadices inp).prod := by
  let K_cap := innerPolyExponents.2.1
  let K_pre := innerPolyExponents.2.2
  let kMax := max kInit (max kCond (max kStep kFinal))
  let M := (K_cap + 2) * kMax + K_pre + 1
  refine ⟨M + 5, fun inp hV => ?_⟩
  let W := (encode inp).width + 2
  have hW2 : 2 ≤ W := by omega
  have hWcap_le : W ^ K_cap + 2 ≤ W ^ (K_cap + 2) := by
    have hge1 : 1 ≤ W ^ K_cap := Nat.one_le_pow _ _ (by omega)
    have h4 : 4 * W ^ K_cap ≤ W ^ (K_cap + 2) := by
      rw [pow_add W K_cap 2, mul_comm 4]
      exact Nat.mul_le_mul_left (W ^ K_cap) (by nlinarith only [hW2])
    omega
  have hpow_cap : ∀ k ≤ kMax, (W ^ K_cap + 2) ^ k ≤ W ^ ((K_cap + 2) * kMax) := by
    intro k hk
    calc (W ^ K_cap + 2) ^ k
        ≤ (W ^ (K_cap + 2)) ^ k := Nat.pow_le_pow_left hWcap_le k
      _ = W ^ ((K_cap + 2) * k) := (pow_mul _ _ _).symm
      _ ≤ W ^ ((K_cap + 2) * kMax) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hk)
  have hmono : ∀ {a : ℕ}, a ≤ M → W ^ a ≤ W ^ M := fun ha => Nat.pow_le_pow_right (by omega) ha
  have hge1 : 1 ≤ W ^ M := Nat.one_le_pow _ _ (by omega)
  have hprod_ge1 : 1 ≤ (innerFreqRadices inp).prod * (jwScaleRadices inp).prod :=
    Nat.mul_pos (innerFreqRadices_prod_pos hV) (jwScaleRadices_prod_pos inp)
  have hInit : W ^ kInit ≤ W ^ M := by
    refine hmono ?_
    have : kInit ≤ kMax := le_max_left _ _
    have : 1 * kMax ≤ (K_cap + 2) * kMax := Nat.mul_le_mul_right kMax (by omega)
    omega
  have hCond0 : (W ^ K_cap + 2) ^ kCond ≤ W ^ ((K_cap + 2) * kMax) :=
    hpow_cap kCond ((le_max_left _ _).trans (le_max_right _ _))
  have hStep0 : (W ^ K_cap + 2) ^ kStep ≤ W ^ ((K_cap + 2) * kMax) :=
    hpow_cap kStep (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hFin0 : (W ^ K_cap + 2) ^ kFinal ≤ W ^ ((K_cap + 2) * kMax) :=
    hpow_cap kFinal (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hCond : (W ^ K_cap + 2) ^ kCond ≤ W ^ M := hCond0.trans (hmono (by omega))
  have hFin : (W ^ K_cap + 2) ^ kFinal ≤ W ^ M := hFin0.trans (hmono (by omega))
  have hstep_fac : (W ^ K_cap + 2) ^ kStep + (W ^ K_cap + 2) ^ kCond + 6 ≤ 8 * W ^ ((K_cap + 2) * kMax) := by
    have : 1 ≤ W ^ ((K_cap + 2) * kMax) := Nat.one_le_pow _ _ (by omega)
    omega
  have hmain : W ^ K_pre * (innerFreqRadices inp).prod * (jwScaleRadices inp).prod *
      ((W ^ K_cap + 2) ^ kStep + (W ^ K_cap + 2) ^ kCond + 6) ≤
      8 * W ^ M * ((innerFreqRadices inp).prod * (jwScaleRadices inp).prod) := by
    have h1 := Nat.mul_le_mul_left (W ^ K_pre * (innerFreqRadices inp).prod * (jwScaleRadices inp).prod) hstep_fac
    have h2 : W ^ K_pre * (innerFreqRadices inp).prod * (jwScaleRadices inp).prod * (8 * W ^ ((K_cap + 2) * kMax)) =
        8 * (W ^ ((K_cap + 2) * kMax + K_pre)) * ((innerFreqRadices inp).prod * (jwScaleRadices inp).prod) := by
      rw [pow_add]; ring
    rw [h2] at h1
    refine h1.trans ?_
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 (hmono (by omega)))
  have hrest : W ^ kInit + (W ^ K_cap + 2) ^ kCond + 4 + (W ^ K_cap + 2) ^ kFinal ≤
      8 * W ^ M * ((innerFreqRadices inp).prod * (jwScaleRadices inp).prod) := by
    have hle : W ^ kInit + (W ^ K_cap + 2) ^ kCond + 4 + (W ^ K_cap + 2) ^ kFinal ≤ 8 * W ^ M := by omega
    exact hle.trans (Nat.le_mul_of_pos_right _ hprod_ge1)
  have htot : innerTime inp ≤ 16 * W ^ M * ((innerFreqRadices inp).prod * (jwScaleRadices inp).prod) := by
    have h2k : 8 * W ^ M * ((innerFreqRadices inp).prod * (jwScaleRadices inp).prod) +
        8 * W ^ M * ((innerFreqRadices inp).prod * (jwScaleRadices inp).prod) =
        16 * W ^ M * ((innerFreqRadices inp).prod * (jwScaleRadices inp).prod) := by ring
    change W ^ kInit +
      (W ^ K_pre * (innerFreqRadices inp).prod * (jwScaleRadices inp).prod *
        ((W ^ K_cap + 2) ^ kStep + (W ^ K_cap + 2) ^ kCond + 6) + (W ^ K_cap + 2) ^ kCond + 4) +
      (W ^ K_cap + 2) ^ kFinal ≤
      16 * W ^ M * ((innerFreqRadices inp).prod * (jwScaleRadices inp).prod)
    omega
  have h16 : 16 * W ^ M ≤ W ^ (M + 5) := by
    rw [pow_add W M 5, mul_comm 16]
    have h16' : 16 ≤ W ^ 5 := by
      have : 2 ^ 5 ≤ W ^ 5 := Nat.pow_le_pow_left hW2 5
      omega
    exact Nat.mul_le_mul_left (W ^ M) h16'
  calc innerTime inp
      ≤ 16 * W ^ M * ((innerFreqRadices inp).prod * (jwScaleRadices inp).prod) := htot
    _ ≤ W ^ (M + 5) * ((innerFreqRadices inp).prod * (jwScaleRadices inp).prod) := Nat.mul_le_mul_right _ h16
    _ = W ^ (M + 5) * (innerFreqRadices inp).prod * (jwScaleRadices inp).prod := by ring

end MachineAssembly

end Sqrt12.InnerMachine

#print axioms Sqrt12.InnerMachine.innerRun_complete
#print axioms Sqrt12.InnerMachine.innerMachine_runs
#print axioms Sqrt12.InnerMachine.innerSpace_poly
#print axioms Sqrt12.InnerMachine.innerTime_bound
