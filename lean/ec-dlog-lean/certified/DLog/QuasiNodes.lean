/-
Adapted for Lean 4.30.0-rc2 from
https://github.com/kzoacn/math/blob/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/dlog/DLog/QuasiNodes.lean
Copyright (c) 2026 Kaiyi Zhang. MIT license in DLog/License.lean.
-/
import DLog.GramShortest
import DLog.ExactBall

/-!
# Node bound for the shortest-vector search on a quasi-HKZ basis

The radius is the length of the first column. The projected suffix satisfies
the contiguous segment inequalities and begins at length at least the radius
divided by the square root of two. The estimate counts every visited prefix.
-/

namespace DLog.QuasiNodes

open Matrix DLog.Triangular DLog.Segment DLog.Enumeration
open DLog.RationalGeometry (QMat castMatrix)
open DLog.RationalCenters (blockCenter blockSq)
open DLog.HKZ (tailBlock tailBlock_positive)

variable {n : ℕ}

/-- At one node the feasible integers have scaled distance at most `R` from a
common center. The center may change from one node to another. -/
theorem integer_choices_le {a R : ℝ} {z : Finset ℤ} (ha : 0 < a) (hR : 0 ≤ R)
    (hz : ∃ c : ℝ, ∀ i ∈ z, |a * (i : ℝ) - c| ≤ R) :
    (z.card : ℝ) ≤ 1 + 2 * R / a := by
  rcases z.eq_empty_or_nonempty with he | hn
  · rw [he, Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨c, hc⟩ := hz
  let u := z.min' hn
  let v := z.max' hn
  have hsub : z ⊆ Finset.Icc u v :=
    fun i hi => Finset.mem_Icc.mpr ⟨z.min'_le i hi, z.le_max' i hi⟩
  have huv : u ≤ v := z.min'_le_max' hn
  have hcard : (z.card : ℤ) ≤ v + 1 - u := by
    rw [← Int.card_Icc_of_le u v (by omega)]
    exact_mod_cast Finset.card_le_card hsub
  have hcard' : (z.card : ℝ) ≤ (v : ℝ) + 1 - u := by exact_mod_cast hcard
  have hwidth : (v : ℝ) - u ≤ 2 * R / a := by
    rw [le_div_iff₀ ha]
    linarith only [(abs_le.mp (hc u (z.min'_mem hn))).1, (abs_le.mp (hc v (z.max'_mem hn))).2]
  linarith only [hcard', hwidth]

private theorem excess_nonpos {choices : List ℤ → Finset ℤ} {s : List ℝ} {z : List ℤ} {E : ℝ}
    (h : InBall choices s z E) : E ≤ 0 := by
  cases s with
  | nil => exact h
  | cons => exact h.1

/-- Each feasible integer lies in an interval of length at most `2 * R / a`.
The radius remaining at a node can be smaller than the initial radius. -/
theorem visits_product_le {choices : List ℤ → Finset ℤ} {R E : ℝ}
    {s : List ℝ} {z : List ℤ} (hR : 0 ≤ R) (he : -(R ^ 2) ≤ E)
    (hs : ∀ x ∈ s, 0 < x) (hw : InBall choices s z E) :
    (visits choices s z : ℝ) ≤ (s.length + 1 : ℝ) * factors (2 * R) s := by
  induction s generalizing z E with
  | nil => simp [visits, factors]
  | cons a t ih =>
    obtain ⟨_, c, hc⟩ := hw
    have ha := hs a (by simp)
    have hpos : ∀ x ∈ t, 0 < x := fun x hx => hs x (by simp [hx])
    have hb : ((choices z).card : ℝ) ≤ 1 + 2 * R / a := by
      apply integer_choices_le ha hR
      refine ⟨a * c, ?_⟩
      intro i hi
      rw [← mul_sub, ← Real.sqrt_sq hR]
      exact Real.abs_le_sqrt (by linarith only [he, excess_nonpos (hc i hi)])
    let M : ℝ := (t.length + 1 : ℝ) * factors (2 * R) t
    have hM : 0 ≤ M := mul_nonneg (by positivity)
      (zero_le_one.trans (factors_ge_one (by positivity) hpos))
    have hsum := Finset.sum_le_card_nsmul (choices z)
      (fun i => (visits choices t (i :: z) : ℝ)) M
      (fun i hi => ih (he.trans (le_add_of_nonneg_left (sq_nonneg _))) hpos (hc i hi))
    rw [nsmul_eq_mul] at hsum
    rw [visits, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
    calc
      _ ≤ factors (2 * R) (a :: t) + (1 + 2 * R / a) * M :=
        add_le_add (factors_ge_one (by positivity) hs)
          (hsum.trans (mul_le_mul_of_nonneg_right hb hM))
      _ = _ := by
        simp only [M, factors, List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add,
          Nat.cast_one]
        ring

/-- The leading direction costs at most three choices. The suffix has at most
`1 + 2 * √2 ≤ 4` times its normalized short-length factor per direction. -/
theorem factors_le {h : ℝ} {t : List ℝ} (hh : 0 < h) (ht : ∀ x ∈ t, 0 < x)
    (hs : StartsAt (h / Real.sqrt 2) t) (hm : SegmentBound t) (hn : t.length = n) :
    factors (2 * h) (h :: t).reverse ≤ 3 * 4 ^ n * Real.sqrt (n + 1 : ℝ) ^ n := by
  have hc : 1 + 2 * h / (h / Real.sqrt 2) ≤ 4 := by
    rw [div_div_eq_mul_div, mul_right_comm, mul_div_cancel_right₀ _ hh.ne']
    have : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr (by norm_num)
    linarith
  have hpen := normalized_penalty_le (by positivity) ht hs hm (D := n + 1) (by omega)
  have hf := factors_scaled_le (show 0 ≤ 2 * h by positivity)
    (show 0 < h / Real.sqrt 2 by positivity) ht
  have htail : factors (2 * h) t ≤ 4 ^ n * Real.sqrt (n + 1 : ℝ) ^ n := by
    refine hf.trans ?_
    rw [hn, Nat.cast_add, Nat.cast_one] at hpen
    rw [hn]
    have hp : 0 ≤ (t.map fun x => max 1 (h / Real.sqrt 2 / x)).prod := by
      apply zero_le_one.trans
      apply List.one_le_prod
      simp
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hc _) hpen hp (by positivity)
  rw [factors, List.map_reverse, List.prod_reverse, List.map_cons, List.prod_cons,
    mul_div_cancel_right₀ _ hh.ne', show (1 : ℝ) + 2 = 3 by norm_num, mul_assoc]
  exact mul_le_mul_of_nonneg_left htail (by norm_num)

/-- The auxiliary tree uses the same centers, squared lengths and initial
budget as `GramShortest.search`. The argument `n` below is the suffix rank. -/
def nodes (G : QMat (n + 1)) : ℕ :=
  ExactBall.rationalVisits (blockCenter G 0 (fun _ => 0)) (blockSq G)
    (GramShortest.normSq G (GramShortest.first (n + 1)))

theorem nodes_eq (G : QMat (n + 1)) :
    nodes G = ExactBall.rationalVisits (blockCenter G 0 (fun _ => 0)) (blockSq G) (G 0 0) := by
  rw [nodes, GramShortest.normSq_first]

noncomputable def bound (n : ℕ) : ℝ :=
  ((n : ℝ) + 2) * 3 * 4 ^ n * Real.sqrt (n + 1 : ℝ) ^ n

theorem gram_zero {G : QMat (n + 1)} {R : Mat (n + 1)} (hr : Positive R)
    (hg : castMatrix G = Rᵀ * R) : (G 0 0 : ℝ) = R 0 0 ^ 2 := by
  have hz (i : Fin n) : R i.succ 0 = 0 := hr.upper (Fin.succ_pos i)
  change castMatrix G 0 0 = _
  rw [hg, Matrix.mul_apply, Fin.sum_univ_succ]
  simp [hz, sq]

/-- The weak form requires only the contiguous inequalities on the suffix
and a lower bound on its first length when the suffix is nonempty. -/
theorem nodes_le_segments {G : QMat (n + 1)} {R : Mat (n + 1)} (hr : Positive R)
    (hg : castMatrix G = Rᵀ * R) (hm : SegmentBound (lengths (tailBlock R)))
    (hs : StartsAt (R 0 0 / Real.sqrt 2) (lengths (tailBlock R))) :
    (nodes G : ℝ) ≤ bound n := by
  have hh := hr.diag 0
  have hsq := gram_zero hr hg
  have hB : (0 : ℚ) ≤ G 0 0 := by
    have : (0 : ℝ) ≤ (G 0 0 : ℝ) := hsq.symm ▸ sq_nonneg _
    exact_mod_cast this
  obtain ⟨hp, hl⟩ := RationalCenters.blockSq_spec hr hg
  have he : ExactBall.lengths (blockSq G) = (R 0 0 :: lengths (tailBlock R)).reverse := by
    rw [hl, SplitGeometry.lengths, List.ofFn_succ]
    rfl
  let c := blockCenter G 0 (fun _ => 0)
  have hw := ExactBall.inBall (fun z => (c z : ℝ)) (ExactBall.lengths_pos hp) (R 0 0)
  have hv := visits_product_le hh.le le_rfl (ExactBall.lengths_pos hp) hw
  rw [nodes_eq, ExactBall.rationalVisits_eq _ hp hB, hsq, Real.sqrt_sq hh.le]
  apply hv.trans
  have hlen := lengths_length (tailBlock R)
  have hf := factors_le hh (lengths_pos (tailBlock_positive hr)) hs hm hlen
  rw [he, List.length_reverse, List.length_cons, hlen, Nat.cast_add, Nat.cast_one]
  exact (mul_le_mul_of_nonneg_left hf (by positivity)).trans_eq (by unfold bound; ring)

/-- HKZ on the projected suffix implies the contiguous estimates. -/
theorem nodes_le {G : QMat (n + 1)} {R : Mat (n + 1)} (hr : Positive R)
    (hg : castMatrix G = Rᵀ * R) (hk : ProjectedShortest (tailBlock R))
    (hs : StartsAt (R 0 0 / Real.sqrt 2) (lengths (tailBlock R))) :
    (nodes G : ℝ) ≤ bound n :=
  nodes_le_segments hr hg (segment_bound (tailBlock_positive hr) hk) hs

/-- For a size-reduced first pair the successful Kannan test implies the
required lower bound on the next diagonal. -/
theorem pair_bound {R : Mat (n + 2)} (hr : Positive R)
    (hsize : |R 0 1| ≤ R 0 0 / 2)
    (hpair : 3 * R 0 0 ^ 2 ≤ 4 * (Rᵀ * R) 1 1) :
    R 0 0 / Real.sqrt 2 ≤ R 1 1 := by
  have hz (i : Fin n) : R i.succ.succ 1 = 0 := by
    apply hr.upper
    rw [← Fin.succ_zero_eq_one]
    exact Fin.succ_lt_succ_iff.mpr (Fin.succ_pos i)
  have he : (Rᵀ * R) 1 1 = R 0 1 ^ 2 + R 1 1 ^ 2 := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp [hz, sq]
  rw [he] at hpair
  have h₁ := sq_le_sq' (abs_le.mp hsize).1 (abs_le.mp hsize).2
  apply (sq_le_sq₀ (div_nonneg (hr.diag 0).le (Real.sqrt_nonneg _)) (hr.diag 1).le).mp
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  linarith only [hpair, h₁]

theorem starts_of_test {G : QMat (n + 2)} {R : Mat (n + 2)} (hr : Positive R)
    (hg : castMatrix G = Rᵀ * R) (hsize : SizeReduction.SizeReduced R)
    (htest : 3 * G 0 0 ≤ 4 * G 1 1) :
    StartsAt (R 0 0 / Real.sqrt 2) (lengths (tailBlock R)) := by
  have ht : 3 * (G 0 0 : ℝ) ≤ 4 * (G 1 1 : ℝ) := by exact_mod_cast htest
  rw [gram_zero hr hg, show (G 1 1 : ℝ) = (Rᵀ * R) 1 1 by rw [← hg]; rfl] at ht
  rw [lengths, List.ofFn_succ, StartsAt]
  simpa [tailBlock] using pair_bound hr (hsize Fin.zero_lt_one) ht

/-- This uses exactly the rational comparison in the improving loop together
with the size reduction and the HKZ condition on the projected basis. -/
theorem nodes_le_of_test {G : QMat (n + 2)} {R : Mat (n + 2)} (hr : Positive R)
    (hg : castMatrix G = Rᵀ * R) (hk : ProjectedShortest (tailBlock R))
    (hsize : SizeReduction.SizeReduced R) (htest : 3 * G 0 0 ≤ 4 * G 1 1) :
    (nodes G : ℝ) ≤ bound (n + 1) :=
  nodes_le hr hg hk (starts_of_test hr hg hsize htest)

/-- An absolute constant for the local term in the rank recurrence. -/
theorem bound_le (n : ℕ) :
    bound n ≤ 6 ^ (n + 1) * Real.sqrt (n + 1 : ℕ) ^ (n + 1) := by
  have hc : ((n : ℝ) + 2) * 3 * 4 ^ n ≤ 6 ^ (n + 1) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      push_cast
      calc
        _ = ((n : ℝ) + 1 + 2) * 3 * 4 * 4 ^ n := by rw [pow_succ]; ring
        _ ≤ (((n : ℝ) + 2) * 3 * 6) * 4 ^ n :=
          mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
        _ = (((n : ℝ) + 2) * 3 * 4 ^ n) * 6 := by ring
        _ ≤ 6 ^ (n + 1) * 6 := mul_le_mul_of_nonneg_right ih (by norm_num)
        _ = _ := (pow_succ _ _).symm
  have hs : 1 ≤ Real.sqrt (n + 1 : ℝ) := Real.one_le_sqrt.mpr (by simp)
  rw [bound, Nat.cast_add, Nat.cast_one]
  exact mul_le_mul hc (pow_le_pow_right₀ hs (Nat.le_succ n)) (by positivity) (by positivity)

end DLog.QuasiNodes
