import Sqrt12.ShortBoxPTAcc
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

/-! ## Section 5: Polynomial Step-Count Bound `sbTotalSteps_le` -/

/-- Helper: `(2 * ℓ + 2) ^ (2 * ℓ)` for `ℓ ≤ shortBoxMaxDepth (2 * B₀)` is bounded by
`102 ^ 100 * (2 * B₀ + 1) ^ 2` for ALL `B₀ : ℕ`! -/
private lemma depth_pow_depth_le (B₀ ℓ : ℕ) (hℓ : ℓ ≤ shortBoxMaxDepth (2 * B₀)) :
    (2 * ℓ + 2) ^ (2 * ℓ) ≤ 102 ^ 100 * (2 * B₀ + 1) ^ 2 := by
  set k := ((2 * B₀).size + 1).size
  have hℓk : ℓ ≤ 6 + 4 * k := hℓ
  by_cases hk : k ≤ 11
  · have hℓ50 : ℓ ≤ 50 := by omega
    have h1 : (2 * ℓ + 2) ^ (2 * ℓ) ≤ 102 ^ 100 := by
      calc (2 * ℓ + 2) ^ (2 * ℓ)
          ≤ 102 ^ (2 * ℓ) := Nat.pow_le_pow_left (by omega) _
        _ ≤ 102 ^ 100 := Nat.pow_le_pow_right (by decide) (by omega)
    exact h1.trans (Nat.le_mul_of_pos_right _ (by positivity))
  · push Not at hk
    -- For `k ≥ 12`, `2 * ℓ + 2 ≤ 2 ^ (k + 4)`, so `(2*ℓ+2)^(2*ℓ) ≤ 2^((12+8*k)*(k+4)) ≤ 2^(2^(k-1)-2) ≤ (2*B₀+1)^2`!
    have hbase : 2 * ℓ + 2 ≤ 2 ^ (k + 4) := by
      have h1 : 2 * ℓ + 2 ≤ 14 + 8 * k := by omega
      have h2 : ∀ n, 14 + 8 * n ≤ 2 ^ (n + 4) := by
        intro n; induction n with
        | zero => decide
        | succ n ih => rw [show n + 1 + 4 = (n + 4) + 1 by omega, pow_succ]; omega
      exact h1.trans (h2 k)
    have hexp_quad : (2 * ℓ) * (k + 4) ≤ 2 ^ (k - 1) := by
      have h1 : (2 * ℓ) * (k + 4) ≤ (12 + 8 * k) * (k + 4) :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : ∀ m, (12 + 8 * (m + 12)) * ((m + 12) + 4) ≤ 2 ^ (m + 11) := by
        intro m; induction m with
        | zero => decide
        | succ m ih =>
          rw [show m + 1 + 11 = (m + 11) + 1 by omega, pow_succ]
          have hstep : (12 + 8 * (m + 1 + 12)) * ((m + 1 + 12) + 4) ≤
              2 * ((12 + 8 * (m + 12)) * ((m + 12) + 4)) := by
            have hdiff : 2 * ((12 + 8 * (m + 12)) * ((m + 12) + 4)) =
                (12 + 8 * (m + 1 + 12)) * ((m + 1 + 12) + 4) + (8 * m ^ 2 + 220 * m + 1484) := by ring
            exact Nat.le_of_add_right_le hdiff.ge
          exact hstep.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right 2 ih)
      have hk12 := h2 (k - 12)
      have hsub1 : k - 12 + 12 = k := by omega
      have hsub2 : k - 12 + 11 = k - 1 := by omega
      rw [hsub1, hsub2] at hk12
      exact h1.trans hk12
    -- Now relate `2^(k - 1)` to `(2 * B₀).size`:
    have hs_pos : 0 < (2 * B₀).size + 1 := Nat.succ_pos _
    have hk_lb : 2 ^ (k - 1) ≤ (2 * B₀).size + 1 := by
      have hk_pos : 0 < k := by omega
      have h1 := Nat.size_pos.mpr hs_pos
      have hlt : ¬ (2 * B₀).size + 1 < 2 ^ (k - 1) := by
        intro hlt'
        have := Nat.size_le.mpr hlt'
        omega
      omega
    have hB_lb : 2 ^ ((2 * B₀).size - 1) ≤ 2 * B₀ + 1 := by
      by_cases h0 : 2 * B₀ = 0
      · simp [h0]
      · have hpos : 0 < 2 * B₀ := by omega
        have hlt : ¬ 2 * B₀ < 2 ^ ((2 * B₀).size - 1) := by
          intro hlt'
          have := Nat.size_le.mpr hlt'
          have hsz := Nat.size_pos.mpr hpos
          omega
        omega
    have hpow_le : 2 ^ (2 ^ (k - 1)) ≤ (2 * B₀ + 1) ^ 2 * 102 ^ 100 := by
      have h1 : 2 ^ (k - 1) ≤ 2 * ((2 * B₀).size - 1) + 4 := by
        have hsz : 2 ≤ (2 * B₀).size := by
          have : 2 ^ 11 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          have : 2 ^ 11 = 2048 := by decide
          omega
        omega
      calc 2 ^ (2 ^ (k - 1))
          ≤ 2 ^ (2 * ((2 * B₀).size - 1) + 4) := Nat.pow_le_pow_right (by decide) h1
        _ = (2 ^ ((2 * B₀).size - 1)) ^ 2 * 2 ^ 4 := by rw [pow_add, mul_comm 2, pow_mul]
        _ ≤ (2 * B₀ + 1) ^ 2 * 102 ^ 100 :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hB_lb 2) (by
              calc 2 ^ 4 ≤ 102 ^ 4 := Nat.pow_le_pow_left (by decide) 4
                _ ≤ 102 ^ 100 := Nat.pow_le_pow_right (by decide) (by decide))
    calc (2 * ℓ + 2) ^ (2 * ℓ)
        ≤ (2 ^ (k + 4)) ^ (2 * ℓ) := Nat.pow_le_pow_left hbase _
      _ = 2 ^ ((k + 4) * (2 * ℓ)) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (2 ^ (k - 1)) := Nat.pow_le_pow_right (by decide) (by rw [mul_comm]; exact hexp_quad)
      _ ≤ (2 * B₀ + 1) ^ 2 * 102 ^ 100 := hpow_le
      _ = 102 ^ 100 * (2 * B₀ + 1) ^ 2 := mul_comm _ _

/-- Helper: telescoping bound on the product of `A_t^6` across all `ℓ` ShortBox schedule levels:
`∏_{t < ℓ} (A_t ^ 6) ≤ (2 ^ 20) ^ ℓ * (2 * B₀) ^ 3`! -/
private lemma prod_schedule_A_pow6_le {B₀ : ℕ} (hB₀ : 1 ≤ B₀) :
    let sch := shortBoxSchedule (2 * B₀)
    ((sch.map fun p => p.1 ^ 6).prod) ≤ (2 ^ 20) ^ sch.length * (2 * B₀) ^ 3 := by
  intro sch
  have hsp := shortBoxScheduleAux_spec (2 * B₀) (shortBoxMaxDepth (2 * B₀))
  change ((shortBoxScheduleAux (2 * B₀) (shortBoxMaxDepth (2 * B₀))).2.map fun p => p.1 ^ 6).prod ≤
    (2 ^ 20) ^ (shortBoxScheduleAux (2 * B₀) (shortBoxMaxDepth (2 * B₀))).2.length * (2 * B₀) ^ 3
  generalize shortBoxScheduleAux (2 * B₀) (shortBoxMaxDepth (2 * B₀)) = aux at hsp ⊢
  rcases aux with ⟨w_end, sch'⟩
  set ℓ := sch'.length
  by_cases hℓ0 : ℓ = 0
  · have hnil : sch' = [] := List.eq_nil_of_length_eq_zero hℓ0
    rw [hnil, hℓ0]; simp
    exact Nat.one_le_pow 3 (2 * B₀) (by omega)
  · have hℓpos : 0 < ℓ := by omega
    let W (t : ℕ) : ℕ := if ht : t < ℓ then (sch'[t]'ht).2 else w_end
    let A (t : ℕ) : ℕ := if ht : t < ℓ then (sch'[t]'ht).1 else 1
    have hW0 : W 0 = 2 * B₀ := by
      dsimp only [W]; rw [dif_pos hℓpos]; exact hsp.2.2 hℓpos
    have hstep : ∀ t < ℓ, (A t) ^ 5 ≤ 2 * W t ∧ W (t + 1) = 40 * (A t) ^ 3 := by
      intro t ht
      obtain ⟨hgt, hAeq, hWnext⟩ := hsp.1 t ht
      have hWt : W t = (sch'[t]'ht).2 := dif_pos ht
      have hAt : A t = fifthRootCeil (W t) := by dsimp only [A]; rw [dif_pos ht, hWt]; exact hAeq
      have hW1 : W (t + 1) = shortBoxNextW (W t) := by
        dsimp only [W]; rw [dif_pos ht]; exact hWnext
      constructor
      · have h9 : 9 ≤ A t := by
          by_contra hlt; push Not at hlt
          have hle8 : A t ≤ 8 := by omega
          have hge := (fifthRootCeil_spec (W t)).1
          rw [← hAt] at hge
          have h85 : (A t) ^ 5 ≤ 8 ^ 5 := Nat.pow_le_pow_left hle8 5
          have : 8 ^ 5 = shortBoxThresh := by unfold shortBoxThresh; norm_num
          rw [hWt] at hge
          omega
        have hsub := (fifthRootCeil_spec (W t)).2 (by rw [← hAt]; omega)
        rw [← hAt] at hsub
        have hpoly : (A t) ^ 5 ≤ 2 * (A t - 1) ^ 5 := by
          obtain ⟨u, hu⟩ : ∃ u, A t = u + 9 := ⟨A t - 9, by omega⟩
          rw [hu, show u + 9 - 1 = u + 8 by omega]
          have hdiff : 2 * (u + 8) ^ 5 = (u + 9) ^ 5 +
              (u ^ 5 + 35 * u ^ 4 + 470 * u ^ 3 + 2950 * u ^ 2 + 8155 * u + 6487) := by ring
          omega
        omega
      · rw [hW1]; unfold shortBoxNextW; rw [← hAt]
    have htele : (∏ t ∈ Finset.range ℓ, W t) ^ 2 ≤ (8 * 40 ^ 5) ^ ℓ * (W 0) ^ 5 := by
      have hstep5 : ∀ t < ℓ, (W (t + 1)) ^ 5 ≤ 8 * 40 ^ 5 * (W t) ^ 3 := fun t ht => by
        obtain ⟨hA5, hW1⟩ := hstep t ht
        calc (W (t + 1)) ^ 5 = (40 * (A t) ^ 3) ^ 5 := by rw [hW1]
          _ = 40 ^ 5 * ((A t) ^ 5) ^ 3 := by ring
          _ ≤ 40 ^ 5 * (2 * W t) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hA5 3)
          _ = 8 * 40 ^ 5 * (W t) ^ 3 := by ring
      have hprod5 : (∏ t ∈ Finset.range ℓ, (W (t + 1)) ^ 5) ≤
          (8 * 40 ^ 5) ^ ℓ * (∏ t ∈ Finset.range ℓ, (W t) ^ 3) := by
        calc ∏ t ∈ Finset.range ℓ, (W (t + 1)) ^ 5
            ≤ ∏ t ∈ Finset.range ℓ, (8 * 40 ^ 5 * (W t) ^ 3) :=
              Finset.prod_le_prod' fun t ht => hstep5 t (Finset.mem_range.mp ht)
          _ = (8 * 40 ^ 5) ^ ℓ * (∏ t ∈ Finset.range ℓ, (W t) ^ 3) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      have hshift_gen : ∀ m, W 0 * (∏ t ∈ Finset.range m, W (t + 1)) =
          (∏ t ∈ Finset.range m, W t) * W m := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.prod_range_succ, Finset.prod_range_succ, ← mul_assoc, ih, mul_right_comm]
      have hWℓ_pos : 1 ≤ W ℓ := by
        have hlast := hstep (ℓ - 1) (by omega)
        have heq : (ℓ - 1) + 1 = ℓ := by omega
        rw [heq] at hlast
        have hA1 : 1 ≤ A (ℓ - 1) := by
          dsimp only [A]; rw [dif_pos (by omega), (hsp.1 (ℓ - 1) (by omega)).2.1]
          exact fifthRootCeil_ge_one _
        have : 1 ≤ (A (ℓ - 1)) ^ 3 := Nat.one_le_pow _ _ hA1
        omega
      have hP_pos : 0 < ∏ t ∈ Finset.range ℓ, W t := by
        apply Finset.prod_pos; intro t ht
        have hgt := (hsp.1 t (Finset.mem_range.mp ht)).1
        dsimp only [W]; rw [dif_pos (Finset.mem_range.mp ht)]; unfold shortBoxThresh at hgt; omega
      set P := ∏ t ∈ Finset.range ℓ, W t
      have h5_ineq : P ^ 5 * (W ℓ) ^ 5 ≤ (W 0) ^ 5 * ((8 * 40 ^ 5) ^ ℓ * P ^ 3) := by
        have h1 : (W 0) ^ 5 * (∏ t ∈ Finset.range ℓ, (W (t + 1)) ^ 5) = P ^ 5 * (W ℓ) ^ 5 := by
          rw [Finset.prod_pow, ← mul_pow, hshift_gen ℓ, mul_pow]
        rw [← h1]
        have h2 := Nat.mul_le_mul_left ((W 0) ^ 5) hprod5
        conv_rhs at h2 => rw [Finset.prod_pow]
        exact h2
      have hP5 : P ^ 5 ≤ (W 0) ^ 5 * (8 * 40 ^ 5) ^ ℓ * P ^ 3 := by
        have h1 : 1 ≤ (W ℓ) ^ 5 := Nat.one_le_pow _ _ hWℓ_pos
        calc P ^ 5 = P ^ 5 * 1 := (mul_one _).symm
          _ ≤ P ^ 5 * (W ℓ) ^ 5 := Nat.mul_le_mul_left _ h1
          _ ≤ (W 0) ^ 5 * ((8 * 40 ^ 5) ^ ℓ * P ^ 3) := h5_ineq
          _ = (W 0) ^ 5 * (8 * 40 ^ 5) ^ ℓ * P ^ 3 := by ring
      have hP2 : P ^ 2 * P ^ 3 ≤ ((8 * 40 ^ 5) ^ ℓ * (W 0) ^ 5) * P ^ 3 := by
        calc P ^ 2 * P ^ 3 = P ^ 5 := by ring
          _ ≤ (W 0) ^ 5 * (8 * 40 ^ 5) ^ ℓ * P ^ 3 := hP5
          _ = ((8 * 40 ^ 5) ^ ℓ * (W 0) ^ 5) * P ^ 3 := by ring
      exact Nat.le_of_mul_le_mul_right hP2 (pow_pos hP_pos 3)
    have hmap_eq : (sch'.map fun p => p.1 ^ 6).prod = ∏ t ∈ Finset.range ℓ, (A t) ^ 6 := by
      have hgen : ∀ l : List (ℕ × ℕ), (l.map fun p => p.1 ^ 6).prod =
          ∏ t ∈ Finset.range l.length, (if ht : t < l.length then (l[t]'ht).1 else 1) ^ 6 := by
        intro l; induction l with
        | nil => simp
        | cons a tl ih =>
          simp only [List.map_cons, List.prod_cons, List.length_cons, Finset.prod_range_succ',
            Nat.zero_lt_succ, dite_true, List.getElem_cons_zero, Nat.add_lt_add_iff_right,
            List.getElem_cons_succ, ih, mul_comm]
      exact hgen sch'
    rw [hmap_eq]
    set Q := ∏ t ∈ Finset.range ℓ, (A t) ^ 6
    have hQ5 : Q ^ 5 ≤ ((2 ^ 20) ^ ℓ * (2 * B₀) ^ 3) ^ 5 := by
      have h1 : Q ^ 5 = ∏ t ∈ Finset.range ℓ, ((A t) ^ 5) ^ 6 := by
        unfold Q; rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun t _ => by ring
      have h2 : (∏ t ∈ Finset.range ℓ, ((A t) ^ 5) ^ 6) ≤
          2 ^ (6 * ℓ) * (∏ t ∈ Finset.range ℓ, W t) ^ 6 := by
        calc ∏ t ∈ Finset.range ℓ, ((A t) ^ 5) ^ 6
            ≤ ∏ t ∈ Finset.range ℓ, (2 * W t) ^ 6 :=
              Finset.prod_le_prod' fun t ht => Nat.pow_le_pow_left (hstep t (Finset.mem_range.mp ht)).1 6
          _ = (∏ _t ∈ Finset.range ℓ, 2 ^ 6) * (∏ t ∈ Finset.range ℓ, (W t) ^ 6) := by
              simp_rw [mul_pow]; rw [Finset.prod_mul_distrib]
          _ = 2 ^ (6 * ℓ) * (∏ t ∈ Finset.range ℓ, W t) ^ 6 := by
              rw [Finset.prod_const, Finset.card_range, ← pow_mul, Finset.prod_pow]
      have h3 : (∏ t ∈ Finset.range ℓ, W t) ^ 6 ≤ ((8 * 40 ^ 5) ^ ℓ * (W 0) ^ 5) ^ 3 := by
        rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul]
        exact Nat.pow_le_pow_left htele 3
      have hconst : 2 ^ 6 * (8 * 40 ^ 5) ^ 3 ≤ (2 ^ 20) ^ 5 := by norm_num
      calc Q ^ 5 ≤ 2 ^ (6 * ℓ) * ((8 * 40 ^ 5) ^ ℓ * (W 0) ^ 5) ^ 3 :=
            (h1 ▸ h2).trans (Nat.mul_le_mul_left _ h3)
        _ = (2 ^ 6 * (8 * 40 ^ 5) ^ 3) ^ ℓ * ((W 0) ^ 3) ^ 5 := by
            rw [mul_pow, ← pow_mul, ← pow_mul, pow_mul 2 6 ℓ, mul_comm ℓ 3, pow_mul (8 * 40 ^ 5) 3 ℓ,
              ← mul_assoc, ← mul_pow, mul_comm 5 3, ← pow_mul]
        _ ≤ ((2 ^ 20) ^ 5) ^ ℓ * ((2 * B₀) ^ 3) ^ 5 := by
            rw [hW0]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hconst ℓ)
        _ = ((2 ^ 20) ^ ℓ * (2 * B₀) ^ 3) ^ 5 := by
            rw [← pow_mul (2 ^ 20) 5 ℓ, mul_comm 5 ℓ, pow_mul (2 ^ 20) ℓ 5, ← mul_pow]
    by_contra hgt
    push Not at hgt
    have hlt5 := Nat.pow_lt_pow_left hgt (by decide : 5 ≠ 0)
    omega

set_option maxHeartbeats 1600000 in
/-- **Main Polynomial Step-Count Bound (`sbTotalSteps_le`):**
For EVERY valid `ShortBoxSpec`, the total number of ShortBox ticks `sbTotalSteps spec`
is polynomially bounded in `2 ^ (4 * spec.totalDim)` and `spec.B₀` (with explicit universal constants!):
`sbTotalSteps spec ≤ 102 ^ 100 * (2 ^ (4 * spec.totalDim) + spec.B₀ + 2) ^ 33`! -/
theorem sbTotalSteps_le {spec : ShortBoxSpec} (hv : spec.Valid) :
    sbTotalSteps spec ≤ 102 ^ 100 * (2 ^ (4 * spec.totalDim) + spec.B₀ + 2) ^ 33 := by
  suffices hgen : ∀ C102 : ℕ,
      (∀ B₀ ℓ, ℓ ≤ shortBoxMaxDepth (2 * B₀) → (2 * ℓ + 2) ^ (2 * ℓ) ≤ C102 * (2 * B₀ + 1) ^ 2) →
      sbTotalSteps spec ≤ C102 * (2 ^ (4 * spec.totalDim) + spec.B₀ + 2) ^ 33 from
    hgen (102 ^ 100) depth_pow_depth_le
  intro C102 hC102
  set S := 2 ^ (4 * spec.totalDim) + spec.B₀ + 2
  have hmx1 : 1 ≤ spec.m_x := hv.mx_pos
  have hB1 : 1 ≤ spec.B₀ := hv.B₀_pos
  have htot1 : 1 ≤ spec.totalDim := by
    have := spec.s_add_mx_le_totalDim; omega
  have hS_ge19 : 19 ≤ S := by
    have : 16 ≤ 2 ^ (4 * spec.totalDim) :=
      (show 16 = 2 ^ 4 by decide).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  set ℓ := spec.depth
  have hℓ_le : ℓ ≤ shortBoxMaxDepth (2 * spec.B₀) := shortBoxSchedule_length_le (2 * spec.B₀)
  -- Key domination facts from `4 * totalDim ≥ 4 * m_x * (2 * ℓ + 1) = 8 * m_x * ℓ + 4 * m_x`:
  have h4dim : 8 * spec.m_x * ℓ + 4 * spec.m_x ≤ 4 * spec.totalDim := by
    unfold ShortBoxSpec.totalDim; nlinarith only [hmx1]
  have h2_8ℓ : 2 ^ (8 * ℓ) ≤ S := by
    have h1 : 8 * ℓ ≤ 4 * spec.totalDim := by nlinarith only [h4dim, hmx1]
    exact (Nat.pow_le_pow_right (by decide) h1).trans (by omega)
  have h2_4m : 2 ^ (4 * spec.m_x) ≤ S :=
    (Nat.pow_le_pow_right (by decide) (by omega : 4 * spec.m_x ≤ 4 * spec.totalDim)).trans (by omega)
  have h2_8mℓ : 2 ^ (8 * spec.m_x * ℓ) ≤ S :=
    (Nat.pow_le_pow_right (by decide) (by omega : 8 * spec.m_x * ℓ ≤ 4 * spec.totalDim)).trans (by omega)
  have hmx_le : spec.m_x ≤ S :=
    Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_right (by decide) (by omega : spec.m_x ≤ 4 * spec.m_x)).trans h2_4m)
  have hℓ_le_S : 2 * ℓ + 2 ≤ S := by
    have h1 : 2 * ℓ + 2 ≤ 2 ^ (2 * ℓ + 2) := Nat.lt_two_pow_self.le
    have h2 : 2 * ℓ + 2 ≤ 4 * spec.totalDim := by nlinarith only [h4dim, hmx1]
    exact (h1.trans (Nat.pow_le_pow_right (by decide) h2)).trans (by omega)
  have hB_le : 2 * spec.B₀ + 1 ≤ 2 * S := by
    have : 0 ≤ 2 ^ (4 * spec.totalDim) := Nat.zero_le _
    dsimp only [S]; omega
  -- 1. Branch factors:
  have hf_e0 : 2 ^ spec.m_x ≤ S :=
    (Nat.pow_le_pow_right (by decide) (by omega : spec.m_x ≤ 4 * spec.m_x)).trans h2_4m
  have hf_br : 3 ^ (ℓ * spec.m_x) ≤ S := by
    calc 3 ^ (ℓ * spec.m_x) ≤ (2 ^ 2) ^ (ℓ * spec.m_x) := Nat.pow_le_pow_left (by decide) _
      _ = 2 ^ (2 * (ℓ * spec.m_x)) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (8 * spec.m_x * ℓ) := Nat.pow_le_pow_right (by decide) (by nlinarith only [hmx1])
      _ ≤ S := h2_8mℓ
  have hf_term : (terminalPoints (Fin spec.m_x) ((spec.m_x * spec.finalW ^ 2 : ℕ) : ℤ)).card ≤ S ^ 6 := by
    refine (card_terminalPoints_le spec.m_x spec.finalW (sbFinalW_pos hv)).trans ?_
    have hfw : spec.finalW ≤ shortBoxThresh := shortBoxFinalW_le (2 * spec.B₀)
    have hbase : 32 * (2 + spec.finalW) ≤ 2 ^ 24 := by
      have h24 : 32 * (2 + shortBoxThresh) ≤ 2 ^ 24 := by unfold shortBoxThresh; norm_num
      omega
    calc (32 * (2 + spec.finalW)) ^ spec.m_x
        ≤ (2 ^ 24) ^ spec.m_x := Nat.pow_le_pow_left hbase _
      _ = (2 ^ (4 * spec.m_x)) ^ 6 := by rw [← pow_mul, ← pow_mul]; congr 1; ring
      _ ≤ S ^ 6 := Nat.pow_le_pow_left h2_4m 6
  -- 2. Frequency product `(sbPeriodsList spec).prod`:
  have hfreq_le : (sbPeriodsList spec).prod ≤ C102 * S ^ 25 := by
    rw [sbPeriodsList_prod_eq_fin]
    have hsplit : (∏ j : Fin spec.numConstraints,
        DampedFilter.period spec.numConstraints (sbCutoffAt spec) j) =
        DampedFilter.period spec.numConstraints (sbCutoffAt spec) ⟨0, by unfold ShortBoxSpec.numConstraints; omega⟩ *
        (∏ r ∈ Finset.range ℓ,
          if hr : r < ℓ then
            DampedFilter.period spec.numConstraints (sbCutoffAt spec) ⟨2 * r + 1, by unfold ShortBoxSpec.numConstraints; omega⟩ *
            DampedFilter.period spec.numConstraints (sbCutoffAt spec) ⟨2 * r + 2, by unfold ShortBoxSpec.numConstraints; omega⟩
          else 1) *
        DampedFilter.period spec.numConstraints (sbCutoffAt spec) ⟨2 * ℓ + 1, by unfold ShortBoxSpec.numConstraints; omega⟩ := by
      have hstep : ∀ n (g : ℕ → ℕ),
          (∏ i ∈ Finset.range (2 * n + 2), g i) =
          g 0 * (∏ r ∈ Finset.range n, (g (2 * r + 1) * g (2 * r + 2))) * g (2 * n + 1) := by
        intro n g; induction n with
        | zero => simp [Finset.prod_range_succ]
        | succ n ih =>
          rw [show 2 * (n + 1) + 2 = (2 * n + 2) + 2 by omega,
            Finset.prod_range_succ, Finset.prod_range_succ, ih, Finset.prod_range_succ,
            show 2 * n + 2 + 1 = 2 * (n + 1) + 1 by omega]
          ring
      let f : Fin (2 * ℓ + 2) → ℕ := DampedFilter.period spec.numConstraints (sbCutoffAt spec)
      have h1 := hstep ℓ (fun i => if hi : i < 2 * ℓ + 2 then f ⟨i, hi⟩ else 1)
      rw [← Fin.prod_univ_eq_prod_range] at h1
      have hl : (∏ j : Fin (2 * ℓ + 2), if hi : j.val < 2 * ℓ + 2 then f ⟨j.val, hi⟩ else 1) =
          ∏ j : Fin (2 * ℓ + 2), f j := Finset.prod_congr rfl fun j _ => by simp
      rw [hl] at h1
      change (∏ j : Fin (2 * ℓ + 2), f j) = _
      rw [h1]
      simp only [Nat.zero_lt_succ, dite_true, show 2 * ℓ + 1 < 2 * ℓ + 2 by omega]
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl ?_) rfl
      refine Finset.prod_congr rfl fun r hr => ?_
      have hrl : r < ℓ := Finset.mem_range.mp hr
      rw [dif_pos hrl, dif_pos (by omega), dif_pos (by omega)]
      rfl
    rw [hsplit]
    -- Bound `L_0`:
    have hL0 : DampedFilter.period spec.numConstraints (sbCutoffAt spec)
        ⟨0, by unfold ShortBoxSpec.numConstraints; omega⟩ ≤ 16 * S ^ 4 := by
      unfold DampedFilter.period; rw [sbCutoffAt_zero]
      change 8 * (2 * ℓ + 2) * (spec.m_x * spec.B₀ ^ 2 + 1) ≤ _
      have h1 : spec.m_x * spec.B₀ ^ 2 + 1 ≤ 2 * S ^ 3 := by
        have hmul : spec.m_x * spec.B₀ ^ 2 ≤ S * S ^ 2 :=
          Nat.mul_le_mul hmx_le (Nat.pow_le_pow_left (by omega) 2)
        have hone : 1 ≤ S ^ 3 := Nat.one_le_pow _ _ (by omega)
        have hcube : S * S ^ 2 = S ^ 3 := by ring
        omega
      calc 8 * (2 * ℓ + 2) * (spec.m_x * spec.B₀ ^ 2 + 1)
          ≤ 8 * S * (2 * S ^ 3) := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hℓ_le_S) h1
        _ = 16 * S ^ 4 := by ring
    -- Bound `L_last`:
    have hLlast : DampedFilter.period spec.numConstraints (sbCutoffAt spec)
        ⟨2 * ℓ + 1, by unfold ShortBoxSpec.numConstraints; omega⟩ ≤ 8 * S := by
      unfold DampedFilter.period; rw [sbCutoffAt_term]
      change 8 * (2 * ℓ + 2) * (0 + 1) ≤ _
      omega
    -- Bound middle product over `r ∈ range ℓ`:
    have hmid : (∏ r ∈ Finset.range ℓ,
        if hr : r < ℓ then
          DampedFilter.period spec.numConstraints (sbCutoffAt spec) ⟨2 * r + 1, by unfold ShortBoxSpec.numConstraints; omega⟩ *
          DampedFilter.period spec.numConstraints (sbCutoffAt spec) ⟨2 * r + 2, by unfold ShortBoxSpec.numConstraints; omega⟩
        else 1) ≤ C102 * 256 * S ^ 16 := by
      have hterm_le : ∀ r ∈ Finset.range ℓ,
          (if hr : r < ℓ then
            DampedFilter.period spec.numConstraints (sbCutoffAt spec) ⟨2 * r + 1, by unfold ShortBoxSpec.numConstraints; omega⟩ *
            DampedFilter.period spec.numConstraints (sbCutoffAt spec) ⟨2 * r + 2, by unfold ShortBoxSpec.numConstraints; omega⟩
           else 1) ≤
          2 ^ 16 * (2 * ℓ + 2) ^ 2 * spec.m_x ^ 2 * (((spec.sched.getD r (0, 0)).1) ^ 6) ^ 2 := by
        intro r hr
        have hrl : r < ℓ := Finset.mem_range.mp hr
        rw [dif_pos hrl]
        unfold DampedFilter.period
        rw [sbCutoffAt_shell spec r hrl, sbCutoffAt_win spec r hrl]
        set A_r := (spec.sched.getD r (0, 0)).1
        have hA1 : 1 ≤ A_r := by
          have hget : spec.sched.getD r (0, 0) = spec.sched[r]'hrl := List.getD_eq_getElem _ _ hrl
          have hsp := shortBoxScheduleAux_spec (2 * spec.B₀) (shortBoxMaxDepth (2 * spec.B₀))
          change 1 ≤ (spec.sched.getD r (0, 0)).1
          rw [hget]
          change 1 ≤ ((shortBoxScheduleAux (2 * spec.B₀) (shortBoxMaxDepth (2 * spec.B₀))).2[r]'hrl).1
          rw [(hsp.1 r hrl).2.1]
          exact fifthRootCeil_ge_one _
        have hH_le : shellCutoff A_r spec.m_x ≤ 6 * spec.m_x * A_r ^ 4 := by
          unfold shellCutoff
          have h1 : A_r ^ 2 + 1 ≤ 2 * A_r ^ 2 := by nlinarith only [hA1]
          have h2 : (4 * (A_r ^ 2 + 1)) ^ 2 ≤ 64 * A_r ^ 4 := by nlinarith only [h1]
          have h3 : spec.m_x * (4 * (A_r ^ 2 + 1)) ^ 2 ≤ 12 * (6 * spec.m_x * A_r ^ 4) := by
            have hmul : spec.m_x * (4 * (A_r ^ 2 + 1)) ^ 2 ≤ spec.m_x * (64 * A_r ^ 4) :=
              Nat.mul_le_mul_left _ h2
            nlinarith only [hmul]
          exact Nat.div_le_of_le_mul h3
        have hH1 : shellCutoff A_r spec.m_x + 1 ≤ 7 * spec.m_x * A_r ^ 4 := by
          have : 1 ≤ spec.m_x * A_r ^ 4 := Nat.mul_pos hmx1 (pow_pos hA1 4)
          have hadd : 6 * spec.m_x * A_r ^ 4 + spec.m_x * A_r ^ 4 = 7 * spec.m_x * A_r ^ 4 := by ring
          omega
        have hW1 : (A_r ^ 2 + 1) * shellCutoff A_r spec.m_x + 1 ≤ 13 * spec.m_x * A_r ^ 6 := by
          have h1 : A_r ^ 2 + 1 ≤ 2 * A_r ^ 2 := by nlinarith only [hA1]
          have h2 : (A_r ^ 2 + 1) * shellCutoff A_r spec.m_x ≤ (2 * A_r ^ 2) * (6 * spec.m_x * A_r ^ 4) :=
            Nat.mul_le_mul h1 hH_le
          have h3 : 1 ≤ spec.m_x * A_r ^ 6 := Nat.mul_pos hmx1 (pow_pos hA1 6)
          have h4 : (2 * A_r ^ 2) * (6 * spec.m_x * A_r ^ 4) = 12 * spec.m_x * A_r ^ 6 := by ring
          have h5 : 12 * spec.m_x * A_r ^ 6 + spec.m_x * A_r ^ 6 = 13 * spec.m_x * A_r ^ 6 := by ring
          omega
        have hA10 : A_r ^ 10 ≤ (A_r ^ 6) ^ 2 := by
          rw [← pow_mul]
          exact Nat.pow_le_pow_right hA1 (by decide)
        change 8 * (2 * ℓ + 2) * (shellCutoff A_r spec.m_x + 1) *
          (8 * (2 * ℓ + 2) * ((A_r ^ 2 + 1) * shellCutoff A_r spec.m_x + 1)) ≤ _
        calc 8 * (2 * ℓ + 2) * (shellCutoff A_r spec.m_x + 1) *
              (8 * (2 * ℓ + 2) * ((A_r ^ 2 + 1) * shellCutoff A_r spec.m_x + 1))
            ≤ 8 * (2 * ℓ + 2) * (7 * spec.m_x * A_r ^ 4) *
              (8 * (2 * ℓ + 2) * (13 * spec.m_x * A_r ^ 6)) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hH1) (Nat.mul_le_mul_left _ hW1)
          _ = 5824 * (2 * ℓ + 2) ^ 2 * spec.m_x ^ 2 * A_r ^ 10 := by ring
          _ ≤ 2 ^ 16 * (2 * ℓ + 2) ^ 2 * spec.m_x ^ 2 * (A_r ^ 6) ^ 2 :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num : 5824 ≤ 2 ^ 16))) hA10
      have hprod_split : (∏ r ∈ Finset.range ℓ,
          2 ^ 16 * (2 * ℓ + 2) ^ 2 * spec.m_x ^ 2 * (((spec.sched.getD r (0, 0)).1) ^ 6) ^ 2) =
          (2 ^ 16) ^ ℓ * (2 * ℓ + 2) ^ (2 * ℓ) * spec.m_x ^ (2 * ℓ) *
            (∏ r ∈ Finset.range ℓ, ((spec.sched.getD r (0, 0)).1) ^ 6) ^ 2 := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
          Finset.prod_const, Finset.prod_const, Finset.prod_const, Finset.card_range,
          ← Nat.pow_mul (2 * ℓ + 2), ← Nat.pow_mul spec.m_x, Finset.prod_pow]
      have hA6_prod : (∏ r ∈ Finset.range ℓ, ((spec.sched.getD r (0, 0)).1) ^ 6) =
          (spec.sched.map fun p => p.1 ^ 6).prod := by
        have hgen : ∀ l : List (ℕ × ℕ),
            (∏ r ∈ Finset.range l.length, ((l.getD r (0, 0)).1) ^ 6) = (l.map fun p => p.1 ^ 6).prod := by
          intro l; induction l with
          | nil => simp
          | cons a tl ih =>
            rw [List.length_cons, Finset.prod_range_succ', List.map_cons, List.prod_cons, mul_comm]
            simp only [List.getD_cons_zero, List.getD_cons_succ]
            rw [ih]
        exact hgen spec.sched
      have hp1 : (2 ^ 16) ^ ℓ ≤ S ^ 2 := by
        calc (2 ^ 16) ^ ℓ = (2 ^ (8 * ℓ)) ^ 2 := by
              rw [← Nat.pow_mul 2 16 ℓ, ← Nat.pow_mul 2 (8 * ℓ) 2]
              exact congrArg (2 ^ ·) (by omega)
          _ ≤ S ^ 2 := Nat.pow_le_pow_left h2_8ℓ 2
      have hp2 : (2 * ℓ + 2) ^ (2 * ℓ) ≤ C102 * 4 * S ^ 2 := by
        refine (hC102 spec.B₀ ℓ hℓ_le).trans ?_
        have h1 : (2 * spec.B₀ + 1) ^ 2 ≤ (2 * S) ^ 2 := Nat.pow_le_pow_left hB_le 2
        calc C102 * (2 * spec.B₀ + 1) ^ 2 ≤ C102 * (2 * S) ^ 2 := Nat.mul_le_mul_left _ h1
          _ = C102 * 4 * S ^ 2 := by ring
      have hp3 : spec.m_x ^ (2 * ℓ) ≤ S := by
        calc spec.m_x ^ (2 * ℓ) ≤ (2 ^ spec.m_x) ^ (2 * ℓ) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
          _ = 2 ^ (2 * spec.m_x * ℓ) := by rw [← pow_mul, mul_comm spec.m_x, mul_right_comm]
          _ ≤ 2 ^ (8 * spec.m_x * ℓ) :=
            Nat.pow_le_pow_right (by decide)
              (Nat.mul_le_mul_right ℓ (Nat.mul_le_mul_right spec.m_x (by decide : 2 ≤ 8)))
          _ ≤ S := h2_8mℓ
      have hp4 : (∏ r ∈ Finset.range ℓ, ((spec.sched.getD r (0, 0)).1) ^ 6) ^ 2 ≤ 64 * S ^ 11 := by
        rw [hA6_prod]
        have hA6 := prod_schedule_A_pow6_le hB1
        dsimp only at hA6
        rw [show shortBoxSchedule (2 * spec.B₀) = spec.sched from rfl] at hA6
        rw [show spec.sched.length = ℓ from rfl] at hA6
        have hsq : ((spec.sched.map fun p => p.1 ^ 6).prod) ^ 2 ≤
            ((2 ^ 20) ^ ℓ * (2 * spec.B₀) ^ 3) ^ 2 := Nat.pow_le_pow_left hA6 2
        refine hsq.trans ?_
        rw [mul_pow]
        have ha : ((2 ^ 20) ^ ℓ) ^ 2 ≤ S ^ 5 := by
          have h40 : ∀ t : ℕ, 20 * t * 2 = 8 * t * 5 := fun t => by omega
          calc ((2 ^ 20) ^ ℓ) ^ 2 = (2 ^ (8 * ℓ)) ^ 5 := by
                rw [← Nat.pow_mul 2 20 ℓ, ← Nat.pow_mul 2 (20 * ℓ) 2, ← Nat.pow_mul 2 (8 * ℓ) 5]
                exact congrArg (2 ^ ·) (h40 ℓ)
            _ ≤ S ^ 5 := Nat.pow_le_pow_left h2_8ℓ 5
        have hb : ((2 * spec.B₀) ^ 3) ^ 2 ≤ 64 * S ^ 6 := by
          have h1 : 2 * spec.B₀ ≤ 2 * S := by dsimp only [S]; omega
          have h6 : ∀ x : ℕ, (2 * x) ^ 6 = 64 * x ^ 6 := fun x => by ring
          calc ((2 * spec.B₀) ^ 3) ^ 2 = (2 * spec.B₀) ^ 6 := by rw [← Nat.pow_mul]
            _ ≤ (2 * S) ^ 6 := Nat.pow_le_pow_left h1 6
            _ = 64 * S ^ 6 := h6 S
        have h11 : ∀ x : ℕ, x ^ 5 * (64 * x ^ 6) = 64 * x ^ 11 := fun x => by ring
        calc ((2 ^ 20) ^ ℓ) ^ 2 * ((2 * spec.B₀) ^ 3) ^ 2
            ≤ S ^ 5 * (64 * S ^ 6) := Nat.mul_le_mul ha hb
          _ = 64 * S ^ 11 := h11 S
      have h16 : ∀ x c : ℕ, x ^ 2 * (c * 4 * x ^ 2) * x * (64 * x ^ 11) = c * 256 * x ^ 16 :=
        fun x c => by ring
      calc (∏ r ∈ Finset.range ℓ, _)
          ≤ ∏ r ∈ Finset.range ℓ,
              2 ^ 16 * (2 * ℓ + 2) ^ 2 * spec.m_x ^ 2 * (((spec.sched.getD r (0, 0)).1) ^ 6) ^ 2 :=
            Finset.prod_le_prod' hterm_le
        _ = (2 ^ 16) ^ ℓ * (2 * ℓ + 2) ^ (2 * ℓ) * spec.m_x ^ (2 * ℓ) *
              (∏ r ∈ Finset.range ℓ, ((spec.sched.getD r (0, 0)).1) ^ 6) ^ 2 := hprod_split
        _ ≤ S ^ 2 * (C102 * 4 * S ^ 2) * S * (64 * S ^ 11) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1 hp2) hp3) hp4
        _ = C102 * 256 * S ^ 16 := h16 S C102
    have hconst_le : 32768 ≤ S ^ 4 := by
      have : 32768 ≤ 19 ^ 4 := by norm_num
      exact this.trans (Nat.pow_le_pow_left hS_ge19 4)
    have h21 : ∀ x c : ℕ, (16 * x ^ 4) * (c * 256 * x ^ 16) * (8 * x) = c * (32768 * x ^ 21) :=
      fun x c => by ring
    have h25 : ∀ x c : ℕ, c * (x ^ 4 * x ^ 21) = c * x ^ 25 := fun x c => by ring
    calc DampedFilter.period spec.numConstraints (sbCutoffAt spec) ⟨0, by unfold ShortBoxSpec.numConstraints; omega⟩ *
          (∏ r ∈ Finset.range ℓ, _) *
          DampedFilter.period spec.numConstraints (sbCutoffAt spec) ⟨2 * ℓ + 1, by unfold ShortBoxSpec.numConstraints; omega⟩
        ≤ (16 * S ^ 4) * (C102 * 256 * S ^ 16) * (8 * S) :=
          Nat.mul_le_mul (Nat.mul_le_mul hL0 hmid) hLlast
      _ = C102 * (32768 * S ^ 21) := h21 S C102
      _ ≤ C102 * (S ^ 4 * S ^ 21) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hconst_le)
      _ = C102 * S ^ 25 := h25 S C102
  -- 3. Combine branch factors and frequency product:
  unfold sbTotalSteps
  have h33 : ∀ a b : ℕ, a * a * a ^ 6 * (b * a ^ 25) = b * a ^ 33 := fun a b => by ring
  exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hf_e0 hf_br) hf_term) hfreq_le).trans_eq
    (h33 S C102)

/-! ## Section 6: Uniform Working-Space Width Bound `sbCursorRun_width_le` -/

private lemma width_encode_list_nat_le (l : List ℕ) (B : ℕ) (hB : ∀ x ∈ l, x.size ≤ B) :
    (encode l).width ≤ l.length * (B + 2) + 1 := by
  have h1 := width_encode_list_le l (w := B + 1) fun x hx => by
    rw [width_encode_nat]
    exact Nat.succ_le_succ (hB x hx)
  omega

private lemma width_encode_rat_le (q : ℚ) (D N : ℕ)
    (hD : q.den ≤ 2 ^ D) (hN : q.num.natAbs ≤ 2 ^ N) :
    (encode q).width ≤ N + D + 8 := by
  have hd : q.den.size ≤ D + 1 := Nat.size_le.mpr (hD.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
  have hn : q.num.natAbs.size ≤ N + 1 := Nat.size_le.mpr (hN.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
  have hq : (encode q).width = (encode q.num).width + (encode q.den).width + 1 := rfl
  have hnum_w : (encode q.num).width ≤ q.num.natAbs.size + 4 := by
    rw [width_encode_int]
    have hbool : (decide (q.num < 0)).toNat ≤ 1 := by cases decide (q.num < 0) <;> decide
    omega
  rw [hq, width_encode_nat]
  omega

private lemma sbCursorStep_false_fields (spec : ShortBoxSpec) (c : ShortBoxCursor)
    (h : (sbCursorStep spec c).1 = false) :
    (sbCursorStep spec c).2.e0Mask = 0 ∧
    (sbCursorStep spec c).2.branchDigits = List.replicate (spec.depth * spec.m_x) 0 ∧
    (sbCursorStep spec c).2.termVec = List.replicate spec.m_x 0 ∧
    (sbCursorStep spec c).2.freqDigits = odometerZero (sbPeriodsList spec) := by
  unfold sbCursorStep at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢
  all_goals try cases h
  exact ⟨rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 800000 in
/-- **Uniform Working-Space Width Bound (`sbCursorRun_width_le`):**
At EVERY tick `n ≤ sbTotalSteps spec` of `sbCursorRun spec n`, the bit-width of the cursor
`(encode (sbCursorRun spec n).2).width` is bounded uniformly in `spec` with ZERO dependence on `n`! -/
theorem sbCursorRun_width_le {spec : ShortBoxSpec} (hv : spec.Valid) (n : ℕ)
    (hn : n ≤ sbTotalSteps spec) :
    (encode (sbCursorRun spec n).2).width ≤
      spec.m_x + 4 * spec.depth * spec.m_x +
        spec.m_x * ((spec.m_x * spec.finalW ^ 2).size + 2) +
        sbLogNumFreqs spec + 2 * spec.numConstraints +
        4 * (sbAccPrec spec + sbLogTotalSteps spec + sbLogCoeffNorm spec + sbMassBits spec) + 84 := by
  set cur := (sbCursorRun spec n).2
  have hrun := sbCursorRun_spec spec n hn
  obtain ⟨_, hdec, hfr_lt, hden1, hden2, hacc_err⟩ := hrun
  have hfinal_fields : n = sbTotalSteps spec →
      cur.e0Mask = 0 ∧
      cur.branchDigits = List.replicate (spec.depth * spec.m_x) 0 ∧
      cur.termVec = List.replicate spec.m_x 0 ∧
      cur.freqDigits = odometerZero (sbPeriodsList spec) := by
    intro hEq
    have hpos := sbTotalSteps_pos (spec := spec)
    have hstep_eq : cur = (sbCursorStep spec (sbCursorRun spec (sbTotalSteps spec - 1)).2).2 := by
      show (sbCursorRun spec n).2 = _
      rw [hEq, show sbTotalSteps spec = (sbTotalSteps spec - 1) + 1 by omega]; rfl
    have hlast_cont := (sbCursorRun_spec spec (sbTotalSteps spec) le_rfl).1
    simp only [lt_self_iff_false, decide_false] at hlast_cont
    rw [show sbTotalSteps spec = (sbTotalSteps spec - 1) + 1 by omega] at hlast_cont
    rw [hstep_eq]
    exact sbCursorStep_false_fields spec _ hlast_cont
  -- Bound each of the 5 fields of `cur`:
  have he0_lt : cur.e0Mask < 2 ^ spec.m_x := by
    by_cases hlt : n < sbTotalSteps spec
    · have h1 := hdec hlt
      have he0_eq : cur.e0Mask = (sbDecodeStep spec n).1 := congrArg Prod.fst h1
      rw [he0_eq]
      dsimp only [sbDecodeStep]
      unfold sbTotalSteps at hlt
      have hpos1 : 0 < (sbPeriodsList spec).prod := sbPeriodsList_prod_pos spec
      have hpos2 : 0 < (terminalPoints (Fin spec.m_x) ((spec.m_x * spec.finalW ^ 2 : ℕ) : ℤ)).card :=
        Finset.card_pos.mpr ⟨fun _ => 0, mem_terminal.mpr ⟨fun _ => le_rfl, by
          simp only [zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]; exact Int.natCast_nonneg _⟩⟩
      have hpos3 : 0 < 3 ^ (spec.depth * spec.m_x) := pow_pos (by decide) _
      rw [Nat.div_lt_iff_lt_mul hpos3, Nat.div_lt_iff_lt_mul hpos2, Nat.div_lt_iff_lt_mul hpos1]
      exact hlt
    · rw [(hfinal_fields (by omega)).1]; exact Nat.two_pow_pos _
  have hbr_bd : cur.branchDigits.length = spec.depth * spec.m_x ∧
      ∀ x ∈ cur.branchDigits, x.size ≤ 2 := by
    by_cases hlt : n < sbTotalSteps spec
    · have hbr_eq : cur.branchDigits = (sbDecodeStep spec n).2.1 :=
        congrArg (fun p => p.2.1) (hdec hlt)
      rw [hbr_eq]; dsimp only [sbDecodeStep]
      have hpos3 : ∀ r ∈ List.replicate (spec.depth * spec.m_x) 3, 0 < r := fun r hr => by
        rw [(List.mem_replicate.mp hr).2]; decide
      refine ⟨by rw [odometerDecode_length, List.length_replicate], fun x hx => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      have hj' : j < (List.replicate (spec.depth * spec.m_x) 3).length := by
        rw [odometerDecode_length] at hj; exact hj
      have hlt3 := odometerDecode_lt hpos3
        ((n / (sbPeriodsList spec).prod /
          (terminalPoints (Fin spec.m_x) ((spec.m_x * spec.finalW ^ 2 : ℕ) : ℤ)).card) %
          3 ^ (spec.depth * spec.m_x)) ⟨j, hj'⟩
      rw [List.getD_eq_getElem _ _ hj, List.getElem_replicate] at hlt3
      exact Nat.size_le.mpr (by omega)
    · rw [(hfinal_fields (by omega)).2.1]
      refine ⟨by simp, fun x hx => ?_⟩
      rw [(List.mem_replicate.mp hx).2]; decide
  have hu_bd : cur.termVec.length = spec.m_x ∧
      ∀ x ∈ cur.termVec, x.size ≤ (spec.m_x * spec.finalW ^ 2).size := by
    by_cases hlt : n < sbTotalSteps spec
    · have hu_eq : cur.termVec = (sbDecodeStep spec n).2.2.1 :=
        congrArg (fun p => p.2.2.1) (hdec hlt)
      rw [hu_eq]; dsimp only [sbDecodeStep]
      set D := spec.m_x * spec.finalW ^ 2
      set uIdx := (n / (sbPeriodsList spec).prod) % (terminalPoints (Fin spec.m_x) (D : ℤ)).card
      have hu_lt : uIdx < (terminalPoints (Fin spec.m_x) (D : ℤ)).card :=
        Nat.mod_lt _ (Finset.card_pos.mpr ⟨fun _ => 0, mem_terminal.mpr ⟨fun _ => le_rfl, by simp⟩⟩)
      have hterm := termVecIter_bijection spec.m_x D
      have hmem : listToFinZ spec.m_x (termVecIter spec.m_x D (List.replicate spec.m_x 0) uIdx) ∈
          terminalPoints (Fin spec.m_x) (D : ℤ) := by
        rw [← hterm.2.2.2.2.2]
        exact Finset.mem_image.mpr ⟨uIdx, Finset.mem_range.mpr hu_lt, rfl⟩
      have hlen : (termVecIter spec.m_x D (List.replicate spec.m_x 0) uIdx).length = spec.m_x :=
        (hterm.2.2.2.1 uIdx hu_lt).1
      refine ⟨hlen, fun x hx => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      have hj' : j < spec.m_x := by omega
      have hsum := (mem_terminal.mp hmem).2
      have hsq : (listToFinZ spec.m_x (termVecIter spec.m_x D (List.replicate spec.m_x 0) uIdx) ⟨j, hj'⟩) ^ 2 ≤ (D : ℤ) := by
        calc (listToFinZ spec.m_x (termVecIter spec.m_x D (List.replicate spec.m_x 0) uIdx) ⟨j, hj'⟩) ^ 2
            ≤ ∑ q : Fin spec.m_x, (listToFinZ spec.m_x (termVecIter spec.m_x D (List.replicate spec.m_x 0) uIdx) q) ^ 2 :=
              Finset.single_le_sum (f := fun q => (listToFinZ spec.m_x (termVecIter spec.m_x D (List.replicate spec.m_x 0) uIdx) q) ^ 2)
                (fun _ _ => sq_nonneg _) (Finset.mem_univ (⟨j, hj'⟩ : Fin spec.m_x))
          _ ≤ (D : ℤ) := hsum
      have hx_eq : listToFinZ spec.m_x (termVecIter spec.m_x D (List.replicate spec.m_x 0) uIdx) ⟨j, hj'⟩ =
          ((termVecIter spec.m_x D (List.replicate spec.m_x 0) uIdx)[j]'hj : ℤ) := by
        unfold listToFinZ; rw [List.getD_eq_getElem _ _ hj]
      rw [hx_eq] at hsq
      have hx_le : (termVecIter spec.m_x D (List.replicate spec.m_x 0) uIdx)[j]'hj ≤ D := by
        have h1 : ((termVecIter spec.m_x D (List.replicate spec.m_x 0) uIdx)[j]'hj) ^ 2 ≤ D := by
          exact_mod_cast hsq
        nlinarith only [h1]
      exact Nat.size_le_size hx_le
    · rw [(hfinal_fields (by omega)).2.2.1]
      refine ⟨by simp, fun x hx => ?_⟩
      rw [(List.mem_replicate.mp hx).2]; simp
  have hfr_len : cur.freqDigits.length = spec.numConstraints := by
    by_cases hlt : n < sbTotalSteps spec
    · have hfr_eq : cur.freqDigits = (sbDecodeStep spec n).2.2.2 :=
        congrArg (fun p => p.2.2.2) (hdec hlt)
      rw [hfr_eq]; dsimp only [sbDecodeStep]
      rw [odometerDecode_length, sbPeriodsList_length]
    · rw [(hfinal_fields (by omega)).2.2.2]; simp [odometerZero, sbPeriodsList_length]
  have hfr_width : (encode cur.freqDigits).width ≤ sbLogNumFreqs spec + 2 * spec.numConstraints + 1 := by
    have hgen : ∀ (l p : List ℕ) (hp : l.length = p.length),
        (∀ j (hj : j < l.length), l[j]'hj < p[j]'(hp ▸ hj)) →
        (encode l).width ≤ (p.map Nat.size).sum + 2 * p.length + 1 := by
      intro l; induction l with
      | nil =>
        intro p hp _
        cases p with
        | nil => have : (encode ([] : List ℕ)).width = 1 := rfl; rw [this]; simp
        | cons _ _ => simp at hp
      | cons a tl ih =>
        intro p hp hlt
        cases p with
        | nil => simp at hp
        | cons r rp =>
          have htl := ih rp (by simpa using hp) (fun j hj => by
            have := hlt (j + 1) (by simp; omega); simpa using this)
          have ha : a < r := hlt 0 (by simp)
          have hasz : a.size ≤ r.size := Nat.size_le_size ha.le
          rw [width_encode_cons, width_encode_nat]
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          omega
    unfold sbLogNumFreqs
    rw [← sbPeriodsList_length spec]
    exact hgen cur.freqDigits (sbPeriodsList spec) (by rw [hfr_len, sbPeriodsList_length]) (fun j hj => by
      have hj' : j < spec.numConstraints := by omega
      have h1 := hfr_lt ⟨j, hj'⟩
      rw [List.getD_eq_getElem _ _ hj] at h1
      have hget : (sbPeriodsList spec)[j]'(by rw [sbPeriodsList_length]; exact hj') =
          DampedFilter.period spec.numConstraints (sbCutoffAt spec) ⟨j, hj'⟩ := by
        rw [← List.getD_eq_getElem _ 1]
        exact sbPeriodsList_getD spec ⟨j, hj'⟩
      rwa [hget])
  -- Bound `‖toComplex cur.acc‖` via `hacc_err` + `sbEvalLeaf_error`:
  have hleaf_norm : ∀ k < n, ‖toComplex (sbLeafAt spec k)‖ ≤
      (2 : ℝ) ^ (sbLogCoeffNorm spec + sbMassBits spec + 1) := by
    intro k _
    have hposF := sbPeriodsList_pos spec
    have hfr_k : ∀ j : Fin spec.numConstraints,
        (sbDecodeStep spec k).2.2.2.getD j.val 0 <
          DampedFilter.period spec.numConstraints (sbCutoffAt spec) j := fun j => by
      dsimp only [sbDecodeStep]
      have h1 := odometerDecode_lt hposF (k % (sbPeriodsList spec).prod)
        ⟨j.val, by rw [sbPeriodsList_length]; exact j.isLt⟩
      have hget : (sbPeriodsList spec)[j.val]'(by rw [sbPeriodsList_length]; exact j.isLt) =
          DampedFilter.period spec.numConstraints (sbCutoffAt spec) j := by
        rw [← List.getD_eq_getElem _ 1, sbPeriodsList_getD]
      rwa [hget] at h1
    set p := sbDecodeStep spec k
    set Pf := sbPf spec
    have hPf1 : 1 ≤ Pf := by unfold Pf sbPf; omega
    have herr := sbEvalLeaf_error hv p.1 p.2.1 p.2.2.1 p.2.2.2 hfr_k
    have hex_norm : ‖sbExactLeaf spec p.1 p.2.1 p.2.2.1 p.2.2.2 hfr_k‖ ≤
        (2 : ℝ) ^ (sbLogCoeffNorm spec + sbMassBits spec) := by
      unfold sbExactLeaf
      rw [norm_mul, norm_mul]
      have hsgn : ‖(sbSignZ spec.m_x spec.depth p.1 p.2.1 : ℂ)‖ = 1 := by
        unfold sbSignZ; split_ifs <;> simp
      have hc_bd : ‖DampedFilter.prodCoeff (Pf : ℝ) (sbCutoffAt spec)
          (fun j v => (((sbWeightTables spec).getD j.val []).getD v 0 : ℝ))
          (fun j => ⟨p.2.2.2.getD j.val 0, hfr_k j⟩)‖ ≤ (2 : ℝ) ^ sbLogCoeffNorm spec := by
        unfold DampedFilter.prodCoeff sbLogCoeffNorm
        rw [norm_prod]
        calc ∏ j : Fin spec.numConstraints,
              ‖DampedFilter.axisCoeff (Pf : ℝ) (DampedFilter.period spec.numConstraints (sbCutoffAt spec) j)
                (sbCutoffAt spec j) (fun v => (((sbWeightTables spec).getD j.val []).getD v 0 : ℝ))
                ⟨p.2.2.2.getD j.val 0, hfr_k j⟩‖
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
                ⟨p.2.2.2.getD j.val 0, hfr_k j⟩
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
      have hg_bd : ‖∑' X : Fin spec.totalDim → ℤ,
          ((Real.exp (-Real.pi * affineQuadR (sbQuadMat spec Pf p.1 p.2.1 p.2.2.1)
              (sbQuadLin spec Pf p.1 p.2.1 p.2.2.1) (sbQuadConst spec Pf p.1 p.2.1 p.2.2.1)
              (fun i => (X i : ℝ))) : ℝ) : ℂ) *
            ee (quadPhase (sbPhaseMat spec p.1 p.2.1 p.2.2.1 p.2.2.2)
              (sbPhaseLin spec p.1 p.2.1 p.2.2.1 p.2.2.2)
              (sbPhaseConst spec p.1 p.2.1 p.2.2.1 p.2.2.2) X)‖ ≤ (2 : ℝ) ^ sbMassBits spec := by
        obtain ⟨hsum_m, hle_m⟩ := sbMass_le hv p.1 p.2.1 p.2.2.1
        have hpt : ∀ X : Fin spec.totalDim → ℤ,
            ‖((Real.exp (-Real.pi * affineQuadR (sbQuadMat spec Pf p.1 p.2.1 p.2.2.1)
                (sbQuadLin spec Pf p.1 p.2.1 p.2.2.1) (sbQuadConst spec Pf p.1 p.2.1 p.2.2.1)
                (fun i => (X i : ℝ))) : ℝ) : ℂ) *
              ee (quadPhase (sbPhaseMat spec p.1 p.2.1 p.2.2.1 p.2.2.2)
                (sbPhaseLin spec p.1 p.2.1 p.2.2.1 p.2.2.2)
                (sbPhaseConst spec p.1 p.2.1 p.2.2.1 p.2.2.2) X)‖ ≤
            Real.exp (-Real.pi * (affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => ((extractZ spec X i : ℤ) : ℝ)) +
              spec.g1R (fun q => ((extractX spec X q : ℤ) : ℝ)) +
              DampedFilter.potential (sbCutoffAt spec) (sbEvalJ spec p.1 p.2.1 p.2.2.1 X) / 2)) := by
          intro X
          rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
            sbQuad_evalR_eq]
          apply Real.exp_le_exp.mpr
          have hpot_eq : (∑ j : Fin spec.numConstraints,
              sbConstraintEvalR spec p.1 p.2.1 p.2.2.1 j (fun i => (X i : ℝ)) /
                ((sbCutoffAt spec j + 1 : ℕ) : ℝ)) =
              DampedFilter.potential (sbCutoffAt spec) (sbEvalJ spec p.1 p.2.1 p.2.2.1 X) := by
            unfold DampedFilter.potential
            exact Finset.sum_congr rfl fun j _ => by rw [sbConstraintEvalR_int]
          have hz_eq : extractZ spec (fun i => (X i : ℝ)) = fun i => ((extractZ spec X i : ℤ) : ℝ) := rfl
          have hx_eq : extractX spec (fun i => (X i : ℝ)) = fun q => ((extractX spec X q : ℤ) : ℝ) := rfl
          rw [hpot_eq, hz_eq, hx_eq]
          set pot := DampedFilter.potential (sbCutoffAt spec) (sbEvalJ spec p.1 p.2.1 p.2.2.1 X)
          set g0 := affineQuadR spec.A₀ spec.β₀ spec.γ₀ (fun i => ((extractZ spec X i : ℤ) : ℝ))
          set g1 := spec.g1R (fun q => ((extractX spec X q : ℤ) : ℝ))
          have hpot_nn : 0 ≤ pot := DampedFilter.potential_nonneg (sbCutoffAt spec) (sbEvalJ spec p.1 p.2.1 p.2.2.1 X)
          have hPfr : (1 : ℝ) ≤ (Pf : ℝ) := by exact_mod_cast hPf1
          have hpi : 0 < Real.pi := Real.pi_pos
          have hhalf : (1 / 2 : ℝ) ≤ (Pf : ℝ) := by linarith
          have hpot_le : pot / 2 ≤ (Pf : ℝ) * pot := by
            rw [div_eq_mul_inv, mul_comm]
            exact mul_le_mul_of_nonneg_right (by norm_num at hhalf ⊢; exact hhalf) hpot_nn
          have hsum_le : g0 + g1 + pot / 2 ≤ g0 + g1 + (Pf : ℝ) * pot :=
            add_le_add le_rfl hpot_le
          exact mul_le_mul_of_nonpos_left hsum_le (neg_nonpos.mpr hpi.le)
        have hsum_g := hsum_m.of_nonneg_of_le (fun _ => norm_nonneg _) hpt
        exact (norm_tsum_le_tsum_norm hsum_g).trans ((hsum_g.tsum_le_tsum hpt hsum_m).trans hle_m)
      rw [hsgn, one_mul, pow_add]
      exact mul_le_mul hc_bd hg_bd (norm_nonneg _) (by positivity)
    have htri := norm_add_le
      (toComplex (sbLeafAt spec k) - sbExactLeaf spec p.1 p.2.1 p.2.2.1 p.2.2.2 hfr_k)
      (sbExactLeaf spec p.1 p.2.1 p.2.2.1 p.2.2.2 hfr_k)
    rw [sub_add_cancel] at htri
    have herr1 : 1 / (2 : ℝ) ^ (spec.M_sb + sbLogTotalSteps spec + 5) ≤ (2 : ℝ) ^ (sbLogCoeffNorm spec + sbMassBits spec) := by
      have h1 : 1 / (2 : ℝ) ^ (spec.M_sb + sbLogTotalSteps spec + 5) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_two_pow
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (sbLogCoeffNorm spec + sbMassBits spec) := by
        exact_mod_cast Nat.one_le_two_pow
      linarith
    have hpow2 : (2 : ℝ) ^ (sbLogCoeffNorm spec + sbMassBits spec + 1) =
        2 * (2 : ℝ) ^ (sbLogCoeffNorm spec + sbMassBits spec) := by rw [pow_succ]; ring
    have herr' : ‖toComplex (sbLeafAt spec k) - sbExactLeaf spec p.1 p.2.1 p.2.2.1 p.2.2.2 hfr_k‖ ≤
        1 / (2 : ℝ) ^ (spec.M_sb + sbLogTotalSteps spec + 5) := by
      dsimp only [sbLeafAt]; exact herr
    linarith
  have hacc_norm : ‖toComplex cur.acc‖ ≤
      (2 : ℝ) ^ (sbLogTotalSteps spec + sbLogCoeffNorm spec + sbMassBits spec + 2) := by
    have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ sbLogTotalSteps spec := by
      exact_mod_cast hn.trans (sbTotalSteps_le_two_pow hv)
    have hsum_bd : ‖∑ k ∈ Finset.range n, toComplex (sbLeafAt spec k)‖ ≤
        (n : ℝ) * (2 : ℝ) ^ (sbLogCoeffNorm spec + sbMassBits spec + 1) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ k ∈ Finset.range n, ‖toComplex (sbLeafAt spec k)‖
          ≤ ∑ _k ∈ Finset.range n, (2 : ℝ) ^ (sbLogCoeffNorm spec + sbMassBits spec + 1) :=
            Finset.sum_le_sum fun k hk => hleaf_norm k (Finset.mem_range.mp hk)
        _ = (n : ℝ) * (2 : ℝ) ^ (sbLogCoeffNorm spec + sbMassBits spec + 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have herr_le : (n : ℝ) / (2 : ℝ) ^ sbAccPrec spec ≤ (2 : ℝ) ^ sbLogTotalSteps spec := by
      have hden_ge : (1 : ℝ) ≤ (2 : ℝ) ^ sbAccPrec spec := by exact_mod_cast Nat.one_le_two_pow
      exact (div_le_self (Nat.cast_nonneg n) hden_ge).trans hn_le
    have htri := norm_add_le
      (toComplex cur.acc - ∑ k ∈ Finset.range n, toComplex (sbLeafAt spec k))
      (∑ k ∈ Finset.range n, toComplex (sbLeafAt spec k))
    rw [sub_add_cancel] at htri
    have h1 : (n : ℝ) * (2 : ℝ) ^ (sbLogCoeffNorm spec + sbMassBits spec + 1) ≤
        (2 : ℝ) ^ (sbLogTotalSteps spec + sbLogCoeffNorm spec + sbMassBits spec + 1) := by
      calc (n : ℝ) * (2 : ℝ) ^ (sbLogCoeffNorm spec + sbMassBits spec + 1)
          ≤ (2 : ℝ) ^ sbLogTotalSteps spec * (2 : ℝ) ^ (sbLogCoeffNorm spec + sbMassBits spec + 1) :=
            mul_le_mul_of_nonneg_right hn_le (by positivity)
        _ = (2 : ℝ) ^ (sbLogTotalSteps spec + sbLogCoeffNorm spec + sbMassBits spec + 1) := by
            rw [← pow_add]; exact congrArg ((2 : ℝ) ^ ·) (by omega)
    have h2 : (2 : ℝ) ^ sbLogTotalSteps spec ≤
        (2 : ℝ) ^ (sbLogTotalSteps spec + sbLogCoeffNorm spec + sbMassBits spec + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : (2 : ℝ) ^ (sbLogTotalSteps spec + sbLogCoeffNorm spec + sbMassBits spec + 2) =
        2 * (2 : ℝ) ^ (sbLogTotalSteps spec + sbLogCoeffNorm spec + sbMassBits spec + 1) := by
      rw [show sbLogTotalSteps spec + sbLogCoeffNorm spec + sbMassBits spec + 2 =
        (sbLogTotalSteps spec + sbLogCoeffNorm spec + sbMassBits spec + 1) + 1 by omega, pow_succ]; ring
    linarith
  have hnum_le : ∀ (q : ℚ), |(q : ℝ)| ≤ (2 : ℝ) ^ (sbLogTotalSteps spec + sbLogCoeffNorm spec + sbMassBits spec + 2) →
      q.den ≤ 2 ^ (sbAccPrec spec + 1) →
      q.num.natAbs ≤ 2 ^ (sbAccPrec spec + sbLogTotalSteps spec + sbLogCoeffNorm spec + sbMassBits spec + 3) := by
    intro q hqabs hqden
    have hqeq : |(q : ℝ)| = ((q.num.natAbs : ℕ) : ℝ) / ((q.den : ℕ) : ℝ) := by
      rw [Rat.cast_def, abs_div, abs_of_pos (show (0 : ℝ) < (q.den : ℝ) by exact_mod_cast q.pos),
        ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [hqeq, div_le_iff₀ (by exact_mod_cast q.pos)] at hqabs
    have hcast : ((q.num.natAbs : ℕ) : ℝ) ≤
        ((2 ^ (sbAccPrec spec + sbLogTotalSteps spec + sbLogCoeffNorm spec + sbMassBits spec + 3) : ℕ) : ℝ) := by
      calc ((q.num.natAbs : ℕ) : ℝ)
          ≤ (2 : ℝ) ^ (sbLogTotalSteps spec + sbLogCoeffNorm spec + sbMassBits spec + 2) * ((q.den : ℕ) : ℝ) := hqabs
        _ ≤ (2 : ℝ) ^ (sbLogTotalSteps spec + sbLogCoeffNorm spec + sbMassBits spec + 2) *
            ((2 ^ (sbAccPrec spec + 1) : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hqden) (by positivity)
        _ = ((2 ^ (sbAccPrec spec + sbLogTotalSteps spec + sbLogCoeffNorm spec + sbMassBits spec + 3) : ℕ) : ℝ) := by
            push_cast; rw [← pow_add]; exact congrArg ((2 : ℝ) ^ ·) (by omega)
    exact_mod_cast hcast
  have habs_re : |(cur.acc.1 : ℝ)| ≤ (2 : ℝ) ^ (sbLogTotalSteps spec + sbLogCoeffNorm spec + sbMassBits spec + 2) := by
    have hre : |(cur.acc.1 : ℝ)| = |(toComplex cur.acc).re| := by simp [toComplex]
    rw [hre]; exact (Complex.abs_re_le_norm _).trans hacc_norm
  have habs_im : |(cur.acc.2 : ℝ)| ≤ (2 : ℝ) ^ (sbLogTotalSteps spec + sbLogCoeffNorm spec + sbMassBits spec + 2) := by
    have him : |(cur.acc.2 : ℝ)| = |(toComplex cur.acc).im| := by simp [toComplex]
    rw [him]; exact (Complex.abs_im_le_norm _).trans hacc_norm
  have hw_e0 : (encode cur.e0Mask).width ≤ spec.m_x + 1 := by
    rw [width_encode_nat]
    have := Nat.size_le.mpr he0_lt
    omega
  have hw_br : (encode cur.branchDigits).width ≤ 4 * spec.depth * spec.m_x + 1 := by
    have h1 := width_encode_list_nat_le cur.branchDigits 2 hbr_bd.2
    rw [hbr_bd.1] at h1
    nlinarith only [h1]
  have hw_u : (encode cur.termVec).width ≤ spec.m_x * ((spec.m_x * spec.finalW ^ 2).size + 2) + 1 := by
    have h1 := width_encode_list_nat_le cur.termVec (spec.m_x * spec.finalW ^ 2).size hu_bd.2
    rwa [hu_bd.1] at h1
  have hw_acc1 : (encode cur.acc.1).width ≤
      2 * sbAccPrec spec + sbLogTotalSteps spec + sbLogCoeffNorm spec + sbMassBits spec + 12 := by
    have h1 := width_encode_rat_le cur.acc.1 (sbAccPrec spec + 1)
      (sbAccPrec spec + sbLogTotalSteps spec + sbLogCoeffNorm spec + sbMassBits spec + 3)
      hden1 (hnum_le _ habs_re hden1)
    omega
  have hw_acc2 : (encode cur.acc.2).width ≤
      2 * sbAccPrec spec + sbLogTotalSteps spec + sbLogCoeffNorm spec + sbMassBits spec + 12 := by
    have h1 := width_encode_rat_le cur.acc.2 (sbAccPrec spec + 1)
      (sbAccPrec spec + sbLogTotalSteps spec + sbLogCoeffNorm spec + sbMassBits spec + 3)
      hden2 (hnum_le _ habs_im hden2)
    omega
  -- Combine widths of `((e0Mask, branchDigits), (termVec, (freqDigits, (acc.1, acc.2))))`:
  change ((encode cur.e0Mask).width + (encode cur.branchDigits).width + 1) +
    ((encode cur.termVec).width + ((encode cur.freqDigits).width +
      ((encode cur.acc.1).width + (encode cur.acc.2).width + 1) + 1) + 1) + 1 ≤ _
  omega

#print axioms P.sbEvalLeaf
#print axioms P.sbCursorInit
#print axioms P.sbCursorStep
#print axioms P.sbCursorResult
#print axioms sbCursorRun_spec
#print axioms sbCursor_correct
#print axioms sbTotalSteps_le
#print axioms sbCursorRun_width_le

end Sqrt12.ShortBoxPT
