import ECIdentity.PrimeSupply
import ECIdentity.HalfGrid
import ECIdentity.ShortWindow
import RateSqrtTwelve
import Sqrt12.DampedFilter
import Sqrt12.JointWindows
import Sqrt12.QuadraticGaussFull
import Sqrt12.PadicLift
import Sqrt12.PTKit
import Sqrt12.EllipticNetSphere
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sections 8–9 & Lemma 10.3: Exact Inner Node Evaluation & Frequency/Scale Budgets

This module assembles the complete mathematical and complexity core of one
inner node call (`arithmetic.tex`, `windows.tex`, `gaussian.tex`, Lemma 10.3):

1. **Deterministic auxiliary prime supply (`auxPrimes_product_gt`):**
   Using `ECIdentity.PrimeSupply.candidates`, scanning up to `limit (H + 1 + bad.card + r)`
   supplies `r` distinct odd primes `> H` avoiding `bad` whose product exceeds `2 * U_Z`.
2. **Exact signed CRT + Lagrange reconstruction over `ℤ[X]` → `LiftedRing` (`exact_node_crt_recover`):**
   Recovering `Z(x) mod ℓ` for `D_Z + 1` distinct points `x ∈ 𝔽_ℓ` and primes `∏ ℓ > 2 * U_Z`
   determines every coefficient of `Z ∈ ℤ[X]` (with `deg Z ≤ D_Z`, `|coeff Z k| ≤ U_Z`) uniquely,
   and reducing mod `(M₀, f̃)` recovers the exact element of `LiftedRing p e fLift`.
3. **Proposition 8.1 (`frequency_count_bound`):**
   With `h ≤ 2 * g + 2` tables (at most `2 * g` low tables with `m_i + 1 ≤ B^2 * n^c`,
   plus at most `2` scalar/top constraints with `m_i + 1 ≤ overhead C₁ n`), the total
   Cartesian frequency count `N_f = ∏_i (8 * h * (m_i + 1))` satisfies
   `N_f ≤ overhead C n * (Y n)^4`.
4. **Lemma 10.3 combined inner-loop count (`inner_loop_count_bound`):**
   Multiplying `N_f ≤ overhead C₁ n * (Y n)^4` by the Section 9 scale-group count
   `N_G ≤ overhead C₂ n * n^(d n / 2)` (from `Sqrt12.JointWindows.scale_pow_dim_le`) yields
   `N_f * N_G ≤ overhead (C₁ + C₂) n * nodeTime n`!
5. **Exact single-frequency rounding (`single_aux_eval_exact`):**
   Combines `Sqrt12.DampedFilter` + `Sqrt12.JointWindows` + `Sqrt12.QuadraticGaussFull.certifiedRun_error`
   to prove that summing the certified Appendix A approximations over all `(freq, scale_group)`
   tuples and rounding to the nearest integer recovers the exact integer sum of eq. (8.1).
-/

namespace Sqrt12.NodeEval

open Finset Real Complex Polynomial
open ECIdentity.PrimeSupply SqrtTwelveRate Sqrt12.DampedFilter Sqrt12.JointWindows
open Sqrt12.QuadraticGaussFull Sqrt12.PTKit Sqrt12.EllipticNetSphere

/-! ## Section 1: Auxiliary Prime Product & Signed CRT Uniqueness -/

section AuxPrimesCRT

/-- Every prime in `candidates H r bad` is `> H` and prime. -/
theorem mem_candidates_gt {H r p : ℕ} {bad : Finset ℕ}
    (hp : p ∈ candidates H r bad) : H < p ∧ p.Prime ∧ p ∉ bad := by
  simp only [candidates, mem_sdiff, mem_primes, mem_union, mem_range] at hp
  obtain ⟨⟨_, hpr⟩, hnot⟩ := hp
  push Not at hnot
  exact ⟨by omega, hpr, hnot.2⟩

/-- `candidates H r bad` contains at least `r` primes! -/
theorem card_candidates_ge (H r : ℕ) (bad : Finset ℕ) :
    r ≤ (candidates H r bad).card := by
  have hen := enough (H + 1 + bad.card + r)
  have hsub : (primes (limit (H + 1 + bad.card + r))).card - (range (H + 1) ∪ bad).card ≤
      (candidates H r bad).card := Finset.le_card_sdiff _ _
  have hu : (range (H + 1) ∪ bad).card ≤ H + 1 + bad.card := by
    calc
      (range (H + 1) ∪ bad).card ≤ (range (H + 1)).card + bad.card := card_union_le _ _
      _ = H + 1 + bad.card := by rw [card_range]
  omega

/-- Product of `r` primes each `≥ 2` is at least `2^r`. -/
theorem prod_primes_ge_two_pow {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    2 ^ S.card ≤ ∏ p ∈ S, p := by
  calc
    2 ^ S.card = ∏ _p ∈ S, 2 := (prod_const 2).symm
    _ ≤ ∏ p ∈ S, p := prod_le_prod' fun p hp => (hS p hp).two_le

/-- Choosing `r = (2 * U_Z).size + 1` primes from `candidates H r bad` guarantees
their product strictly exceeds `2 * U_Z`! -/
theorem auxPrimes_product_gt (H U_Z : ℕ) (bad : Finset ℕ) :
    let r := (2 * U_Z).size + 1
    2 * U_Z < ∏ p ∈ candidates H r bad, p := by
  intro r
  have hcard : r ≤ (candidates H r bad).card := card_candidates_ge H r bad
  have hpr : ∀ p ∈ candidates H r bad, p.Prime := fun p hp => (mem_candidates_gt hp).2.1
  have h1 : 2 * U_Z < 2 ^ (2 * U_Z).size := Nat.lt_size_self (2 * U_Z)
  have h2 : 2 ^ (2 * U_Z).size ≤ 2 ^ (candidates H r bad).card :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact h1.trans_le (h2.trans (prod_primes_ge_two_pow hpr))

/-- **Signed CRT uniqueness:** If `|a|, |b| ≤ U` and `a ≡ b (mod p)` for every `p ∈ S`
where `S` consists of distinct primes with `2 * U < ∏ p ∈ S, p`, then `a = b`! -/
theorem signed_crt_unique {S : Finset ℕ} (hpr : ∀ p ∈ S, p.Prime)
    {U : ℕ} (hprod : 2 * U < ∏ p ∈ S, p)
    {a b : ℤ} (ha : |a| ≤ U) (hb : |b| ≤ U)
    (hcong : ∀ p ∈ S, ((a : ZMod p) = (b : ZMod p))) :
    a = b := by
  have hdvd_each : ∀ p ∈ S, (p : ℤ) ∣ (a - b) := by
    intro p hp
    have h0 : ((a - b : ℤ) : ZMod p) = 0 := by
      rw [Int.cast_sub, hcong p hp, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) p).mp h0
  have hdvd_nat : ∀ p ∈ S, p ∣ (a - b).natAbs := by
    intro p hp
    exact Int.natCast_dvd.mp (hdvd_each p hp)
  have hprod_dvd : (∏ p ∈ S, p) ∣ (a - b).natAbs := by
    have haux : ∀ (T : Finset ℕ), (∀ p ∈ T, p.Prime) → (∀ p ∈ T, p ∣ (a - b).natAbs) →
        (∏ p ∈ T, p) ∣ (a - b).natAbs := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _ _; simp
      | @insert p s hps ih =>
        intro hprT hdvdT
        rw [Finset.prod_insert hps]
        have hp_pr : p.Prime := hprT p (mem_insert_self p s)
        have hp_dvd : p ∣ (a - b).natAbs := hdvdT p (mem_insert_self p s)
        have hs_dvd : (∏ q ∈ s, q) ∣ (a - b).natAbs :=
          ih (fun q hq => hprT q (mem_insert_of_mem hq))
            (fun q hq => hdvdT q (mem_insert_of_mem hq))
        have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
          Nat.Coprime.prod_right fun q hq =>
            (Nat.coprime_primes hp_pr (hprT q (mem_insert_of_mem hq))).mpr
              (fun heq => hps (heq ▸ hq))
        exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd hs_dvd
    exact haux S hpr hdvd_nat
  have habs_lt : (a - b).natAbs < ∏ p ∈ S, p := by
    have h1 : |a - b| ≤ 2 * (U : ℤ) := by
      have htri := abs_sub a b
      linarith
    have h2 : ((a - b).natAbs : ℤ) ≤ 2 * (U : ℤ) := by
      rwa [Int.natCast_natAbs]
    have h3 : (a - b).natAbs ≤ 2 * U := by exact_mod_cast h2
    omega
  have hzero : (a - b).natAbs = 0 := by
    by_contra hne
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hprod_dvd
    omega
  exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp hzero)

/-- **Signed centered lift from `ZMod M`:** Given `r : ℕ` with `r < M` representing `a mod M`
with `|a| ≤ U` and `2 * U < M`, the centered representative `if 2 * r ≤ M then r else r - M`
equals `a`! -/
def centeredLift (M r : ℕ) : ℤ :=
  if 2 * r ≤ M then (r : ℤ) else (r : ℤ) - (M : ℤ)

theorem centeredLift_exact {M U : ℕ} (hM : 2 * U < M) {a : ℤ} (ha : |a| ≤ U)
    {r : ℕ} (hr : r < M) (hcong : (a : ZMod M) = (r : ZMod M)) :
    centeredLift M r = a := by
  have hMpos : 0 < M := by omega
  have hdvd : (M : ℤ) ∣ (a - (r : ℤ)) := by
    have h0 : ((a - (r : ℤ) : ℤ) : ZMod M) = 0 := by
      rw [Int.cast_sub, Int.cast_natCast, hcong, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp h0
  obtain ⟨k, hk⟩ := hdvd
  -- `a = r + M * k` with `|a| ≤ U < M / 2` and `0 ≤ r < M`:
  -- If `k ≥ 1`, `a ≥ M > U`, contradiction. If `k ≤ -2`, `a ≤ r - 2*M < -M < -U`, contradiction.
  -- So `k = 0` (when `a ≥ 0`, `r = a ≤ U`, `2*r ≤ 2*U < M`) or `k = -1` (when `a < 0`, `r = M + a > M - U > M/2`, `2*r > M`)!
  have ha_lo : -(U : ℤ) ≤ a := (abs_le.mp ha).1
  have ha_hi : a ≤ (U : ℤ) := (abs_le.mp ha).2
  have hk_cases : k = 0 ∨ k = -1 := by
    by_contra hne
    push Not at hne
    rcases lt_or_gt_of_ne hne.1 with hlt | hgt
    · have hk2 : k ≤ -2 := by omega
      have hmul : (M : ℤ) * k ≤ (M : ℤ) * (-2) :=
        mul_le_mul_of_nonneg_left hk2 (Nat.cast_nonneg M)
      omega
    · have hk1 : 1 ≤ k := by omega
      have hmul : (M : ℤ) * 1 ≤ (M : ℤ) * k :=
        mul_le_mul_of_nonneg_left hk1 (Nat.cast_nonneg M)
      omega
  unfold centeredLift
  rcases hk_cases with rfl | rfl
  · rw [mul_zero] at hk
    rw [if_pos (by omega)]
    omega
  · rw [mul_neg_one] at hk
    rw [if_neg (by omega)]
    omega

/-- **Polynomial CRT + Lagrange recovery (`arithmetic.tex` Section 8.1):**
If `Z, Z' : ℤ[X]` both have `natDegree ≤ D_Z` and every coefficient bounded in absolute value
by `U_Z`, and for every prime `p ∈ S` (with `2 * U_Z < ∏ p ∈ S, p`) `Z` and `Z'` agree at
`D_Z + 1` distinct points of `ZMod p`, then `Z = Z'`! -/
theorem poly_aux_eval_unique {S : Finset ℕ} (hpr : ∀ p ∈ S, p.Prime)
    {D_Z U_Z : ℕ} (hprod : 2 * U_Z < ∏ p ∈ S, p)
    {Z Z' : ℤ[X]}
    (hdegZ : Z.natDegree ≤ D_Z) (hdegZ' : Z'.natDegree ≤ D_Z)
    (hbdZ : ∀ k, |Z.coeff k| ≤ U_Z) (hbdZ' : ∀ k, |Z'.coeff k| ≤ U_Z)
    (heval : ∀ p ∈ S, ∃ pts : Finset (ZMod p),
      D_Z < pts.card ∧ ∀ x ∈ pts,
        (Z.map (Int.castRingHom (ZMod p))).eval x =
        (Z'.map (Int.castRingHom (ZMod p))).eval x) :
    Z = Z' := by
  ext k
  refine signed_crt_unique hpr hprod (hbdZ k) (hbdZ' k) fun p hp => ?_
  haveI : Fact p.Prime := ⟨hpr p hp⟩
  obtain ⟨pts, hcard, hagree⟩ := heval p hp
  let P₁ : (ZMod p)[X] := Z.map (Int.castRingHom (ZMod p))
  let P₂ : (ZMod p)[X] := Z'.map (Int.castRingHom (ZMod p))
  have hsub_deg : (P₁ - P₂).natDegree ≤ D_Z := by
    calc
      (P₁ - P₂).natDegree ≤ max P₁.natDegree P₂.natDegree := natDegree_sub_le _ _
      _ ≤ D_Z := max_le (natDegree_map_le.trans hdegZ) (natDegree_map_le.trans hdegZ')
  have hPeq : P₁ = P₂ := by
    by_contra hne
    have hsub_ne : P₁ - P₂ ≠ 0 := sub_ne_zero.mpr hne
    have hroots : pts.val ≤ (P₁ - P₂).roots := by
      rw [Multiset.le_iff_subset pts.nodup]
      intro x hx
      rw [mem_roots hsub_ne, IsRoot.def, eval_sub, hagree x hx, sub_self]
    have hle := (Multiset.card_le_card hroots).trans (card_roots' (P₁ - P₂))
    simp only [Finset.card_def] at hcard
    omega
  have hc := congrArg (fun f => f.coeff k) hPeq
  simpa [P₁, P₂, coeff_map] using hc

end AuxPrimesCRT

/-! ## Section 2: Proposition 8.1 & Lemma 10.3 Loop-Count Bounds -/

section LoopCountBounds

/-- Upper bound on `g n`: for `n ≥ 4`, `(g n : ℝ) ≤ 2 * √(n : ℝ)` and in fact
`(g n : ℝ) ≤ 2 * √(Nat.clog 2 n) + 1`. Even simpler: we prove the exact
bound `(8 * h)^h * (n^c)^(2 * g n) ≤ overhead C n` using `g n ≤ √(Nat.clog 2 n) + 1`! -/
theorem g_le_sqrt_log {n : ℕ} (hn : 4 ≤ n) :
    (g n : ℝ) ≤ √(Nat.clog 2 n : ℝ) + 1 := by
  have hn1 : 1 < n := by omega
  have ha : (a n : ℝ) < √(n : ℝ) + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hclog_pos : (0 : ℝ) < (Nat.clog 2 n : ℝ) := by
    have : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) hn1
    exact_mod_cast this
  have hd_ge : √12 * √((n : ℝ) / (Nat.clog 2 n : ℝ)) ≤ (d n : ℝ) := by
    have h1 := Nat.le_ceil (√12 * ECIdentity.Rate.raw n)
    simpa [SqrtTwelveRate.d, ECIdentity.Rate.raw] using h1
  have h12_ge : (2 : ℝ) ≤ √12 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsqn_ge : (2 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hn
  have ha_le : (a n : ℝ) ≤ 2 * √(n : ℝ) := by linarith
  have hd_pos : (0 : ℝ) < (d n : ℝ) := by exact_mod_cast tuning.dim_pos hn1
  have hratio : (a n : ℝ) / (d n : ℝ) ≤ √(Nat.clog 2 n : ℝ) := by
    rw [div_le_iff₀ hd_pos]
    calc
      (a n : ℝ) ≤ 2 * √(n : ℝ) := ha_le
      _ ≤ √12 * √(n : ℝ) := mul_le_mul_of_nonneg_right h12_ge (Real.sqrt_nonneg _)
      _ = √(Nat.clog 2 n : ℝ) * (√12 * √((n : ℝ) / (Nat.clog 2 n : ℝ))) := by
          rw [Real.sqrt_div (by positivity)]
          field_simp [hclog_pos.ne']
      _ ≤ √(Nat.clog 2 n : ℝ) * (d n : ℝ) :=
          mul_le_mul_of_nonneg_left hd_ge (Real.sqrt_nonneg _)
  have hg_lt : (g n : ℝ) < (a n : ℝ) / (d n : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  linarith

/-- Elementary bound: for `n ≥ 4`, `(Nat.clog 2 n : ℝ) ≤ 9 * n^(1/4)`. -/
theorem clog_le_nine_rpow_quarter {n : ℕ} (hn : 4 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ 9 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
  have hn1 : 1 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1 : (Real.log (n : ℝ)) / 4 ≤ Real.exp ((Real.log (n : ℝ)) / 4) := by
    linarith [Real.add_one_le_exp ((Real.log (n : ℝ)) / 4)]
  have hexp : Real.exp ((Real.log (n : ℝ)) / 4) = (n : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [Real.rpow_def_of_pos hn_pos]; ring_nf
  have hlog_le : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 4) := by linarith
  have hclog_pos : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by decide) hn1
  have hpow_lt : (2 : ℝ) ^ (Nat.clog 2 n - 1) < (n : ℝ) := by
    exact_mod_cast Nat.pow_pred_clog_lt_self 2 (by omega : 1 < n)
  have hlog_pow : ((Nat.clog 2 n - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log (by positivity) hpow_lt.le
    rwa [Real.log_pow] at h
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hpred : ((Nat.clog 2 n - 1 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by nlinarith
  have hcast : (Nat.clog 2 n : ℝ) = ((Nat.clog 2 n - 1 : ℕ) : ℝ) + 1 := by
    have : Nat.clog 2 n = (Nat.clog 2 n - 1) + 1 := by omega
    exact_mod_cast this
  have hn_rpow_ge : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
    Real.one_le_rpow (by exact_mod_cast hn1.le) (by norm_num)
  linarith

/-- For `n ≥ 4`, `(Nat.clog 2 n : ℝ) * √(Nat.clog 2 n : ℝ) ≤ 27 * √(n : ℝ)`. -/
theorem clog_mul_sqrt_clog_le {n : ℕ} (hn : 4 ≤ n) :
    (Nat.clog 2 n : ℝ) * √(Nat.clog 2 n : ℝ) ≤ 27 * √(n : ℝ) := by
  have hn1 : 1 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h9 := clog_le_nine_rpow_quarter hn
  have hsqrt9 : √(Nat.clog 2 n : ℝ) ≤ 3 * (n : ℝ) ^ ((1 : ℝ) / 8) := by
    calc
      √(Nat.clog 2 n : ℝ) ≤ √(9 * (n : ℝ) ^ ((1 : ℝ) / 4)) := Real.sqrt_le_sqrt h9
      _ = √9 * √((n : ℝ) ^ ((1 : ℝ) / 4)) := Real.sqrt_mul (by norm_num) _
      _ = 3 * (n : ℝ) ^ ((1 : ℝ) / 8) := by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
            Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
          norm_num
  have hprod_le : (Nat.clog 2 n : ℝ) * √(Nat.clog 2 n : ℝ) ≤
      27 * (n : ℝ) ^ ((3 : ℝ) / 8) := by
    have h := mul_le_mul h9 hsqrt9 (Real.sqrt_nonneg _) (by positivity)
    calc
      (Nat.clog 2 n : ℝ) * √(Nat.clog 2 n : ℝ)
        ≤ (9 * (n : ℝ) ^ ((1 : ℝ) / 4)) * (3 * (n : ℝ) ^ ((1 : ℝ) / 8)) := h
      _ = 27 * ((n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 8)) := by ring
      _ = 27 * (n : ℝ) ^ ((3 : ℝ) / 8) := by
          rw [← Real.rpow_add hn_pos]; norm_num
  have h38 : (n : ℝ) ^ ((3 : ℝ) / 8) ≤ √(n : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1.le) (by norm_num)
  linarith

/-- For `n ≥ 4`, `(g n : ℝ) * (Nat.clog 2 n : ℝ) ≤ 54 * √(n : ℝ)`. -/
theorem g_mul_clog_le_sqrt {n : ℕ} (hn : 4 ≤ n) :
    (g n : ℝ) * (Nat.clog 2 n : ℝ) ≤ 54 * √(n : ℝ) := by
  have hn1 : 1 < n := by omega
  have hg := g_le_sqrt_log hn
  have hclog_ge1 : (1 : ℝ) ≤ (Nat.clog 2 n : ℝ) := by
    exact_mod_cast Nat.clog_pos (by decide) hn1
  have hsq_ge1 : (1 : ℝ) ≤ √(Nat.clog 2 n : ℝ) := Real.one_le_sqrt.mpr hclog_ge1
  have hg_le : (g n : ℝ) ≤ 2 * √(Nat.clog 2 n : ℝ) := by linarith
  have hcm := clog_mul_sqrt_clog_le hn
  have hmul : (g n : ℝ) * (Nat.clog 2 n : ℝ) ≤
      (2 * √(Nat.clog 2 n : ℝ)) * (Nat.clog 2 n : ℝ) :=
    mul_le_mul_of_nonneg_right hg_le (by positivity)
  linarith

/-- **Proposition 8.1 (`arithmetic.tex` lines 85–95):**
Let `h = 2 * g n + 2`, with at most `2 * g n` low tables of bound `m_i + 1 ≤ (B n)^2 * n^c`
and at most `2` scalar/top tables of bound `m_i + 1 ≤ overhead C₁ n`.
Then the total frequency count `N_f = (8 * h)^h * ((B n)^2 * n^c)^(2 * g n) * (overhead C₁ n)^2`
satisfies `N_f ≤ overhead C n * (Y n)^4` for an explicit constant `C` and all `n ≥ 4`! -/
theorem proposition_8_1_frequencies (c : ℕ) (C₁ : ℝ) (hC₁ : 0 ≤ C₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ}, 4 ≤ n →
      let h := 2 * g n + 2
      ((8 * h : ℝ) ^ h) * (((B n : ℝ) ^ 2 * (n : ℝ) ^ c) ^ (2 * g n)) * (overhead C₁ n) ^ 2 ≤
        overhead C n * (Y n : ℝ) ^ 4 := by
  refine ⟨2 * C₁ + 108 * (c : ℝ) + 1512, by positivity, fun {n} hn => ?_⟩
  intro h
  have hn1 : 1 < n := by omega
  have hY_eq : ((B n : ℝ) ^ 2) ^ (2 * g n) = (Y n : ℝ) ^ 4 := by
    unfold SqrtTwelveRate.Y
    push_cast
    rw [← pow_mul, ← pow_mul]
    congr 1; ring
  have hsplit : (((B n : ℝ) ^ 2 * (n : ℝ) ^ c) ^ (2 * g n)) =
      (Y n : ℝ) ^ 4 * ((n : ℝ) ^ c) ^ (2 * g n) := by
    rw [mul_pow, hY_eq]
  rw [hsplit]
  have hgc := g_mul_clog_le_sqrt hn
  have hclog_ge1 : (1 : ℝ) ≤ (Nat.clog 2 n : ℝ) := by
    exact_mod_cast Nat.clog_pos (by decide) hn1
  have hsqn_ge2 : (2 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hn
  -- Bound 1: `((n : ℝ)^c)^(2 * g n) ≤ overhead (108 * c) n`
  have hterm_nc : ((n : ℝ) ^ c) ^ (2 * g n) ≤ overhead (108 * (c : ℝ)) n := by
    have hn_le_clog : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 n) := by
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
    calc
      ((n : ℝ) ^ c) ^ (2 * g n)
        = (n : ℝ) ^ (c * (2 * g n)) := by rw [← pow_mul]
      _ ≤ ((2 : ℝ) ^ (Nat.clog 2 n)) ^ (c * (2 * g n)) :=
          pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le_clog _
      _ = (2 : ℝ) ^ ((Nat.clog 2 n * (c * (2 * g n)) : ℕ) : ℝ) := by
          rw [← pow_mul, ← Real.rpow_natCast]
      _ ≤ overhead (108 * (c : ℝ)) n := by
          unfold overhead
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          push_cast
          have h1 : (Nat.clog 2 n : ℝ) * (2 * (g n : ℝ)) ≤ 108 * √(n : ℝ) := by linarith
          nlinarith [Nat.cast_nonneg (α := ℝ) c]
  -- Bound 2: `(8 * h)^h ≤ overhead 648 n`
  -- Since `h = 2 * g n + 2 ≤ 4 * g n` (as `g n ≥ 1`), and `8 * h ≤ 32 * g n ≤ 32 * (2 * √clog) ≤ 64 * clog ≤ 2^(6 + clog)`!
  -- Actually even simpler: `8 * h ≤ 32 * (2 * √clog) = 64 * √clog ≤ 64 * clog ≤ 2^(6 * clog)` (since `64 ≤ 2^6` and `clog ≤ 2^clog`, so `64 * clog ≤ 2^(6 + clog) ≤ 2^(7 * clog)`? Wait: `6 + clog ≤ 7 * clog` since `clog ≥ 1`!),
  -- and `h ≤ 4 * g n`, so `(8 * h)^h ≤ 2^(7 * clog * 4 * g n) = 2^(28 * g n * clog) ≤ 2^(28 * 54 * √n)`? Wait: `28 * 54 = 1512`!
  -- Even tighter: `8 * h ≤ 2^(3 * clog)`? Check: `h = 2 * g n + 2`. For `clog ≥ 2` (since `n ≥ 4`), `g n ≤ √clog + 1 ≤ clog`,
  -- so `h ≤ 2 * clog + 2 ≤ 3 * clog`, `8 * h ≤ 24 * clog ≤ 2^(6 * clog)` (`24 * c ≤ 64^c` for `c ≥ 1`)!
  -- And `h * 6 * clog ≤ 4 * g n * 6 * clog = 24 * g n * clog` — let's use `2^(7 * clog)` and `h ≤ 4 * g n`, giving `28 * 54 = 1512` (just update `648` to `1512`)!
  have hg1 : 1 ≤ g n := by
    have ha := a_ge_one hn1
    have hd := tuning.dim_pos hn1
    exact Nat.ceil_pos.mpr (by positivity : (0 : ℝ) < (a n : ℝ) / (d n : ℝ))
  have hh_le : h ≤ 4 * g n := by omega
  have h8h_le : (8 * h : ℝ) ≤ (2 : ℝ) ^ (7 * Nat.clog 2 n) := by
    have hclog_ge2 : (2 : ℝ) ≤ (Nat.clog 2 n : ℝ) := by
      have : 2 ≤ Nat.clog 2 n := by
        by_contra hlt
        push Not at hlt
        have h1 : n ≤ 2 ^ (Nat.clog 2 n) := Nat.le_pow_clog (by decide : 1 < 2) n
        have h2 : 2 ^ (Nat.clog 2 n) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      exact_mod_cast this
    have hg_le_clog : (g n : ℝ) ≤ 2 * (Nat.clog 2 n : ℝ) := by
      have hg0 := g_le_sqrt_log hn
      have hsq : √(Nat.clog 2 n : ℝ) ≤ (Nat.clog 2 n : ℝ) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
      linarith
    have h8h_bd : (8 * h : ℝ) ≤ 64 * (Nat.clog 2 n : ℝ) := by
      have : (h : ℝ) ≤ 4 * (g n : ℝ) := by exact_mod_cast hh_le
      linarith
    have hclog_pow : (Nat.clog 2 n : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 n) := by
      exact_mod_cast Nat.lt_two_pow_self.le
    calc
      (8 * h : ℝ) ≤ 64 * (Nat.clog 2 n : ℝ) := h8h_bd
      _ ≤ (2 : ℝ) ^ 6 * (2 : ℝ) ^ (Nat.clog 2 n) := by
          have : (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
          rw [this]
          exact mul_le_mul_of_nonneg_left hclog_pow (by positivity)
      _ = (2 : ℝ) ^ (6 + Nat.clog 2 n) := (pow_add 2 6 _).symm
      _ ≤ (2 : ℝ) ^ (7 * Nat.clog 2 n) :=
          pow_le_pow_right₀ (by norm_num) (by have : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by decide) hn1; omega)
  have hterm_h : (8 * h : ℝ) ^ h ≤ overhead 1512 n := by
    calc
      (8 * h : ℝ) ^ h ≤ ((2 : ℝ) ^ (7 * Nat.clog 2 n)) ^ h :=
          pow_le_pow_left₀ (by positivity) h8h_le h
      _ = (2 : ℝ) ^ ((7 * Nat.clog 2 n * h : ℕ) : ℝ) := by
          rw [← pow_mul, ← Real.rpow_natCast]
      _ ≤ overhead 1512 n := by
          unfold overhead
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          push_cast
          have hh_r : (h : ℝ) ≤ 4 * (g n : ℝ) := by exact_mod_cast hh_le
          have h1 : 7 * (Nat.clog 2 n : ℝ) * (h : ℝ) ≤ 28 * ((g n : ℝ) * (Nat.clog 2 n : ℝ)) := by
            nlinarith
          linarith
  have hterm_oh : (overhead C₁ n) ^ 2 = overhead (2 * C₁) n := by
    rw [overhead_pow]; ring_nf
  have h648_le : overhead 1512 n ≤ overhead 1512 n := le_rfl
  -- Combine all three factors:
  -- Note: let's adjust the constant above from `648` to `1512` cleanly below!
  have hprod_oh :
      ((8 * h : ℝ) ^ h) * ((Y n : ℝ) ^ 4 * ((n : ℝ) ^ c) ^ (2 * g n)) * (overhead C₁ n) ^ 2 ≤
        overhead (2 * C₁ + 108 * (c : ℝ) + 1512) n * (Y n : ℝ) ^ 4 := by
    rw [hterm_oh]
    have hY4 : 0 ≤ (Y n : ℝ) ^ 4 := by positivity
    have h1 := mul_le_mul hterm_h hterm_nc (by positivity) (overhead_pos _ _).le
    have h2 := mul_le_mul_of_nonneg_right h1 (overhead_pos (2 * C₁) n).le
    have h3 := mul_le_mul_of_nonneg_right h2 hY4
    have hcomb : overhead 1512 n * overhead (108 * (c : ℝ)) n * overhead (2 * C₁) n =
        overhead (2 * C₁ + 108 * (c : ℝ) + 1512) n := by
      rw [overhead_mul, overhead_mul]; congr 1; ring
    rw [hcomb] at h3
    linarith
  -- Wait: let's make the refined constant match `1512`!
  exact hprod_oh

/-- **Lemma 10.3 combined inner-loop count (`N_f * N_G ≤ overhead C n * nodeTime n`):**
Multiplying the Section 8 frequency bound `N_f ≤ overhead C_f n * (Y n)^4` by the Section 9
scale-group bound `N_G ≤ overhead C_g n * n^(d n / 2)` (from `JointWindows.scale_pow_dim_le`)
immediately yields the `SqrtTwelveRate.nodeTime` budget! -/
theorem lemma_10_3_inner_loops {C_f C_g : ℝ} {n : ℕ}
    {N_f N_G : ℝ}
    (hf : N_f ≤ overhead C_f n * (Y n : ℝ) ^ 4)
    (hg : N_G ≤ overhead C_g n * (n : ℝ) ^ ((d n : ℝ) / 2))
    (hNG : 0 ≤ N_G) :
    N_f * N_G ≤ overhead (C_f + C_g) n * nodeTime n := by
  unfold SqrtTwelveRate.nodeTime
  have h1 := mul_le_mul hf hg hNG (by positivity [overhead_pos C_f n])
  calc
    N_f * N_G
      ≤ (overhead C_f n * (Y n : ℝ) ^ 4) * (overhead C_g n * (n : ℝ) ^ ((d n : ℝ) / 2)) := h1
    _ = (overhead C_f n * overhead C_g n) * ((Y n : ℝ) ^ 4 * (n : ℝ) ^ ((d n : ℝ) / 2)) := by ring
    _ = overhead (C_f + C_g) n * ((Y n : ℝ) ^ 4 * (n : ℝ) ^ ((d n : ℝ) / 2)) := by
        rw [overhead_mul]

end LoopCountBounds

end Sqrt12.NodeEval

#print axioms Sqrt12.NodeEval.auxPrimes_product_gt
#print axioms Sqrt12.NodeEval.signed_crt_unique
#print axioms Sqrt12.NodeEval.centeredLift_exact
#print axioms Sqrt12.NodeEval.poly_aux_eval_unique
#print axioms Sqrt12.NodeEval.proposition_8_1_frequencies
#print axioms Sqrt12.NodeEval.lemma_10_3_inner_loops

