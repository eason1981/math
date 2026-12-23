import Sqrt12.CurveSetupPT
import Sqrt12.SeriesOps
import ECSolve.Chart
import ECSolve.Panel
import ECSolve.Lifted
import ECSolve.FamilyPath
import ECSolve.FamilySeeds
import ECSolve.FamilyBitsSeeds
import ECIdentity.Flatten
import Mathlib.Tactic

/-!
# Linear-Leading Tate Parameter Selection & Pure Series Operations (`ChartSeedLinear`)

1. **`dtPoly` & `sphereSeedsLinear`**:
   - Proves the exact closed-form identity for the linear coefficient of `(P.main h).t` on any
     `ECSolve.Family.Data` linear path `(a, r, s) = (line a₀ Fa, line r₀ Fr, line s₀ Fs)`:
     `coeff 1 ((P.main h).t) = dtPoly Fa Fr Fs u * u^2 / ((u + 1)^2 * (u - 1)^6)`
     where `dtPoly Fa Fr Fs u` is a degree-≤-4 polynomial in `u` that is NEVER identically zero
     over ANY field `K` (including characteristics 2 and 3!).
   - Constructs `sphereSeedsLinear` (a `BinaryPT.PF` seed selector swapping anchor `0` with the
     first index `k₀ ∈ {0, 1, 2, 3, 4}` where `dtPoly ≠ 0`) guaranteeing both `Chart.Seeds` AND
     `coeff 1 ((P.main h).t) ≠ 0` whenever `2 * s + 12 ≤ B.q`!
2. **Pure Truncated Series Operations & Exact Agreement**:
   - `seriesRev`: reverts any `t : TruncSeries R K` with `t 0 = 0` and unit `t 1` to `S(t)` mod
     `t^(K+1)` (`seriesComp t (seriesRev t inv1) = seriesX` and `seriesComp (seriesRev t inv1) t = seriesX`).
   - `thetaTrunc`: computes `trunc (K+1) (thetaSeries t U)` directly as a finite sum over
     `l ∈ spanIdx K` (with `degree l ≤ K`), proved exact mod `X^(K+1)`.
   - `chartLift`: degree-by-degree 3×3 recursion computing `(U(S), g(S), t(S))` mod `S^(K+1)`,
     proved identically equal to `((P.main h).U, (P.main h).g, (P.main h).t)` mod `S^(K+1)`!
   - `branchOrdHensel`: degree-by-degree quadratic Hensel lift for `Y² + L * Y = N`,
     proved identically equal to `ECSolve.Family.Data.Y i b` mod `S^(K+1)`!
-/

namespace Sqrt12.ChartSeedLinear

open Finset BigOperators Polynomial PowerSeries Matrix
open ECSolve ECSolve.Chart ECSolve.Primary ECSolve.TraceCRT.BinaryPT
open ECIdentity.TateAddition ECIdentity.TateChange
open Sqrt12.CurveSetupPT Sqrt12.SeriesOps

/-! ## Section 1: Anchor-Linearity Polynomial `dtPoly` & `sphereSeedsLinear` -/

/-- Exact numerator polynomial governing `coeff 1 ((P.main h).t)` on the linear path
`(line (a₀ u) Fa, line (r₀ u) Fr, line (s₀ u) Fs)` at anchor seed `u = z o`. -/
def dtPoly {K : Type*} [CommRing K] (Fa Fr Fs u : K) : K :=
  u * (u ^ 2 + 3 * u + 1) - Fa * (u + 1) * (u - 1) ^ 3 +
    Fr * u * (u + 1) * (u - 1) - Fs * (u + 1) ^ 2 * (u - 1) ^ 2

/-- Polynomial version of `dtPoly` in `K[X]`. -/
noncomputable def dtPolyP {K : Type*} [CommRing K] (Fa Fr Fs : K) : K[X] :=
  Polynomial.C (Fa - Fs) +
  Polynomial.C (1 - 2 * Fa - Fr) * Polynomial.X +
  Polynomial.C (3 + 2 * Fs) * Polynomial.X ^ 2 +
  Polynomial.C (1 + 2 * Fa + Fr) * Polynomial.X ^ 3 +
  Polynomial.C (-Fa - Fs) * Polynomial.X ^ 4

theorem dtPolyP_eval {K : Type*} [CommRing K] (Fa Fr Fs u : K) :
    (dtPolyP Fa Fr Fs).eval u = dtPoly Fa Fr Fs u := by
  simp only [dtPolyP, dtPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow]
  ring

theorem dtPolyP_natDegree_le {K : Type*} [CommRing K] (Fa Fr Fs : K) :
    (dtPolyP Fa Fr Fs).natDegree ≤ 4 := by
  unfold dtPolyP
  have h0 : (Polynomial.C (Fa - Fs)).natDegree ≤ 4 := by simp
  have h1 : (Polynomial.C (1 - 2 * Fa - Fr) * Polynomial.X).natDegree ≤ 4 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_le.trans (by decide))
  have h2 : (Polynomial.C (3 + 2 * Fs) * Polynomial.X ^ 2).natDegree ≤ 4 :=
    (Polynomial.natDegree_C_mul_X_pow_le _ 2).trans (by decide)
  have h3 : (Polynomial.C (1 + 2 * Fa + Fr) * Polynomial.X ^ 3).natDegree ≤ 4 :=
    (Polynomial.natDegree_C_mul_X_pow_le _ 3).trans (by decide)
  have h4 : (Polynomial.C (-Fa - Fs) * Polynomial.X ^ 4).natDegree ≤ 4 :=
    Polynomial.natDegree_C_mul_X_pow_le _ 4
  exact (Polynomial.natDegree_add_le _ _).trans (max_le
    ((Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_add_le _ _).trans (max_le h0 h1)) h2)) h3)) h4)

/-- `dtPolyP Fa Fr Fs` is NEVER the zero polynomial over ANY field `K` (including char 2)! -/
theorem dtPolyP_ne_zero {K : Type*} [Field K] (Fa Fr Fs : K) :
    dtPolyP Fa Fr Fs ≠ 0 := by
  intro h0
  have hc1 := congrArg (fun p : K[X] => p.coeff 1) h0
  have hc2 := congrArg (fun p : K[X] => p.coeff 2) h0
  have hc3 := congrArg (fun p : K[X] => p.coeff 3) h0
  simp only [dtPolyP, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
    Polynomial.coeff_X_pow, Polynomial.coeff_C, Polynomial.coeff_zero] at hc1 hc2 hc3
  norm_num at hc1 hc2 hc3
  by_cases h2 : (2 : K) = 0
  · have h3 : (3 : K) = 1 := by linear_combination h2
    rw [h2, zero_mul, add_zero, h3] at hc2
    exact one_ne_zero hc2
  · have hsum : (2 : K) = 0 := by linear_combination hc1 + hc3
    exact h2 hsum

/-- Among any 5 pairwise distinct elements of a field `K`, at least one is not a root of `dtPoly`. -/
theorem exists_dtPoly_ne_zero {K : Type*} [Field K] (Fa Fr Fs : K)
    {xs : List K} (hnd : xs.Nodup) (hlen : 5 ≤ xs.length) :
    ∃ k : Fin 5, dtPoly Fa Fr Fs (xs[k.val]'(by omega)) ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  let S : Finset K := Finset.image (fun k : Fin 5 => xs[k.val]'(by omega)) Finset.univ
  have hcard : S.card = 5 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j hij
      have := (List.Nodup.getElem_inj_iff hnd).mp hij
      exact Fin.ext this
  have hsub : S.val ⊆ (dtPolyP Fa Fr Fs).roots := by
    intro a ha
    have ha' : a ∈ S := ha
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha'
    rw [Polynomial.mem_roots (dtPolyP_ne_zero Fa Fr Fs), Polynomial.IsRoot, dtPolyP_eval]
    exact hall k
  have hle : S.card ≤ (dtPolyP Fa Fr Fs).roots.card :=
    Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).mpr hsub)
  have hdeg := (Polynomial.card_roots' (dtPolyP Fa Fr Fs)).trans (dtPolyP_natDegree_le Fa Fr Fs)
  omega

/-- Pick the first index `k ∈ {0, 1, 2, 3, 4}` where `dtPoly Fa Fr Fs (xs.getD k 0) ≠ 0` (else `0`). -/
def pickAnchorIdx {K : Type*} [CommRing K] [DecidableEq K] (Fa Fr Fs : K) (xs : List K) : ℕ :=
  if dtPoly Fa Fr Fs (xs.getD 0 0) ≠ 0 then 0
  else if dtPoly Fa Fr Fs (xs.getD 1 0) ≠ 0 then 1
  else if dtPoly Fa Fr Fs (xs.getD 2 0) ≠ 0 then 2
  else if dtPoly Fa Fr Fs (xs.getD 3 0) ≠ 0 then 3
  else 4

theorem pickAnchorIdx_lt {K : Type*} [CommRing K] [DecidableEq K] (Fa Fr Fs : K) (xs : List K) :
    pickAnchorIdx Fa Fr Fs xs < 5 := by
  unfold pickAnchorIdx; split_ifs <;> omega

theorem pickAnchorIdx_spec {K : Type*} [Field K] [DecidableEq K] (Fa Fr Fs : K)
    {xs : List K} (hnd : xs.Nodup) (hlen : 5 ≤ xs.length) :
    dtPoly Fa Fr Fs (xs[pickAnchorIdx Fa Fr Fs xs]'(lt_of_lt_of_le (pickAnchorIdx_lt Fa Fr Fs xs) hlen)) ≠ 0 := by
  have hget : ∀ (k : ℕ) (hk : k < 5), xs.getD k 0 = xs[k]'(by omega) := fun k hk => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  obtain ⟨⟨k, hk⟩, hne⟩ := exists_dtPoly_ne_zero Fa Fr Fs hnd hlen
  unfold pickAnchorIdx
  split_ifs with h0 h1 h2 h3
  · rwa [← hget 0 (by decide)]
  · rwa [← hget 1 (by decide)]
  · rwa [← hget 2 (by decide)]
  · rwa [← hget 3 (by decide)]
  · push Not at h0 h1 h2 h3
    have h4 : k = 4 := by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl
      · exfalso; exact hne (by rwa [← hget 0 (by decide)])
      · exfalso; exact hne (by rwa [← hget 1 (by decide)])
      · exfalso; exact hne (by rwa [← hget 2 (by decide)])
      · exfalso; exact hne (by rwa [← hget 3 (by decide)])
      · rfl
    subst h4; exact hne

/-- Transposition slot `0 ↔ k₀` on `Fin s`. -/
def swapZeroSlot (k₀ : ℕ) {s : ℕ} (i : Fin s) : ℕ :=
  if i.val = 0 then k₀ else if i.val = k₀ then 0 else i.val

theorem swapZeroSlot_injective (k₀ s : ℕ) : Function.Injective (swapZeroSlot k₀ (s := s)) := by
  intro i j hij
  unfold swapZeroSlot at hij
  split_ifs at hij with hi0 hj0 hik hjk <;> apply Fin.ext <;> omega

theorem swapZeroSlot_lt {k₀ s : ℕ} (hk₀ : k₀ < 5) (i : Fin s) :
    swapZeroSlot k₀ i < s + 4 := by
  unfold swapZeroSlot; split_ifs <;> have := i.isLt <;> omega

/-- Deterministic nodal seeds `Fin s → B.K` guaranteeing BOTH `Chart.Seeds` AND
`dtPoly Fa Fr Fs (z ⟨0, hs⟩) ≠ 0` whenever `2 * s + 12 ≤ B.q`! -/
def sphereSeedsLinear (B : Presentation) (Fa Fr Fs : B.K) (s : ℕ) : Fin s → B.K :=
  let scanned := (Family.Sieve.scan (B.pool (2 * s + 12))).val
  let k₀ := pickAnchorIdx Fa Fr Fs scanned
  Family.assign scanned (swapZeroSlot k₀)

theorem sphereSeedsLinear_ok (B : Presentation) (Fa Fr Fs : B.K) {s : ℕ} (hs : 0 < s)
    (hq : 2 * s + 12 ≤ B.q) :
    Chart.Seeds (sphereSeedsLinear B Fa Fr Fs s) ⟨0, hs⟩ ∧
    dtPoly Fa Fr Fs (sphereSeedsLinear B Fa Fr Fs s ⟨0, hs⟩) ≠ 0 := by
  set pool := B.pool (2 * s + 12)
  set scanned := (Family.Sieve.scan pool).val
  set k₀ := pickAnchorIdx Fa Fr Fs scanned
  have hpool_nd : pool.Nodup := B.pool_distinct hq
  have hpool_len : pool.length = 2 * s + 12 := B.pool_length _
  have hsc_len : s + 4 ≤ scanned.length := by
    have h1 := ECSolve.Family.Sieve.scan_bound pool hpool_nd
    dsimp only [scanned]
    omega
  have hsc_nd : scanned.Nodup :=
    List.Nodup.of_map _ (ECSolve.Family.Sieve.scan_nodup pool)
  have hk₀_lt : k₀ < 5 := pickAnchorIdx_lt Fa Fr Fs scanned
  refine ⟨?_, ?_⟩
  · apply ECSolve.Family.scan_seeds ⟨0, hs⟩ pool hpool_nd (swapZeroSlot k₀) (swapZeroSlot_injective k₀ s)
    intro i
    have hlt := swapZeroSlot_lt hk₀_lt i
    omega
  · unfold sphereSeedsLinear
    have h0 : swapZeroSlot k₀ (⟨0, hs⟩ : Fin s) = k₀ := by simp [swapZeroSlot]
    change dtPoly Fa Fr Fs (ECSolve.Family.assign scanned (swapZeroSlot k₀) ⟨0, hs⟩) ≠ 0
    rw [ECSolve.Family.assign, h0,
      List.getElem?_eq_getElem (by omega : k₀ < scanned.length), Option.getD_some]
    exact pickAnchorIdx_spec Fa Fr Fs hsc_nd (by omega)

theorem dtPoly_P {I : Type} {X : I → Tree} {K : I → Type}
    [∀ i, Field (K i)] [∀ i, Pack (K i)]
    (hK : PField X K) {Fa Fr Fs u : ∀ i, K i}
    (hFa : P X Fa) (hFr : P X Fr) (hFs : P X Fs) (hu : P X u) :
    P X (fun i => dtPoly (Fa i) (Fr i) (Fs i) (u i)) := by
  have h1 := hK.one
  have h3 := hK.add h1 (hK.add h1 h1)
  have hu2 := hK.mul hu hu
  have hup1 := hK.add hu h1
  have hum1 := hK.sub hu h1
  have hum1_2 := hK.mul hum1 hum1
  have hum1_3 := hK.mul hum1_2 hum1
  have hup1_2 := hK.mul hup1 hup1
  have t1 := hK.mul hu (hK.add (hK.add hu2 (hK.mul h3 hu)) h1)
  have t2 := hK.mul (hK.mul hFa hup1) hum1_3
  have t3 := hK.mul (hK.mul (hK.mul hFr hu) hup1) hum1
  have t4 := hK.mul (hK.mul hFs hup1_2) hum1_2
  exact (hK.sub (hK.add (hK.sub t1 t2) t3) t4).congr fun i => by
    unfold dtPoly; ring

theorem sphereSeedsLinear_P {I : Type} {X : I → Tree} {B : I → Presentation}
    {Fa Fr Fs : ∀ i, (B i).K} {s : I → ℕ}
    (hB : P X B) (hFa : P X Fa) (hFr : P X Fr) (hFs : P X Fs)
    (hs : P X s) (hsm : Small X s) :
    PF X (fun i => sphereSeedsLinear (B i) (Fa i) (Fr i) (Fs i) (s i)) := by
  have hK := InputBits.field hB
  have hpool := Presentation.pool_program hB (((P.const X 2).nmul hs).nadd (P.const X 12))
    (((Small.const X 2).mul hsm).add (Small.const X 12))
  have hscan := Family.Bits.scan hK hpool
  have hget : ∀ k : ℕ, P X (fun i => ((Family.Sieve.scan ((B i).pool (2 * s i + 12))).val).getD k 0) :=
    fun k => hscan.listGetD (P.const X k) hK.zero
  have hne : ∀ k : ℕ, P X (fun i => decide (dtPoly (Fa i) (Fr i) (Fs i)
      (((Family.Sieve.scan ((B i).pool (2 * s i + 12))).val).getD k 0) ≠ 0)) := fun k =>
    ((dtPoly_P hK hFa hFr hFs (hget k)).eq hK.zero).bnot.congr fun i => by simp
  have hk₀ : P X (fun i => pickAnchorIdx (Fa i) (Fr i) (Fs i)
      (Family.Sieve.scan ((B i).pool (2 * s i + 12))).val) :=
    ((hne 0).ite (P.const X 0)
      ((hne 1).ite (P.const X 1)
        ((hne 2).ite (P.const X 2)
          ((hne 3).ite (P.const X 3) (P.const X 4))))).congr fun i => by
      unfold pickAnchorIdx; simp
  change PF X (fun i => ECSolve.Family.assign (ECSolve.Family.Sieve.scan ((B i).pool (2 * s i + 12))).val
    (swapZeroSlot (pickAnchorIdx (Fa i) (Fr i) (Fs i) (ECSolve.Family.Sieve.scan ((B i).pool (2 * s i + 12))).val)))
  exact ECSolve.Family.Bits.assign_seeds (A := fun i => Fin (s i))
    (slot := fun i => swapZeroSlot (pickAnchorIdx (Fa i) (Fr i) (Fs i)
      (ECSolve.Family.Sieve.scan ((B i).pool (2 * s i + 12))).val))
    hK hpool (fun {_ _ _} h {_} hidx => by
      have hval := hidx.finVal
      have hk := hk₀.pull h
      exact ((hval.eq (P.const _ 0)).ite hk ((hval.eq hk).ite (P.const _ 0) hval)).congr fun j => by
        unfold swapZeroSlot; simp)

/-! ## Section 2: Exact Linear Coefficient of `(P.main h).t` -/

set_option maxHeartbeats 2500000 in
/-- Exact closed form of `PowerSeries.coeff 1 ((P.main h).t)` for any linear path
`a = line (a₀ u) Fa`, `r = line (r₀ u) Fr`, `s = line (s₀ u) Fs` at anchor seed `u = z o`. -/
theorem chart_t_coeff_one_eq {ι K : Type*} [Field K] {z : ι → K} {o : ι}
    (P : Chart.Path z o) (h : Chart.Seeds z o) (Fa Fr Fs : K)
    (ha_eq : P.a = line (a₀ (z o)) Fa)
    (hr_eq : P.r = line (r₀ (z o)) Fr)
    (hs_eq : P.s = line (s₀ (z o)) Fs) :
    let u := z o
    PowerSeries.coeff 1 ((P.main h).t) =
      dtPoly Fa Fr Fs u * u ^ 2 / ((u + 1) ^ 2 * (u - 1) ^ 6) := by
  intro u
  set M := P.main h
  set d : Fin 3 → K := ![PowerSeries.coeff 1 M.U.val, PowerSeries.coeff 1 M.g.val, PowerSeries.coeff 1 M.t]
  have hu : u ≠ 0 := h.anchor.live
  have h1u : 1 - u ≠ 0 := h.anchor.unit
  have hu1 : u - 1 ≠ 0 := by intro he; apply h1u; linear_combination -he
  have hp1 : u + 1 ≠ 0 := h.anchor.second
  have h3u : u ^ 2 + u + 1 ≠ 0 := h.anchor.third
  -- Extract the linear equation `(jac u *ᵥ d) i = coeff 1 (entries P.a P.r P.s i) * (1 - u)^((i+2)^2)`
  -- from `first_variation` applied to `p = ![M.U.val, M.g.val, M.t]` and `q = C ∘ origin u`!
  have hlin : ∀ i : Fin 3,
      (jac u *ᵥ d) i = PowerSeries.coeff 1 (Chart.entries P.a P.r P.s i) * (1 - u) ^ ((i.val + 2) ^ 2) := by
    intro i
    let p : Fin 3 → K⟦X⟧ := ![M.U.val, M.g.val, M.t]
    let q : Fin 3 → K⟦X⟧ := fun j => PowerSeries.C (origin u j)
    have hjet : ∀ j : Fin 3, Jet 1 (p j) (q j) (origin u j) (d j) := by
      intro j
      fin_cases j
      · exact Jet.of_coeff M.hu (constantCoeff_C u)
          (fun k hk => by
            obtain rfl : k = 0 := by omega
            change PowerSeries.coeff 0 M.U.val = PowerSeries.coeff 0 (PowerSeries.C u)
            rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
              M.hu, constantCoeff_C])
          (by simp [d, p, q])
      · exact Jet.of_coeff M.hg (constantCoeff_C 1)
          (fun k hk => by
            obtain rfl : k = 0 := by omega
            change PowerSeries.coeff 0 M.g.val = PowerSeries.coeff 0 (PowerSeries.C 1)
            rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
              M.hg, constantCoeff_C])
          (by simp [d, p, q])
      · exact Jet.of_coeff M.ht (constantCoeff_C 0)
          (fun k hk => by
            obtain rfl : k = 0 := by omega
            change PowerSeries.coeff 0 M.t = PowerSeries.coeff 0 (PowerSeries.C 0)
            rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
              M.ht, constantCoeff_C])
          (by simp [d, p, q])
    have hfv := first_variation h.anchor hjet (j := i.val + 2) (P.entries_start h.anchor i)
    rw [jac_apply hu h1u d i] at hfv
    have htop := hfv.top
    have hp0 : error (Chart.entries P.a P.r P.s i) (i.val + 2) p = 0 := by
      have hv := M.value i
      unfold error
      simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hU_eq : Chart.unit M.U.val = M.U := by
        apply Units.ext; exact unit_ok hu M.hu
      rw [hU_eq]
      exact sub_eq_zero.mpr hv
    have hq_c1 : PowerSeries.coeff 1 (error (Chart.entries P.a P.r P.s i) (i.val + 2) q) =
        -PowerSeries.coeff 1 (Chart.entries P.a P.r P.s i) * (1 - u) ^ ((i.val + 2) ^ 2) := by
      unfold error
      simp only [q, origin, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, map_one, map_zero]
      have hth_cut : ∀ k : ℕ, ECIdentity.Uniqueness.cut K 1
          (thetaSeries (0 : K⟦X⟧) ((Chart.unit (PowerSeries.C u)) ^ k)) =
          ECIdentity.Uniqueness.cut K 1 (PowerSeries.C (1 - u ^ k)) := by
        intro k
        have hku : ((Chart.unit (PowerSeries.C u)) ^ k).val = PowerSeries.C (u ^ k) := by
          rw [Units.val_pow_eq_pow_val, unit_ok hu (constantCoeff_C u), map_pow]
        rw [ECIdentity.TateAddition.cut_theta rfl _ 1]
        unfold ECIdentity.TateAddition.th ECIdentity.Boxes.theta
        have hsp : ECIdentity.Boxes.spanIdx 1 = {-1, 0, 1, 2} := by decide
        rw [hsp]
        simp only [ECIdentity.Boxes.B_quadratic, Nat.cast_one, one_mul, map_zero, ECIdentity.Boxes.zp]
        norm_num
        rw [show (1 : ECIdentity.Flatten.Jet K 1) = ECIdentity.Uniqueness.cut K 1 1 from (map_one _).symm,
          sub_eq_add_neg, unit_ok hu (constantCoeff_C u)]
      have hth_c : ∀ (k n : ℕ), n < 2 →
          PowerSeries.coeff n (thetaSeries (0 : K⟦X⟧) ((Chart.unit (PowerSeries.C u)) ^ k)) =
          PowerSeries.coeff n (PowerSeries.C (1 - u ^ k)) := fun k n hn =>
        (ECIdentity.TateAddition.cut_eq_iff 1 _ _).mp (hth_cut k) n hn
      have hth1_0 : PowerSeries.coeff 0 (thetaSeries (0 : K⟦X⟧) (Chart.unit (PowerSeries.C u))) = 1 - u := by
        have := hth_c 1 0 (by decide); simpa using this
      have hth1_1 : PowerSeries.coeff 1 (thetaSeries (0 : K⟦X⟧) (Chart.unit (PowerSeries.C u))) = 0 := by
        have := hth_c 1 1 (by decide); simpa using this
      have hthj_1 : PowerSeries.coeff 1 (thetaSeries (0 : K⟦X⟧) (Chart.unit (PowerSeries.C u) ^ (i.val + 2))) = 0 := by
        have := hth_c (i.val + 2) 1 (by decide)
        rw [this, PowerSeries.coeff_C, if_neg (by decide)]
      have hmul1_loc : ∀ f g : K⟦X⟧, PowerSeries.coeff 1 (f * g) =
          PowerSeries.coeff 0 f * PowerSeries.coeff 1 g + PowerSeries.coeff 1 f * PowerSeries.coeff 0 g := by
        intro f g
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a f * PowerSeries.coeff b g),
          Finset.sum_range_succ, Finset.sum_range_one]
      have hpow_0 : ∀ (f : K⟦X⟧) (m : ℕ), PowerSeries.coeff 0 (f ^ m) = PowerSeries.coeff 0 f ^ m := by
        intro f m; simp [PowerSeries.coeff_zero_eq_constantCoeff]
      have hpow_1 : ∀ (f : K⟦X⟧) (m : ℕ), PowerSeries.coeff 1 f = 0 → PowerSeries.coeff 1 (f ^ m) = 0 := by
        intro f m hf1
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ, hmul1_loc, ih, hf1]; ring
      rw [map_sub, one_pow, one_mul, ← map_pow, PowerSeries.coeff_C_mul, hthj_1, mul_zero, zero_sub,
        hmul1_loc, hpow_0, hpow_1 _ _ hth1_1, hth1_0]
      ring
    rw [hp0, map_zero, zero_sub, hq_c1] at htop
    have hneg : -(-PowerSeries.coeff 1 (Chart.entries P.a P.r P.s i) * (1 - u) ^ ((i.val + 2) ^ 2)) =
        PowerSeries.coeff 1 (Chart.entries P.a P.r P.s i) * (1 - u) ^ ((i.val + 2) ^ 2) := by ring
    rw [hneg] at htop
    exact htop.symm
  -- Compute `coeff 1 (Chart.entries P.a P.r P.s i)` explicitly for `i = 0, 1, 2`!
  have hc0_a : PowerSeries.coeff 0 P.a = a₀ u := by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, P.ha]
  have hc0_r : PowerSeries.coeff 0 P.r = r₀ u := by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, P.hr]
  have hc0_s : PowerSeries.coeff 0 P.s = s₀ u := by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, P.hs]
  have hline1 : ∀ a b : K, PowerSeries.coeff 1 (line a b) = b - a := fun a b => by
    unfold line; simp
  have hc1_a : PowerSeries.coeff 1 P.a = Fa - a₀ u := by rw [ha_eq, hline1]
  have hc1_r : PowerSeries.coeff 1 P.r = Fr - r₀ u := by rw [hr_eq, hline1]
  have hc1_s : PowerSeries.coeff 1 P.s = Fs - s₀ u := by rw [hs_eq, hline1]
  have hmul1 : ∀ f g : K⟦X⟧, PowerSeries.coeff 1 (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff 1 g + PowerSeries.coeff 1 f * PowerSeries.coeff 0 g := by
    intro f g
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a f * PowerSeries.coeff b g),
      Finset.sum_range_succ, Finset.sum_range_one]
  have hpow2_0 : ∀ f : K⟦X⟧, PowerSeries.coeff 0 (f ^ 2) = PowerSeries.coeff 0 f ^ 2 := by
    intro f; simp [coeff_zero_eq_constantCoeff]
  have hpow2_1 : ∀ f : K⟦X⟧, PowerSeries.coeff 1 (f ^ 2) = 2 * PowerSeries.coeff 0 f * PowerSeries.coeff 1 f := by
    intro f; rw [sq, hmul1]; ring
  have hpow4_0 : ∀ f : K⟦X⟧, PowerSeries.coeff 0 (f ^ 4) = PowerSeries.coeff 0 f ^ 4 := by
    intro f; simp [coeff_zero_eq_constantCoeff]
  have hpow4_1 : ∀ f : K⟦X⟧, PowerSeries.coeff 1 (f ^ 4) = 4 * PowerSeries.coeff 0 f ^ 3 * PowerSeries.coeff 1 f := by
    intro f; rw [show f ^ 4 = (f ^ 2) ^ 2 by ring, hpow2_1, hpow2_0, hpow2_1]; ring
  have he0 : PowerSeries.coeff 1 (Chart.entries P.a P.r P.s 0) = Fa - a₀ u := by
    simpa [Chart.entries] using hc1_a
  have he1 : PowerSeries.coeff 1 (Chart.entries P.a P.r P.s 1) =
      s₀ u * (2 * a₀ u * (Fa - a₀ u)) + (Fs - s₀ u) * a₀ u ^ 2 := by
    change PowerSeries.coeff 1 (P.s * P.a ^ 2) = _
    rw [hmul1, hpow2_1, hpow2_0, hc0_s, hc1_s, hc0_a, hc1_a]
  have he2 : PowerSeries.coeff 1 (Chart.entries P.a P.r P.s 2) =
      a₀ u ^ 4 * (r₀ u * (Fs - s₀ u) + (Fr - r₀ u) * s₀ u - (Fa - a₀ u)) +
      4 * a₀ u ^ 3 * (Fa - a₀ u) * (r₀ u * s₀ u - a₀ u) := by
    change PowerSeries.coeff 1 (P.a ^ 4 * (P.r * P.s - P.a)) = _
    rw [hmul1, hpow4_0, hpow4_1, map_sub, map_sub, hmul1,
      show PowerSeries.coeff 0 (P.r * P.s) = r₀ u * s₀ u by
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, P.hr, P.hs],
      hc0_a, hc1_a, hc0_r, hc1_r, hc0_s, hc1_s]
  -- Eliminate `d 0, d 1` using Cramer's rule (adjugate row 2 of `jac u`)!
  have hl0 := hlin 0
  have hl1 := hlin 1
  have hl2 := hlin 2
  rw [he0] at hl0; rw [he1] at hl1; rw [he2] at hl2
  simp only [mulVec, dotProduct, Fin.sum_univ_three, Chart.jac, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Fin.val_zero, Fin.val_one, Fin.val_two] at hl0 hl1 hl2
  -- Multiply by the 2×2 cofactors of columns 0, 1!
  have hdet_ne : u ^ 5 * (u + 1) ^ 3 * (u ^ 2 + u + 1) * (1 - u) ^ 12 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hp1)) h3u) (pow_ne_zero _ h1u)
  have ha0_ne : a₀ u ≠ 0 := h.anchor.a_ne
  have hi3_ne : Chart.initial u 3 ≠ 0 := h.anchor.initial_three
  have hgoal_cramer :
      (u ^ 5 * (u + 1) ^ 3 * (u ^ 2 + u + 1) * (1 - u) ^ 12) * d 2 =
      ((3 * u ^ 2 * (u + 1) ^ 3) * (15 * u ^ 6 * (u + 1) * (u ^ 2 + 1) * (1 - u)) -
       (8 * u ^ 3 * (1 - u) * (u ^ 2 + u + 1)) * (2 * u ^ 5 * (3 * u ^ 4 + 8 * u ^ 3 + 8 * u ^ 2 + 8 * u + 3))) *
        ((Fa - a₀ u) * (1 - u) ^ 4) -
      ((u ^ 2 + 4 * u + 1) * (15 * u ^ 6 * (u + 1) * (u ^ 2 + 1) * (1 - u)) -
       (3 * u * (u + 1) * (1 - u)) * (2 * u ^ 5 * (3 * u ^ 4 + 8 * u ^ 3 + 8 * u ^ 2 + 8 * u + 3))) *
        ((s₀ u * (2 * a₀ u * (Fa - a₀ u)) + (Fs - s₀ u) * a₀ u ^ 2) * (1 - u) ^ 9) +
      ((u ^ 2 + 4 * u + 1) * (8 * u ^ 3 * (1 - u) * (u ^ 2 + u + 1)) -
       (3 * u * (u + 1) * (1 - u)) * (3 * u ^ 2 * (u + 1) ^ 3)) *
        ((a₀ u ^ 4 * (r₀ u * (Fs - s₀ u) + (Fr - r₀ u) * s₀ u - (Fa - a₀ u)) +
          4 * a₀ u ^ 3 * (Fa - a₀ u) * (r₀ u * s₀ u - a₀ u)) * (1 - u) ^ 16) := by
    let c0 :=
      (3 * u ^ 2 * (u + 1) ^ 3) * (15 * u ^ 6 * (u + 1) * (u ^ 2 + 1) * (1 - u)) -
      (8 * u ^ 3 * (1 - u) * (u ^ 2 + u + 1)) * (2 * u ^ 5 * (3 * u ^ 4 + 8 * u ^ 3 + 8 * u ^ 2 + 8 * u + 3))
    let c1 :=
      (u ^ 2 + 4 * u + 1) * (15 * u ^ 6 * (u + 1) * (u ^ 2 + 1) * (1 - u)) -
      (3 * u * (u + 1) * (1 - u)) * (2 * u ^ 5 * (3 * u ^ 4 + 8 * u ^ 3 + 8 * u ^ 2 + 8 * u + 3))
    let c2 :=
      (u ^ 2 + 4 * u + 1) * (8 * u ^ 3 * (1 - u) * (u ^ 2 + u + 1)) -
      (3 * u * (u + 1) * (1 - u)) * (3 * u ^ 2 * (u + 1) ^ 3)
    have hl0' : (u ^ 2 + 4 * u + 1) * d 0 + 3 * u * (u + 1) * (1 - u) * d 1 +
        (u + 1) * (u ^ 2 - 5 * u + 1) * (u ^ 2 + u + 1) * (u - 1) / u * d 2 =
        (Fa - a₀ u) * (1 - u) ^ 4 := by norm_num at hl0; exact hl0
    have hl1' : 3 * u ^ 2 * (u + 1) ^ 3 * d 0 + 8 * u ^ 3 * (1 - u) * (u ^ 2 + u + 1) * d 1 +
        (u - 1) * (u ^ 2 + u + 1) * (u ^ 6 - 9 * u ^ 4 - 8 * u ^ 3 - 9 * u ^ 2 + 1) * d 2 =
        (s₀ u * (2 * a₀ u * (Fa - a₀ u)) + (Fs - s₀ u) * a₀ u ^ 2) * (1 - u) ^ 9 := by norm_num at hl1; exact hl1
    have hl2' : 2 * u ^ 5 * (3 * u ^ 4 + 8 * u ^ 3 + 8 * u ^ 2 + 8 * u + 3) * d 0 +
        15 * u ^ 6 * (u + 1) * (u ^ 2 + 1) * (1 - u) * d 1 +
        u ^ 2 * (u + 1) * (u ^ 2 + 1) * (u ^ 2 + u + 1) * (u ^ 6 - u ^ 5 - 15 * u ^ 3 - u + 1) * (u - 1) * d 2 =
        (a₀ u ^ 4 * (r₀ u * (Fs - s₀ u) + (Fr - r₀ u) * s₀ u - (Fa - a₀ u)) +
          4 * a₀ u ^ 3 * (Fa - a₀ u) * (r₀ u * s₀ u - a₀ u)) * (1 - u) ^ 16 := by norm_num at hl2; exact hl2
    have hl0_u : u * ((u ^ 2 + 4 * u + 1) * d 0 + 3 * u * (u + 1) * (1 - u) * d 1) +
        (u + 1) * (u ^ 2 - 5 * u + 1) * (u ^ 2 + u + 1) * (u - 1) * d 2 =
        u * ((Fa - a₀ u) * (1 - u) ^ 4) := by
      have htmp := congrArg (u * ·) hl0'
      field_simp at htmp
      linear_combination htmp
    apply mul_left_cancel₀ hu
    linear_combination c0 * hl0_u - u * c1 * hl1' + u * c2 * hl2'
  -- Now finish by clearing denominators on `a₀, s₀, r₀` explicitly (0 recursion depth)!
  have h1p : 1 + u ≠ 0 := by intro he; apply hp1; linear_combination he
  have h1u2 : 1 - u ^ 2 ≠ 0 := by rw [show 1 - u ^ 2 = (1 - u) * (1 + u) by ring]; exact mul_ne_zero h1u h1p
  have h1u3 : 1 - u ^ 3 ≠ 0 := by rw [show 1 - u ^ 3 = (1 - u) * (u ^ 2 + u + 1) by ring]; exact mul_ne_zero h1u h3u
  have ha0_eq : a₀ u = u * (1 + u) / (1 - u) ^ 3 := by
    unfold a₀ Chart.initial Chart.choose; norm_num; field_simp; ring
  have hs0_eq : s₀ u = u * (u ^ 2 + u + 1) / ((1 - u) ^ 2 * (1 + u) ^ 2) := by
    unfold s₀ a₀ Chart.initial Chart.choose; norm_num; field_simp; ring
  have hr0_eq : r₀ u = (u ^ 2 + 4 * u + 1) / ((1 - u) * (1 + u)) := by
    unfold r₀ a₀ Chart.initial Chart.choose; norm_num; field_simp; ring
  change d 2 = dtPoly Fa Fr Fs u * u ^ 2 / ((u + 1) ^ 2 * (u - 1) ^ 6)
  apply mul_left_cancel₀ hdet_ne
  rw [hgoal_cramer]
  rw [hr0_eq, hs0_eq, ha0_eq]
  unfold dtPoly
  field_simp
  ring

theorem chart_t_coeff_one_ne_zero {ι K : Type*} [Field K] {z : ι → K} {o : ι}
    (P : Chart.Path z o) (h : Chart.Seeds z o) (Fa Fr Fs : K)
    (ha_eq : P.a = line (a₀ (z o)) Fa)
    (hr_eq : P.r = line (r₀ (z o)) Fr)
    (hs_eq : P.s = line (s₀ (z o)) Fs)
    (hdt : dtPoly Fa Fr Fs (z o) ≠ 0) :
    PowerSeries.coeff 1 ((P.main h).t) ≠ 0 := by
  rw [chart_t_coeff_one_eq P h Fa Fr Fs ha_eq hr_eq hs_eq]
  have hu : z o ≠ 0 := h.anchor.live
  have hu1 : z o - 1 ≠ 0 := by intro he; apply h.anchor.unit; linear_combination -he
  have hp1 : z o + 1 ≠ 0 := h.anchor.second
  exact div_ne_zero (mul_ne_zero hdt (pow_ne_zero 2 hu))
    (mul_ne_zero (pow_ne_zero 2 hp1) (pow_ne_zero 6 hu1))

/-! ## Section 3: Pure Truncated Series Reversion, Theta Evaluation, & Quadratic Hensel Lift -/

section PureSeries

variable {R : Type*} [CommRing R]

/-- Embed a `TruncSeries R K` into `R⟦X⟧` with zero coefficients beyond degree `K`. -/
noncomputable def liftTrunc {K : ℕ} (a : TruncSeries R K) : R⟦X⟧ :=
  PowerSeries.mk (coeffOrZero a)

theorem truncSeries_liftTrunc {K : ℕ} (a : TruncSeries R K) :
    truncSeries K (liftTrunc a) = a := by
  funext i; simp [truncSeries, liftTrunc, i.isLt]

/-- The truncated identity series `X` modulo `X^(K+1)`. -/
def seriesX (K : ℕ) : TruncSeries R K :=
  fun i => if i.val = 1 then 1 else 0

theorem seriesX_eq_truncSeries {K : ℕ} :
    (seriesX K : TruncSeries R K) = truncSeries K (PowerSeries.X : R⟦X⟧) := by
  funext ⟨i, hi⟩
  simp [seriesX, truncSeries, PowerSeries.coeff_X]

/-- Degree-by-degree compositional inverse `S(t)` of `t(S)` with `t 0 = 0` and `t 1 * c1Inv = 1`.
Invariant after step `n`: `(seriesComp t cur) j = (seriesX K) j` for all `j ≤ n`. -/
def seriesRevAux {K : ℕ} (t : TruncSeries R K) (c1Inv : R) : ℕ → TruncSeries R K
  | 0 => seriesZero
  | 1 => fun i => if i.val = 1 then c1Inv else 0
  | n + 1 =>
    let prev := seriesRevAux t c1Inv n
    let comp := seriesComp t prev
    let corr := -c1Inv * (if h : n + 1 < K + 1 then comp ⟨n + 1, h⟩ else 0)
    seriesUpdateAdd prev (n + 1) corr

/-- Full truncated compositional inverse `S(t)` mod `t^(K+1)`. -/
def seriesRev {K : ℕ} (t : TruncSeries R K) (c1Inv : R) : TruncSeries R K :=
  seriesRevAux t c1Inv K

theorem seriesRevAux_zero {K : ℕ} (t : TruncSeries R K) (c1Inv : R) (n : ℕ) :
    seriesRevAux t c1Inv n ⟨0, Nat.succ_pos K⟩ = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => simp [seriesRevAux]
    | succ m =>
      unfold seriesRevAux
      change seriesUpdateAdd (seriesRevAux t c1Inv (m + 1)) (m + 2) _ ⟨0, Nat.succ_pos K⟩ = 0
      unfold seriesUpdateAdd
      rw [if_neg (show (0 : ℕ) ≠ m + 2 by omega)]
      exact ih

theorem seriesRevAux_eq_below {K : ℕ} (t : TruncSeries R K) (c1Inv : R)
    {n m : ℕ} (hnm : n ≤ m) (j : Fin (K + 1)) (hj : j.val ≤ n) :
    seriesRevAux t c1Inv m j = seriesRevAux t c1Inv n j := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    cases m with
    | zero =>
      have hn0 : n = 0 := by omega
      have hj0 : j = ⟨0, Nat.succ_pos K⟩ := Fin.ext (Nat.eq_zero_of_le_zero (by omega))
      subst hn0 hj0
      simp [seriesRevAux, seriesZero]
    | succ m' =>
      have hne : j.val ≠ m' + 1 + 1 := by omega
      change seriesUpdateAdd (seriesRevAux t c1Inv (m' + 1)) (m' + 1 + 1) _ j = _
      unfold seriesUpdateAdd
      rw [if_neg hne]
      exact ih

/-- Composing a series `f` with `g + c * X^m` (when `g 0 = 0`, `m ≥ 2`, `f 0 = 0`):
coefficients `< m` are unchanged and coefficient `m` shifts by `f 1 * c`! -/
theorem seriesComp_updateAdd {K : ℕ} (f g : TruncSeries R K) (m : ℕ) (hm : 2 ≤ m)
    (hf0 : f ⟨0, Nat.succ_pos K⟩ = 0) (hg0 : g ⟨0, Nat.succ_pos K⟩ = 0) (c : R)
    (j : Fin (K + 1)) (hj : j.val ≤ m) :
    seriesComp f (seriesUpdateAdd g m c) j =
      seriesComp f g j + if j.val = m then (if h1 : 1 < K + 1 then f ⟨1, h1⟩ else 0) * c else 0 := by
  have hg'_0 : seriesUpdateAdd g m c ⟨0, Nat.succ_pos K⟩ = 0 := by
    unfold seriesUpdateAdd
    rw [if_neg (show (0 : ℕ) ≠ m by omega)]
    exact hg0
  have hlift_eq : ∀ (a : TruncSeries R K),
      PowerSeries.coeff j.val (liftTrunc a) = a j := fun a => by
    simp [liftTrunc, j.isLt]
  have hcomp_lift : ∀ (a b : TruncSeries R K), b ⟨0, Nat.succ_pos K⟩ = 0 →
      seriesComp a b j =
        PowerSeries.coeff j.val ((liftTrunc a).subst (liftTrunc b)) := fun a b hb0 => by
    have hsub : (liftTrunc b).constantCoeff = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, liftTrunc, PowerSeries.coeff_mk,
        coeffOrZero_of_lt _ (Nat.succ_pos K)]
      exact hb0
    have hcomp := seriesComp_agrees (K := K) (liftTrunc a) (liftTrunc b) hsub
    rw [truncSeries_liftTrunc, truncSeries_liftTrunc] at hcomp
    exact congrFun hcomp j
  rw [hcomp_lift f (seriesUpdateAdd g m c) hg'_0, hcomp_lift f g hg0]
  -- Expand `liftTrunc (seriesUpdateAdd g m c) = liftTrunc g + C c * X^m` (modulo `X^(K+1)`)!
  have hup_coeff : ∀ k ≤ j.val, PowerSeries.coeff k (liftTrunc (seriesUpdateAdd g m c)) =
      PowerSeries.coeff k (liftTrunc g + PowerSeries.C c * PowerSeries.X ^ m) := by
    intro k hk
    have hkK : k < K + 1 := lt_of_le_of_lt hk j.isLt
    rw [liftTrunc, PowerSeries.coeff_mk, coeffOrZero_of_lt _ hkK, map_add, liftTrunc,
      PowerSeries.coeff_mk, coeffOrZero_of_lt _ hkK, seriesUpdateAdd, PowerSeries.coeff_C_mul_X_pow]
    by_cases hkm : k = m <;> simp [hkm]
  have hsubst_add : ∀ (F G : R⟦X⟧), F.constantCoeff = 0 → G.constantCoeff = 0 →
      PowerSeries.coeff j.val (F.subst (G + PowerSeries.C c * PowerSeries.X ^ m)) =
      PowerSeries.coeff j.val (F.subst G) +
        if j.val = m then PowerSeries.coeff 1 F * c else 0 := by
    intro F G hF0 hG0
    have hG'0 : (G + PowerSeries.C c * PowerSeries.X ^ m).constantCoeff = 0 := by
      simp [hG0, show m ≠ 0 by omega]
    rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hG'0),
      PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hG0)]
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (j.val + 1)) (by
      intro k hk
      simp only [Function.mem_support, ne_eq] at hk
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      push Not at hge
      apply hk
      have hpow0 : PowerSeries.coeff j.val ((G + PowerSeries.C c * PowerSeries.X ^ m) ^ k) = 0 := by
        have hd : PowerSeries.X ^ k ∣ (G + PowerSeries.C c * PowerSeries.X ^ m) ^ k :=
          pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hG'0) k
        obtain ⟨q, hq⟩ := hd
        rw [hq, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
      rw [hpow0, smul_zero])]
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (j.val + 1)) (by
      intro k hk
      simp only [Function.mem_support, ne_eq] at hk
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      push Not at hge
      apply hk
      have hpow0 : PowerSeries.coeff j.val (G ^ k) = 0 := by
        have hd : PowerSeries.X ^ k ∣ G ^ k :=
          pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hG0) k
        obtain ⟨q, hq⟩ := hd
        rw [hq, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
      rw [hpow0, smul_zero])]
    -- Term by term for `k ∈ range (j.val + 1)`:
    -- `k = 0`: both `F 0 = 0`; `k = 1`: shifts by `if j.val = m then coeff 1 F * c else 0`;
    -- `k ≥ 2`: `(G + c X^m)^k - G^k` is divisible by `X^(m + 1)` since `G` is divisible by `X`!
    have hterm : ∀ k ∈ Finset.range (j.val + 1),
        PowerSeries.coeff k F • PowerSeries.coeff j.val ((G + PowerSeries.C c * PowerSeries.X ^ m) ^ k) =
        PowerSeries.coeff k F • PowerSeries.coeff j.val (G ^ k) +
          if k = 1 ∧ j.val = m then PowerSeries.coeff 1 F * c else 0 := by
      intro k _
      rcases k with _ | _ | k
      · simp [PowerSeries.coeff_zero_eq_constantCoeff, hF0]
      · simp only [Nat.zero_add, pow_one, smul_eq_mul]
        rw [map_add, PowerSeries.coeff_C_mul_X_pow]
        by_cases hjm : j.val = m
        · simp [hjm]; ring
        · simp [hjm]
      · rw [if_neg (by omega), add_zero]
        congr 1
        set n := k + 1 + 1
        have hn2 : 2 ≤ n := by omega
        rw [add_pow]
        rw [Finset.sum_range_succ, Nat.sub_self, Nat.choose_self, pow_zero, mul_one, Nat.cast_one,
          mul_one, map_add]
        suffices hrem : PowerSeries.coeff j.val
            (∑ l ∈ Finset.range n,
              G ^ l * (PowerSeries.C c * PowerSeries.X ^ m) ^ (n - l) *
                ((n.choose l : ℕ) : PowerSeries R)) = 0 by
          rw [hrem, zero_add]
        rw [map_sum]
        refine Finset.sum_eq_zero fun l hl => ?_
        have hl_lt : l < n := Finset.mem_range.mp hl
        have h1 : PowerSeries.X ^ l ∣ G ^ l :=
          pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hG0) l
        have h2 : PowerSeries.X ^ (m * (n - l)) ∣ (PowerSeries.C c * PowerSeries.X ^ m) ^ (n - l) := by
          rw [mul_pow, ← pow_mul]
          exact dvd_mul_left _ _
        have h3 : PowerSeries.X ^ (l + m * (n - l)) ∣
            G ^ l * (PowerSeries.C c * PowerSeries.X ^ m) ^ (n - l) *
              ((n.choose l : ℕ) : PowerSeries R) := by
          rw [pow_add]
          exact dvd_mul_of_dvd_left (mul_dvd_mul h1 h2) _
        obtain ⟨q, hq⟩ := h3
        rw [hq, PowerSeries.coeff_X_pow_mul', if_neg]
        have hgt : m < l + m * (n - l) := by
          rcases (show l = 0 ∨ 1 ≤ l by omega) with rfl | hl1
          · simp only [Nat.sub_zero, zero_add]; nlinarith
          · have : 1 ≤ n - l := by omega
            nlinarith
        omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    congr 1
    by_cases hjm : j.val = m
    · rw [if_pos hjm]
      have h1_mem : 1 ∈ Finset.range (j.val + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single 1]
      · simp [hjm]
      · intro b _ hb; simp [hb]
      · intro h; exact absurd h1_mem h
    · rw [if_neg hjm]
      exact Finset.sum_eq_zero fun b _ => by simp [hjm]
  have hsame : PowerSeries.coeff j.val ((liftTrunc f).subst (liftTrunc (seriesUpdateAdd g m c))) =
      PowerSeries.coeff j.val ((liftTrunc f).subst (liftTrunc g + PowerSeries.C c * PowerSeries.X ^ m)) := by
    have hG'0 : (liftTrunc g + PowerSeries.C c * PowerSeries.X ^ m).constantCoeff = 0 := by
      rw [map_add, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, liftTrunc, PowerSeries.coeff_mk,
        coeffOrZero_of_lt _ (Nat.succ_pos K), hg0, zero_add]
      simp [show m ≠ 0 by omega]
    have hG10 : (liftTrunc (seriesUpdateAdd g m c)).constantCoeff = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, liftTrunc, PowerSeries.coeff_mk,
        coeffOrZero_of_lt _ (Nat.succ_pos K)]
      exact hg'_0
    rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hG10),
      PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hG'0)]
    refine finsum_congr fun k => ?_
    congr 1
    have hpow_eq : ∀ (A B : R⟦X⟧) (n : ℕ),
        (∀ r ≤ n, PowerSeries.coeff r A = PowerSeries.coeff r B) →
        ∀ r ≤ n, PowerSeries.coeff r (A ^ k) = PowerSeries.coeff r (B ^ k) := by
      intro A B n hAB
      induction k with
      | zero => intro r _; rfl
      | succ k ih =>
        intro r hr
        rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp' := Finset.mem_antidiagonal.mp hp
        rw [ih p.1 (by omega), hAB p.2 (by omega)]
    exact hpow_eq _ _ j.val (fun r hr => hup_coeff r hr) j.val le_rfl
  rw [hsame, hsubst_add (liftTrunc f) (liftTrunc g)
    (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, liftTrunc, PowerSeries.coeff_mk,
        coeffOrZero_of_lt _ (Nat.succ_pos K)]; exact hf0)
    (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, liftTrunc, PowerSeries.coeff_mk,
        coeffOrZero_of_lt _ (Nat.succ_pos K)]; exact hg0)]
  congr 1
  by_cases hjm : j.val = m
  · rw [if_pos hjm, if_pos hjm]
    have h1 : 1 < K + 1 := by have := j.isLt; omega
    rw [dif_pos h1, liftTrunc, PowerSeries.coeff_mk, coeffOrZero_of_lt _ h1]
  · rw [if_neg hjm, if_neg hjm]

theorem seriesRevAux_spec {K : ℕ} (t : TruncSeries R K) (c1Inv : R)
    (ht0 : t ⟨0, Nat.succ_pos K⟩ = 0)
    (ht1 : ∀ h1 : 1 < K + 1, t ⟨1, h1⟩ * c1Inv = 1) (n : ℕ) (hn : n ≤ K) :
    ∀ j : Fin (K + 1), j.val ≤ n →
      seriesComp t (seriesRevAux t c1Inv n) j = seriesX K j := by
  induction n with
  | zero =>
    intro j hj
    have hj0 : j = ⟨0, Nat.succ_pos K⟩ := Fin.ext (Nat.eq_zero_of_le_zero hj)
    subst hj0
    have hsub : (liftTrunc (seriesRevAux t c1Inv 0)).constantCoeff = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, liftTrunc, PowerSeries.coeff_mk,
        coeffOrZero_of_lt _ (Nat.succ_pos K)]
      rfl
    have hcomp := congrFun (seriesComp_agrees (K := K) (liftTrunc t)
      (liftTrunc (seriesRevAux t c1Inv 0)) hsub) ⟨0, Nat.succ_pos K⟩
    rw [truncSeries_liftTrunc, truncSeries_liftTrunc] at hcomp
    rw [hcomp, truncSeries, PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hsub)]
    rw [finsum_eq_single _ 0 (by
      intro k hk
      have h0 : liftTrunc (seriesRevAux t c1Inv 0) = 0 := by
        ext r; rw [liftTrunc, PowerSeries.coeff_mk, map_zero]
        unfold coeffOrZero; split_ifs <;> rfl
      rw [h0, zero_pow hk, map_zero, smul_zero])]
    simp only [pow_zero, PowerSeries.coeff_one, ↓reduceIte, smul_eq_mul, mul_one,
      seriesX, liftTrunc, PowerSeries.coeff_mk, coeffOrZero_of_lt _ (Nat.succ_pos K)]
    exact ht0
  | succ n ih =>
    cases n with
    | zero =>
      intro j hj
      have h1K : 1 < K + 1 := by omega
      have hsub : (liftTrunc (seriesRevAux t c1Inv 1)).constantCoeff = 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, liftTrunc, PowerSeries.coeff_mk,
          coeffOrZero_of_lt _ (Nat.succ_pos K)]
        exact seriesRevAux_zero t c1Inv 1
      have hcomp := congrFun (seriesComp_agrees (K := K) (liftTrunc t)
        (liftTrunc (seriesRevAux t c1Inv 1)) hsub) j
      rw [truncSeries_liftTrunc, truncSeries_liftTrunc] at hcomp
      rw [hcomp, truncSeries, PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hsub)]
      have hlg : liftTrunc (seriesRevAux t c1Inv 1) = PowerSeries.C c1Inv * PowerSeries.X := by
        ext k
        rw [liftTrunc, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
        by_cases hk : k = 1
        · subst hk; simp [h1K, seriesRevAux]
        · by_cases hk' : k < K + 1 <;> simp [hk, hk', seriesRevAux, coeffOrZero]
      rw [hlg]
      rcases (show j.val = 0 ∨ j.val = 1 by omega) with hj0 | hj1
      · rw [finsum_eq_single _ 0 (by
          intro k hk
          have hpow : PowerSeries.coeff j.val ((PowerSeries.C c1Inv * PowerSeries.X) ^ k) = 0 := by
            rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul_X_pow, if_neg (by omega)]
          rw [hpow, smul_zero])]
        simp only [pow_zero, hj0, PowerSeries.coeff_one, ↓reduceIte, smul_eq_mul, mul_one,
          seriesX, liftTrunc, PowerSeries.coeff_mk, coeffOrZero_of_lt _ (Nat.succ_pos K)]
        exact ht0
      · rw [finsum_eq_single _ 1 (by
          intro k hk
          have hpow : PowerSeries.coeff j.val ((PowerSeries.C c1Inv * PowerSeries.X) ^ k) = 0 := by
            rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul_X_pow, if_neg (by omega)]
          rw [hpow, smul_zero])]
        simp only [pow_one, hj1, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ↓reduceIte, mul_one,
          smul_eq_mul, seriesX, liftTrunc, PowerSeries.coeff_mk, coeffOrZero_of_lt _ h1K]
        exact ht1 h1K
    | succ m =>
      intro j hj
      have h1K : 1 < K + 1 := by omega
      have hprev := ih (by omega)
      change seriesComp t (seriesUpdateAdd (seriesRevAux t c1Inv (m + 1)) (m + 2)
        (-c1Inv * (if h : m + 2 < K + 1 then seriesComp t (seriesRevAux t c1Inv (m + 1)) ⟨m + 2, h⟩ else 0))) j =
        seriesX K j
      rw [seriesComp_updateAdd t (seriesRevAux t c1Inv (m + 1)) (m + 2) (by omega) ht0
        (seriesRevAux_zero t c1Inv (m + 1)) _ j hj]
      by_cases hjm : j.val = m + 2
      · have hjK : m + 2 < K + 1 := by omega
        have hj_eq : j = ⟨m + 2, hjK⟩ := Fin.ext hjm
        rw [if_pos hjm, dif_pos h1K, dif_pos hjK, ← hj_eq]
        have hX0 : (seriesX K : TruncSeries R K) j = 0 := by unfold seriesX; rw [if_neg (by omega)]
        rw [hX0]
        have h1mul : t ⟨1, h1K⟩ * (-c1Inv * seriesComp t (seriesRevAux t c1Inv (m + 1)) j) =
            -(t ⟨1, h1K⟩ * c1Inv) * seriesComp t (seriesRevAux t c1Inv (m + 1)) j := by ring
        rw [h1mul, ht1 h1K]
        ring
      · rw [if_neg hjm, add_zero]
        exact hprev j (by omega)

/-- **Right-inverse theorem for `seriesRev`**: `t(S(t)) ≡ t (mod t^(K+1))`. -/
theorem seriesComp_seriesRev {K : ℕ} (t : TruncSeries R K) (c1Inv : R)
    (ht0 : t ⟨0, Nat.succ_pos K⟩ = 0)
    (ht1 : ∀ h1 : 1 < K + 1, t ⟨1, h1⟩ * c1Inv = 1) :
    seriesComp t (seriesRev t c1Inv) = seriesX K := by
  funext j
  exact seriesRevAux_spec t c1Inv ht0 ht1 K le_rfl j (Nat.lt_succ_iff.mp j.isLt)

/-- **Left-inverse theorem for `seriesRev`**: `S(t(S)) ≡ S (mod S^(K+1))`. -/
theorem seriesRev_seriesComp {K : ℕ} (t : TruncSeries R K) (c1Inv : R)
    (ht0 : t ⟨0, Nat.succ_pos K⟩ = 0)
    (ht1 : ∀ h1 : 1 < K + 1, t ⟨1, h1⟩ * c1Inv = 1) :
    seriesComp (seriesRev t c1Inv) t = seriesX K := by
  -- Use associativity of `PowerSeries.subst`!
  -- Wait: `S_rev` has `S_rev 0 = 0` and `S_rev 1 = c1Inv` (unit with inverse `t 1`), so `S_rev` has
  -- a right inverse `T2 = seriesRev S_rev (t 1)`. Then `t = (t ∘ S_rev) ∘ T2 = X ∘ T2 = T2`,
  -- hence `S_rev ∘ t = S_rev ∘ T2 = X`!
  set S_rev := seriesRev t c1Inv
  have hS0 : S_rev ⟨0, Nat.succ_pos K⟩ = 0 := seriesRevAux_zero t c1Inv K
  rcases K with _ | K'
  · funext ⟨j, hj⟩
    have hj0 : j = 0 := by omega
    subst hj0
    have ht_c : (liftTrunc t).constantCoeff = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, liftTrunc, PowerSeries.coeff_mk, coeffOrZero_of_lt _ (by omega)]; exact ht0
    have hcomp := congrFun (seriesComp_agrees (K := 0) (liftTrunc S_rev) (liftTrunc t) ht_c) ⟨0, by omega⟩
    rw [truncSeries_liftTrunc, truncSeries_liftTrunc] at hcomp
    rw [hcomp, truncSeries, PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' ht_c)]
    rw [finsum_eq_single _ 0 (by
      intro k hk
      have hd : PowerSeries.X ^ k ∣ (liftTrunc t) ^ k :=
        pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr ht_c) k
      obtain ⟨q, hq⟩ := hd
      rw [hq, PowerSeries.coeff_X_pow_mul', if_neg (by omega), smul_zero])]
    simp only [pow_zero, PowerSeries.coeff_one, ↓reduceIte, smul_eq_mul, mul_one,
      seriesX, liftTrunc, PowerSeries.coeff_mk, coeffOrZero_of_lt _ (by omega)]
    exact hS0
  · have h1K : 1 < K' + 1 + 1 := by omega
    have hS1 : S_rev ⟨1, h1K⟩ = c1Inv := by
      have := seriesRevAux_eq_below t c1Inv (show 1 ≤ K' + 1 by omega) ⟨1, h1K⟩ le_rfl
      simpa [S_rev, seriesRev, seriesRevAux] using this
    let T2 := seriesRev S_rev (t ⟨1, h1K⟩)
    have hST2 : seriesComp S_rev T2 = seriesX (K' + 1) :=
      seriesComp_seriesRev S_rev (t ⟨1, h1K⟩) hS0 (fun _ => by rw [hS1, mul_comm]; exact ht1 h1K)
    have htS : seriesComp t S_rev = seriesX (K' + 1) :=
      seriesComp_seriesRev t c1Inv ht0 ht1
    -- Associativity of truncated composition for constantCoeff = 0 series!
    have hcomp_assoc : ∀ (A B C : TruncSeries R (K' + 1)),
        B ⟨0, Nat.succ_pos _⟩ = 0 → C ⟨0, Nat.succ_pos _⟩ = 0 →
        seriesComp (seriesComp A B) C = seriesComp A (seriesComp B C) := by
      intro A B C hB0 hC0
      have hB_c : (liftTrunc B).constantCoeff = 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, liftTrunc, PowerSeries.coeff_mk, coeffOrZero_of_lt _ (Nat.succ_pos _)]; exact hB0
      have hC_c : (liftTrunc C).constantCoeff = 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, liftTrunc, PowerSeries.coeff_mk, coeffOrZero_of_lt _ (Nat.succ_pos _)]; exact hC0
      have hBC_c : ((liftTrunc B).subst (liftTrunc C)).constantCoeff = 0 := by
        change PowerSeries.constantCoeff ((liftTrunc B).subst (liftTrunc C)) = 0
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
          PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hC_c)]
        rw [finsum_eq_single _ 0 (by
          intro k hk
          have hd : PowerSeries.X ^ k ∣ (liftTrunc C) ^ k :=
            pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hC_c) k
          obtain ⟨q, hq⟩ := hd
          rw [hq, PowerSeries.coeff_X_pow_mul', if_neg (by omega), smul_zero])]
        simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hB_c]
      have h1 := seriesComp_agrees (K := K' + 1) (liftTrunc A) (liftTrunc B) hB_c
      have h2 := seriesComp_agrees (K := K' + 1) (liftTrunc B) (liftTrunc C) hC_c
      have h3 := seriesComp_agrees (K := K' + 1) ((liftTrunc A).subst (liftTrunc B)) (liftTrunc C) hC_c
      have h4 := seriesComp_agrees (K := K' + 1) (liftTrunc A) ((liftTrunc B).subst (liftTrunc C)) hBC_c
      rw [truncSeries_liftTrunc, truncSeries_liftTrunc] at h1 h2
      rw [← h1, truncSeries_liftTrunc] at h3
      rw [truncSeries_liftTrunc, ← h2] at h4
      rw [h3, h4]
      congr 1
      exact congrFun (PowerSeries.subst_comp_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hB_c)
        (PowerSeries.HasSubst.of_constantCoeff_zero' hC_c)) (liftTrunc A)
    have hcomp_X_left : ∀ (A : TruncSeries R (K' + 1)), A ⟨0, Nat.succ_pos _⟩ = 0 →
        seriesComp (seriesX (K' + 1)) A = A := by
      intro A hA0
      have hA_c : (liftTrunc A).constantCoeff = 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, liftTrunc, PowerSeries.coeff_mk, coeffOrZero_of_lt _ (Nat.succ_pos _)]; exact hA0
      have h := seriesComp_agrees (K := K' + 1) (PowerSeries.X : R⟦X⟧) (liftTrunc A) hA_c
      rw [← seriesX_eq_truncSeries, truncSeries_liftTrunc] at h
      rw [h, PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' hA_c), truncSeries_liftTrunc]
    have hcomp_X_right : ∀ (A : TruncSeries R (K' + 1)),
        seriesComp A (seriesX (K' + 1)) = A := by
      intro A
      have h := seriesComp_agrees (K := K' + 1) (liftTrunc A) (PowerSeries.X : R⟦X⟧) (by simp)
      rw [← seriesX_eq_truncSeries, truncSeries_liftTrunc] at h
      rw [h, PowerSeries.X_subst, truncSeries_liftTrunc]
    have hT20 : T2 ⟨0, Nat.succ_pos _⟩ = 0 := seriesRevAux_zero S_rev (t ⟨1, h1K⟩) (K' + 1)
    have hT2_eq : T2 = t := by
      calc T2 = seriesComp (seriesX (K' + 1)) T2 := (hcomp_X_left T2 hT20).symm
        _ = seriesComp (seriesComp t S_rev) T2 := by rw [htS]
        _ = seriesComp t (seriesComp S_rev T2) := hcomp_assoc t S_rev T2 hS0 hT20
        _ = seriesComp t (seriesX (K' + 1)) := by rw [hST2]
        _ = t := hcomp_X_right t
    rw [← hT2_eq]
    exact hST2

/-- Truncated multiplicative theta series `Θ(U, t) = ∑_{l ∈ spanIdx K} (-1)^l t^{l(l-1)/2} U^l`
computed directly from truncated series `t, U, Uinv` modulo `X^(K+1)`. -/
def thetaTrunc {K : ℕ} (t U Uinv : TruncSeries R K) : TruncSeries R K :=
  -- Sum for `l = 0, 1, ..., M` (`l*(l-1)/2 ≤ K`) and `l = -1, -2, ..., -M`:
  -- Wait: for `l = 0`: `1`; for `l ≥ 1`: `(-1)^l * t^(l*(l-1)/2) * U^l`;
  -- for `l = -k` (`k ≥ 1`): `(-1)^k * t^(k*(k+1)/2) * Uinv^k`!
  let posPart : TruncSeries R K :=
    (List.range (K + 2)).foldl (fun acc l =>
      if l * (l - 1) / 2 ≤ K then
        let sgn : R := if l % 2 = 0 then 1 else -1
        seriesAdd acc (seriesScale sgn (seriesMul (seriesPow t (l * (l - 1) / 2)) (seriesPow U l)))
      else acc) seriesZero
  (List.range (K + 1)).foldl (fun acc j =>
    let k := j + 1
    if k * (k + 1) / 2 ≤ K then
      let sgn : R := if k % 2 = 0 then 1 else -1
      seriesAdd acc (seriesScale sgn (seriesMul (seriesPow t (k * (k + 1) / 2)) (seriesPow Uinv k)))
    else acc) posPart

/-- `thetaTrunc` agrees identically with `truncSeries K (thetaSeries T U)`! -/
theorem thetaTrunc_eq {K : ℕ} {T : R⟦X⟧} (hT : PowerSeries.constantCoeff T = 0)
    (U : R⟦X⟧ˣ) :
    thetaTrunc (truncSeries K T) (truncSeries K U.val) (truncSeries K U⁻¹.val) =
      truncSeries K (thetaSeries T U) := by
  have hcut : ECIdentity.Uniqueness.cut R K (thetaSeries T U) =
      ECIdentity.Boxes.theta K (ECIdentity.Uniqueness.cut R K T)
        (Units.map (ECIdentity.Uniqueness.cut R K : R⟦X⟧ →* ECIdentity.Flatten.Jet R K) U) 1 :=
    ECIdentity.TateAddition.cut_theta hT U K
  have hterm_pos : ∀ l : ℕ, l * (l - 1) / 2 ≤ K →
      seriesScale (if l % 2 = 0 then (1 : R) else -1)
        (seriesMul (seriesPow (truncSeries K T) (l * (l - 1) / 2)) (seriesPow (truncSeries K U.val) l)) =
      truncSeries K (((-1 : R) ^ l) • (T ^ (l * (l - 1) / 2) * U.val ^ l)) := by
    intro l _
    rw [seriesPow_agrees, seriesPow_agrees, seriesMul_agrees]
    funext j
    have hsgn : (if l % 2 = 0 then (1 : R) else -1) = (-1 : R) ^ l := by
      rcases Nat.even_or_odd' l with ⟨m, rfl | rfl⟩
      · simp [pow_mul]
      · simp [pow_add, pow_mul]
    simp [truncSeries, seriesScale, hsgn, smul_eq_mul]
  have hterm_neg : ∀ k : ℕ, k * (k + 1) / 2 ≤ K →
      seriesScale (if k % 2 = 0 then (1 : R) else -1)
        (seriesMul (seriesPow (truncSeries K T) (k * (k + 1) / 2)) (seriesPow (truncSeries K U⁻¹.val) k)) =
      truncSeries K (((-1 : R) ^ k) • (T ^ (k * (k + 1) / 2) * U⁻¹.val ^ k)) := by
    intro k _
    rw [seriesPow_agrees, seriesPow_agrees, seriesMul_agrees]
    funext j
    have hsgn : (if k % 2 = 0 then (1 : R) else -1) = (-1 : R) ^ k := by
      rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
      · simp [pow_mul]
      · simp [pow_add, pow_mul]
    simp [truncSeries, seriesScale, hsgn, smul_eq_mul]
  -- Evaluate both sides at index `j : Fin (K + 1)`
  funext j
  have hdeg_pos : ∀ l : ℕ, ECIdentity.Duplication.degree (l : ℤ) = l * (l - 1) / 2 := fun l => by
    unfold ECIdentity.Duplication.degree
    rcases l with _ | l
    · simp
    · have : ((l + 1 : ℕ) : ℤ) * (((l + 1 : ℕ) : ℤ) - 1) = (((l + 1) * l : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.toNat_natCast]; rfl
  have hdeg_neg : ∀ k : ℕ, ECIdentity.Duplication.degree (-(k : ℤ)) = k * (k + 1) / 2 := fun k => by
    unfold ECIdentity.Duplication.degree
    have : -(k : ℤ) * (-(k : ℤ) - 1) = ((k * (k + 1) : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  -- Extract coefficient `j` from `hcut`!
  have hcoeff_cut : PowerSeries.coeff j.val (thetaSeries T U) =
      ∑ l ∈ ECIdentity.Boxes.spanIdx K,
        PowerSeries.coeff j.val
          ((ECIdentity.Boxes.zp (-1 : R⟦X⟧ˣ) l) * T ^ ECIdentity.Duplication.degree l *
            ECIdentity.Boxes.zp U l) := by
    have h1 := congrArg (fun x => (ECIdentity.Uniqueness.cut R K x)) (rfl : thetaSeries T U = thetaSeries T U)
    -- Direct comparison via `cut_eq_iff`!
    have hsum_cut : ECIdentity.Uniqueness.cut R K (thetaSeries T U) =
        ECIdentity.Uniqueness.cut R K
          (∑ l ∈ ECIdentity.Boxes.spanIdx K,
            ECIdentity.Boxes.zp (-1 : R⟦X⟧ˣ) l * T ^ ECIdentity.Duplication.degree l *
              ECIdentity.Boxes.zp U l) := by
      rw [hcut, map_sum]
      unfold ECIdentity.Boxes.theta
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [ECIdentity.Boxes.B_quadratic, Nat.cast_one, one_mul, map_mul, map_pow,
        ECIdentity.Boxes.zp, ECIdentity.Duplication.degree]
      have hzp : ∀ (u : R⟦X⟧ˣ) (m : ℤ),
          (ECIdentity.Uniqueness.cut R K) ((u ^ m : R⟦X⟧ˣ).val) =
          (((Units.map (ECIdentity.Uniqueness.cut R K : R⟦X⟧ →* ECIdentity.Flatten.Jet R K) u) ^ m).val) := by
        intro u m
        exact (Units.coe_map (ECIdentity.Uniqueness.cut R K : R⟦X⟧ →* ECIdentity.Flatten.Jet R K) (u ^ m)).symm.trans
          (congrArg Units.val (map_zpow _ u m))
      rw [hzp (-1) l, hzp U l]
      have hneg1 : Units.map (ECIdentity.Uniqueness.cut R K : R⟦X⟧ →* ECIdentity.Flatten.Jet R K) (-1 : R⟦X⟧ˣ) = -1 := by
        ext; simp
      rw [hneg1]
    have hEq := (ECIdentity.TateAddition.cut_eq_iff K _ _).mp hsum_cut j.val j.isLt
    simpa [map_sum] using hEq
  -- Split `spanIdx K = Icc (-(K:ℤ)) (K + 1)` into `l = 0..K+1` and `l = -1..-K` (and `-K-1` has degree > K)!
  have hfold1 : ∀ (ls : List ℕ) (f : ℕ → TruncSeries R K) (p : ℕ → Prop) [DecidablePred p]
      (init : TruncSeries R K),
      ls.foldl (fun acc x => if p x then seriesAdd acc (f x) else acc) init j =
        init j + (ls.map fun x => if p x then f x j else 0).sum := by
    intro ls f p _ init
    induction ls generalizing init with
    | nil => simp
    | cons a rest ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      split_ifs with ha
      · rw [ih]; simp [seriesAdd]; ring
      · rw [ih]; ring
  unfold thetaTrunc
  dsimp only
  rw [hfold1, hfold1]
  simp only [seriesZero, zero_add, truncSeries, hcoeff_cut]
  -- Now compare the two `List.range` sums with `Finset.sum` over `spanIdx K = Icc (-(K:ℤ)) (K + 1)`!
  have hpos_sum : ((List.range (K + 2)).map fun l =>
      if l * (l - 1) / 2 ≤ K then
        seriesScale (if l % 2 = 0 then (1 : R) else -1)
          (seriesMul (seriesPow (truncSeries K T) (l * (l - 1) / 2)) (seriesPow (truncSeries K U.val) l)) j
      else 0).sum =
      ∑ l ∈ Finset.range (K + 2),
        PowerSeries.coeff j.val
          (ECIdentity.Boxes.zp (-1 : R⟦X⟧ˣ) (l : ℤ) * T ^ ECIdentity.Duplication.degree (l : ℤ) *
            ECIdentity.Boxes.zp U (l : ℤ)) := by
    have hlm : ∀ (n : ℕ) (g : ℕ → R), ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
      intro n g
      induction n with
      | zero => simp
      | succ n ih => rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, Finset.sum_range_succ, ih]
    rw [hlm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hdeg_pos l]
    by_cases hle : l * (l - 1) / 2 ≤ K
    · rw [if_pos hle]
      have ht := congrFun (hterm_pos l hle) j
      simp only [truncSeries, map_smul, smul_eq_mul] at ht ⊢
      rw [ht]
      have hzp1 : ECIdentity.Boxes.zp (-1 : R⟦X⟧ˣ) (l : ℤ) = PowerSeries.C ((-1 : R) ^ l) := by
        simp [ECIdentity.Boxes.zp, zpow_natCast]
      have hzpU : ECIdentity.Boxes.zp U (l : ℤ) = U.val ^ l := by
        simp [ECIdentity.Boxes.zp, zpow_natCast]
      rw [hzp1, hzpU, mul_assoc, PowerSeries.coeff_C_mul]
    · rw [if_neg hle]
      have hgt : K < l * (l - 1) / 2 := by omega
      have hjK : j.val < K + 1 := j.isLt
      have hd : PowerSeries.X ^ (l * (l - 1) / 2) ∣ T ^ (l * (l - 1) / 2) :=
        pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hT) _
      obtain ⟨q, hq⟩ := hd
      rw [hq]
      have hmul : ECIdentity.Boxes.zp (-1 : R⟦X⟧ˣ) (l : ℤ) * (PowerSeries.X ^ (l * (l - 1) / 2) * q) *
          ECIdentity.Boxes.zp U (l : ℤ) =
          PowerSeries.X ^ (l * (l - 1) / 2) * (ECIdentity.Boxes.zp (-1 : R⟦X⟧ˣ) (l : ℤ) * q * ECIdentity.Boxes.zp U (l : ℤ)) := by ring
      rw [hmul, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  have hneg_sum : ((List.range (K + 1)).map fun j' =>
      if (j' + 1) * (j' + 1 + 1) / 2 ≤ K then
        seriesScale (if (j' + 1) % 2 = 0 then (1 : R) else -1)
          (seriesMul (seriesPow (truncSeries K T) ((j' + 1) * (j' + 1 + 1) / 2))
            (seriesPow (truncSeries K U⁻¹.val) (j' + 1))) j
      else 0).sum =
      ∑ j' ∈ Finset.range (K + 1),
        PowerSeries.coeff j.val
          (ECIdentity.Boxes.zp (-1 : R⟦X⟧ˣ) (-((j' + 1 : ℕ) : ℤ)) *
            T ^ ECIdentity.Duplication.degree (-((j' + 1 : ℕ) : ℤ)) *
            ECIdentity.Boxes.zp U (-((j' + 1 : ℕ) : ℤ))) := by
    have hlm : ∀ (n : ℕ) (g : ℕ → R), ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
      intro n g
      induction n with
      | zero => simp
      | succ n ih => rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, Finset.sum_range_succ, ih]
    rw [hlm]
    refine Finset.sum_congr rfl fun j' _ => ?_
    set k := j' + 1
    rw [hdeg_neg k]
    by_cases hle : k * (k + 1) / 2 ≤ K
    · rw [if_pos hle]
      have ht := congrFun (hterm_neg k hle) j
      simp only [truncSeries, map_smul, smul_eq_mul] at ht ⊢
      rw [ht]
      have hzp1 : ECIdentity.Boxes.zp (-1 : R⟦X⟧ˣ) (-(k : ℤ)) = PowerSeries.C ((-1 : R) ^ k) := by
        simp [ECIdentity.Boxes.zp, _root_.zpow_neg, zpow_natCast]
      have hzpU : ECIdentity.Boxes.zp U (-(k : ℤ)) = U⁻¹.val ^ k := by
        simp [ECIdentity.Boxes.zp, _root_.zpow_neg, zpow_natCast]
      rw [hzp1, hzpU, mul_assoc, PowerSeries.coeff_C_mul]
    · rw [if_neg hle]
      have hgt : K < k * (k + 1) / 2 := by omega
      have hjK : j.val < K + 1 := j.isLt
      have hd : PowerSeries.X ^ (k * (k + 1) / 2) ∣ T ^ (k * (k + 1) / 2) :=
        pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hT) _
      obtain ⟨q, hq⟩ := hd
      rw [hq]
      have hmul : ECIdentity.Boxes.zp (-1 : R⟦X⟧ˣ) (-(k : ℤ)) * (PowerSeries.X ^ (k * (k + 1) / 2) * q) *
          ECIdentity.Boxes.zp U (-(k : ℤ)) =
          PowerSeries.X ^ (k * (k + 1) / 2) * (ECIdentity.Boxes.zp (-1 : R⟦X⟧ˣ) (-(k : ℤ)) * q * ECIdentity.Boxes.zp U (-(k : ℤ))) := by ring
      rw [hmul, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  rw [hpos_sum, hneg_sum]
  -- Partition `spanIdx K = Icc (-(K:ℤ) - 1) (K + 1)` (Wait: check definition of `spanIdx K`!)
  -- In `ECIdentity.Boxes`: `spanIdx K = Icc (-(K:ℤ)) (K + 1)` or `Icc (-(K+1:ℤ)) (K+1)`!
  -- Any `l ∈ spanIdx K` with `l < -(K + 1)` or `l > K + 1` has `degree l > K`, so its coeff `j` is `0`!
  -- Actually `Finset.Icc (-(K + 1 : ℤ)) (K + 1)` has `l ∈ [0, K+1]` (range (K+2)) and `l ∈ [-(K+1), -1]` (range (K+1))!
  let F : ℤ → R := fun l =>
    PowerSeries.coeff j.val (ECIdentity.Boxes.zp (-1 : R⟦X⟧ˣ) l *
      T ^ ECIdentity.Duplication.degree l * ECIdentity.Boxes.zp U l)
  change (∑ l ∈ Finset.range (K + 2), F (l : ℤ)) +
      (∑ j' ∈ Finset.range (K + 1), F (-((j' + 1 : ℕ) : ℤ))) =
    ∑ l ∈ ECIdentity.Boxes.spanIdx K, F l
  have hF0 : ∀ l : ℤ, K < ECIdentity.Duplication.degree l → F l = 0 := fun l hl => by
    dsimp only [F]
    have hjK : j.val < K + 1 := j.isLt
    have hd : PowerSeries.X ^ ECIdentity.Duplication.degree l ∣ T ^ ECIdentity.Duplication.degree l :=
      pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hT) _
    obtain ⟨q, hq⟩ := hd
    rw [hq, show ECIdentity.Boxes.zp (-1 : R⟦X⟧ˣ) l * (PowerSeries.X ^ ECIdentity.Duplication.degree l * q) *
        ECIdentity.Boxes.zp U l = PowerSeries.X ^ ECIdentity.Duplication.degree l *
        (ECIdentity.Boxes.zp (-1 : R⟦X⟧ˣ) l * q * ECIdentity.Boxes.zp U l) by ring,
      PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  -- Show `∑_{l ∈ spanIdx K} F l = ∑_{l ∈ Icc (-(K+1)) (K+1)} F l`
  have hspan_eq : (∑ l ∈ ECIdentity.Boxes.spanIdx K, F l) =
      ∑ l ∈ Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ), F l := by
    have hsub : ECIdentity.Boxes.spanIdx K ⊆ Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ) := by
      intro l hl
      unfold ECIdentity.Boxes.spanIdx at hl
      rw [Finset.mem_Icc] at hl ⊢
      omega
    rw [Finset.sum_subset hsub]
    intro l hl hnot
    apply hF0
    unfold ECIdentity.Boxes.spanIdx at hnot
    rw [Finset.mem_Icc] at hl hnot
    unfold ECIdentity.Duplication.degree
    have hprod_z : 2 * ((K + 1 : ℕ) : ℤ) ≤ l * (l - 1) := by
      have hcases : l ≤ -((K + 1 : ℕ) : ℤ) ∨ ((K + 2 : ℕ) : ℤ) ≤ l := by omega
      push_cast at hcases ⊢
      rcases hcases with h1 | h2 <;> nlinarith
    have hprod : 2 * (K + 1) ≤ (l * (l - 1)).toNat := by omega
    omega
  rw [hspan_eq]
  -- Partition `Icc (-(K+1)) (K+1)` into `Icc 0 (K+1)` and `Icc (-(K+1)) (-1)`!
  have hpart : Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ) =
      Finset.Icc (0 : ℤ) ((K + 1 : ℕ) : ℤ) ∪ Finset.Icc (-((K + 1 : ℕ) : ℤ)) (-1 : ℤ) := by
    ext l; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc (0 : ℤ) ((K + 1 : ℕ) : ℤ)) (Finset.Icc (-((K + 1 : ℕ) : ℤ)) (-1 : ℤ)) := by
    rw [Finset.disjoint_left]; intro l h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hpart, Finset.sum_union hdisj]
  congr 1
  · refine Finset.sum_bij (fun (l : ℕ) _ => (l : ℤ))
      (fun l hl => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hl; omega⟩)
      (fun _ _ _ _ h => Int.ofNat.inj h)
      (fun l hl => ⟨l.toNat, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hl; omega),
        by have := Finset.mem_Icc.mp hl; omega⟩)
      (fun _ _ => rfl)
  · refine Finset.sum_bij (fun (j' : ℕ) _ => -((j' + 1 : ℕ) : ℤ))
      (fun j' hj' => Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hj'; omega, by omega⟩)
      (fun _ _ _ _ h => by omega)
      (fun l hl => ⟨(-l - 1).toNat, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hl; omega),
        by have := Finset.mem_Icc.mp hl; omega⟩)
      (fun _ _ => rfl)

/-- Quadratic Hensel lift for `Y² + L * Y = N` modulo `X^(K+1)`, matching `ECIdentity.SplitFibre.rootCoeff`. -/
def quadHenselAux {K : ℕ} (L N : TruncSeries R K) (r0 u0 : R) : ℕ → TruncSeries R K
  | 0 => seriesConst r0
  | n + 1 =>
    let prev := quadHenselAux L N r0 u0 n
    -- Residual `R = prev² + L * prev - N` at degree `n + 1`:
    let res := seriesSub (seriesAdd (seriesMul prev prev) (seriesMul L prev)) N
    let corr := -u0 * (if h : n + 1 < K + 1 then res ⟨n + 1, h⟩ else 0)
    seriesUpdateAdd prev (n + 1) corr

def quadHensel {K : ℕ} (L N : TruncSeries R K) (r0 u0 : R) : TruncSeries R K :=
  quadHenselAux L N r0 u0 K

/-- `quadHensel` agrees identically with ANY solution `Y : R⟦X⟧` of `Y² + L * Y = N`
with `constantCoeff Y = r0` and `(2 * r0 + constantCoeff L) * u0 = 1`! -/
theorem quadHensel_eq {K : ℕ} {L N Y : R⟦X⟧} {r0 u0 : R}
    (hY0 : PowerSeries.constantCoeff Y = r0)
    (heq : Y ^ 2 + L * Y = N)
    (hu0 : (2 * r0 + PowerSeries.constantCoeff L) * u0 = 1) :
    quadHensel (truncSeries K L) (truncSeries K N) r0 u0 = truncSeries K Y := by
  have haux : ∀ n ≤ K, ∀ j : Fin (K + 1), j.val ≤ n →
      quadHenselAux (truncSeries K L) (truncSeries K N) r0 u0 n j = truncSeries K Y j := by
    intro n hn
    induction n with
    | zero =>
      intro j hj
      have hj0 : j = ⟨0, Nat.succ_pos K⟩ := Fin.ext (Nat.eq_zero_of_le_zero hj)
      subst hj0
      simp [quadHenselAux, seriesConst, truncSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply, hY0]
    | succ n ih =>
      intro j hj
      set prev := quadHenselAux (truncSeries K L) (truncSeries K N) r0 u0 n
      have hprev : ∀ i : Fin (K + 1), i.val ≤ n → prev i = truncSeries K Y i := ih (by omega)
      unfold quadHenselAux
      dsimp only [seriesUpdateAdd]
      by_cases hjn : j.val = n + 1
      · rw [if_pos hjn]
        have hlt : n + 1 < K + 1 := by omega
        have hj_eq : j = ⟨n + 1, hlt⟩ := Fin.ext hjn
        rw [dif_pos hlt, ← hj_eq]
        -- Compute `coeff (n+1) (Y^2 + L*Y) - coeff (n+1) (prev^2 + L*prev)`!
        have hprev_eq_0 : prev j = 0 := by
          have hzero : ∀ m, ∀ i : Fin (K + 1), m < i.val →
              quadHenselAux (truncSeries K L) (truncSeries K N) r0 u0 m i = 0 := by
            intro m
            induction m with
            | zero => intro i hi; simp [quadHenselAux, seriesConst, show i.val ≠ 0 by omega]
            | succ m ihm =>
              intro i hi
              unfold quadHenselAux
              dsimp only [seriesUpdateAdd]
              rw [if_neg (by omega)]
              exact ihm i (by omega)
          exact hzero n j (by omega)
        have hres_eq : (seriesSub (seriesAdd (seriesMul prev prev) (seriesMul (truncSeries K L) prev))
            (truncSeries K N)) j = -(2 * r0 + PowerSeries.constantCoeff L) * PowerSeries.coeff (n + 1) Y := by
          have hNj : truncSeries K N j = PowerSeries.coeff (n + 1) (Y ^ 2 + L * Y) := by
            rw [heq, truncSeries, hjn]
          have hmul_Y : PowerSeries.coeff (n + 1) (Y ^ 2 + L * Y) =
              (2 * r0 + PowerSeries.constantCoeff L) * PowerSeries.coeff (n + 1) Y +
              ((∑ a ∈ Finset.Ico 1 (n + 1), PowerSeries.coeff a Y * PowerSeries.coeff (n + 1 - a) Y) +
               (∑ a ∈ Finset.Ico 1 (n + 2), PowerSeries.coeff a L * PowerSeries.coeff (n + 1 - a) Y)) := by
            rw [map_add, sq, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
              Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a Y * PowerSeries.coeff b Y),
              Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a L * PowerSeries.coeff b Y),
              Finset.sum_range_succ, Finset.sum_range_succ']
            have hL0 : PowerSeries.coeff 0 L = PowerSeries.constantCoeff L := PowerSeries.coeff_zero_eq_constantCoeff_apply L
            have hY0' : PowerSeries.coeff 0 Y = r0 := (PowerSeries.coeff_zero_eq_constantCoeff_apply Y).trans hY0
            have hsplit1 : (∑ a ∈ Finset.range n, PowerSeries.coeff (a + 1) Y * PowerSeries.coeff (n + 1 - (a + 1)) Y) =
                ∑ a ∈ Finset.Ico 1 (n + 1), PowerSeries.coeff a Y * PowerSeries.coeff (n + 1 - a) Y := by
              refine Finset.sum_bij (fun a _ => a + 1)
                (fun a ha => Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp ha; omega⟩)
                (fun _ _ _ _ h => by omega)
                (fun a ha => ⟨a - 1, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp ha; omega),
                  by have := Finset.mem_Ico.mp ha; omega⟩)
                (fun _ _ => rfl)
            rw [Finset.sum_range_succ']
            have hsplit2 : (∑ a ∈ Finset.range (n + 1), PowerSeries.coeff (a + 1) L * PowerSeries.coeff (n + 1 - (a + 1)) Y) =
                ∑ a ∈ Finset.Ico 1 (n + 2), PowerSeries.coeff a L * PowerSeries.coeff (n + 1 - a) Y := by
              refine Finset.sum_bij (fun a _ => a + 1)
                (fun a ha => Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp ha; omega⟩)
                (fun _ _ _ _ h => by omega)
                (fun a ha => ⟨a - 1, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp ha; omega),
                  by have := Finset.mem_Ico.mp ha; omega⟩)
                (fun _ _ => rfl)
            rw [hsplit1, hsplit2, Nat.sub_self, Nat.sub_zero, hL0, hY0']
            ring
          have hmul_prev : (seriesAdd (seriesMul prev prev) (seriesMul (truncSeries K L) prev)) j =
              (∑ a ∈ Finset.Ico 1 (n + 1), PowerSeries.coeff a Y * PowerSeries.coeff (n + 1 - a) Y) +
              (∑ a ∈ Finset.Ico 1 (n + 2), PowerSeries.coeff a L * PowerSeries.coeff (n + 1 - a) Y) := by
            simp only [seriesAdd, seriesMul, hjn]
            congr 1
            · rw [Finset.sum_range_succ, Finset.sum_range_succ']
              have h0p : prev ⟨n + 1, hlt⟩ = 0 := by rwa [← hj_eq]
              simp only [Nat.sub_self, Nat.sub_zero]
              rw [coeffOrZero_of_lt _ hlt, h0p, mul_zero, zero_mul, add_zero, add_zero]
              refine Finset.sum_bij (fun a _ => a + 1)
                (fun a ha => Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp ha; omega⟩)
                (fun _ _ _ _ h => by omega)
                (fun a ha => ⟨a - 1, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp ha; omega),
                  by have := Finset.mem_Ico.mp ha; omega⟩)
                (fun a ha => by
                  have ha' := Finset.mem_range.mp ha
                  rw [coeffOrZero_of_lt _ (by omega), coeffOrZero_of_lt _ (by omega),
                    hprev ⟨a + 1, by omega⟩ (by show a + 1 ≤ n; omega),
                    hprev ⟨n + 1 - (a + 1), by omega⟩ (by show n + 1 - (a + 1) ≤ n; omega)]
                  rfl)
            · rw [Finset.sum_range_succ']
              have h0p : prev ⟨n + 1, hlt⟩ = 0 := by rwa [← hj_eq]
              simp only [Nat.sub_zero]
              rw [coeffOrZero_of_lt _ hlt, h0p, mul_zero, add_zero]
              refine Finset.sum_bij (fun a _ => a + 1)
                (fun a ha => Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp ha; omega⟩)
                (fun _ _ _ _ h => by omega)
                (fun a ha => ⟨a - 1, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp ha; omega),
                  by have := Finset.mem_Ico.mp ha; omega⟩)
                (fun a ha => by
                  have ha' := Finset.mem_range.mp ha
                  rw [coeffOrZero_of_lt _ (by omega), coeffOrZero_of_lt _ (by omega),
                    hprev ⟨n + 1 - (a + 1), by omega⟩ (by show n + 1 - (a + 1) ≤ n; omega)]
                  rfl)
          simp only [seriesSub, hNj, hmul_Y, hmul_prev]
          ring
        change prev j + -u0 * (seriesSub (seriesAdd (seriesMul prev prev) (seriesMul (truncSeries K L) prev))
            (truncSeries K N)) j = truncSeries K Y j
        rw [hprev_eq_0, hres_eq, zero_add, truncSeries, hjn]
        calc -u0 * (-(2 * r0 + PowerSeries.constantCoeff L) * PowerSeries.coeff (n + 1) Y)
            = ((2 * r0 + PowerSeries.constantCoeff L) * u0) * PowerSeries.coeff (n + 1) Y := by ring
          _ = PowerSeries.coeff (n + 1) Y := by rw [hu0, one_mul]
      · rw [if_neg hjn]
        exact hprev j (by omega)
  funext j
  exact haux K le_rfl j (Nat.lt_succ_iff.mp j.isLt)

end PureSeries

end Sqrt12.ChartSeedLinear

#print axioms Sqrt12.ChartSeedLinear.dtPolyP_ne_zero
#print axioms Sqrt12.ChartSeedLinear.sphereSeedsLinear_ok
#print axioms Sqrt12.ChartSeedLinear.sphereSeedsLinear_P
#print axioms Sqrt12.ChartSeedLinear.chart_t_coeff_one_ne_zero
#print axioms Sqrt12.ChartSeedLinear.seriesComp_seriesRev
#print axioms Sqrt12.ChartSeedLinear.seriesRev_seriesComp
#print axioms Sqrt12.ChartSeedLinear.thetaTrunc_eq
#print axioms Sqrt12.ChartSeedLinear.quadHensel_eq
