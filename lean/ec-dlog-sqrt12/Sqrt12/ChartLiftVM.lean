import Sqrt12.OuterArrayVM
import Sqrt12.ChartSeedLinear
import ECSolve.Chart
import Mathlib.Tactic

/-!
# Space-Bounded Chart Lift, Theta Series, Series Reversion, and Quadratic Hensel VM (`ChartLiftVM`)

Implements four core outer-stage `ArrayScanVM` routines with `ValidPres`, `Realizes`,
ring-homomorphism commutation (`mapTruncSeries`), and exact algebraic agreement:

1. **`thetaTruncFn`** (`Realizes ... 3`):
   Computes the truncated multiplicative theta series `Θ(t, U)` mod `X^(K+1)` via the
   incremental identity `1 - U + ∑_{k=1}^K (-1)^k t^{k(k+1)/2} (U^{-k} - U^{k+1})`,
   agreeing identically with `ChartSeedLinear.thetaTrunc` and `ECIdentity.TateAddition.thetaSeries`.

2. **`seriesRevFn`** (`Realizes ... 4`):
   Computes the truncated compositional inverse `S(t)` of `t(S)` mod `t^(K+1)`
   agreeing identically with `ChartSeedLinear.seriesRev` (`seriesComp t S = X`, `seriesComp S t = X`).

3. **`quadHenselFn`** (`Realizes ... 3`):
   Computes the quadratic Hensel lift `Y(S)` solving `Y² + L * Y = N` mod `S^(K+1)`
   agreeing identically with `ChartSeedLinear.quadHensel` and `ChartSeedLinear.quadHensel_eq`.

4. **`chartLiftFn`** (`Realizes ... 4`):
   Computes the 3-variable formal chart lift `(U(S), g(S), t(S))` mod `S^(K+1)` from
   `(b₀, b₁, b₂)` and seed `(u, u⁻¹, det(jac u)⁻¹)` using `thetaTruncFn` and an exact
   `BinaryPT.P` 3×3 adjugate Jacobian solver `chartJacSolveCtrlFn`, agreeing identically
   with `ECSolve.Chart.parameters` modulo `S^(K+1)` over any field `K` and commuting with
   every ring homomorphism `φ : R →+* S` (in particular `PadicLift.reduce`).
-/

namespace Sqrt12.ChartLiftVM

open scoped PowerSeries Matrix
open ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT ECSolve.TraceCRT.BinaryPT.StackVM
open Sqrt12.TwoZoneTape Sqrt12.TwoZoneDSL Sqrt12.PTKit Sqrt12.PadicLift Sqrt12.SeriesOps
open Sqrt12.ArrayScanVM Sqrt12.OuterArrayVM Sqrt12.ChartSeedLinear

private lemma rSeq {F₁ F₂ : Ctrl × List Row → Ctrl × List Row} {d₁ d₂ d : ℕ}
    (h₂ : Realizes F₂ d₂) (h₁ : Realizes F₁ d₁) (hp₁ : ValidPres F₁)
    (hd₁ : d₁ ≤ d := by omega) (hd₂ : d₂ ≤ d := by omega) : Realizes (F₂ ∘ F₁) d :=
  (h₁.seq hp₁ h₂).mono_deg (max_le hd₁ hd₂)

/-! ## Section 1: Pure `TruncSeries` Routines, Ring-Hom Commutation, and Exact Agreement -/

section PureAlg

/-- Coefficientwise image of a `TruncSeries R K` under a ring homomorphism `φ : R →+* S`. -/
def mapTruncSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {K : ℕ}
    (a : TruncSeries R K) : TruncSeries S K :=
  fun j => φ (a j)

section MapHelpers

variable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {K : ℕ}

lemma mapTruncSeries_zero : mapTruncSeries φ (seriesZero (R := R) (K := K)) = seriesZero := by
  funext j; simp [mapTruncSeries, seriesZero]

lemma mapTruncSeries_one : mapTruncSeries φ (seriesOne (R := R) (K := K)) = seriesOne := by
  funext j; simp [mapTruncSeries, seriesOne, seriesConst]

lemma mapTruncSeries_const (c : R) :
    mapTruncSeries φ (seriesConst (K := K) c) = seriesConst (φ c) := by
  funext j; simp only [mapTruncSeries, seriesConst]; split_ifs <;> simp

lemma mapTruncSeries_add (a b : TruncSeries R K) :
    mapTruncSeries φ (seriesAdd a b) = seriesAdd (mapTruncSeries φ a) (mapTruncSeries φ b) := by
  funext j; simp [mapTruncSeries, seriesAdd]

lemma mapTruncSeries_sub (a b : TruncSeries R K) :
    mapTruncSeries φ (seriesSub a b) = seriesSub (mapTruncSeries φ a) (mapTruncSeries φ b) := by
  funext j; simp [mapTruncSeries, seriesSub]

lemma mapTruncSeries_scale (c : R) (a : TruncSeries R K) :
    mapTruncSeries φ (seriesScale c a) = seriesScale (φ c) (mapTruncSeries φ a) := by
  funext j; simp [mapTruncSeries, seriesScale]

lemma mapTruncSeries_coeffOrZero (a : TruncSeries R K) (i : ℕ) :
    φ (coeffOrZero a i) = coeffOrZero (mapTruncSeries φ a) i := by
  unfold coeffOrZero; split_ifs <;> simp [mapTruncSeries]

lemma mapTruncSeries_mul (a b : TruncSeries R K) :
    mapTruncSeries φ (seriesMul a b) = seriesMul (mapTruncSeries φ a) (mapTruncSeries φ b) := by
  funext j
  simp only [mapTruncSeries, seriesMul, map_sum, map_mul, mapTruncSeries_coeffOrZero]

lemma mapTruncSeries_updateAdd (a : TruncSeries R K) (m : ℕ) (c : R) :
    mapTruncSeries φ (seriesUpdateAdd a m c) =
      seriesUpdateAdd (mapTruncSeries φ a) m (φ c) := by
  funext j
  simp only [mapTruncSeries, seriesUpdateAdd]
  split_ifs <;> simp

lemma mapTruncSeries_inv (a : TruncSeries R K) (inv0 : R) :
    mapTruncSeries φ (seriesInv a inv0) = seriesInv (mapTruncSeries φ a) (φ inv0) := by
  have haux : ∀ k : ℕ,
      φ (seriesInvCoeff a inv0 k) = seriesInvCoeff (mapTruncSeries φ a) (φ inv0) k := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      cases k with
      | zero => simp [seriesInvCoeff]
      | succ k =>
        simp only [seriesInvCoeff]
        split_ifs
        · simp only [map_mul, map_neg, map_sum]
          congr 2
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' := Finset.mem_range.mp hj
          rw [mapTruncSeries_coeffOrZero, ih (k - j) (by omega)]
        · exact map_zero φ
  funext j; exact haux j.val

lemma mapTruncSeries_comp (f g : TruncSeries R K) :
    mapTruncSeries φ (seriesComp f g) = seriesComp (mapTruncSeries φ f) (mapTruncSeries φ g) := by
  have haux : ∀ (rem : ℕ) (h : rem ≤ K) (acc : TruncSeries R K),
      mapTruncSeries φ (seriesCompLoop f g rem h acc).val =
        (seriesCompLoop (mapTruncSeries φ f) (mapTruncSeries φ g) rem h (mapTruncSeries φ acc)).val := by
    intro rem
    induction rem with
    | zero => intro _ _; rfl
    | succ rem ih =>
      intro h acc
      simp only [seriesCompLoop, ih (Nat.le_of_succ_le h)]
      congr 2
      funext j
      simp only [seriesAddConstCosted, seriesMulCosted_val, mapTruncSeries, seriesAddConst]
      have hm := congrFun (mapTruncSeries_mul φ acc g) j
      simp only [mapTruncSeries] at hm
      split_ifs <;> simp [hm]
  exact haux K le_rfl (seriesConst (f ⟨K, Nat.lt_succ_self K⟩)) |>.trans (by
    simp only [seriesComp, seriesCompCosted, mapTruncSeries_const, mapTruncSeries])

lemma mapTruncSeries_quadHensel (L N : TruncSeries R K) (r0 u0 : R) :
    mapTruncSeries φ (quadHensel L N r0 u0) =
      quadHensel (mapTruncSeries φ L) (mapTruncSeries φ N) (φ r0) (φ u0) := by
  have haux : ∀ n : ℕ,
      mapTruncSeries φ (quadHenselAux L N r0 u0 n) =
        quadHenselAux (mapTruncSeries φ L) (mapTruncSeries φ N) (φ r0) (φ u0) n := by
    intro n
    induction n with
    | zero => exact mapTruncSeries_const φ r0
    | succ n ih =>
      simp only [quadHenselAux, mapTruncSeries_updateAdd, ih]
      congr 1
      rw [map_mul, map_neg]
      congr 1
      split_ifs with h
      · have h1 := congrFun (mapTruncSeries_sub φ
          (seriesAdd (seriesMul (quadHenselAux L N r0 u0 n) (quadHenselAux L N r0 u0 n))
            (seriesMul L (quadHenselAux L N r0 u0 n))) N) ⟨n + 1, h⟩
        rw [mapTruncSeries_add, mapTruncSeries_mul, mapTruncSeries_mul, ih] at h1
        exact h1
      · exact map_zero φ
  exact haux K

lemma mapTruncSeries_seriesRev (t : TruncSeries R K) (c1Inv : R) :
    mapTruncSeries φ (seriesRev t c1Inv) =
      seriesRev (mapTruncSeries φ t) (φ c1Inv) := by
  have haux : ∀ n : ℕ,
      mapTruncSeries φ (seriesRevAux t c1Inv n) =
        seriesRevAux (mapTruncSeries φ t) (φ c1Inv) n := by
    intro n
    induction n with
    | zero =>
      simp only [seriesRevAux]; exact mapTruncSeries_zero φ
    | succ n ih =>
      cases n with
      | zero =>
        funext j; simp only [Nat.zero_add, seriesRevAux, mapTruncSeries]; split_ifs <;> simp
      | succ n =>
        simp only [seriesRevAux, mapTruncSeries_updateAdd, ih]
        congr 1
        rw [map_mul, map_neg]
        congr 1
        split_ifs with h
        · have h1 := congrFun (mapTruncSeries_comp φ t (seriesRevAux t c1Inv (n + 1))) ⟨n + 2, h⟩
          rw [ih] at h1
          exact h1
        · exact map_zero φ
  exact haux K

end MapHelpers

/-! ### 1.1 Incremental `thetaTruncFast` -/

section ThetaFast

variable {R : Type*} [CommRing R]

/-- State of incremental theta accumulation: `(acc, tk, tTri, uPow, uInvPow, sgn)`. -/
abbrev ThetaState (R : Type*) (K : ℕ) :=
  TruncSeries R K × TruncSeries R K × TruncSeries R K ×
  TruncSeries R K × TruncSeries R K × R

/-- One incremental step (`k ↦ k + 1`) of `thetaTruncFast`. -/
def thetaTruncFastStep {K : ℕ} (t U Uinv : TruncSeries R K) (st : ThetaState R K) :
    ThetaState R K :=
  let (acc, tk, tTri, uPow, uInvPow, sgn) := st
  let tk' := seriesMul tk t
  let tTri' := seriesMul tTri tk'
  let uPow' := seriesMul uPow U
  let uInvPow' := seriesMul uInvPow Uinv
  let sgn' := -sgn
  let acc' := seriesAdd acc (seriesScale sgn' (seriesMul tTri' (seriesSub uInvPow' uPow')))
  (acc', tk', tTri', uPow', uInvPow', sgn')

/-- Initial state before loop (`l = 0, 1` already included: `1 - U`). -/
def thetaTruncFastInit {K : ℕ} (U : TruncSeries R K) : ThetaState R K :=
  (seriesSub seriesOne U, seriesOne, seriesOne, U, seriesOne, 1)

/-- Fast incremental truncated multiplicative theta series `Θ(t, U)` modulo `X^(K+1)`. -/
def thetaTruncFast {K : ℕ} (t U Uinv : TruncSeries R K) : TruncSeries R K :=
  ((thetaTruncFastStep t U Uinv)^[K] (thetaTruncFastInit U)).1

lemma mapTruncSeries_thetaTruncFast {S : Type*} [CommRing S] (φ : R →+* S) {K : ℕ}
    (t U Uinv : TruncSeries R K) :
    mapTruncSeries φ (thetaTruncFast t U Uinv) =
      thetaTruncFast (mapTruncSeries φ t) (mapTruncSeries φ U) (mapTruncSeries φ Uinv) := by
  let mapSt : ThetaState R K → ThetaState S K := fun st =>
    (mapTruncSeries φ st.1, mapTruncSeries φ st.2.1, mapTruncSeries φ st.2.2.1,
     mapTruncSeries φ st.2.2.2.1, mapTruncSeries φ st.2.2.2.2.1, φ st.2.2.2.2.2)
  have hcomm : ∀ n, mapSt ((thetaTruncFastStep t U Uinv)^[n] (thetaTruncFastInit U)) =
      (thetaTruncFastStep (mapTruncSeries φ t) (mapTruncSeries φ U) (mapTruncSeries φ Uinv))^[n]
        (thetaTruncFastInit (mapTruncSeries φ U)) := by
    intro n
    induction n with
    | zero =>
      simp [mapSt, thetaTruncFastInit, mapTruncSeries_sub, mapTruncSeries_one]
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      rcases ((thetaTruncFastStep t U Uinv)^[n] (thetaTruncFastInit U)) with
        ⟨acc, tk, tTri, uPow, uInvPow, sgn⟩
      simp [mapSt, thetaTruncFastStep, mapTruncSeries_add, mapTruncSeries_sub,
        mapTruncSeries_mul, mapTruncSeries_scale]
  exact congrArg Prod.fst (hcomm K)

/-- `thetaTruncFast` agrees identically with `truncSeries K (thetaSeries T U)`! -/
theorem thetaTruncFast_eq {K : ℕ} {T : R⟦X⟧} (hT : PowerSeries.constantCoeff T = 0)
    (U : R⟦X⟧ˣ) :
    thetaTruncFast (truncSeries K T) (truncSeries K U.val) (truncSeries K U⁻¹.val) =
      truncSeries K (ECIdentity.TateAddition.thetaSeries T U) := by
  set t := truncSeries K T
  set u := truncSeries K U.val
  set ui := truncSeries K U⁻¹.val
  have hinv : ∀ k : ℕ,
      let st := (thetaTruncFastStep t u ui)^[k] (thetaTruncFastInit u)
      st.2.1 = truncSeries K (T ^ k) ∧
      st.2.2.1 = truncSeries K (T ^ (k * (k + 1) / 2)) ∧
      st.2.2.2.1 = truncSeries K (U.val ^ (k + 1)) ∧
      st.2.2.2.2.1 = truncSeries K (U⁻¹.val ^ k) ∧
      st.2.2.2.2.2 = (-1 : R) ^ k ∧
      st.1 = truncSeries K ((1 - U.val) +
        ∑ j ∈ Finset.range k,
          PowerSeries.C ((-1 : R) ^ (j + 1)) * T ^ ((j + 1) * (j + 2) / 2) *
            (U⁻¹.val ^ (j + 1) - U.val ^ (j + 2))) := by
    intro k
    induction k with
    | zero =>
      dsimp only [Function.iterate_zero_apply, thetaTruncFastInit]
      refine ⟨?_, ?_, ?_, ?_, by simp, ?_⟩
      · funext j; simp [seriesOne, seriesConst, truncSeries, PowerSeries.coeff_one]
      · funext j; simp [seriesOne, seriesConst, truncSeries, PowerSeries.coeff_one]
      · simp [u]
      · funext j; simp [seriesOne, seriesConst, truncSeries, PowerSeries.coeff_one]
      · funext j
        simp [Finset.range_zero, Finset.sum_empty, add_zero, seriesSub, seriesOne, seriesConst,
          truncSeries, map_sub, PowerSeries.coeff_one, u]
    | succ k ih =>
      obtain ⟨htk, htri, hup, huip, hsgn, hacc⟩ := ih
      rw [Function.iterate_succ_apply']
      rcases hst : (thetaTruncFastStep t u ui)^[k] (thetaTruncFastInit u) with
        ⟨acc, tk, tTri, uPow, uInvPow, sgn⟩
      rw [hst] at htk htri hup huip hsgn hacc
      dsimp only at htk htri hup huip hsgn hacc
      dsimp only [thetaTruncFastStep]
      have htk' : seriesMul tk t = truncSeries K (T ^ (k + 1)) := by
        rw [htk, seriesMul_agrees, pow_succ]
      have htri_nat : k * (k + 1) / 2 + (k + 1) = (k + 1) * (k + 2) / 2 := by
        have h2 : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
        obtain ⟨m, hm⟩ := h2
        have h3 : (k + 1) * (k + 2) = 2 * (m + (k + 1)) := by linarith
        omega
      have htri' : seriesMul tTri (seriesMul tk t) = truncSeries K (T ^ ((k + 1) * (k + 2) / 2)) := by
        rw [htri, htk', seriesMul_agrees, ← pow_add, htri_nat]
      have hup' : seriesMul uPow u = truncSeries K (U.val ^ (k + 2)) := by
        rw [hup, seriesMul_agrees, ← pow_succ]
      have huip' : seriesMul uInvPow ui = truncSeries K (U⁻¹.val ^ (k + 1)) := by
        rw [huip, seriesMul_agrees, ← pow_succ]
      have hsgn' : -sgn = (-1 : R) ^ (k + 1) := by
        rw [hsgn, pow_succ]; ring
      refine ⟨htk', htri', hup', huip', hsgn', ?_⟩
      rw [hacc, htri', hup', huip', hsgn', Finset.sum_range_succ, ← add_assoc]
      funext j
      simp only [seriesAdd, seriesScale, truncSeries, map_add, map_sub]
      have hmul_sub : seriesMul (truncSeries K (T ^ ((k + 1) * (k + 2) / 2)))
            (seriesSub (truncSeries K (U⁻¹.val ^ (k + 1))) (truncSeries K (U.val ^ (k + 2)))) =
          truncSeries K (T ^ ((k + 1) * (k + 2) / 2) * (U⁻¹.val ^ (k + 1) - U.val ^ (k + 2))) := by
        have hsub : seriesSub (truncSeries K (U⁻¹.val ^ (k + 1))) (truncSeries K (U.val ^ (k + 2))) =
            truncSeries K (U⁻¹.val ^ (k + 1) - U.val ^ (k + 2)) := by
          funext i; simp [seriesSub, truncSeries]
        rw [hsub, seriesMul_agrees]
      rw [hmul_sub]
      simp only [truncSeries, mul_assoc, PowerSeries.coeff_C_mul]
  -- Now compare `(hinv K).2.2.2.2.2` with `thetaTrunc_eq hT U`!
  rw [← thetaTrunc_eq hT U]
  unfold thetaTruncFast
  rw [(hinv K).2.2.2.2.2]
  -- Evaluate `thetaTrunc t u ui` at every `j : Fin (K + 1)`:
  funext j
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
  have hlm : ∀ (n : ℕ) (g : ℕ → R), ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
    intro n g
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, Finset.sum_range_succ, ih]
  unfold thetaTrunc
  dsimp only
  rw [hfold1, hfold1, hlm, hlm]
  simp only [seriesZero, zero_add]
  have hsgn_eq : ∀ n : ℕ, (if n % 2 = 0 then (1 : R) else -1) = (-1 : R) ^ n := fun n => by
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · simp [pow_mul]
    · simp [pow_add, pow_mul]
  have hzero_gt : ∀ (m : ℕ) (P : R⟦X⟧), K < m → PowerSeries.coeff j.val (T ^ m * P) = 0 := by
    intro m P hm
    have hd : PowerSeries.X ^ m ∣ T ^ m := pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hT) m
    obtain ⟨q, hq⟩ := hd
    rw [hq, mul_assoc, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  have hpos_sum : (∑ l ∈ Finset.range (K + 2),
      if l * (l - 1) / 2 ≤ K then
        seriesScale (if l % 2 = 0 then (1 : R) else -1)
          (seriesMul (seriesPow t (l * (l - 1) / 2)) (seriesPow u l)) j
      else 0) =
      PowerSeries.coeff j.val (1 - U.val) +
      ∑ i ∈ Finset.range K,
        PowerSeries.coeff j.val
          (PowerSeries.C ((-1 : R) ^ (i + 2)) * T ^ ((i + 1) * (i + 2) / 2) * U.val ^ (i + 2)) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have h0 : (if 0 * (0 - 1) / 2 ≤ K then
        seriesScale (if 0 % 2 = 0 then (1 : R) else -1)
          (seriesMul (seriesPow t (0 * (0 - 1) / 2)) (seriesPow u 0)) j
      else 0) = PowerSeries.coeff j.val (1 : R⟦X⟧) := by
      rw [show 0 * (0 - 1) / 2 = 0 from rfl, if_pos (Nat.zero_le K),
        seriesPow_agrees, seriesPow_agrees, seriesMul_agrees]
      simp [seriesScale, truncSeries]
    have h1 : (if 1 * (1 - 1) / 2 ≤ K then
        seriesScale (if 1 % 2 = 0 then (1 : R) else -1)
          (seriesMul (seriesPow t (1 * (1 - 1) / 2)) (seriesPow u 1)) j
      else 0) = -PowerSeries.coeff j.val U.val := by
      rw [show 1 * (1 - 1) / 2 = 0 from rfl, if_pos (Nat.zero_le K),
        seriesPow_agrees, seriesPow_agrees, seriesMul_agrees]
      simp [seriesScale, truncSeries]
    rw [h0, h1, map_sub]
    have hrest : (∑ i ∈ Finset.range K,
        if (i + 2) * (i + 2 - 1) / 2 ≤ K then
          seriesScale (if (i + 2) % 2 = 0 then (1 : R) else -1)
            (seriesMul (seriesPow t ((i + 2) * (i + 2 - 1) / 2)) (seriesPow u (i + 2))) j
        else 0) =
        ∑ i ∈ Finset.range K,
          PowerSeries.coeff j.val
            (PowerSeries.C ((-1 : R) ^ (i + 2)) * T ^ ((i + 1) * (i + 2) / 2) * U.val ^ (i + 2)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hdeg : (i + 2) * (i + 2 - 1) / 2 = (i + 1) * (i + 2) / 2 := by
        rw [show i + 2 - 1 = i + 1 by omega, mul_comm]
      rw [hdeg]
      by_cases hle : (i + 1) * (i + 2) / 2 ≤ K
      · rw [if_pos hle, seriesPow_agrees, seriesPow_agrees, seriesMul_agrees]
        simp only [seriesScale, truncSeries, hsgn_eq, mul_assoc, PowerSeries.coeff_C_mul]
      · rw [if_neg hle, mul_assoc, PowerSeries.coeff_C_mul, hzero_gt _ _ (by omega), mul_zero]
    rw [hrest]; ring
  have hneg_sum : (∑ i ∈ Finset.range (K + 1),
      if (i + 1) * (i + 1 + 1) / 2 ≤ K then
        seriesScale (if (i + 1) % 2 = 0 then (1 : R) else -1)
          (seriesMul (seriesPow t ((i + 1) * (i + 1 + 1) / 2)) (seriesPow ui (i + 1))) j
      else 0) =
      ∑ i ∈ Finset.range K,
        PowerSeries.coeff j.val
          (PowerSeries.C ((-1 : R) ^ (i + 1)) * T ^ ((i + 1) * (i + 2) / 2) * U⁻¹.val ^ (i + 1)) := by
    rw [Finset.sum_range_succ]
    have hlast : ¬ (K + 1) * (K + 1 + 1) / 2 ≤ K := by
      have : 2 * (K + 1) ≤ (K + 1) * (K + 1 + 1) := by nlinarith
      omega
    rw [if_neg hlast, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdeg : (i + 1) * (i + 1 + 1) / 2 = (i + 1) * (i + 2) / 2 := rfl
    rw [hdeg]
    by_cases hle : (i + 1) * (i + 2) / 2 ≤ K
    · rw [if_pos hle, seriesPow_agrees, seriesPow_agrees, seriesMul_agrees]
      simp only [seriesScale, truncSeries, hsgn_eq, mul_assoc, PowerSeries.coeff_C_mul]
    · rw [if_neg hle, mul_assoc, PowerSeries.coeff_C_mul, hzero_gt _ _ (by omega), mul_zero]
  rw [hpos_sum, hneg_sum]
  simp only [truncSeries, map_add, map_sum]
  rw [add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_add]
  congr 1
  rw [pow_succ ((-1 : R)) (i + 1), map_mul, map_neg, map_one]
  ring

end ThetaFast

/-! ### 1.2 Pure 3×3 Chart Jacobian Solver and `chartLift` -/

section ChartPure

variable {R : Type*} [CommRing R]

/-- Polynomial 3×3 Jacobian matrix `chartJac u uInv` matching `ECSolve.Chart.jac u`
over any commutative ring `R` (using `uInv` in place of `u⁻¹`). -/
def chartJac (u uInv : R) : Matrix (Fin 3) (Fin 3) R :=
  !![ u ^ 2 + 4 * u + 1, 3 * u * (u + 1) * (1 - u),
        (u + 1) * (u ^ 2 - 5 * u + 1) * (u ^ 2 + u + 1) * (u - 1) * uInv
    ; 3 * u ^ 2 * (u + 1) ^ 3, 8 * u ^ 3 * (1 - u) * (u ^ 2 + u + 1),
        (u - 1) * (u ^ 2 + u + 1) * (u ^ 6 - 9 * u ^ 4 - 8 * u ^ 3 - 9 * u ^ 2 + 1)
    ; 2 * u ^ 5 * (3 * u ^ 4 + 8 * u ^ 3 + 8 * u ^ 2 + 8 * u + 3),
        15 * u ^ 6 * (u + 1) * (u ^ 2 + 1) * (1 - u),
        u ^ 2 * (u + 1) * (u ^ 2 + 1) * (u ^ 2 + u + 1) * (u ^ 6 - u ^ 5 - 15 * u ^ 3 - u + 1) * (u - 1) ]

/-- Closed-form determinant of `chartJac u uInv` matching `ECSolve.Chart.jac_det`. -/
def chartJacDet (u : R) : R :=
  u ^ 5 * (u + 1) ^ 3 * (u ^ 2 + u + 1) * (1 - u) ^ 12

/-- Adjugate-based 3×3 linear solver `chartJacSolve u uInv detInv r0 r1 r2 =
`detInv • adjugate (chartJac u uInv) *ᵥ ![-r0, -r1, -r2]`. -/
def chartJacSolve (u uInv detInv r0 r1 r2 : R) : Fin 3 → R :=
  let M := chartJac u uInv
  let c00 := M 1 1 * M 2 2 - M 1 2 * M 2 1
  let c01 := -(M 0 1 * M 2 2 - M 0 2 * M 2 1)
  let c02 := M 0 1 * M 1 2 - M 0 2 * M 1 1
  let c10 := -(M 1 0 * M 2 2 - M 1 2 * M 2 0)
  let c11 := M 0 0 * M 2 2 - M 0 2 * M 2 0
  let c12 := -(M 0 0 * M 1 2 - M 0 2 * M 1 0)
  let c20 := M 1 0 * M 2 1 - M 1 1 * M 2 0
  let c21 := -(M 0 0 * M 2 1 - M 0 1 * M 2 0)
  let c22 := M 0 0 * M 1 1 - M 0 1 * M 1 0
  ![detInv * (c00 * (-r0) + c01 * (-r1) + c02 * (-r2)),
    detInv * (c10 * (-r0) + c11 * (-r1) + c12 * (-r2)),
    detInv * (c20 * (-r0) + c21 * (-r1) + c22 * (-r2))]

lemma chartJac_map {S : Type*} [CommRing S] (φ : R →+* S) (u uInv : R) (i j : Fin 3) :
    φ (chartJac u uInv i j) = chartJac (φ u) (φ uInv) i j := by
  fin_cases i <;> fin_cases j <;> simp [chartJac, map_ofNat]

lemma chartJacSolve_map {S : Type*} [CommRing S] (φ : R →+* S) (u uInv detInv r0 r1 r2 : R)
    (i : Fin 3) :
    φ (chartJacSolve u uInv detInv r0 r1 r2 i) =
      chartJacSolve (φ u) (φ uInv) (φ detInv) (φ r0) (φ r1) (φ r2) i := by
  fin_cases i <;> simp [chartJacSolve, chartJac_map]

lemma chartJac_eq_jac {K : Type*} [Field K] (u : K) :
    chartJac u u⁻¹ = ECSolve.Chart.jac u := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [chartJac, ECSolve.Chart.jac, div_eq_mul_inv]

lemma chartJac_mulVec_chartJacSolve {K : Type*} [Field K] {u : K} (hu : ECSolve.Chart.Seed u)
    (r0 r1 r2 : K) :
    ECSolve.Chart.jac u *ᵥ chartJacSolve u u⁻¹ (chartJacDet u)⁻¹ r0 r1 r2 = ![-r0, -r1, -r2] := by
  have hdet_eq : (ECSolve.Chart.jac u).det = chartJacDet u := ECSolve.Chart.jac_det hu.live
  have hdet_ne : chartJacDet u ≠ 0 := by
    unfold chartJacDet
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu.live)
      (pow_ne_zero _ hu.second)) hu.third) (pow_ne_zero _ hu.unit)
  have hM : chartJac u u⁻¹ = ECSolve.Chart.jac u := chartJac_eq_jac u
  set M := ECSolve.Chart.jac u
  have hdet_exp : M.det =
      M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
      M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
      M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0) := by
    rw [Matrix.det_fin_three]; ring
  have hmul : (chartJacDet u)⁻¹ * M.det = 1 := by rw [hdet_eq, inv_mul_cancel₀ hdet_ne]
  ext i
  rcases i with ⟨_ | _ | _ | i, hi⟩
  · change (M *ᵥ chartJacSolve u u⁻¹ (chartJacDet u)⁻¹ r0 r1 r2) 0 = ![-r0, -r1, -r2] 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, chartJacSolve, hM,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.isValue]
    calc _ = ((chartJacDet u)⁻¹ * M.det) * (-r0) := by rw [hdet_exp]; ring
      _ = -r0 := by rw [hmul, one_mul]
  · change (M *ᵥ chartJacSolve u u⁻¹ (chartJacDet u)⁻¹ r0 r1 r2) 1 = ![-r0, -r1, -r2] 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, chartJacSolve, hM,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.isValue]
    calc _ = ((chartJacDet u)⁻¹ * M.det) * (-r1) := by rw [hdet_exp]; ring
      _ = -r1 := by rw [hmul, one_mul]
  · change (M *ᵥ chartJacSolve u u⁻¹ (chartJacDet u)⁻¹ r0 r1 r2) 2 = ![-r0, -r1, -r2] 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, chartJacSolve, hM,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.isValue]
    calc _ = ((chartJacDet u)⁻¹ * M.det) * (-r2) := by rw [hdet_exp]; ring
      _ = -r2 := by rw [hmul, one_mul]
  · omega

lemma chartJacSolve_eq_choose {K : Type*} [Field K] {u : K} (hu : ECSolve.Chart.Seed u)
    (r0 r1 r2 : K) :
    chartJacSolve u u⁻¹ (chartJacDet u)⁻¹ r0 r1 r2 =
      Classical.choose (hu.surj ![-r0, -r1, -r2]) := by
  have hdet_ne : (ECSolve.Chart.jac u).det ≠ 0 := by
    rw [ECSolve.Chart.jac_det hu.live]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu.live)
      (pow_ne_zero _ hu.second)) hu.third) (pow_ne_zero _ hu.unit)
  have hinj : Function.Injective (ECSolve.Chart.jac u).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.isUnit_iff_isUnit_det _ |>.mpr (isUnit_iff_ne_zero.mpr hdet_ne))
  apply hinj
  rw [chartJac_mulVec_chartJacSolve hu, Classical.choose_spec (hu.surj ![-r0, -r1, -r2])]

/-- One degree-`m` step of the pure truncated 3×3 chart lift `(U, g, t)`. -/
def chartLiftStep {K : ℕ} (b0 b1 b2 : TruncSeries R K) (u uInv detInv : R) (m : ℕ)
    (st : TruncSeries R K × TruncSeries R K × TruncSeries R K) :
    TruncSeries R K × TruncSeries R K × TruncSeries R K :=
  let (U, g, t) := st
  let Uinv := seriesInv U uInv
  let th1 := thetaTruncFast t U Uinv
  let U2 := seriesMul U U
  let Uinv2 := seriesMul Uinv Uinv
  let th2 := thetaTruncFast t U2 Uinv2
  let g2 := seriesMul g g
  let g3 := seriesMul g2 g
  let th1_2 := seriesMul th1 th1
  let th1_4 := seriesMul th1_2 th1_2
  let e0 := seriesSub (seriesMul (seriesMul g3 U) th2) (seriesMul b0 th1_4)
  let U3 := seriesMul U2 U
  let Uinv3 := seriesMul Uinv2 Uinv
  let th3 := thetaTruncFast t U3 Uinv3
  let th1_8 := seriesMul th1_4 th1_4
  let th1_9 := seriesMul th1_8 th1
  let g4 := seriesMul g2 g2
  let g8 := seriesMul g4 g4
  let e1 := seriesSub (seriesMul (seriesMul g8 U3) th3) (seriesMul b1 th1_9)
  let U6 := seriesMul U3 U3
  let U4 := seriesMul U3 U
  let Uinv4 := seriesMul Uinv3 Uinv
  let th4 := thetaTruncFast t U4 Uinv4
  let th1_16 := seriesMul th1_8 th1_8
  let g12 := seriesMul g8 g4
  let g15 := seriesMul g12 g3
  let e2 := seriesSub (seriesMul (seriesMul g15 U6) th4) (seriesMul b2 th1_16)
  let d := chartJacSolve u uInv detInv (coeffOrZero e0 m) (coeffOrZero e1 m) (coeffOrZero e2 m)
  (seriesUpdateAdd U m (d 0), seriesUpdateAdd g m (d 1), seriesUpdateAdd t m (d 2))

/-- Iterative `n`-step pure truncated 3×3 chart lift. -/
def chartLiftAux {K : ℕ} (b0 b1 b2 : TruncSeries R K) (u uInv detInv : R) :
    ℕ → TruncSeries R K × TruncSeries R K × TruncSeries R K
  | 0 => (seriesConst u, seriesOne, seriesZero)
  | n + 1 => chartLiftStep b0 b1 b2 u uInv detInv (n + 1) (chartLiftAux b0 b1 b2 u uInv detInv n)

/-- Full degree-`K` pure truncated 3×3 chart lift `(U, g, t)`. -/
def chartLift {K : ℕ} (b0 b1 b2 : TruncSeries R K) (u uInv detInv : R) :
    TruncSeries R K × TruncSeries R K × TruncSeries R K :=
  chartLiftAux b0 b1 b2 u uInv detInv K

lemma mapTruncSeries_chartLift {S : Type*} [CommRing S] (φ : R →+* S) {K : ℕ}
    (b0 b1 b2 : TruncSeries R K) (u uInv detInv : R) :
    let res := chartLift b0 b1 b2 u uInv detInv
    (mapTruncSeries φ res.1, mapTruncSeries φ res.2.1, mapTruncSeries φ res.2.2) =
      chartLift (mapTruncSeries φ b0) (mapTruncSeries φ b1) (mapTruncSeries φ b2)
        (φ u) (φ uInv) (φ detInv) := by
  have haux : ∀ n,
      let res := chartLiftAux b0 b1 b2 u uInv detInv n
      (mapTruncSeries φ res.1, mapTruncSeries φ res.2.1, mapTruncSeries φ res.2.2) =
        chartLiftAux (mapTruncSeries φ b0) (mapTruncSeries φ b1) (mapTruncSeries φ b2)
          (φ u) (φ uInv) (φ detInv) n := by
    intro n
    induction n with
    | zero =>
      simp [chartLiftAux, mapTruncSeries_const, mapTruncSeries_one, mapTruncSeries_zero]
    | succ n ih =>
      rcases hprev : chartLiftAux b0 b1 b2 u uInv detInv n with ⟨U, g, t⟩
      rw [hprev] at ih
      dsimp only at ih
      dsimp only [chartLiftAux]
      rw [hprev, ← ih]
      dsimp only [chartLiftStep]
      rw [mapTruncSeries_updateAdd, mapTruncSeries_updateAdd, mapTruncSeries_updateAdd,
        chartJacSolve_map, chartJacSolve_map, chartJacSolve_map,
        mapTruncSeries_coeffOrZero, mapTruncSeries_coeffOrZero, mapTruncSeries_coeffOrZero]
      simp only [mapTruncSeries_sub, mapTruncSeries_mul, mapTruncSeries_inv, mapTruncSeries_thetaTruncFast]
  exact haux K

/-- **Exact Agreement with `ECSolve.Chart.parameters`**:
Over any field `K` with `ECSolve.Chart.Seed u`, `chartLift` agrees identically modulo `S^(K+1)`
with `(ECSolve.Chart.parameters hu b hb).U`, `.g`, and `.t`! -/
theorem chartLift_agrees_parameters {K : Type*} [Field K] {deg : ℕ} {u : K}
    (hu : ECSolve.Chart.Seed u) {b : ECSolve.Chart.Triple K⟦X⟧}
    (hb : ∀ i : Fin 3, PowerSeries.constantCoeff (b i) = ECSolve.Chart.initial u (i.val + 2)) :
    let res := chartLift (truncSeries deg (b 0)) (truncSeries deg (b 1)) (truncSeries deg (b 2))
      u u⁻¹ (chartJacDet u)⁻¹
    let M := ECSolve.Chart.parameters hu b hb
    res.1 = truncSeries deg M.U.val ∧
    res.2.1 = truncSeries deg M.g.val ∧
    res.2.2 = truncSeries deg M.t := by
  set S := ECSolve.Chart.system hu b hb
  have hstage : ∀ n ≤ deg,
      let res := chartLiftAux (truncSeries deg (b 0)) (truncSeries deg (b 1)) (truncSeries deg (b 2))
        u u⁻¹ (chartJacDet u)⁻¹ n
      res.1 = truncSeries deg (S.stage n 0) ∧
      res.2.1 = truncSeries deg (S.stage n 1) ∧
      res.2.2 = truncSeries deg (S.stage n 2) := by
    intro n hn
    induction n with
    | zero =>
      dsimp only [chartLiftAux, ECSolve.Lift.System.stage, S, ECSolve.Chart.system,
        ECSolve.Chart.origin]
      refine ⟨?_, ?_, ?_⟩ <;> funext j <;>
        simp [seriesConst, seriesOne, seriesZero, truncSeries, PowerSeries.coeff_C,
          PowerSeries.coeff_one]
    | succ n ih =>
      obtain ⟨hU, hg, ht⟩ := ih (by omega)
      rcases hprev : chartLiftAux (truncSeries deg (b 0)) (truncSeries deg (b 1))
          (truncSeries deg (b 2)) u u⁻¹ (chartJacDet u)⁻¹ n with ⟨U, g, t⟩
      rw [hprev] at hU hg ht
      dsimp only at hU hg ht
      set p := S.stage n
      have hgood := S.good n
      have hp0 : PowerSeries.constantCoeff (p 0) = u := hgood.1 0
      have hp1 : PowerSeries.constantCoeff (p 1) = 1 := hgood.1 1
      have hp2 : PowerSeries.constantCoeff (p 2) = 0 := hgood.1 2
      set Uu : K⟦X⟧ˣ := ECSolve.Chart.unit (p 0)
      have hUu_val : Uu.val = p 0 := ECSolve.Chart.unit_ok hu.live hp0
      have hUinv_val : seriesInv U u⁻¹ = truncSeries deg Uu⁻¹.val := by
        rw [hU, ← hUu_val]
        have hc0 : PowerSeries.constantCoeff Uu.val * u⁻¹ = 1 := by
          rw [hUu_val, hp0, mul_inv_cancel₀ hu.live]
        have h := seriesInv_agrees (K := deg) Uu.val u⁻¹ hc0
        dsimp only at h
        have hu_eq : (PowerSeries.isUnit_iff_constantCoeff.mpr (IsUnit.of_mul_eq_one u⁻¹ hc0)).unit = Uu :=
          Units.ext rfl
        rwa [hu_eq] at h
      have hth1 : thetaTruncFast t U (seriesInv U u⁻¹) =
          truncSeries deg (ECIdentity.TateAddition.thetaSeries (p 2) Uu) := by
        rw [hUinv_val, ht, hU, ← hUu_val]
        exact thetaTruncFast_eq hp2 Uu
      have hpow_unit : ∀ k : ℕ, (Uu ^ k).val = p 0 ^ k ∧ ((Uu ^ k)⁻¹).val = Uu⁻¹.val ^ k := fun k => by
        refine ⟨by rw [Units.val_pow_eq_pow_val, hUu_val], ?_⟩
        rw [show (Uu ^ k)⁻¹ = Uu⁻¹ ^ k from (inv_pow Uu k).symm, Units.val_pow_eq_pow_val]
      have hU2 : seriesMul U U = truncSeries deg (Uu ^ 2).val := by
        rw [hU, seriesMul_agrees, (hpow_unit 2).1, sq]
      have hUinv2 : seriesMul (seriesInv U u⁻¹) (seriesInv U u⁻¹) = truncSeries deg (Uu ^ 2)⁻¹.val := by
        rw [hUinv_val, seriesMul_agrees, (hpow_unit 2).2, sq]
      have hth2 : thetaTruncFast t (seriesMul U U) (seriesMul (seriesInv U u⁻¹) (seriesInv U u⁻¹)) =
          truncSeries deg (ECIdentity.TateAddition.thetaSeries (p 2) (Uu ^ 2)) := by
        rw [ht, hU2, hUinv2]; exact thetaTruncFast_eq hp2 (Uu ^ 2)
      have hU3 : seriesMul (seriesMul U U) U = truncSeries deg (Uu ^ 3).val := by
        rw [hU2, hU, seriesMul_agrees, (hpow_unit 2).1, (hpow_unit 3).1]; ring_nf
      have hUinv3 : seriesMul (seriesMul (seriesInv U u⁻¹) (seriesInv U u⁻¹)) (seriesInv U u⁻¹) =
          truncSeries deg (Uu ^ 3)⁻¹.val := by
        rw [hUinv2, hUinv_val, seriesMul_agrees, (hpow_unit 2).2, (hpow_unit 3).2]; ring_nf
      have hth3 : thetaTruncFast t (seriesMul (seriesMul U U) U)
            (seriesMul (seriesMul (seriesInv U u⁻¹) (seriesInv U u⁻¹)) (seriesInv U u⁻¹)) =
          truncSeries deg (ECIdentity.TateAddition.thetaSeries (p 2) (Uu ^ 3)) := by
        rw [ht, hU3, hUinv3]; exact thetaTruncFast_eq hp2 (Uu ^ 3)
      have hU4 : seriesMul (seriesMul (seriesMul U U) U) U = truncSeries deg (Uu ^ 4).val := by
        rw [hU3, hU, seriesMul_agrees, (hpow_unit 3).1, (hpow_unit 4).1]; ring_nf
      have hUinv4 : seriesMul (seriesMul (seriesMul (seriesInv U u⁻¹) (seriesInv U u⁻¹)) (seriesInv U u⁻¹))
            (seriesInv U u⁻¹) = truncSeries deg (Uu ^ 4)⁻¹.val := by
        rw [hUinv3, hUinv_val, seriesMul_agrees, (hpow_unit 3).2, (hpow_unit 4).2]; ring_nf
      have hth4 : thetaTruncFast t (seriesMul (seriesMul (seriesMul U U) U) U)
            (seriesMul (seriesMul (seriesMul (seriesInv U u⁻¹) (seriesInv U u⁻¹)) (seriesInv U u⁻¹))
              (seriesInv U u⁻¹)) =
          truncSeries deg (ECIdentity.TateAddition.thetaSeries (p 2) (Uu ^ 4)) := by
        rw [ht, hU4, hUinv4]; exact thetaTruncFast_eq hp2 (Uu ^ 4)
      have hsub_tr : ∀ A B : K⟦X⟧, seriesSub (truncSeries deg A) (truncSeries deg B) = truncSeries deg (A - B) := by
        intro A B; funext j; simp [seriesSub, truncSeries]
      set T1 := ECIdentity.TateAddition.thetaSeries (p 2) Uu
      set T2 := ECIdentity.TateAddition.thetaSeries (p 2) (Uu ^ 2)
      set T3 := ECIdentity.TateAddition.thetaSeries (p 2) (Uu ^ 3)
      set T4 := ECIdentity.TateAddition.thetaSeries (p 2) (Uu ^ 4)
      have hT1_2 : seriesMul (truncSeries deg T1) (truncSeries deg T1) = truncSeries deg (T1 ^ 2) := by
        rw [seriesMul_agrees, ← sq]
      have hT1_4 : seriesMul (truncSeries deg (T1 ^ 2)) (truncSeries deg (T1 ^ 2)) = truncSeries deg (T1 ^ 4) := by
        rw [seriesMul_agrees, ← pow_add]
      have hT1_8 : seriesMul (truncSeries deg (T1 ^ 4)) (truncSeries deg (T1 ^ 4)) = truncSeries deg (T1 ^ 8) := by
        rw [seriesMul_agrees, ← pow_add]
      have hT1_9 : seriesMul (truncSeries deg (T1 ^ 8)) (truncSeries deg T1) = truncSeries deg (T1 ^ 9) := by
        rw [seriesMul_agrees, ← pow_succ]
      have hT1_16 : seriesMul (truncSeries deg (T1 ^ 8)) (truncSeries deg (T1 ^ 8)) = truncSeries deg (T1 ^ 16) := by
        rw [seriesMul_agrees, ← pow_add]
      have hg2 : seriesMul (truncSeries deg (p 1)) (truncSeries deg (p 1)) = truncSeries deg (p 1 ^ 2) := by
        rw [seriesMul_agrees, ← sq]
      have hg3 : seriesMul (truncSeries deg (p 1 ^ 2)) (truncSeries deg (p 1)) = truncSeries deg (p 1 ^ 3) := by
        rw [seriesMul_agrees, ← pow_succ]
      have hg4 : seriesMul (truncSeries deg (p 1 ^ 2)) (truncSeries deg (p 1 ^ 2)) = truncSeries deg (p 1 ^ 4) := by
        rw [seriesMul_agrees, ← pow_add]
      have hg8 : seriesMul (truncSeries deg (p 1 ^ 4)) (truncSeries deg (p 1 ^ 4)) = truncSeries deg (p 1 ^ 8) := by
        rw [seriesMul_agrees, ← pow_add]
      have hg12 : seriesMul (truncSeries deg (p 1 ^ 8)) (truncSeries deg (p 1 ^ 4)) = truncSeries deg (p 1 ^ 12) := by
        rw [seriesMul_agrees, ← pow_add]
      have hg15 : seriesMul (truncSeries deg (p 1 ^ 12)) (truncSeries deg (p 1 ^ 3)) = truncSeries deg (p 1 ^ 15) := by
        rw [seriesMul_agrees, ← pow_add]
      have he0 : seriesSub
          (seriesMul (seriesMul (seriesMul (seriesMul g g) g) U)
            (thetaTruncFast t (seriesMul U U) (seriesMul (seriesInv U u⁻¹) (seriesInv U u⁻¹))))
          (seriesMul (truncSeries deg (b 0))
            (seriesMul (seriesMul (thetaTruncFast t U (seriesInv U u⁻¹)) (thetaTruncFast t U (seriesInv U u⁻¹)))
              (seriesMul (thetaTruncFast t U (seriesInv U u⁻¹)) (thetaTruncFast t U (seriesInv U u⁻¹))))) =
          truncSeries deg (S.eval p 0) := by
        rw [hth2, hth1, hg, hU, hg2, hg3, hT1_2, hT1_4, seriesMul_agrees, seriesMul_agrees,
          seriesMul_agrees, hsub_tr]
        congr 1
        change p 1 ^ 3 * p 0 * T2 - b 0 * T1 ^ 4 =
          p 1 ^ (2 ^ 2 - 1) * p 0 ^ ECSolve.Chart.choose 2 * T2 - b 0 * T1 ^ (2 ^ 2)
        rw [show 2 ^ 2 - 1 = 3 from rfl, show ECSolve.Chart.choose 2 = 1 from rfl,
          show 2 ^ 2 = 4 from rfl, pow_one]
      have he1 : seriesSub
          (seriesMul (seriesMul
              (seriesMul (seriesMul (seriesMul g g) (seriesMul g g)) (seriesMul (seriesMul g g) (seriesMul g g)))
              (seriesMul (seriesMul U U) U))
            (thetaTruncFast t (seriesMul (seriesMul U U) U)
              (seriesMul (seriesMul (seriesInv U u⁻¹) (seriesInv U u⁻¹)) (seriesInv U u⁻¹))))
          (seriesMul (truncSeries deg (b 1))
            (seriesMul
              (seriesMul
                (seriesMul (seriesMul (thetaTruncFast t U (seriesInv U u⁻¹)) (thetaTruncFast t U (seriesInv U u⁻¹)))
                  (seriesMul (thetaTruncFast t U (seriesInv U u⁻¹)) (thetaTruncFast t U (seriesInv U u⁻¹))))
                (seriesMul (seriesMul (thetaTruncFast t U (seriesInv U u⁻¹)) (thetaTruncFast t U (seriesInv U u⁻¹)))
                  (seriesMul (thetaTruncFast t U (seriesInv U u⁻¹)) (thetaTruncFast t U (seriesInv U u⁻¹)))))
              (thetaTruncFast t U (seriesInv U u⁻¹)))) =
          truncSeries deg (S.eval p 1) := by
        rw [hth3, hth1, hg, hU3, (hpow_unit 3).1, hg2, hg4, hg8, hT1_2, hT1_4, hT1_8, hT1_9,
          seriesMul_agrees, seriesMul_agrees, seriesMul_agrees, hsub_tr]
        rfl
      have he2 : seriesSub
          (seriesMul (seriesMul
              (seriesMul
                (seriesMul (seriesMul (seriesMul g g) (seriesMul g g)) (seriesMul (seriesMul g g) (seriesMul g g)))
                (seriesMul (seriesMul g g) (seriesMul g g)))
              (seriesMul (seriesMul g g) g))
            (seriesMul (seriesMul (seriesMul U U) U) (seriesMul (seriesMul U U) U)) |> fun x =>
            seriesMul x
              (thetaTruncFast t (seriesMul (seriesMul (seriesMul U U) U) U)
                (seriesMul (seriesMul (seriesMul (seriesInv U u⁻¹) (seriesInv U u⁻¹)) (seriesInv U u⁻¹))
                  (seriesInv U u⁻¹))))
          (seriesMul (truncSeries deg (b 2))
            (seriesMul
              (seriesMul
                (seriesMul (seriesMul (thetaTruncFast t U (seriesInv U u⁻¹)) (thetaTruncFast t U (seriesInv U u⁻¹)))
                  (seriesMul (thetaTruncFast t U (seriesInv U u⁻¹)) (thetaTruncFast t U (seriesInv U u⁻¹))))
                (seriesMul (seriesMul (thetaTruncFast t U (seriesInv U u⁻¹)) (thetaTruncFast t U (seriesInv U u⁻¹)))
                  (seriesMul (thetaTruncFast t U (seriesInv U u⁻¹)) (thetaTruncFast t U (seriesInv U u⁻¹)))))
              (seriesMul
                (seriesMul (seriesMul (thetaTruncFast t U (seriesInv U u⁻¹)) (thetaTruncFast t U (seriesInv U u⁻¹)))
                  (seriesMul (thetaTruncFast t U (seriesInv U u⁻¹)) (thetaTruncFast t U (seriesInv U u⁻¹))))
                (seriesMul (seriesMul (thetaTruncFast t U (seriesInv U u⁻¹)) (thetaTruncFast t U (seriesInv U u⁻¹)))
                  (seriesMul (thetaTruncFast t U (seriesInv U u⁻¹)) (thetaTruncFast t U (seriesInv U u⁻¹))))))) =
          truncSeries deg (S.eval p 2) := by
        dsimp only
        rw [hth4, hth1, hg, hU3, (hpow_unit 3).1, hg2, hg3, hg4, hg8, hg12, hg15,
          hT1_2, hT1_4, hT1_8, hT1_16,
          seriesMul_agrees, seriesMul_agrees, seriesMul_agrees, seriesMul_agrees, hsub_tr, ← pow_add]
        rfl
      -- Now match `chartJacSolve` with `Classical.choose (S.onto (-row (S.eval p) (n + 1)))`!
      have hlt : n + 1 < deg + 1 := by omega
      have hvec : ![-PowerSeries.coeff (n + 1) (S.eval p 0),
                    -PowerSeries.coeff (n + 1) (S.eval p 1),
                    -PowerSeries.coeff (n + 1) (S.eval p 2)] =
          -ECSolve.Lift.row (S.eval p) (n + 1) := by
        ext i; fin_cases i <;> rfl
      have hchoose : chartJacSolve u u⁻¹ (chartJacDet u)⁻¹
            (PowerSeries.coeff (n + 1) (S.eval p 0))
            (PowerSeries.coeff (n + 1) (S.eval p 1))
            (PowerSeries.coeff (n + 1) (S.eval p 2)) =
          Classical.choose (S.onto (-ECSolve.Lift.row (S.eval p) (n + 1))) := by
        have hdet_ne : (ECSolve.Chart.jac u).det ≠ 0 := by
          rw [ECSolve.Chart.jac_det hu.live]
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu.live)
            (pow_ne_zero _ hu.second)) hu.third) (pow_ne_zero _ hu.unit)
        have hinj : Function.Injective (ECSolve.Chart.jac u).mulVec :=
          Matrix.mulVec_injective_iff_isUnit.mpr
            ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_ne))
        apply hinj
        rw [chartJac_mulVec_chartJacSolve hu, hvec]
        exact (Classical.choose_spec (S.onto (-ECSolve.Lift.row (S.eval p) (n + 1)))).symm
      have hup_eq : ∀ (A : K⟦X⟧) (c : K),
          seriesUpdateAdd (truncSeries deg A) (n + 1) c =
            truncSeries deg (A + PowerSeries.X ^ (n + 1) * PowerSeries.C c) := by
        intro A c; funext j
        simp only [seriesUpdateAdd, truncSeries, map_add, PowerSeries.coeff_X_pow_mul']
        by_cases hj : j.val = n + 1
        · rw [if_pos hj, if_pos (by omega), hj, Nat.sub_self, PowerSeries.coeff_zero_C]
        · rw [if_neg hj]
          by_cases hge : n + 1 ≤ j.val
          · rw [if_pos hge, PowerSeries.coeff_C, if_neg (by omega), add_zero]
          · rw [if_neg hge, add_zero]
      -- Assemble the three coordinates:
      simp only [chartLiftAux, hprev, chartLiftStep]
      rw [he0, he1, he2, coeffOrZero_of_lt _ hlt, coeffOrZero_of_lt _ hlt, coeffOrZero_of_lt _ hlt]
      simp only [truncSeries]
      rw [hchoose]
      dsimp only [ECSolve.Lift.System.stage, ECSolve.Lift.System.advance, ECSolve.Lift.System.adjust]
      rw [hU, hg, ht]
      exact ⟨hup_eq _ _, hup_eq _ _, hup_eq _ _⟩
  obtain ⟨hU, hg, ht⟩ := hstage deg le_rfl
  have hsol : ∀ i : Fin 3, truncSeries deg (S.stage deg i) = truncSeries deg (S.solution i) := by
    intro i; funext j
    simp only [truncSeries, ECSolve.Lift.System.solution, PowerSeries.coeff_mk]
    exact S.stable j.val deg (Nat.lt_succ_iff.mp j.isLt) i
  have hU_sol : (ECSolve.Chart.parameters hu b hb).U.val = S.solution 0 := by
    dsimp only [ECSolve.Chart.parameters]
    exact ECSolve.Chart.unit_ok hu.live (S.starts 0)
  have hg_sol : (ECSolve.Chart.parameters hu b hb).g.val = S.solution 1 := by
    dsimp only [ECSolve.Chart.parameters]
    exact ECSolve.Chart.unit_ok one_ne_zero (S.starts 1)
  have ht_sol : (ECSolve.Chart.parameters hu b hb).t = S.solution 2 := rfl
  exact ⟨hU.trans ((hsol 0).trans (by rw [hU_sol])),
         hg.trans ((hsol 1).trans (by rw [hg_sol])),
         ht.trans ((hsol 2).trans (by rw [ht_sol]))⟩

end ChartPure

end PureAlg

/-! ## Section 2: Space-Bounded `thetaTruncFn` (`Realizes ... 3`) -/

section ThetaVM

/-- Negate scalar register `sr` in `Ctrl`. -/
def negSRegFn (sr : ℕ) (c : Ctrl) : Ctrl :=
  setSReg c sr (rNeg (modSafe c.1.1) (getSReg c sr))

lemma validPres_negSReg (sr : ℕ) : ValidPres (fun st => (negSRegFn sr st.1, st.2)) := by
  intro ctx L B c rs hv
  have hM := hv.1.2.1.1
  have hMs : modSafe c.1.1 = ctx.1 := by rw [hv.1.1, modSafe_eq hM]
  dsimp only [negSRegFn]; rw [hMs]
  exact ⟨validCtrl_setSReg hv.1 (rNeg_valid hM (getSReg_valid hv.1 sr).1), hv.2⟩

lemma realizes_negSReg (sr : ℕ) : Realizes (fun st => (negSRegFn sr st.1, st.2)) 0 :=
  Realizes.of_ctrl (P_setSReg P_self sr (P_rNeg (P_modSafe P_self.fst.fst) (P_getSReg P_self sr)))

/-- Helper: `evalColSeries` for `runScanFn 6 a b c` (`slot[a] := slot[a] + sreg[b] * slot[c]`). -/
lemma evalColSeries_runScan_fmadd {a b c : ℕ} {ctx : RingCtx} {K B : ℕ} {ctrl : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B ctrl rs) (ha : a < numSlots) :
    evalColSeries (ctxPoly ctx.1 ctx.2) ctx a K (runScanFn 6 a b c (ctrl, rs)).2 =
      seriesAdd (evalColSeries (ctxPoly ctx.1 ctx.2) ctx a K rs)
        (seriesScale (evalElem (ctxPoly ctx.1 ctx.2) (getSReg ctrl b))
          (evalColSeries (ctxPoly ctx.1 ctx.2) ctx c K rs)) := by
  funext ⟨j, hj⟩
  have hread : readEntry ctx (runScanFn 6 a b c (ctrl, rs)).2 j a =
      rAdd ctx.1 (readEntry ctx rs j a)
        (rMulSafe ctx.1 ctx.2 (getSReg ctrl b) (readEntry ctx rs j c)) := by
    have hM := hv.1.2.1.1
    have haux : ∀ (xs : List Row) (c0 : Ctrl) (i : ℕ),
        ValidCtrl ctx (K + 1) B c0 → (∀ r ∈ xs, ValidRow ctx r) → i < xs.length →
        c0.2.2 = ctrl.2.2 →
        getSlot ctx ((scanList (scanStepFn 6 a b c) c0 xs).2.getD i []) a =
        rAdd ctx.1 (getSlot ctx (xs.getD i []) a)
          (rMulSafe ctx.1 ctx.2 (getSReg ctrl b) (getSlot ctx (xs.getD i []) c)) := by
      intro xs
      induction xs with
      | nil => intro _ _ _ _ hi; simp at hi
      | cons x xs ih =>
        intro c0 i hc0 hxs hi hsreg
        have hx := hxs x List.mem_cons_self
        have hc0M : modSafe c0.1.1 = ctx.1 := by rw [hc0.1, modSafe_eq hM]
        cases i with
        | zero =>
          simp only [scanList_cons, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
            scanStepFn, hc0.1]
          rw [getSlot_setSlot_same (by rw [hx.1]; exact ha)]
          simp only [getSReg, hsreg]
          rw [modSafe_eq hM, hc0.1, hv.1.1]
        | succ i =>
          obtain ⟨hc1, _⟩ := scanStepFn_valid 6 a b c ctx (K + 1) B c0 x hc0 hx
          have hsreg1 : (scanStepFn 6 a b c (c0, x)).1.2.2 = ctrl.2.2 := by
            simp only [scanStepFn, bumpCur]; exact hsreg
          simpa [scanList_cons] using ih (scanStepFn 6 a b c (c0, x)).1 i hc1
            (fun r hr => hxs r (List.mem_cons_of_mem _ hr)) (Nat.lt_of_succ_lt_succ hi) hsreg1
    unfold readEntry runScanFn
    have hlen : j < rs.length := by rw [hv.2.1]; exact hj
    exact haux rs (zeroIRegFn 0 ctrl) j (validCtrl_zeroIRegFn hv.1 (by decide)) hv.2.2 hlen rfl
  simp only [evalColSeries, seriesAdd, seriesScale, hread]
  have h1 := readEntry_valid hv hj a
  have h2 := getSReg_valid hv.1 b
  have h3 := readEntry_valid hv hj c
  have hmul_v := rMulSafe_valid hv.1.2.1.1 (getSReg ctrl b) (readEntry ctx rs j c)
  rw [evalElem_rAdd _ (by rw [h1.1, hmul_v.1]),
    evalElem_rMulSafe hv.1.2.1.1 h3.1]

/-- One iteration step of `thetaTruncFn dst tSlot uSlot uInvSlot`
using scratch slots `14..21` (`14=tk, 15=tTri, 16=uPow, 17=uInvPow, 18=diff, 19=prod, 21=mulScr`)
and `sreg 2 = sgn`. Leaves slots `0..13` (except `dst`), `22..23`, `ireg 3`, and `sreg 3..7` untouched! -/
def thetaTruncStepFn (dst tSlot uSlot uInvSlot : ℕ) : Ctrl × List Row → Ctrl × List Row :=
  (runScanFn 6 dst 2 19) ∘
  (fun st => (negSRegFn 2 st.1, st.2)) ∘
  (seriesMulFn 19 15 18 21) ∘
  (runScanFn 4 18 17 16) ∘
  (runScanFn 1 17 20 0) ∘ (seriesMulFn 20 17 uInvSlot 21) ∘
  (runScanFn 1 16 20 0) ∘ (seriesMulFn 20 16 uSlot 21) ∘
  (runScanFn 1 15 20 0) ∘ (seriesMulFn 20 15 14 21) ∘
  (runScanFn 1 14 20 0) ∘ (seriesMulFn 20 14 tSlot 21)

/-- Full space-bounded AoS `thetaTruncFn dst tSlot uSlot uInvSlot` (`Realizes ... 3`). -/
def thetaTruncFn (dst tSlot uSlot uInvSlot : ℕ) : Ctrl × List Row → Ctrl × List Row :=
  (forReg1UpFn 2 (thetaTruncStepFn dst tSlot uSlot uInvSlot)) ∘
  (fun st => (oneSRegFn 2 st.1, st.2)) ∘
  (runScanFn 18 17 1 0) ∘
  (runScanFn 1 16 uSlot 0) ∘
  (runScanFn 18 15 1 0) ∘
  (runScanFn 18 14 1 0) ∘
  (runScanFn 4 dst 18 uSlot) ∘
  (runScanFn 18 18 1 0)

theorem validPres_thetaTruncStep (dst tSlot uSlot uInvSlot : ℕ) :
    ValidPres (thetaTruncStepFn dst tSlot uSlot uInvSlot) :=
  (ValidPres.runScan 6 dst 2 19).compR
    ((validPres_negSReg 2).compR
      ((validPres_seriesMul 19 15 18 21).compR
        ((ValidPres.runScan 4 18 17 16).compR
          ((ValidPres.runScan 1 17 20 0).compR
            ((validPres_seriesMul 20 17 uInvSlot 21).compR
              ((ValidPres.runScan 1 16 20 0).compR
                ((validPres_seriesMul 20 16 uSlot 21).compR
                  ((ValidPres.runScan 1 15 20 0).compR
                    ((validPres_seriesMul 20 15 14 21).compR
                      ((ValidPres.runScan 1 14 20 0).compR
                        (validPres_seriesMul 20 14 tSlot 21)))))))))))

theorem validPres_thetaTrunc (dst tSlot uSlot uInvSlot : ℕ) :
    ValidPres (thetaTruncFn dst tSlot uSlot uInvSlot) :=
  (ValidPres.forReg1Up (by decide) (validPres_thetaTruncStep dst tSlot uSlot uInvSlot)).compR
    ((validPres_oneSReg 2).compR
      ((ValidPres.runScan 18 17 1 0).compR
        ((ValidPres.runScan 1 16 uSlot 0).compR
          ((ValidPres.runScan 18 15 1 0).compR
            ((ValidPres.runScan 18 14 1 0).compR
              ((ValidPres.runScan 4 dst 18 uSlot).compR
                (ValidPres.runScan 18 18 1 0)))))))

theorem realizes_thetaTruncStep (dst tSlot uSlot uInvSlot : ℕ) :
    Realizes (thetaTruncStepFn dst tSlot uSlot uInvSlot) 2 := by
  unfold thetaTruncStepFn
  have h1 := rSeq (d := 2) (Realizes.runScan 1 14 20 0) (realizes_seriesMul 20 14 tSlot 21) (validPres_seriesMul 20 14 tSlot 21)
  have p1 := (ValidPres.runScan 1 14 20 0).compR (validPres_seriesMul 20 14 tSlot 21)
  have h2 := rSeq (d := 2) (realizes_seriesMul 20 15 14 21) h1 p1
  have p2 := (validPres_seriesMul 20 15 14 21).compR p1
  have h3 := rSeq (d := 2) (Realizes.runScan 1 15 20 0) h2 p2
  have p3 := (ValidPres.runScan 1 15 20 0).compR p2
  have h4 := rSeq (d := 2) (realizes_seriesMul 20 16 uSlot 21) h3 p3
  have p4 := (validPres_seriesMul 20 16 uSlot 21).compR p3
  have h5 := rSeq (d := 2) (Realizes.runScan 1 16 20 0) h4 p4
  have p5 := (ValidPres.runScan 1 16 20 0).compR p4
  have h6 := rSeq (d := 2) (realizes_seriesMul 20 17 uInvSlot 21) h5 p5
  have p6 := (validPres_seriesMul 20 17 uInvSlot 21).compR p5
  have h7 := rSeq (d := 2) (Realizes.runScan 1 17 20 0) h6 p6
  have p7 := (ValidPres.runScan 1 17 20 0).compR p6
  have h8 := rSeq (d := 2) (Realizes.runScan 4 18 17 16) h7 p7
  have p8 := (ValidPres.runScan 4 18 17 16).compR p7
  have h9 := rSeq (d := 2) (realizes_seriesMul 19 15 18 21) h8 p8
  have p9 := (validPres_seriesMul 19 15 18 21).compR p8
  have h10 := rSeq (d := 2) (realizes_negSReg 2) h9 p9
  have p10 := (validPres_negSReg 2).compR p9
  simpa only [Function.comp_assoc] using rSeq (d := 2) (Realizes.runScan 6 dst 2 19) h10 p10

private lemma thetaTruncStepFn_keep_ireg2 (dst tSlot uSlot uInvSlot : ℕ) :
    ∀ ctx L B c rs, ValidState ctx L B c rs →
      getIReg (thetaTruncStepFn dst tSlot uSlot uInvSlot (c, rs)).1 2 = getIReg c 2 := by
  intro ctx L B
  have hsc : ∀ op a b d, ∀ c0 rs0, ValidState ctx L B c0 rs0 →
      getIReg (runScanFn op a b d (c0, rs0)).1 2 = getIReg c0 2 :=
    fun op a b d _ _ h0 => runScanFn_getIReg_ne op a b d h0 (by unfold numIRegs; omega) (by decide)
  have hmul : ∀ d a b s, ∀ c0 rs0, ValidState ctx L B c0 rs0 →
      getIReg (seriesMulFn d a b s (c0, rs0)).1 2 = getIReg c0 2 :=
    fun _ _ _ _ _ _ h0 => seriesMulFn_getIReg_ne h0 (by unfold numIRegs; omega) (by decide) (by decide)
  unfold thetaTruncStepFn
  have p1 := validPres_seriesMul 20 14 tSlot 21
  have p2 := (ValidPres.runScan 1 14 20 0).compR p1
  have p3 := (validPres_seriesMul 20 15 14 21).compR p2
  have p4 := (ValidPres.runScan 1 15 20 0).compR p3
  have p5 := (validPres_seriesMul 20 16 uSlot 21).compR p4
  have p6 := (ValidPres.runScan 1 16 20 0).compR p5
  have p7 := (validPres_seriesMul 20 17 uInvSlot 21).compR p6
  have p8 := (ValidPres.runScan 1 17 20 0).compR p7
  have p9 := (ValidPres.runScan 4 18 17 16).compR p8
  have p10 := (validPres_seriesMul 19 15 18 21).compR p9
  have p11 := (validPres_negSReg 2).compR p10
  exact keep_ireg_comp p11 (hsc _ _ _ _)
    (keep_ireg_comp p10 (fun _ _ _ => rfl)
      (keep_ireg_comp p9 (hmul _ _ _ _)
        (keep_ireg_comp p8 (hsc _ _ _ _)
          (keep_ireg_comp p7 (hsc _ _ _ _)
            (keep_ireg_comp p6 (hmul _ _ _ _)
              (keep_ireg_comp p5 (hsc _ _ _ _)
                (keep_ireg_comp p4 (hmul _ _ _ _)
                  (keep_ireg_comp p3 (hsc _ _ _ _)
                    (keep_ireg_comp p2 (hmul _ _ _ _)
                      (keep_ireg_comp p1 (hsc _ _ _ _) (hmul _ _ _ _)))))))))))

theorem realizes_thetaTrunc (dst tSlot uSlot uInvSlot : ℕ) :
    Realizes (thetaTruncFn dst tSlot uSlot uInvSlot) 3 := by
  unfold thetaTruncFn
  have h1 := rSeq (d := 1) (Realizes.runScan 4 dst 18 uSlot) (Realizes.runScan 18 18 1 0) (ValidPres.runScan 18 18 1 0)
  have p1 := (ValidPres.runScan 4 dst 18 uSlot).compR (ValidPres.runScan 18 18 1 0)
  have h2 := rSeq (d := 1) (Realizes.runScan 18 14 1 0) h1 p1
  have p2 := (ValidPres.runScan 18 14 1 0).compR p1
  have h3 := rSeq (d := 1) (Realizes.runScan 18 15 1 0) h2 p2
  have p3 := (ValidPres.runScan 18 15 1 0).compR p2
  have h4 := rSeq (d := 1) (Realizes.runScan 1 16 uSlot 0) h3 p3
  have p4 := (ValidPres.runScan 1 16 uSlot 0).compR p3
  have h5 := rSeq (d := 1) (Realizes.runScan 18 17 1 0) h4 p4
  have p5 := (ValidPres.runScan 18 17 1 0).compR p4
  have h6 := rSeq (d := 1) (realizes_oneSReg 2) h5 p5
  have p6 := (validPres_oneSReg 2).compR p5
  have hloop : Realizes (forReg1UpFn 2 (thetaTruncStepFn dst tSlot uSlot uInvSlot)) 3 :=
    Realizes.forReg1Up (by unfold numIRegs; omega) (by decide)
      (realizes_thetaTruncStep dst tSlot uSlot uInvSlot)
      (validPres_thetaTruncStep dst tSlot uSlot uInvSlot)
      (thetaTruncStepFn_keep_ireg2 dst tSlot uSlot uInvSlot)
  simpa only [Function.comp_assoc] using rSeq (d := 3) hloop h6 p6

private lemma thetaTruncStepFn_agrees {dst tSlot uSlot uInvSlot K B : ℕ}
    {ctx : RingCtx} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs)
    (hdst : dst < 14) (ht : tSlot < 14) (hu : uSlot < 14) (hui : uInvSlot < 14) :
    let st := thetaTruncStepFn dst tSlot uSlot uInvSlot (c, rs)
    let fLift := ctxPoly ctx.1 ctx.2
    let tS := evalColSeries fLift ctx tSlot K rs
    let uS := evalColSeries fLift ctx uSlot K rs
    let uiS := evalColSeries fLift ctx uInvSlot K rs
    let prev : ThetaState (AdjoinRoot fLift) K :=
      (evalColSeries fLift ctx dst K rs, evalColSeries fLift ctx 14 K rs,
       evalColSeries fLift ctx 15 K rs, evalColSeries fLift ctx 16 K rs,
       evalColSeries fLift ctx 17 K rs, evalElem fLift (getSReg c 2))
    let nxt := thetaTruncFastStep tS uS uiS prev
    ValidState ctx (K + 1) B st.1 st.2 ∧
    (∀ k < numIRegs, k ≠ 0 → k ≠ 1 → getIReg st.1 k = getIReg c k) ∧
    (∀ sr < numSRegs, 3 ≤ sr → getSReg st.1 sr = getSReg c sr) ∧
    (∀ s < numSlots, s ≠ dst → (s < 14 ∨ 22 ≤ s) →
      evalColSeries fLift ctx s K st.2 = evalColSeries fLift ctx s K rs) ∧
    evalColSeries fLift ctx dst K st.2 = nxt.1 ∧
    evalColSeries fLift ctx 14 K st.2 = nxt.2.1 ∧
    evalColSeries fLift ctx 15 K st.2 = nxt.2.2.1 ∧
    evalColSeries fLift ctx 16 K st.2 = nxt.2.2.2.1 ∧
    evalColSeries fLift ctx 17 K st.2 = nxt.2.2.2.2.1 ∧
    evalElem fLift (getSReg st.1 2) = nxt.2.2.2.2.2 := by
  dsimp only [thetaTruncStepFn, Function.comp_apply]
  set fLift := ctxPoly ctx.1 ctx.2
  rcases hs1 : seriesMulFn 20 14 tSlot 21 (c, rs) with ⟨c1, rs1⟩
  rcases hs2 : runScanFn 1 14 20 0 (c1, rs1) with ⟨c2, rs2⟩
  rcases hs3 : seriesMulFn 20 15 14 21 (c2, rs2) with ⟨c3, rs3⟩
  rcases hs4 : runScanFn 1 15 20 0 (c3, rs3) with ⟨c4, rs4⟩
  rcases hs5 : seriesMulFn 20 16 uSlot 21 (c4, rs4) with ⟨c5, rs5⟩
  rcases hs6 : runScanFn 1 16 20 0 (c5, rs5) with ⟨c6, rs6⟩
  rcases hs7 : seriesMulFn 20 17 uInvSlot 21 (c6, rs6) with ⟨c7, rs7⟩
  rcases hs8 : runScanFn 1 17 20 0 (c7, rs7) with ⟨c8, rs8⟩
  rcases hs9 : runScanFn 4 18 17 16 (c8, rs8) with ⟨c9, rs9⟩
  rcases hs10 : seriesMulFn 19 15 18 21 (c9, rs9) with ⟨c10, rs10⟩
  set c11 := negSRegFn 2 c10
  rcases hs12 : runScanFn 6 dst 2 19 (c11, rs10) with ⟨c12, rs12⟩
  obtain ⟨hv1, hr1, hsr1, hval1, hne1⟩ := step_seriesMul hv hs1 (hb := by unfold numSlots; omega)
    (hdb := by omega) (hsb := by omega)
  obtain ⟨hv2, hr2, hsr2, hne2⟩ := step_runScan_pure hv1 hs2 (by omega) (by omega)
  obtain ⟨hv3, hr3, hsr3, hval3, hne3⟩ := step_seriesMul hv2 hs3
  obtain ⟨hv4, hr4, hsr4, hne4⟩ := step_runScan_pure hv3 hs4 (by omega) (by omega)
  obtain ⟨hv5, hr5, hsr5, hval5, hne5⟩ := step_seriesMul hv4 hs5 (hb := by unfold numSlots; omega)
    (hdb := by omega) (hsb := by omega)
  obtain ⟨hv6, hr6, hsr6, hne6⟩ := step_runScan_pure hv5 hs6 (by omega) (by omega)
  obtain ⟨hv7, hr7, hsr7, hval7, hne7⟩ := step_seriesMul hv6 hs7 (hb := by unfold numSlots; omega)
    (hdb := by omega) (hsb := by omega)
  obtain ⟨hv8, hr8, hsr8, hne8⟩ := step_runScan_pure hv7 hs8 (by omega) (by omega)
  obtain ⟨hv9, hr9, hsr9, hne9⟩ := step_runScan_pure hv8 hs9 (by omega) (by omega)
  obtain ⟨hv10, hr10, hsr10, hval10, hne10⟩ := step_seriesMul hv9 hs10
  have hv11 : ValidState ctx (K + 1) B c11 rs10 := validPres_negSReg 2 ctx (K + 1) B c10 rs10 hv10
  obtain ⟨hv12, hr12, hsr12, hne12⟩ := step_runScan_pure hv11 hs12 (by omega) (by omega)
  -- Frame for all slots outside `{14..21}` through `s1..s10`
  have hfr10 : ∀ s < numSlots, (s < 14 ∨ 22 ≤ s) →
      evalColSeries fLift ctx s K rs10 = evalColSeries fLift ctx s K rs := by
    intro s hs hband
    rw [hne10 s hs (by omega) (by omega), hne9 s hs (by omega), hne8 s hs (by omega),
      hne7 s hs (by omega) (by omega), hne6 s hs (by omega), hne5 s hs (by omega) (by omega),
      hne4 s hs (by omega), hne3 s hs (by omega) (by omega), hne2 s hs (by omega),
      hne1 s hs (by omega) (by omega)]
  have h14_s2 : evalColSeries fLift ctx 14 K rs2 =
      seriesMul (evalColSeries fLift ctx 14 K rs) (evalColSeries fLift ctx tSlot K rs) := by
    have h := evalColSeries_runScan_copy hv1 (a := 14) (b := 20) (c := 0) (by unfold numSlots; omega)
    rw [hs2] at h; rw [h, hval1]
  have h15_s4 : evalColSeries fLift ctx 15 K rs4 =
      seriesMul (evalColSeries fLift ctx 15 K rs) (evalColSeries fLift ctx 14 K rs2) := by
    have h := evalColSeries_runScan_copy hv3 (a := 15) (b := 20) (c := 0) (by unfold numSlots; omega)
    rw [hs4] at h
    rw [h, hval3, hne2 15 (by unfold numSlots; omega) (by decide),
      hne1 15 (by unfold numSlots; omega) (by decide) (by decide)]
  have h16_s6 : evalColSeries fLift ctx 16 K rs6 =
      seriesMul (evalColSeries fLift ctx 16 K rs) (evalColSeries fLift ctx uSlot K rs) := by
    have h := evalColSeries_runScan_copy hv5 (a := 16) (b := 20) (c := 0) (by unfold numSlots; omega)
    rw [hs6] at h
    have hpre4 : ∀ s < numSlots, s ≠ 14 → s ≠ 15 → s ≠ 20 → s ≠ 21 →
        evalColSeries fLift ctx s K rs4 = evalColSeries fLift ctx s K rs :=
      fun s hs h14 h15 h20 h21 => by
        rw [hne4 s hs h15, hne3 s hs h20 h21, hne2 s hs h14, hne1 s hs h20 h21]
    rw [h, hval5, hpre4 16 (by unfold numSlots; omega) (by decide) (by decide) (by decide) (by decide),
      hpre4 uSlot (by unfold numSlots; omega) (by omega) (by omega) (by omega) (by omega)]
  have h17_s8 : evalColSeries fLift ctx 17 K rs8 =
      seriesMul (evalColSeries fLift ctx 17 K rs) (evalColSeries fLift ctx uInvSlot K rs) := by
    have h := evalColSeries_runScan_copy hv7 (a := 17) (b := 20) (c := 0) (by unfold numSlots; omega)
    rw [hs8] at h
    have hpre6 : ∀ s < numSlots, s ≠ 14 → s ≠ 15 → s ≠ 16 → s ≠ 20 → s ≠ 21 →
        evalColSeries fLift ctx s K rs6 = evalColSeries fLift ctx s K rs :=
      fun s hs h14 h15 h16 h20 h21 => by
        rw [hne6 s hs h16, hne5 s hs h20 h21, hne4 s hs h15, hne3 s hs h20 h21,
          hne2 s hs h14, hne1 s hs h20 h21]
    rw [h, hval7, hpre6 17 (by unfold numSlots; omega) (by decide) (by decide) (by decide) (by decide) (by decide),
      hpre6 uInvSlot (by unfold numSlots; omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  have h14_s10 : evalColSeries fLift ctx 14 K rs10 = evalColSeries fLift ctx 14 K rs2 := by
    rw [hne10 14 (by unfold numSlots; omega) (by decide) (by decide), hne9 14 (by unfold numSlots; omega) (by decide),
      hne8 14 (by unfold numSlots; omega) (by decide), hne7 14 (by unfold numSlots; omega) (by decide) (by decide),
      hne6 14 (by unfold numSlots; omega) (by decide), hne5 14 (by unfold numSlots; omega) (by decide) (by decide),
      hne4 14 (by unfold numSlots; omega) (by decide), hne3 14 (by unfold numSlots; omega) (by decide) (by decide)]
  have h15_s10 : evalColSeries fLift ctx 15 K rs10 = evalColSeries fLift ctx 15 K rs4 := by
    rw [hne10 15 (by unfold numSlots; omega) (by decide) (by decide), hne9 15 (by unfold numSlots; omega) (by decide),
      hne8 15 (by unfold numSlots; omega) (by decide), hne7 15 (by unfold numSlots; omega) (by decide) (by decide),
      hne6 15 (by unfold numSlots; omega) (by decide), hne5 15 (by unfold numSlots; omega) (by decide) (by decide)]
  have h16_s8 : evalColSeries fLift ctx 16 K rs8 = evalColSeries fLift ctx 16 K rs6 := by
    rw [hne8 16 (by unfold numSlots; omega) (by decide), hne7 16 (by unfold numSlots; omega) (by decide) (by decide)]
  have h16_s10 : evalColSeries fLift ctx 16 K rs10 = evalColSeries fLift ctx 16 K rs6 := by
    rw [hne10 16 (by unfold numSlots; omega) (by decide) (by decide), hne9 16 (by unfold numSlots; omega) (by decide),
      h16_s8]
  have h17_s10 : evalColSeries fLift ctx 17 K rs10 = evalColSeries fLift ctx 17 K rs8 := by
    rw [hne10 17 (by unfold numSlots; omega) (by decide) (by decide), hne9 17 (by unfold numSlots; omega) (by decide)]
  have h18_s9 : evalColSeries fLift ctx 18 K rs9 =
      seriesSub (evalColSeries fLift ctx 17 K rs8) (evalColSeries fLift ctx 16 K rs6) := by
    have h := evalColSeries_runScan_sub hv8 (a := 18) (b := 17) (c := 16) (by unfold numSlots; omega)
    rw [hs9] at h; rw [h, h16_s8]
  have h19_s10 : evalColSeries fLift ctx 19 K rs10 =
      seriesMul (evalColSeries fLift ctx 15 K rs4)
        (seriesSub (evalColSeries fLift ctx 17 K rs8) (evalColSeries fLift ctx 16 K rs6)) := by
    rw [hval10, hne9 15 (by unfold numSlots; omega) (by decide),
      hne8 15 (by unfold numSlots; omega) (by decide), hne7 15 (by unfold numSlots; omega) (by decide) (by decide),
      hne6 15 (by unfold numSlots; omega) (by decide), hne5 15 (by unfold numSlots; omega) (by decide) (by decide),
      h18_s9]
  have hsr10 : ∀ sr < numSRegs, 2 ≤ sr → getSReg c10 sr = getSReg c sr := fun sr hsr h2 => by
    rw [hsr10 sr hsr (by omega) (by omega), hsr9, hsr8, hsr7 sr hsr (by omega) (by omega), hsr6,
      hsr5 sr hsr (by omega) (by omega), hsr4, hsr3 sr hsr (by omega) (by omega), hsr2,
      hsr1 sr hsr (by omega) (by omega)]
  have hsgn_c11 : evalElem fLift (getSReg c11 2) = -evalElem fLift (getSReg c 2) := by
    have h2l : 2 < c10.2.2.length := by rw [hv10.1.2.2.2.2.2.2.1]; unfold numSRegs; omega
    have hMs : modSafe c10.1.1 = ctx.1 := by rw [hv10.1.1, modSafe_eq hv.1.2.1.1]
    dsimp only [c11, negSRegFn]
    rw [getSReg_setSReg_same h2l, hMs, evalElem_rNeg hv.1.2.1.1, hsr10 2 (by unfold numSRegs; omega) le_rfl]
  have hfmadd := evalColSeries_runScan_fmadd hv11 (a := dst) (b := 2) (c := 19) (by unfold numSlots; omega)
  rw [hs12] at hfmadd
  refine ⟨hv12, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk h0 h1
    rw [hr12 k hk h0]
    change getIReg c10 k = getIReg c k
    rw [hr10 k hk h0 h1, hr9 k hk h0, hr8 k hk h0, hr7 k hk h0 h1, hr6 k hk h0,
      hr5 k hk h0 h1, hr4 k hk h0, hr3 k hk h0 h1, hr2 k hk h0, hr1 k hk h0 h1]
  · intro sr hsr h3
    have hsrl : sr < c10.2.2.length := by rw [hv10.1.2.2.2.2.2.2.1]; exact hsr
    rw [hsr12]
    dsimp only [c11, negSRegFn]
    rw [getSReg_setSReg_ne hsrl (by omega), hsr10 sr hsr (by omega)]
  · intro s hs hsd hband
    rw [hne12 s hs hsd, hfr10 s hs hband]
  · dsimp only [thetaTruncFastStep]
    rw [hfmadd, hfr10 dst (by unfold numSlots; omega) (Or.inl hdst), hsgn_c11, h19_s10,
      h15_s4, h14_s2, h16_s6, h17_s8]
  · dsimp only [thetaTruncFastStep]; rw [hne12 14 (by unfold numSlots; omega) (by omega), h14_s10, h14_s2]
  · dsimp only [thetaTruncFastStep]; rw [hne12 15 (by unfold numSlots; omega) (by omega), h15_s10, h15_s4, h14_s2]
  · dsimp only [thetaTruncFastStep]; rw [hne12 16 (by unfold numSlots; omega) (by omega), h16_s10, h16_s6]
  · dsimp only [thetaTruncFastStep]; rw [hne12 17 (by unfold numSlots; omega) (by omega), h17_s10, h17_s8]
  · dsimp only [thetaTruncFastStep]; rw [hsr12, hsgn_c11]

/-- **Exact Agreement of `thetaTruncFn` with `thetaTruncFast`** (preserving slots outside `{dst, 14..21}`,
`ireg 3`, and `sreg 3..7`)! -/
theorem thetaTruncFn_agrees {dst tSlot uSlot uInvSlot K B : ℕ}
    {ctx : RingCtx} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs) (hm : 0 < ctx.2.length)
    (hdst : dst < 14) (ht : tSlot < 14) (hu : uSlot < 14) (hui : uInvSlot < 14)
    (hdt : dst ≠ tSlot) (hdu : dst ≠ uSlot) (hdui : dst ≠ uInvSlot) :
    let st := thetaTruncFn dst tSlot uSlot uInvSlot (c, rs)
    let fLift := ctxPoly ctx.1 ctx.2
    ValidState ctx (K + 1) B st.1 st.2 ∧
    getIReg st.1 3 = getIReg c 3 ∧
    (∀ sr < numSRegs, 3 ≤ sr → getSReg st.1 sr = getSReg c sr) ∧
    (∀ s < numSlots, s ≠ dst → (s < 14 ∨ 22 ≤ s) →
      evalColSeries fLift ctx s K st.2 = evalColSeries fLift ctx s K rs) ∧
    evalColSeries fLift ctx dst K st.2 =
      thetaTruncFast (evalColSeries fLift ctx tSlot K rs)
        (evalColSeries fLift ctx uSlot K rs) (evalColSeries fLift ctx uInvSlot K rs) := by
  unfold thetaTruncFn forReg1UpFn
  dsimp only [Function.comp_apply]
  set fLift := ctxPoly ctx.1 ctx.2
  set tS := evalColSeries fLift ctx tSlot K rs
  set uS := evalColSeries fLift ctx uSlot K rs
  set uiS := evalColSeries fLift ctx uInvSlot K rs
  rcases hs0 : runScanFn 18 18 1 0 (c, rs) with ⟨c0, rs0⟩
  rcases hs1 : runScanFn 4 dst 18 uSlot (c0, rs0) with ⟨c1, rs1⟩
  rcases hs2 : runScanFn 18 14 1 0 (c1, rs1) with ⟨c2, rs2⟩
  rcases hs3 : runScanFn 18 15 1 0 (c2, rs2) with ⟨c3, rs3⟩
  rcases hs4 : runScanFn 1 16 uSlot 0 (c3, rs3) with ⟨c4, rs4⟩
  rcases hs5 : runScanFn 18 17 1 0 (c4, rs4) with ⟨c5, rs5⟩
  set c6 := oneSRegFn 2 c5
  obtain ⟨hv0, hr0, hsr0, hne0⟩ := step_runScan_pure hv hs0 (by omega) (by omega)
  obtain ⟨hv1, hr1, hsr1, hne1⟩ := step_runScan_pure hv0 hs1 (by omega) (by omega)
  obtain ⟨hv2, hr2, hsr2, hne2⟩ := step_runScan_pure hv1 hs2 (by omega) (by omega)
  obtain ⟨hv3, hr3, hsr3, hne3⟩ := step_runScan_pure hv2 hs3 (by omega) (by omega)
  obtain ⟨hv4, hr4, hsr4, hne4⟩ := step_runScan_pure hv3 hs4 (by omega) (by omega)
  obtain ⟨hv5, hr5, hsr5, hne5⟩ := step_runScan_pure hv4 hs5 (by omega) (by omega)
  have hv6 : ValidState ctx (K + 1) B c6 rs5 := validPres_oneSReg 2 ctx (K + 1) B c5 rs5 hv5
  have hL4 : getIReg c6 4 = K + 1 := hv6.1.2.2.2.2.2.1
  have hfr_init : ∀ s < numSlots, s ≠ dst → (s < 14 ∨ 22 ≤ s) →
      evalColSeries fLift ctx s K rs5 = evalColSeries fLift ctx s K rs := by
    intro s hs hsd hband
    rw [hne5 s hs (by omega), hne4 s hs (by omega), hne3 s hs (by omega),
      hne2 s hs (by omega), hne1 s hs hsd, hne0 s hs (by omega)]
  have hdst_init : evalColSeries fLift ctx dst K rs5 = seriesSub seriesOne uS := by
    have h18 := evalColSeries_runScan_constNat hv (a := 18) (b := 1) (c := 0) (by unfold numSlots; omega) hm
    rw [hs0] at h18
    have hsub := evalColSeries_runScan_sub hv0 (a := dst) (b := 18) (c := uSlot) (by unfold numSlots; omega)
    rw [hs1] at hsub
    rw [hne5 dst (by unfold numSlots; omega) (by omega), hne4 dst (by unfold numSlots; omega) (by omega),
      hne3 dst (by unfold numSlots; omega) (by omega), hne2 dst (by unfold numSlots; omega) (by omega),
      hsub, h18, hne0 uSlot (by unfold numSlots; omega) (by omega)]
    simp only [Nat.cast_one]
    rfl
  have h14_init : evalColSeries fLift ctx 14 K rs5 = seriesOne := by
    have h := evalColSeries_runScan_constNat hv1 (a := 14) (b := 1) (c := 0) (by unfold numSlots; omega) hm
    rw [hs2] at h
    rw [hne5 14 (by unfold numSlots; omega) (by decide), hne4 14 (by unfold numSlots; omega) (by decide),
      hne3 14 (by unfold numSlots; omega) (by decide), h]; simp [seriesOne]
  have h15_init : evalColSeries fLift ctx 15 K rs5 = seriesOne := by
    have h := evalColSeries_runScan_constNat hv2 (a := 15) (b := 1) (c := 0) (by unfold numSlots; omega) hm
    rw [hs3] at h
    rw [hne5 15 (by unfold numSlots; omega) (by decide), hne4 15 (by unfold numSlots; omega) (by decide), h]; simp [seriesOne]
  have h16_init : evalColSeries fLift ctx 16 K rs5 = uS := by
    have h := evalColSeries_runScan_copy hv3 (a := 16) (b := uSlot) (c := 0) (by unfold numSlots; omega)
    rw [hs4] at h
    rw [hne5 16 (by unfold numSlots; omega) (by decide), h,
      hne3 uSlot (by unfold numSlots; omega) (by omega), hne2 uSlot (by unfold numSlots; omega) (by omega),
      hne1 uSlot (by unfold numSlots; omega) hdu.symm, hne0 uSlot (by unfold numSlots; omega) (by omega)]
  have h17_init : evalColSeries fLift ctx 17 K rs5 = seriesOne := by
    have h := evalColSeries_runScan_constNat hv4 (a := 17) (b := 1) (c := 0) (by unfold numSlots; omega) hm
    rw [hs5] at h; simpa [fLift, seriesOne] using h
  have hsgn_init : evalElem fLift (getSReg c6 2) = 1 := by
    have h2l : 2 < c5.2.2.length := by rw [hv5.1.2.2.2.2.2.2.1]; unfold numSRegs; omega
    dsimp only [c6, oneSRegFn]
    rw [getSReg_setSReg_same h2l, hv5.1.1, modSafe_eq hv.1.2.1.1]
    exact evalElem_rOne fLift hm
  set step : Ctrl × List Row → Ctrl × List Row := fun s =>
    let s' := thetaTruncStepFn dst tSlot uSlot uInvSlot s; (incIRegFn 2 s'.1, s'.2)
  set initSt : Ctrl × List Row := (oneIRegFn 2 c6, rs5)
  have hinv : ∀ n : ℕ,
      let st := step^[n] initSt
      let alg := (thetaTruncFastStep tS uS uiS)^[n] (thetaTruncFastInit uS)
      ValidState ctx (K + 1) B st.1 st.2 ∧
      getIReg st.1 3 = getIReg c 3 ∧
      (∀ sr < numSRegs, 3 ≤ sr → getSReg st.1 sr = getSReg c sr) ∧
      (∀ s < numSlots, s ≠ dst → (s < 14 ∨ 22 ≤ s) →
        evalColSeries fLift ctx s K st.2 = evalColSeries fLift ctx s K rs) ∧
      evalColSeries fLift ctx dst K st.2 = alg.1 ∧
      evalColSeries fLift ctx 14 K st.2 = alg.2.1 ∧
      evalColSeries fLift ctx 15 K st.2 = alg.2.2.1 ∧
      evalColSeries fLift ctx 16 K st.2 = alg.2.2.2.1 ∧
      evalColSeries fLift ctx 17 K st.2 = alg.2.2.2.2.1 ∧
      evalElem fLift (getSReg st.1 2) = alg.2.2.2.2.2 := by
    intro n
    induction n with
    | zero =>
      dsimp only [Function.iterate_zero_apply, initSt, thetaTruncFastInit]
      have h3l : 3 < c6.2.1.length := by rw [hv6.1.2.2.2.1]; unfold numIRegs; omega
      refine ⟨⟨validCtrl_oneIRegFn hv6.1 (by decide), hv6.2⟩, ?_, ?_, hfr_init,
        hdst_init, h14_init, h15_init, h16_init, h17_init, hsgn_init⟩
      · rw [oneIRegFn, getIReg_setIReg_ne h3l (by decide)]
        change getIReg c5 3 = getIReg c 3
        rw [hr5 3 (by unfold numIRegs; omega) (by decide), hr4 3 (by unfold numIRegs; omega) (by decide),
          hr3 3 (by unfold numIRegs; omega) (by decide), hr2 3 (by unfold numIRegs; omega) (by decide),
          hr1 3 (by unfold numIRegs; omega) (by decide), hr0 3 (by unfold numIRegs; omega) (by decide)]
      · intro sr hsr h3
        have hsrl : sr < c5.2.2.length := by rw [hv5.1.2.2.2.2.2.2.1]; exact hsr
        change getSReg (oneSRegFn 2 c5) sr = getSReg c sr
        rw [oneSRegFn, getSReg_setSReg_ne hsrl (by omega), hsr5, hsr4, hsr3, hsr2, hsr1, hsr0]
    | succ n ih =>
      obtain ⟨hvn, hr3n, hsrn, hfrn, hdstn, h14n, h15n, h16n, h17n, hsgnn⟩ := ih
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rcases hst_eq : step^[n] initSt with ⟨cn, rsn⟩
      rw [hst_eq] at hvn hr3n hsrn hfrn hdstn h14n h15n h16n h17n hsgnn
      dsimp only [step]
      have hstep := thetaTruncStepFn_agrees hvn hdst ht hu hui
      rcases hst'_eq : thetaTruncStepFn dst tSlot uSlot uInvSlot (cn, rsn) with ⟨cn', rsn'⟩
      dsimp only at hstep; rw [hst'_eq] at hstep
      have h3l : 3 < cn'.2.1.length := by rw [hstep.1.1.2.2.2.1]; unfold numIRegs; omega
      have hts_eq : evalColSeries fLift ctx tSlot K rsn = tS :=
        hfrn tSlot (by unfold numSlots; omega) hdt.symm (Or.inl ht)
      have hus_eq : evalColSeries fLift ctx uSlot K rsn = uS :=
        hfrn uSlot (by unfold numSlots; omega) hdu.symm (Or.inl hu)
      have huis_eq : evalColSeries fLift ctx uInvSlot K rsn = uiS :=
        hfrn uInvSlot (by unfold numSlots; omega) hdui.symm (Or.inl hui)
      refine ⟨⟨validCtrl_incIRegFn hstep.1.1 (by decide), hstep.1.2⟩,
        by rw [incIRegFn, getIReg_setIReg_ne h3l (by decide),
               hstep.2.1 3 (by unfold numIRegs; omega) (by decide) (by decide), hr3n],
        fun sr hsr h3 => by change getSReg cn' sr = _; rw [hstep.2.2.1 sr hsr h3, hsrn sr hsr h3],
        fun s hs hsd hband => by rw [hstep.2.2.2.1 s hs hsd hband, hfrn s hs hsd hband],
        by rw [hstep.2.2.2.2.1, hts_eq, hus_eq, huis_eq, hdstn, h14n, h15n, h16n, h17n, hsgnn],
        by rw [hstep.2.2.2.2.2.1, hts_eq, hus_eq, huis_eq, hdstn, h14n, h15n, h16n, h17n, hsgnn],
        by rw [hstep.2.2.2.2.2.2.1, hts_eq, hus_eq, huis_eq, hdstn, h14n, h15n, h16n, h17n, hsgnn],
        by rw [hstep.2.2.2.2.2.2.2.1, hts_eq, hus_eq, huis_eq, hdstn, h14n, h15n, h16n, h17n, hsgnn],
        by rw [hstep.2.2.2.2.2.2.2.2.1, hts_eq, hus_eq, huis_eq, hdstn, h14n, h15n, h16n, h17n, hsgnn],
        by change evalElem fLift (getSReg cn' 2) = _
           rw [hstep.2.2.2.2.2.2.2.2.2, hts_eq, hus_eq, huis_eq, hdstn, h14n, h15n, h16n, h17n, hsgnn]⟩
  have hfin := hinv K
  rw [hL4, Nat.add_sub_cancel]
  exact ⟨hfin.1, hfin.2.1, hfin.2.2.1, hfin.2.2.2.1, hfin.2.2.2.2.1⟩

end ThetaVM

/-! ## Section 3: Space-Bounded `seriesRevFn` (`Realizes ... 4`) -/

section SeriesRevVM

/-- Control-only update for one step of `seriesRevFn`:
if `ireg 3 = 1` then `sreg 3 := sreg 5` (`c1Inv`), else `sreg 3 := -(sreg 5 * sreg 0)`. -/
def seriesRevCtrlFn (c : Ctrl) : Ctrl :=
  let M := modSafe c.1.1
  let corr := if getIReg c 3 = 1 then getSReg c 5
              else rNeg M (rMulSafe M c.1.2 (getSReg c 5) (getSReg c 0))
  setSReg c 3 corr

lemma validPres_seriesRevCtrl : ValidPres (fun st => (seriesRevCtrlFn st.1, st.2)) := by
  intro ctx L B c rs hv
  have hM := hv.1.2.1.1
  have hMs : modSafe c.1.1 = ctx.1 := by rw [hv.1.1, modSafe_eq hM]
  unfold seriesRevCtrlFn; dsimp only; rw [hMs, hv.1.1]
  refine ⟨validCtrl_setSReg hv.1 ?_, hv.2⟩
  split_ifs
  · exact getSReg_valid hv.1 5
  · exact rNeg_valid hM (rMulSafe_valid hM (getSReg c 5) (getSReg c 0)).1

lemma realizes_seriesRevCtrl : Realizes (fun st => (seriesRevCtrlFn st.1, st.2)) 0 := by
  refine Realizes.of_ctrl ?_
  have hM := P_modSafe (P_self (A := Ctrl)).fst.fst
  have hrem := (P_self (A := Ctrl)).fst.snd
  have hcond := (P_getIReg P_self 3).eq (P.const _ 1)
  have hcorr := hcond.ite (P_getSReg P_self 5)
    (P_rNeg hM (P_rMulSafe hM hrem (P_getSReg P_self 5) (P_getSReg P_self 0)))
  exact P_setSReg P_self 3 hcorr

/-- One degree-`m` (`m = ireg 3`) step of `seriesRevFn`:
input `t` in slot `0`, accumulator `S` in slot `1`, `c1Inv` in `sreg 5`, scratch slots `10, 11, 12`. -/
def seriesRevStepFn : Ctrl × List Row → Ctrl × List Row :=
  (runScanFn 12 1 3 3) ∘
  (fun st => (seriesRevCtrlFn st.1, st.2)) ∘
  (runScanFn 10 10 3 0) ∘
  (seriesCompFn 10 0 1 11 12)

/-- Full space-bounded AoS `seriesRevFn` (`Realizes ... 4`):
given `t` in slot `0` and `c1Inv` in `sreg 5`, writes `seriesRev t c1Inv` into slot `1`. -/
def seriesRevFn : Ctrl × List Row → Ctrl × List Row :=
  (forReg1UpFn 3 seriesRevStepFn) ∘ (runScanFn 0 1 0 0)

theorem validPres_seriesRevStep : ValidPres seriesRevStepFn :=
  (ValidPres.runScan 12 1 3 3).compR
    (validPres_seriesRevCtrl.compR
      ((ValidPres.runScan 10 10 3 0).compR (validPres_seriesComp 10 0 1 11 12)))

theorem validPres_seriesRev : ValidPres seriesRevFn :=
  (ValidPres.forReg1Up (by decide) validPres_seriesRevStep).compR (ValidPres.runScan 0 1 0 0)

private lemma seriesCompFn_keep_ireg3_local {dst f g tmp ms : ℕ} {ctx : RingCtx} {L B : ℕ}
    {c0 : Ctrl} {rs0 : List Row} (h0 : ValidState ctx L B c0 rs0) :
    getIReg (seriesCompFn dst f g tmp ms (c0, rs0)).1 3 = getIReg c0 3 := by
  unfold seriesCompFn forRegDownFn
  dsimp only [Function.comp_apply]
  set p1 : Ctrl × List Row := (lastIRegFn 8 c0, rs0)
  set p2 := runScanFn 10 f 8 0 p1
  set p3 := runScanFn 2 dst 0 0 p2
  set initSt : Ctrl × List Row := (lastIRegFn 2 p3.1, p3.2)
  have hv_i1 : ValidState ctx L B p1.1 p1.2 := ⟨validCtrl_lastIRegFn h0.1 (by decide), h0.2⟩
  have hv_i2 : ValidState ctx L B p2.1 p2.2 := ValidPres.runScan 10 f 8 0 ctx L B p1.1 p1.2 hv_i1
  have hv_i3 : ValidState ctx L B p3.1 p3.2 := ValidPres.runScan 2 dst 0 0 ctx L B p2.1 p2.2 hv_i2
  have hinit_3 : getIReg initSt.1 3 = getIReg c0 3 := by
    have h3l3 : 3 < p3.1.2.1.length := by rw [hv_i3.1.2.2.2.1]; unfold numIRegs; omega
    have h3l0 : 3 < c0.2.1.length := by rw [h0.1.2.2.2.1]; unfold numIRegs; omega
    dsimp only [initSt]
    rw [lastIRegFn, getIReg_setIReg_ne h3l3 (by decide),
      runScanFn_getIReg_ne 2 dst 0 0 hv_i2 (by unfold numIRegs; omega) (by decide),
      runScanFn_getIReg_ne 10 f 8 0 hv_i1 (by unfold numIRegs; omega) (by decide)]
    dsimp only [p1]
    rw [lastIRegFn, getIReg_setIReg_ne h3l0 (by decide)]
  set step : Ctrl × List Row → Ctrl × List Row := fun s =>
    ((runScanFn 19 dst 0 0) ∘ (runScanFn 10 f 2 0) ∘ (runScanFn 1 dst tmp 0) ∘
      (seriesMulFn tmp dst g ms)) (decIRegFn 2 s.1, s.2)
  have haux : ∀ n, ValidState ctx L B (step^[n] initSt).1 (step^[n] initSt).2 ∧
      getIReg (step^[n] initSt).1 3 = getIReg c0 3 := by
    intro n
    induction n with
    | zero => exact ⟨⟨validCtrl_lastIRegFn hv_i3.1 (by decide), hv_i3.2⟩, hinit_3⟩
    | succ n ih =>
      obtain ⟨hvn, hr3n⟩ := ih
      rw [Function.iterate_succ_apply']
      set sn := step^[n] initSt
      dsimp only [step, Function.comp_apply]
      set q0 : Ctrl × List Row := (decIRegFn 2 sn.1, sn.2)
      set q1 := seriesMulFn tmp dst g ms q0
      set q2 := runScanFn 1 dst tmp 0 q1
      set q3 := runScanFn 10 f 2 0 q2
      set q4 := runScanFn 19 dst 0 0 q3
      have hvd : ValidState ctx L B q0.1 q0.2 := ⟨validCtrl_decIRegFn hvn.1 (by decide), hvn.2⟩
      have hs1 : ValidState ctx L B q1.1 q1.2 := validPres_seriesMul tmp dst g ms ctx L B q0.1 q0.2 hvd
      have hs2 : ValidState ctx L B q2.1 q2.2 := ValidPres.runScan 1 dst tmp 0 ctx L B q1.1 q1.2 hs1
      have hs3 : ValidState ctx L B q3.1 q3.2 := ValidPres.runScan 10 f 2 0 ctx L B q2.1 q2.2 hs2
      have hs4 : ValidState ctx L B q4.1 q4.2 := ValidPres.runScan 19 dst 0 0 ctx L B q3.1 q3.2 hs3
      have h3l : 3 < sn.1.2.1.length := by rw [hvn.1.2.2.2.1]; unfold numIRegs; omega
      refine ⟨hs4, ?_⟩
      rw [runScanFn_getIReg_ne 19 dst 0 0 hs3 (by unfold numIRegs; omega) (by decide),
        runScanFn_getIReg_ne 10 f 2 0 hs2 (by unfold numIRegs; omega) (by decide),
        runScanFn_getIReg_ne 1 dst tmp 0 hs1 (by unfold numIRegs; omega) (by decide),
        seriesMulFn_getIReg_ne hvd (by unfold numIRegs; omega) (by decide) (by decide)]
      dsimp only [q0]
      rw [decIRegFn, getIReg_setIReg_ne h3l (by decide), hr3n]
  exact (haux (getIReg p3.1 4 - 1)).2

theorem realizes_seriesRev : Realizes seriesRevFn 4 := by
  have hstep : Realizes seriesRevStepFn 3 := by
    unfold seriesRevStepFn
    have h1 := rSeq (d := 3) (Realizes.runScan 10 10 3 0) (realizes_seriesComp 10 0 1 11 12)
      (validPres_seriesComp 10 0 1 11 12)
    have p1 := (ValidPres.runScan 10 10 3 0).compR (validPres_seriesComp 10 0 1 11 12)
    have h2 := rSeq (d := 3) realizes_seriesRevCtrl h1 p1
    have p2 := validPres_seriesRevCtrl.compR p1
    simpa only [Function.comp_assoc] using rSeq (d := 3) (Realizes.runScan 12 1 3 3) h2 p2
  have hkeep : ∀ ctx L B c rs, ValidState ctx L B c rs → getIReg (seriesRevStepFn (c, rs)).1 3 = getIReg c 3 := by
    intro ctx L B
    have hsc : ∀ op a b d, ∀ c0 rs0, ValidState ctx L B c0 rs0 →
        getIReg (runScanFn op a b d (c0, rs0)).1 3 = getIReg c0 3 :=
      fun op a b d _ _ h0 => runScanFn_getIReg_ne op a b d h0 (by unfold numIRegs; omega) (by decide)
    unfold seriesRevStepFn
    have p1 := validPres_seriesComp 10 0 1 11 12
    have p2 := (ValidPres.runScan 10 10 3 0).compR p1
    have p3 := validPres_seriesRevCtrl.compR p2
    exact keep_ireg_comp p3 (hsc _ _ _ _)
      (keep_ireg_comp p2 (fun _ _ _ => rfl)
        (keep_ireg_comp p1 (hsc _ _ _ _) (fun _ _ h0 => seriesCompFn_keep_ireg3_local h0)))
  unfold seriesRevFn
  exact rSeq (d := 4)
    (Realizes.forReg1Up (by unfold numIRegs; omega) (by decide) hstep validPres_seriesRevStep hkeep)
    (Realizes.runScan 0 1 0 0) (ValidPres.runScan 0 1 0 0)

/-- **Exact Agreement of `seriesRevFn` with `ChartSeedLinear.seriesRev`**! -/
theorem seriesRevFn_agrees {ctx : RingCtx} {K B : ℕ} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs) :
    let st := seriesRevFn (c, rs)
    let fLift := ctxPoly ctx.1 ctx.2
    ValidState ctx (K + 1) B st.1 st.2 ∧
    evalColSeries fLift ctx 0 K st.2 = evalColSeries fLift ctx 0 K rs ∧
    evalColSeries fLift ctx 1 K st.2 =
      seriesRev (evalColSeries fLift ctx 0 K rs) (evalElem fLift (getSReg c 5)) := by
  unfold seriesRevFn forReg1UpFn
  dsimp only [Function.comp_apply]
  set fLift := ctxPoly ctx.1 ctx.2
  set tS := evalColSeries fLift ctx 0 K rs
  set c1Inv := evalElem fLift (getSReg c 5)
  rcases hs0 : runScanFn 0 1 0 0 (c, rs) with ⟨c0, rs0⟩
  obtain ⟨hv0, _, hsr0, hne0⟩ := step_runScan_pure hv hs0 (by omega) (by omega)
  have hL4 : getIReg c0 4 = K + 1 := hv0.1.2.2.2.2.2.1
  have h1_0 : evalColSeries fLift ctx 1 K rs0 = seriesZero := by
    have h := evalColSeries_runScan_zero hv (a := 1) (b := 0) (c := 0) (by unfold numSlots; omega)
    rwa [hs0] at h
  set step : Ctrl × List Row → Ctrl × List Row := fun s =>
    let s' := seriesRevStepFn s; (incIRegFn 3 s'.1, s'.2)
  set initSt : Ctrl × List Row := (oneIRegFn 3 c0, rs0)
  have hinv : ∀ n ≤ K,
      let st := step^[n] initSt
      ValidState ctx (K + 1) B st.1 st.2 ∧
      getIReg st.1 3 = n + 1 ∧
      evalElem fLift (getSReg st.1 5) = c1Inv ∧
      evalColSeries fLift ctx 0 K st.2 = tS ∧
      evalColSeries fLift ctx 1 K st.2 =
        (if n = 0 then seriesZero else seriesRevAux tS c1Inv n) := by
    intro n hn
    induction n with
    | zero =>
      dsimp only [Function.iterate_zero_apply, initSt]
      have h3l : 3 < c0.2.1.length := by rw [hv0.1.2.2.2.1]; unfold numIRegs; omega
      refine ⟨⟨validCtrl_oneIRegFn hv0.1 (by decide), hv0.2⟩, ?_, ?_, ?_, by simp [h1_0]⟩
      · rw [oneIRegFn, getIReg_setIReg_same h3l, hL4, if_pos (Nat.succ_pos K)]
      · change evalElem fLift (getSReg c0 5) = c1Inv; rw [hsr0]
      · exact hne0 0 (by unfold numSlots; omega) (by decide)
    | succ n ih =>
      obtain ⟨hvn, hr3n, hc1n, ht0n, hS1n⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      rcases hst_eq : step^[n] initSt with ⟨cn, rsn⟩
      rw [hst_eq] at hvn hr3n hc1n ht0n hS1n
      dsimp only [step, seriesRevStepFn, Function.comp_apply]
      rcases h1 : seriesCompFn 10 0 1 11 12 (cn, rsn) with ⟨c1, rs1⟩
      rcases h2 : runScanFn 10 10 3 0 (c1, rs1) with ⟨c2, rs2⟩
      set c3 := seriesRevCtrlFn c2
      rcases h4 : runScanFn 12 1 3 3 (c3, rs2) with ⟨c4, rs4⟩
      obtain ⟨hv1, hr1, hsr1, hval1, hne1⟩ := step_seriesComp hvn h1
      have hr3_c1 : getIReg c1 3 = n + 1 := by
        rw [hr1 3 (by unfold numIRegs; omega) (by decide) (by decide) (by decide) (by decide), hr3n]
      obtain ⟨hv2, hrs2, hr2, hsr2, hread2⟩ := step_runScan_readAt hv1 h2 (hidx := by rw [hr3_c1]; omega)
      have hv3 : ValidState ctx (K + 1) B c3 rs2 := validPres_seriesRevCtrl ctx (K + 1) B c2 rs2 hv2
      obtain ⟨hv4, hr4, hsr4, hne4⟩ := step_runScan_pure hv3 h4 (by omega) (by omega)
      have hr3_c2 : getIReg c2 3 = n + 1 := by
        rw [hr2 3 (by unfold numIRegs; omega) (by decide), hr3_c1]
      have hr3_c4 : getIReg c4 3 = n + 1 := by
        rw [hr4 3 (by unfold numIRegs; omega) (by decide)]
        exact hr3_c2
      have h3l4 : 3 < c4.2.1.length := by rw [hv4.1.2.2.2.1]; unfold numIRegs; omega
      have h5l2 : 5 < c2.2.2.length := by rw [hv2.1.2.2.2.2.2.2.1]; unfold numSRegs; omega
      have h3s2 : 3 < c2.2.2.length := by rw [hv2.1.2.2.2.2.2.2.1]; unfold numSRegs; omega
      have hc1_c2 : evalElem fLift (getSReg c2 5) = c1Inv := by
        rw [hsr2 5 (by unfold numSRegs; omega) (by decide),
          hsr1 5 (by unfold numSRegs; omega) (by decide) (by decide), hc1n]
      have hadd := evalColSeries_runScan_writeAddAt hv3 (a := 1) (b := 3) (c := 3)
        (by unfold numSlots; omega) (by unfold numIRegs; omega) (by decide)
      rw [h4] at hadd
      have hupd : evalColSeries fLift ctx 1 K rs4 =
          seriesUpdateAdd (evalColSeries fLift ctx 1 K rsn) (n + 1) (evalElem fLift (getSReg c3 3)) := by
        have h1_eq : evalColSeries fLift ctx 1 K rs1 = evalColSeries fLift ctx 1 K rsn :=
          hne1 1 (by unfold numSlots; omega) (by decide) (by decide) (by decide)
        have hr3_c3 : getIReg c3 3 = n + 1 := hr3_c2
        rw [hadd, hrs2, h1_eq, hr3_c3]
      have hcorr_c3 : evalElem fLift (getSReg c3 3) =
          if n = 0 then c1Inv
          else -c1Inv * seriesComp tS (evalColSeries fLift ctx 1 K rsn) ⟨n + 1, by omega⟩ := by
        dsimp only [c3, seriesRevCtrlFn]
        have hMs : modSafe c2.1.1 = ctx.1 := by rw [hv2.1.1, modSafe_eq hv.1.2.1.1]
        rw [getSReg_setSReg_same h3s2, hr3_c2, hMs, hv2.1.1]
        cases n with
        | zero => simp [hc1_c2]
        | succ n' =>
          rw [if_neg (by omega), if_neg (by omega)]
          rw [evalElem_rNeg hv.1.2.1.1,
            evalElem_rMulSafe hv.1.2.1.1 (getSReg_valid hv2.1 0).1,
            hc1_c2, hread2, hr3_c1]
          have h10 := congrFun hval1 ⟨n' + 2, by omega⟩
          change evalElem fLift (readEntry ctx rs1 (n' + 2) 10) =
            seriesComp (evalColSeries fLift ctx 0 K rsn) (evalColSeries fLift ctx 1 K rsn) ⟨n' + 2, by omega⟩ at h10
          rw [h10, ht0n]; ring
      have h4_c4 : getIReg c4 4 = K + 1 := hv4.1.2.2.2.2.2.1
      refine ⟨⟨validCtrl_incIRegFn hv4.1 (by decide), hv4.2⟩, ?_, ?_, ?_, ?_⟩
      · rw [incIRegFn, getIReg_setIReg_same h3l4, h4_c4, hr3_c4, if_pos (by omega)]
      · change evalElem fLift (getSReg c4 5) = c1Inv
        rw [hsr4]; dsimp only [c3, seriesRevCtrlFn]
        rw [getSReg_setSReg_ne h5l2 (by decide), hc1_c2]
      · rw [hne4 0 (by unfold numSlots; omega) (by decide), hrs2,
          hne1 0 (by unfold numSlots; omega) (by decide) (by decide) (by decide), ht0n]
      · rw [if_neg (Nat.succ_ne_zero n), hupd, hcorr_c3, hS1n]
        cases n with
        | zero =>
          funext j
          simp only [Nat.zero_add, ↓reduceIte, seriesUpdateAdd, seriesZero, seriesRevAux]
          split_ifs <;> simp
        | succ n' =>
          rw [if_neg (Nat.succ_ne_zero n'), if_neg (Nat.succ_ne_zero n')]
          simp only [seriesRevAux, dif_pos (show n' + 1 + 1 < K + 1 by omega)]
  have hfin := hinv K le_rfl
  rw [hL4, Nat.add_sub_cancel]
  refine ⟨hfin.1, hfin.2.2.2.1, ?_⟩
  rw [hfin.2.2.2.2]
  cases K with
  | zero =>
    funext j
    simp [seriesRev, seriesRevAux]
  | succ K' =>
    rw [if_neg (Nat.succ_ne_zero K')]
    rfl

end SeriesRevVM

/-! ## Section 4: Space-Bounded `quadHenselFn` (`Realizes ... 3`) -/

section QuadHenselVM

/-- Control-only update for `quadHenselFn`: `sreg 3 := -(sreg 5 * sreg 0)`. -/
def quadHenselCtrlFn (c : Ctrl) : Ctrl :=
  let M := modSafe c.1.1
  setSReg c 3 (rNeg M (rMulSafe M c.1.2 (getSReg c 5) (getSReg c 0)))

lemma validPres_quadHenselCtrl : ValidPres (fun st => (quadHenselCtrlFn st.1, st.2)) := by
  intro ctx L B c rs hv
  have hM := hv.1.2.1.1
  have hMs : modSafe c.1.1 = ctx.1 := by rw [hv.1.1, modSafe_eq hM]
  unfold quadHenselCtrlFn; dsimp only; rw [hMs, hv.1.1]
  exact ⟨validCtrl_setSReg hv.1
    (rNeg_valid hM (rMulSafe_valid hM (getSReg c 5) (getSReg c 0)).1), hv.2⟩

lemma realizes_quadHenselCtrl : Realizes (fun st => (quadHenselCtrlFn st.1, st.2)) 0 := by
  refine Realizes.of_ctrl ?_
  have hM := P_modSafe (P_self (A := Ctrl)).fst.fst
  have hrem := (P_self (A := Ctrl)).fst.snd
  exact P_setSReg P_self 3 (P_rNeg hM (P_rMulSafe hM hrem (P_getSReg P_self 5) (P_getSReg P_self 0)))

/-- One degree-`m` (`m = ireg 3`) step of `quadHenselFn`:
inputs `L` in slot `0`, `N` in slot `1`, accumulator `Y` in slot `2`, `u0` in `sreg 5`,
scratch slots `10, 11, 12, 15`. -/
def quadHenselStepFn : Ctrl × List Row → Ctrl × List Row :=
  (runScanFn 12 2 3 3) ∘
  (fun st => (quadHenselCtrlFn st.1, st.2)) ∘
  (runScanFn 10 12 3 0) ∘
  (runScanFn 4 12 12 1) ∘
  (runScanFn 3 12 10 11) ∘
  (seriesMulFn 11 0 2 15) ∘
  (seriesMulFn 10 2 2 15)

/-- Full space-bounded AoS `quadHenselFn` (`Realizes ... 3`):
given `L` in slot `0`, `N` in slot `1`, `r0` in `sreg 4`, `u0` in `sreg 5`,
writes `quadHensel L N r0 u0` into slot `2`. -/
def quadHenselFn : Ctrl × List Row → Ctrl × List Row :=
  (forReg1UpFn 3 quadHenselStepFn) ∘ (runScanFn 2 2 4 0)

theorem validPres_quadHenselStep : ValidPres quadHenselStepFn :=
  (ValidPres.runScan 12 2 3 3).compR
    (validPres_quadHenselCtrl.compR
      ((ValidPres.runScan 10 12 3 0).compR
        ((ValidPres.runScan 4 12 12 1).compR
          ((ValidPres.runScan 3 12 10 11).compR
            ((validPres_seriesMul 11 0 2 15).compR (validPres_seriesMul 10 2 2 15))))))

theorem validPres_quadHensel : ValidPres quadHenselFn :=
  (ValidPres.forReg1Up (by decide) validPres_quadHenselStep).compR (ValidPres.runScan 2 2 4 0)

theorem realizes_quadHensel : Realizes quadHenselFn 3 := by
  have hstep : Realizes quadHenselStepFn 2 := by
    unfold quadHenselStepFn
    have h1 := rSeq (d := 2) (realizes_seriesMul 11 0 2 15) (realizes_seriesMul 10 2 2 15)
      (validPres_seriesMul 10 2 2 15)
    have p1 := (validPres_seriesMul 11 0 2 15).compR (validPres_seriesMul 10 2 2 15)
    have h2 := rSeq (d := 2) (Realizes.runScan 3 12 10 11) h1 p1
    have p2 := (ValidPres.runScan 3 12 10 11).compR p1
    have h3 := rSeq (d := 2) (Realizes.runScan 4 12 12 1) h2 p2
    have p3 := (ValidPres.runScan 4 12 12 1).compR p2
    have h4 := rSeq (d := 2) (Realizes.runScan 10 12 3 0) h3 p3
    have p4 := (ValidPres.runScan 10 12 3 0).compR p3
    have h5 := rSeq (d := 2) realizes_quadHenselCtrl h4 p4
    have p5 := validPres_quadHenselCtrl.compR p4
    simpa only [Function.comp_assoc] using rSeq (d := 2) (Realizes.runScan 12 2 3 3) h5 p5
  have hkeep : ∀ ctx L B c rs, ValidState ctx L B c rs → getIReg (quadHenselStepFn (c, rs)).1 3 = getIReg c 3 := by
    intro ctx L B
    have hsc : ∀ op a b d, ∀ c0 rs0, ValidState ctx L B c0 rs0 →
        getIReg (runScanFn op a b d (c0, rs0)).1 3 = getIReg c0 3 :=
      fun op a b d _ _ h0 => runScanFn_getIReg_ne op a b d h0 (by unfold numIRegs; omega) (by decide)
    have hmul : ∀ d a b s, ∀ c0 rs0, ValidState ctx L B c0 rs0 →
        getIReg (seriesMulFn d a b s (c0, rs0)).1 3 = getIReg c0 3 :=
      fun _ _ _ _ _ _ h0 => seriesMulFn_getIReg_ne h0 (by unfold numIRegs; omega) (by decide) (by decide)
    unfold quadHenselStepFn
    have p1 := validPres_seriesMul 10 2 2 15
    have p2 := (validPres_seriesMul 11 0 2 15).compR p1
    have p3 := (ValidPres.runScan 3 12 10 11).compR p2
    have p4 := (ValidPres.runScan 4 12 12 1).compR p3
    have p5 := (ValidPres.runScan 10 12 3 0).compR p4
    have p6 := validPres_quadHenselCtrl.compR p5
    exact keep_ireg_comp p6 (hsc _ _ _ _)
      (keep_ireg_comp p5 (fun _ _ _ => rfl)
        (keep_ireg_comp p4 (hsc _ _ _ _)
          (keep_ireg_comp p3 (hsc _ _ _ _)
            (keep_ireg_comp p2 (hsc _ _ _ _)
              (keep_ireg_comp p1 (hmul _ _ _ _) (hmul _ _ _ _))))))
  unfold quadHenselFn
  exact rSeq (d := 3)
    (Realizes.forReg1Up (by unfold numIRegs; omega) (by decide) hstep validPres_quadHenselStep hkeep)
    (Realizes.runScan 2 2 4 0) (ValidPres.runScan 2 2 4 0)

/-- **Exact Agreement of `quadHenselFn` with `ChartSeedLinear.quadHensel`**! -/
theorem quadHenselFn_agrees {ctx : RingCtx} {K B : ℕ} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs) :
    let st := quadHenselFn (c, rs)
    let fLift := ctxPoly ctx.1 ctx.2
    ValidState ctx (K + 1) B st.1 st.2 ∧
    evalColSeries fLift ctx 0 K st.2 = evalColSeries fLift ctx 0 K rs ∧
    evalColSeries fLift ctx 1 K st.2 = evalColSeries fLift ctx 1 K rs ∧
    evalColSeries fLift ctx 2 K st.2 =
      quadHensel (evalColSeries fLift ctx 0 K rs) (evalColSeries fLift ctx 1 K rs)
        (evalElem fLift (getSReg c 4)) (evalElem fLift (getSReg c 5)) := by
  unfold quadHenselFn forReg1UpFn
  dsimp only [Function.comp_apply]
  set fLift := ctxPoly ctx.1 ctx.2
  set LS := evalColSeries fLift ctx 0 K rs
  set NS := evalColSeries fLift ctx 1 K rs
  set r0 := evalElem fLift (getSReg c 4)
  set u0 := evalElem fLift (getSReg c 5)
  rcases hs0 : runScanFn 2 2 4 0 (c, rs) with ⟨c0, rs0⟩
  obtain ⟨hv0, _, hsr0, hne0⟩ := step_runScan_pure hv hs0 (by omega) (by omega)
  have hL4 : getIReg c0 4 = K + 1 := hv0.1.2.2.2.2.2.1
  have h2_0 : evalColSeries fLift ctx 2 K rs0 = seriesConst r0 := by
    have h := evalColSeries_runScan_constSReg hv (a := 2) (b := 4) (c := 0) (by unfold numSlots; omega)
    rwa [hs0] at h
  set step : Ctrl × List Row → Ctrl × List Row := fun s =>
    let s' := quadHenselStepFn s; (incIRegFn 3 s'.1, s'.2)
  set initSt : Ctrl × List Row := (oneIRegFn 3 c0, rs0)
  have hinv : ∀ n ≤ K,
      let st := step^[n] initSt
      ValidState ctx (K + 1) B st.1 st.2 ∧
      getIReg st.1 3 = n + 1 ∧
      evalElem fLift (getSReg st.1 5) = u0 ∧
      evalColSeries fLift ctx 0 K st.2 = LS ∧
      evalColSeries fLift ctx 1 K st.2 = NS ∧
      evalColSeries fLift ctx 2 K st.2 = quadHenselAux LS NS r0 u0 n := by
    intro n hn
    induction n with
    | zero =>
      dsimp only [Function.iterate_zero_apply, initSt, quadHenselAux]
      have h3l : 3 < c0.2.1.length := by rw [hv0.1.2.2.2.1]; unfold numIRegs; omega
      refine ⟨⟨validCtrl_oneIRegFn hv0.1 (by decide), hv0.2⟩, ?_, ?_, ?_, ?_, h2_0⟩
      · rw [oneIRegFn, getIReg_setIReg_same h3l, hL4, if_pos (Nat.succ_pos K)]
      · change evalElem fLift (getSReg c0 5) = u0; rw [hsr0]
      · exact hne0 0 (by unfold numSlots; omega) (by decide)
      · exact hne0 1 (by unfold numSlots; omega) (by decide)
    | succ n ih =>
      obtain ⟨hvn, hr3n, hu0n, hLn, hNn, hYn⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      rcases hst_eq : step^[n] initSt with ⟨cn, rsn⟩
      rw [hst_eq] at hvn hr3n hu0n hLn hNn hYn
      dsimp only [step, quadHenselStepFn, Function.comp_apply]
      rcases h1 : seriesMulFn 10 2 2 15 (cn, rsn) with ⟨c1, rs1⟩
      rcases h2 : seriesMulFn 11 0 2 15 (c1, rs1) with ⟨c2, rs2⟩
      rcases h3 : runScanFn 3 12 10 11 (c2, rs2) with ⟨c3, rs3⟩
      rcases h4 : runScanFn 4 12 12 1 (c3, rs3) with ⟨c4, rs4⟩
      rcases h5 : runScanFn 10 12 3 0 (c4, rs4) with ⟨c5, rs5⟩
      set c6 := quadHenselCtrlFn c5
      rcases h7 : runScanFn 12 2 3 3 (c6, rs5) with ⟨c7, rs7⟩
      obtain ⟨hv1, hr1, hsr1, hval1, hne1⟩ := step_seriesMul hvn h1
      obtain ⟨hv2, hr2, hsr2, hval2, hne2⟩ := step_seriesMul hv1 h2
      obtain ⟨hv3, hr3, hsr3, hne3⟩ := step_runScan_pure hv2 h3 (by omega) (by omega)
      obtain ⟨hv4, hr4, hsr4, hne4⟩ := step_runScan_pure hv3 h4 (by omega) (by omega)
      have hr3_c4 : getIReg c4 3 = n + 1 := by
        rw [hr4 3 (by unfold numIRegs; omega) (by decide), hr3 3 (by unfold numIRegs; omega) (by decide),
          hr2 3 (by unfold numIRegs; omega) (by decide) (by decide),
          hr1 3 (by unfold numIRegs; omega) (by decide) (by decide), hr3n]
      obtain ⟨hv5, hrs5, hr5, hsr5, hread5⟩ := step_runScan_readAt hv4 h5 (hidx := by rw [hr3_c4]; omega)
      have hv6 : ValidState ctx (K + 1) B c6 rs5 := validPres_quadHenselCtrl ctx (K + 1) B c5 rs5 hv5
      obtain ⟨hv7, hr7, hsr7, hne7⟩ := step_runScan_pure hv6 h7 (by omega) (by omega)
      have hr3_c5 : getIReg c5 3 = n + 1 := by
        rw [hr5 3 (by unfold numIRegs; omega) (by decide), hr3_c4]
      have h3l7 : 3 < c7.2.1.length := by rw [hv7.1.2.2.2.1]; unfold numIRegs; omega
      have h5l5 : 5 < c5.2.2.length := by rw [hv5.1.2.2.2.2.2.2.1]; unfold numSRegs; omega
      have h3s5 : 3 < c5.2.2.length := by rw [hv5.1.2.2.2.2.2.2.1]; unfold numSRegs; omega
      have hu0_c5 : evalElem fLift (getSReg c5 5) = u0 := by
        rw [hsr5 5 (by unfold numSRegs; omega) (by decide), hsr4, hsr3,
          hsr2 5 (by unfold numSRegs; omega) (by decide) (by decide),
          hsr1 5 (by unfold numSRegs; omega) (by decide) (by decide), hu0n]
      have hfr4 : ∀ s < numSlots, s < 10 →
          evalColSeries fLift ctx s K rs4 = evalColSeries fLift ctx s K rsn := fun s hs hlt => by
        rw [hne4 s hs (by omega), hne3 s hs (by omega), hne2 s hs (by omega) (by omega),
          hne1 s hs (by omega) (by omega)]
      have hres12 : evalColSeries fLift ctx 12 K rs4 =
          seriesSub (seriesAdd (seriesMul (evalColSeries fLift ctx 2 K rsn) (evalColSeries fLift ctx 2 K rsn))
            (seriesMul LS (evalColSeries fLift ctx 2 K rsn))) NS := by
        have h12_3 := evalColSeries_runScan_add hv2 (a := 12) (b := 10) (c := 11) (by unfold numSlots; omega)
        rw [h3] at h12_3
        have h12_4 := evalColSeries_runScan_sub hv3 (a := 12) (b := 12) (c := 1) (by unfold numSlots; omega)
        rw [h4] at h12_4
        rw [h12_4, h12_3, hne2 10 (by unfold numSlots; omega) (by decide) (by decide), hval1, hval2,
          hne1 0 (by unfold numSlots; omega) (by decide) (by decide),
          hne1 2 (by unfold numSlots; omega) (by decide) (by decide),
          hne3 1 (by unfold numSlots; omega) (by decide),
          hne2 1 (by unfold numSlots; omega) (by decide) (by decide),
          hne1 1 (by unfold numSlots; omega) (by decide) (by decide), hLn, hNn]
      have hcorr_c6 : evalElem fLift (getSReg c6 3) =
          -u0 * (seriesSub (seriesAdd (seriesMul (quadHenselAux LS NS r0 u0 n) (quadHenselAux LS NS r0 u0 n))
            (seriesMul LS (quadHenselAux LS NS r0 u0 n))) NS) ⟨n + 1, by omega⟩ := by
        dsimp only [c6, quadHenselCtrlFn]
        have hMs : modSafe c5.1.1 = ctx.1 := by rw [hv5.1.1, modSafe_eq hv.1.2.1.1]
        rw [getSReg_setSReg_same h3s5, hMs, hv5.1.1, evalElem_rNeg hv.1.2.1.1,
          evalElem_rMulSafe hv.1.2.1.1 (getSReg_valid hv5.1 0).1,
          hu0_c5, hread5, hr3_c4]
        have h12j := congrFun hres12 ⟨n + 1, by omega⟩
        simp only [evalColSeries] at h12j
        rw [h12j, hYn]; ring
      have hadd := evalColSeries_runScan_writeAddAt hv6 (a := 2) (b := 3) (c := 3)
        (by unfold numSlots; omega) (by unfold numIRegs; omega) (by decide)
      rw [h7] at hadd
      have h4_c7 : getIReg c7 4 = K + 1 := hv7.1.2.2.2.2.2.1
      have hr3_c6 : getIReg c6 3 = n + 1 := hr3_c5
      refine ⟨⟨validCtrl_incIRegFn hv7.1 (by decide), hv7.2⟩, ?_, ?_, ?_, ?_, ?_⟩
      · rw [incIRegFn, getIReg_setIReg_same h3l7, h4_c7,
          hr7 3 (by unfold numIRegs; omega) (by decide), hr3_c6, if_pos (by omega)]
      · change evalElem fLift (getSReg c7 5) = u0
        rw [hsr7]; dsimp only [c6, quadHenselCtrlFn]
        rw [getSReg_setSReg_ne h5l5 (by decide), hu0_c5]
      · rw [hne7 0 (by unfold numSlots; omega) (by decide), hrs5, hfr4 0 (by unfold numSlots; omega) (by omega), hLn]
      · rw [hne7 1 (by unfold numSlots; omega) (by decide), hrs5, hfr4 1 (by unfold numSlots; omega) (by omega), hNn]
      · rw [hadd, hrs5, hfr4 2 (by unfold numSlots; omega) (by omega), hYn, hr3_c6, hcorr_c6]
        change seriesUpdateAdd (quadHenselAux LS NS r0 u0 n) (n + 1) _ =
          seriesUpdateAdd (quadHenselAux LS NS r0 u0 n) (n + 1)
            (-u0 * (if h : n + 1 < K + 1 then _ else 0))
        rw [dif_pos (show n + 1 < K + 1 by omega)]
  have hfin := hinv K le_rfl
  rw [hL4, Nat.add_sub_cancel]
  exact ⟨hfin.1, hfin.2.2.2.1, hfin.2.2.2.2.1, hfin.2.2.2.2.2⟩

end QuadHenselVM

/-! ## Section 5: Space-Bounded `chartLiftFn` (`Realizes ... 4`) -/

section ChartLiftVM

/-- Pure `BinaryPT.P` 3×3 adjugate Jacobian solver on `Ctrl`:
reads `u = sreg 4`, `uInv = sreg 5`, `detInv = sreg 6`,
residuals `(r0, r1, r2) = (sreg 3, sreg 7, sreg 2)`,
and writes `(d0, d1, d2) = chartJacSolve u uInv detInv r0 r1 r2` into `(sreg 3, sreg 7, sreg 2)`. -/
def chartJacSolveCtrlFn (c : Ctrl) : Ctrl :=
  let M := modSafe c.1.1
  let rem := c.1.2
  let m := rem.length
  let add := rAdd M
  let sub := rSub M
  let mul := rMulSafe M rem
  let sc := rScalar M
  let one := rOne M m
  let u := getSReg c 4
  let uInv := getSReg c 5
  let detInv := getSReg c 6
  let nr0 := rNeg M (getSReg c 3)
  let nr1 := rNeg M (getSReg c 7)
  let nr2 := rNeg M (getSReg c 2)
  let u2 := mul u u
  let u3 := mul u2 u
  let u4 := mul u2 u2
  let u5 := mul u4 u
  let u6 := mul u4 u2
  let up1 := add u one
  let um1 := sub u one
  let omu := sub one u
  let u2p1 := add u2 one
  let u2pu1 := add u2 up1
  -- Row 0 of `chartJac u uInv`:
  let m00 := add (add u2 (sc 4 u)) one
  let m01 := mul (mul (sc 3 u) up1) omu
  let m02 := mul (mul (mul (mul up1 (add (sub u2 (sc 5 u)) one)) u2pu1) um1) uInv
  -- Row 1:
  let up1_3 := mul (mul up1 up1) up1
  let m10 := mul (sc 3 u2) up1_3
  let m11 := mul (mul (sc 8 u3) omu) u2pu1
  let p12 := add (sub (sub (sub u6 (sc 9 u4)) (sc 8 u3)) (sc 9 u2)) one
  let m12 := mul (mul um1 u2pu1) p12
  -- Row 2:
  let p20 := add (add (add (add (sc 3 u4) (sc 8 u3)) (sc 8 u2)) (sc 8 u)) (rConst M m 3)
  let m20 := mul (sc 2 u5) p20
  let m21 := mul (mul (mul (sc 15 u6) up1) u2p1) omu
  let p22 := add (sub (sub (sub u6 u5) (sc 15 u3)) u) one
  let m22 := mul (mul (mul (mul (mul u2 up1) u2p1) u2pu1) p22) um1
  -- Adjugate entries:
  let c00 := sub (mul m11 m22) (mul m12 m21)
  let c01 := rNeg M (sub (mul m01 m22) (mul m02 m21))
  let c02 := sub (mul m01 m12) (mul m02 m11)
  let c10 := rNeg M (sub (mul m10 m22) (mul m12 m20))
  let c11 := sub (mul m00 m22) (mul m02 m20)
  let c12 := rNeg M (sub (mul m00 m12) (mul m02 m10))
  let c20 := sub (mul m10 m21) (mul m11 m20)
  let c21 := rNeg M (sub (mul m00 m21) (mul m01 m20))
  let c22 := sub (mul m00 m11) (mul m01 m10)
  let d0 := mul detInv (add (add (mul c00 nr0) (mul c01 nr1)) (mul c02 nr2))
  let d1 := mul detInv (add (add (mul c10 nr0) (mul c11 nr1)) (mul c12 nr2))
  let d2 := mul detInv (add (add (mul c20 nr0) (mul c21 nr1)) (mul c22 nr2))
  setSReg (setSReg (setSReg c 3 d0) 7 d1) 2 d2

lemma validPres_chartJacSolveCtrl : ValidPres (fun st => (chartJacSolveCtrlFn st.1, st.2)) := by
  intro ctx L B c rs hv
  have hM := hv.1.2.1.1
  have hMs : modSafe c.1.1 = ctx.1 := by rw [hv.1.1, modSafe_eq hM]
  unfold chartJacSolveCtrlFn
  dsimp only
  rw [hMs, hv.1.1]
  have hadd_v : ∀ {a b : RingElem}, ValidElem ctx a → ValidElem ctx b → ValidElem ctx (rAdd ctx.1 a b) :=
    fun ha _ => rAdd_valid hM ha.1
  have hsub_v : ∀ {a b : RingElem}, ValidElem ctx a → ValidElem ctx b → ValidElem ctx (rSub ctx.1 a b) :=
    fun ha _ => rSub_valid hM ha.1
  have hmul_v : ∀ {a b : RingElem}, ValidElem ctx a → ValidElem ctx b → ValidElem ctx (rMulSafe ctx.1 ctx.2 a b) :=
    fun {_ _} _ _ => rMulSafe_valid hM _ _
  have hsc_v : ∀ (k : ℕ) {a : RingElem}, ValidElem ctx a → ValidElem ctx (rScalar ctx.1 k a) :=
    fun k {_} ha => rScalar_valid hM k ha.1
  have hneg_v : ∀ {a : RingElem}, ValidElem ctx a → ValidElem ctx (rNeg ctx.1 a) :=
    fun ha => rNeg_valid hM ha.1
  have hone_v : ValidElem ctx (rOne ctx.1 ctx.2.length) := rOne_valid hM
  have hc3_v : ValidElem ctx (rConst ctx.1 ctx.2.length 3) := rConst_valid hM 3
  have hu := getSReg_valid hv.1 4
  have hui := getSReg_valid hv.1 5
  have hdi := getSReg_valid hv.1 6
  have hnr0 := hneg_v (getSReg_valid hv.1 3)
  have hnr1 := hneg_v (getSReg_valid hv.1 7)
  have hnr2 := hneg_v (getSReg_valid hv.1 2)
  have hu2 := hmul_v hu hu
  have hu3 := hmul_v hu2 hu
  have hu4 := hmul_v hu2 hu2
  have hu5 := hmul_v hu4 hu
  have hu6 := hmul_v hu4 hu2
  have hup1 := hadd_v hu hone_v
  have hum1 := hsub_v hu hone_v
  have homu := hsub_v hone_v hu
  have hu2p1 := hadd_v hu2 hone_v
  have hu2pu1 := hadd_v hu2 hup1
  have hm00 := hadd_v (hadd_v hu2 (hsc_v 4 hu)) hone_v
  have hm01 := hmul_v (hmul_v (hsc_v 3 hu) hup1) homu
  have hm02 := hmul_v (hmul_v (hmul_v (hmul_v hup1 (hadd_v (hsub_v hu2 (hsc_v 5 hu)) hone_v)) hu2pu1) hum1) hui
  have hup1_3 := hmul_v (hmul_v hup1 hup1) hup1
  have hm10 := hmul_v (hsc_v 3 hu2) hup1_3
  have hm11 := hmul_v (hmul_v (hsc_v 8 hu3) homu) hu2pu1
  have hp12 := hadd_v (hsub_v (hsub_v (hsub_v hu6 (hsc_v 9 hu4)) (hsc_v 8 hu3)) (hsc_v 9 hu2)) hone_v
  have hm12 := hmul_v (hmul_v hum1 hu2pu1) hp12
  have hp20 := hadd_v (hadd_v (hadd_v (hadd_v (hsc_v 3 hu4) (hsc_v 8 hu3)) (hsc_v 8 hu2)) (hsc_v 8 hu)) hc3_v
  have hm20 := hmul_v (hsc_v 2 hu5) hp20
  have hm21 := hmul_v (hmul_v (hmul_v (hsc_v 15 hu6) hup1) hu2p1) homu
  have hp22 := hadd_v (hsub_v (hsub_v (hsub_v hu6 hu5) (hsc_v 15 hu3)) hu) hone_v
  have hm22 := hmul_v (hmul_v (hmul_v (hmul_v (hmul_v hu2 hup1) hu2p1) hu2pu1) hp22) hum1
  have hc00 := hsub_v (hmul_v hm11 hm22) (hmul_v hm12 hm21)
  have hc01 := hneg_v (hsub_v (hmul_v hm01 hm22) (hmul_v hm02 hm21))
  have hc02 := hsub_v (hmul_v hm01 hm12) (hmul_v hm02 hm11)
  have hc10 := hneg_v (hsub_v (hmul_v hm10 hm22) (hmul_v hm12 hm20))
  have hc11 := hsub_v (hmul_v hm00 hm22) (hmul_v hm02 hm20)
  have hc12 := hneg_v (hsub_v (hmul_v hm00 hm12) (hmul_v hm02 hm10))
  have hc20 := hsub_v (hmul_v hm10 hm21) (hmul_v hm11 hm20)
  have hc21 := hneg_v (hsub_v (hmul_v hm00 hm21) (hmul_v hm01 hm20))
  have hc22 := hsub_v (hmul_v hm00 hm11) (hmul_v hm01 hm10)
  have hd0 := hmul_v hdi (hadd_v (hadd_v (hmul_v hc00 hnr0) (hmul_v hc01 hnr1)) (hmul_v hc02 hnr2))
  have hd1 := hmul_v hdi (hadd_v (hadd_v (hmul_v hc10 hnr0) (hmul_v hc11 hnr1)) (hmul_v hc12 hnr2))
  have hd2 := hmul_v hdi (hadd_v (hadd_v (hmul_v hc20 hnr0) (hmul_v hc21 hnr1)) (hmul_v hc22 hnr2))
  exact ⟨validCtrl_setSReg (validCtrl_setSReg (validCtrl_setSReg hv.1 hd0) hd1) hd2, hv.2⟩

set_option maxHeartbeats 400000 in
lemma realizes_chartJacSolveCtrl : Realizes (fun st => (chartJacSolveCtrlFn st.1, st.2)) 0 := by
  refine Realizes.of_ctrl ?_
  have hM := P_modSafe (P_self (A := Ctrl)).fst.fst
  have hrem := (P_self (A := Ctrl)).fst.snd
  have hm := hrem.length
  have hms := hrem.length_small
  have padd := fun {a b} ha hb => PTKit.P.rAdd hM (a := a) (b := b) ha hb
  have psub := fun {a b} ha hb => PTKit.P.rSub hM (a := a) (b := b) ha hb
  have pmul := fun {a b} ha hb => P_rMulSafe hM hrem (a := a) (b := b) ha hb
  have psc := fun (k : ℕ) {a} ha => PTKit.P.rScalar hM (P.const _ k) (a := a) ha
  have pneg := fun {a} ha => P_rNeg hM (a := a) ha
  have pone := P_rConst hM hm hms (P.const _ 1)
  have pc3 := P_rConst hM hm hms (P.const _ 3)
  have pu := P_getSReg P_self 4
  have pui := P_getSReg P_self 5
  have pdi := P_getSReg P_self 6
  have pnr0 := pneg (P_getSReg P_self 3)
  have pnr1 := pneg (P_getSReg P_self 7)
  have pnr2 := pneg (P_getSReg P_self 2)
  have pu2 := pmul pu pu
  have pu3 := pmul pu2 pu
  have pu4 := pmul pu2 pu2
  have pu5 := pmul pu4 pu
  have pu6 := pmul pu4 pu2
  have pup1 := padd pu pone
  have pum1 := psub pu pone
  have pomu := psub pone pu
  have pu2p1 := padd pu2 pone
  have pu2pu1 := padd pu2 pup1
  have pm00 := padd (padd pu2 (psc 4 pu)) pone
  have pm01 := pmul (pmul (psc 3 pu) pup1) pomu
  have pm02 := pmul (pmul (pmul (pmul pup1 (padd (psub pu2 (psc 5 pu)) pone)) pu2pu1) pum1) pui
  have pup1_3 := pmul (pmul pup1 pup1) pup1
  have pm10 := pmul (psc 3 pu2) pup1_3
  have pm11 := pmul (pmul (psc 8 pu3) pomu) pu2pu1
  have pp12 := padd (psub (psub (psub pu6 (psc 9 pu4)) (psc 8 pu3)) (psc 9 pu2)) pone
  have pm12 := pmul (pmul pum1 pu2pu1) pp12
  have pp20 := padd (padd (padd (padd (psc 3 pu4) (psc 8 pu3)) (psc 8 pu2)) (psc 8 pu)) pc3
  have pm20 := pmul (psc 2 pu5) pp20
  have pm21 := pmul (pmul (pmul (psc 15 pu6) pup1) pu2p1) pomu
  have pp22 := padd (psub (psub (psub pu6 pu5) (psc 15 pu3)) pu) pone
  have pm22 := pmul (pmul (pmul (pmul (pmul pu2 pup1) pu2p1) pu2pu1) pp22) pum1
  have pc00 := psub (pmul pm11 pm22) (pmul pm12 pm21)
  have pc01 := pneg (psub (pmul pm01 pm22) (pmul pm02 pm21))
  have pc02 := psub (pmul pm01 pm12) (pmul pm02 pm11)
  have pc10 := pneg (psub (pmul pm10 pm22) (pmul pm12 pm20))
  have pc11 := psub (pmul pm00 pm22) (pmul pm02 pm20)
  have pc12 := pneg (psub (pmul pm00 pm12) (pmul pm02 pm10))
  have pc20 := psub (pmul pm10 pm21) (pmul pm11 pm20)
  have pc21 := pneg (psub (pmul pm00 pm21) (pmul pm01 pm20))
  have pc22 := psub (pmul pm00 pm11) (pmul pm01 pm10)
  have pd0 := pmul pdi (padd (padd (pmul pc00 pnr0) (pmul pc01 pnr1)) (pmul pc02 pnr2))
  have pd1 := pmul pdi (padd (padd (pmul pc10 pnr0) (pmul pc11 pnr1)) (pmul pc12 pnr2))
  have pd2 := pmul pdi (padd (padd (pmul pc20 pnr0) (pmul pc21 pnr1)) (pmul pc22 pnr2))
  exact P_setSReg (P_setSReg (P_setSReg P_self 3 pd0) 7 pd1) 2 pd2

set_option maxHeartbeats 600000 in
lemma chartJacSolveCtrlFn_eval {ctx : RingCtx} {L B : ℕ} {c : Ctrl}
    (hc : ValidCtrl ctx L B c) (hm : 0 < ctx.2.length) :
    let c' := chartJacSolveCtrlFn c
    let fLift := ctxPoly ctx.1 ctx.2
    let sol := chartJacSolve (evalElem fLift (getSReg c 4)) (evalElem fLift (getSReg c 5))
      (evalElem fLift (getSReg c 6)) (evalElem fLift (getSReg c 3))
      (evalElem fLift (getSReg c 7)) (evalElem fLift (getSReg c 2))
    (∀ k, getIReg c' k = getIReg c k) ∧
    getSReg c' 4 = getSReg c 4 ∧
    getSReg c' 5 = getSReg c 5 ∧
    getSReg c' 6 = getSReg c 6 ∧
    evalElem fLift (getSReg c' 3) = sol 0 ∧
    evalElem fLift (getSReg c' 7) = sol 1 ∧
    evalElem fLift (getSReg c' 2) = sol 2 := by
  have hM := hc.2.1.1
  have hMs : modSafe c.1.1 = ctx.1 := by rw [hc.1, modSafe_eq hM]
  have hlen : c.2.2.length = numSRegs := hc.2.2.2.2.2.2.1
  have hlen_set : ∀ (c0 : Ctrl) (k : ℕ) (v : RingElem), (setSReg c0 k v).2.2.length = c0.2.2.length :=
    fun _ _ _ => by simp [setSReg, listSet_length]
  set fLift := ctxPoly ctx.1 ctx.2
  -- Prove register preservation + evaluation using `evalElem` homomorphisms:
  have hadd_v : ∀ {a b : RingElem}, ValidElem ctx a → ValidElem ctx b → ValidElem ctx (rAdd ctx.1 a b) :=
    fun ha _ => rAdd_valid hM ha.1
  have hsub_v : ∀ {a b : RingElem}, ValidElem ctx a → ValidElem ctx b → ValidElem ctx (rSub ctx.1 a b) :=
    fun ha _ => rSub_valid hM ha.1
  have hmul_v : ∀ {a b : RingElem}, ValidElem ctx a → ValidElem ctx b → ValidElem ctx (rMulSafe ctx.1 ctx.2 a b) :=
    fun {_ _} _ _ => rMulSafe_valid hM _ _
  have hsc_v : ∀ (k : ℕ) {a : RingElem}, ValidElem ctx a → ValidElem ctx (rScalar ctx.1 k a) :=
    fun k {_} ha => rScalar_valid hM k ha.1
  have hneg_v : ∀ {a : RingElem}, ValidElem ctx a → ValidElem ctx (rNeg ctx.1 a) :=
    fun ha => rNeg_valid hM ha.1
  have hadd_e : ∀ {a b : RingElem}, ValidElem ctx a → ValidElem ctx b →
      evalElem fLift (rAdd ctx.1 a b) = evalElem fLift a + evalElem fLift b :=
    fun ha hb => evalElem_rAdd fLift (by rw [ha.1, hb.1])
  have hsub_e : ∀ {a b : RingElem}, ValidElem ctx a → ValidElem ctx b →
      evalElem fLift (rSub ctx.1 a b) = evalElem fLift a - evalElem fLift b :=
    fun ha hb => evalElem_rSub hM fLift (by rw [ha.1, hb.1])
  have hmul_e : ∀ {a b : RingElem}, ValidElem ctx a → ValidElem ctx b →
      evalElem fLift (rMulSafe ctx.1 ctx.2 a b) = evalElem fLift a * evalElem fLift b :=
    fun _ hb => evalElem_rMulSafe hM hb.1
  have hsc_e : ∀ (k : ℕ) (a : RingElem),
      evalElem fLift (rScalar ctx.1 k a) = (k : AdjoinRoot fLift) * evalElem fLift a :=
    fun k a => evalElem_rScalar fLift k a
  have hneg_e : ∀ (a : RingElem), evalElem fLift (rNeg ctx.1 a) = -evalElem fLift a :=
    fun a => evalElem_rNeg hM fLift a
  have hone_v : ValidElem ctx (rOne ctx.1 ctx.2.length) := rOne_valid hM
  have hc3_v : ValidElem ctx (rConst ctx.1 ctx.2.length 3) := rConst_valid hM 3
  have hone_e : evalElem fLift (rOne ctx.1 ctx.2.length) = 1 := evalElem_rOne fLift hm
  have hc3_e : evalElem fLift (rConst ctx.1 ctx.2.length 3) = (3 : AdjoinRoot fLift) := by
    simpa using evalElem_rConst fLift hm 3
  -- Evaluate every intermediate `RingElem` in `chartJacSolveCtrlFn c` once:
  set u := getSReg c 4
  set uInv := getSReg c 5
  set detInv := getSReg c 6
  set nr0 := rNeg ctx.1 (getSReg c 3)
  set nr1 := rNeg ctx.1 (getSReg c 7)
  set nr2 := rNeg ctx.1 (getSReg c 2)
  set one := rOne ctx.1 ctx.2.length
  set u2 := rMulSafe ctx.1 ctx.2 u u
  set u3 := rMulSafe ctx.1 ctx.2 u2 u
  set u4 := rMulSafe ctx.1 ctx.2 u2 u2
  set u5 := rMulSafe ctx.1 ctx.2 u4 u
  set u6 := rMulSafe ctx.1 ctx.2 u4 u2
  set up1 := rAdd ctx.1 u one
  set um1 := rSub ctx.1 u one
  set omu := rSub ctx.1 one u
  set u2p1 := rAdd ctx.1 u2 one
  set u2pu1 := rAdd ctx.1 u2 up1
  set m00 := rAdd ctx.1 (rAdd ctx.1 u2 (rScalar ctx.1 4 u)) one
  set m01 := rMulSafe ctx.1 ctx.2 (rMulSafe ctx.1 ctx.2 (rScalar ctx.1 3 u) up1) omu
  set m02 := rMulSafe ctx.1 ctx.2 (rMulSafe ctx.1 ctx.2 (rMulSafe ctx.1 ctx.2 (rMulSafe ctx.1 ctx.2 up1 (rAdd ctx.1 (rSub ctx.1 u2 (rScalar ctx.1 5 u)) one)) u2pu1) um1) uInv
  set up1_3 := rMulSafe ctx.1 ctx.2 (rMulSafe ctx.1 ctx.2 up1 up1) up1
  set m10 := rMulSafe ctx.1 ctx.2 (rScalar ctx.1 3 u2) up1_3
  set m11 := rMulSafe ctx.1 ctx.2 (rMulSafe ctx.1 ctx.2 (rScalar ctx.1 8 u3) omu) u2pu1
  set p12 := rAdd ctx.1 (rSub ctx.1 (rSub ctx.1 (rSub ctx.1 u6 (rScalar ctx.1 9 u4)) (rScalar ctx.1 8 u3)) (rScalar ctx.1 9 u2)) one
  set m12 := rMulSafe ctx.1 ctx.2 (rMulSafe ctx.1 ctx.2 um1 u2pu1) p12
  set p20 := rAdd ctx.1 (rAdd ctx.1 (rAdd ctx.1 (rAdd ctx.1 (rScalar ctx.1 3 u4) (rScalar ctx.1 8 u3)) (rScalar ctx.1 8 u2)) (rScalar ctx.1 8 u)) (rConst ctx.1 ctx.2.length 3)
  set m20 := rMulSafe ctx.1 ctx.2 (rScalar ctx.1 2 u5) p20
  set m21 := rMulSafe ctx.1 ctx.2 (rMulSafe ctx.1 ctx.2 (rMulSafe ctx.1 ctx.2 (rScalar ctx.1 15 u6) up1) u2p1) omu
  set p22 := rAdd ctx.1 (rSub ctx.1 (rSub ctx.1 (rSub ctx.1 u6 u5) (rScalar ctx.1 15 u3)) u) one
  set m22 := rMulSafe ctx.1 ctx.2 (rMulSafe ctx.1 ctx.2 (rMulSafe ctx.1 ctx.2 (rMulSafe ctx.1 ctx.2 (rMulSafe ctx.1 ctx.2 u2 up1) u2p1) u2pu1) p22) um1
  set c00 := rSub ctx.1 (rMulSafe ctx.1 ctx.2 m11 m22) (rMulSafe ctx.1 ctx.2 m12 m21)
  set c01 := rNeg ctx.1 (rSub ctx.1 (rMulSafe ctx.1 ctx.2 m01 m22) (rMulSafe ctx.1 ctx.2 m02 m21))
  set c02 := rSub ctx.1 (rMulSafe ctx.1 ctx.2 m01 m12) (rMulSafe ctx.1 ctx.2 m02 m11)
  set c10 := rNeg ctx.1 (rSub ctx.1 (rMulSafe ctx.1 ctx.2 m10 m22) (rMulSafe ctx.1 ctx.2 m12 m20))
  set c11 := rSub ctx.1 (rMulSafe ctx.1 ctx.2 m00 m22) (rMulSafe ctx.1 ctx.2 m02 m20)
  set c12 := rNeg ctx.1 (rSub ctx.1 (rMulSafe ctx.1 ctx.2 m00 m12) (rMulSafe ctx.1 ctx.2 m02 m10))
  set c20 := rSub ctx.1 (rMulSafe ctx.1 ctx.2 m10 m21) (rMulSafe ctx.1 ctx.2 m11 m20)
  set c21 := rNeg ctx.1 (rSub ctx.1 (rMulSafe ctx.1 ctx.2 m00 m21) (rMulSafe ctx.1 ctx.2 m01 m20))
  set c22 := rSub ctx.1 (rMulSafe ctx.1 ctx.2 m00 m11) (rMulSafe ctx.1 ctx.2 m01 m10)
  set d0 := rMulSafe ctx.1 ctx.2 detInv (rAdd ctx.1 (rAdd ctx.1 (rMulSafe ctx.1 ctx.2 c00 nr0) (rMulSafe ctx.1 ctx.2 c01 nr1)) (rMulSafe ctx.1 ctx.2 c02 nr2))
  set d1 := rMulSafe ctx.1 ctx.2 detInv (rAdd ctx.1 (rAdd ctx.1 (rMulSafe ctx.1 ctx.2 c10 nr0) (rMulSafe ctx.1 ctx.2 c11 nr1)) (rMulSafe ctx.1 ctx.2 c12 nr2))
  set d2 := rMulSafe ctx.1 ctx.2 detInv (rAdd ctx.1 (rAdd ctx.1 (rMulSafe ctx.1 ctx.2 c20 nr0) (rMulSafe ctx.1 ctx.2 c21 nr1)) (rMulSafe ctx.1 ctx.2 c22 nr2))
  have hu := getSReg_valid hc 4; have hui := getSReg_valid hc 5; have hdi := getSReg_valid hc 6
  have hnr0 := hneg_v (getSReg_valid hc 3); have hnr1 := hneg_v (getSReg_valid hc 7); have hnr2 := hneg_v (getSReg_valid hc 2)
  have hu2 := hmul_v hu hu; have hu3 := hmul_v hu2 hu; have hu4 := hmul_v hu2 hu2
  have hu5 := hmul_v hu4 hu; have hu6 := hmul_v hu4 hu2
  have hup1 := hadd_v hu hone_v; have hum1 := hsub_v hu hone_v; have homu := hsub_v hone_v hu
  have hu2p1 := hadd_v hu2 hone_v; have hu2pu1 := hadd_v hu2 hup1
  have hm00 := hadd_v (hadd_v hu2 (hsc_v 4 hu)) hone_v
  have hm01 := hmul_v (hmul_v (hsc_v 3 hu) hup1) homu
  have hm02 := hmul_v (hmul_v (hmul_v (hmul_v hup1 (hadd_v (hsub_v hu2 (hsc_v 5 hu)) hone_v)) hu2pu1) hum1) hui
  have hup1_3 := hmul_v (hmul_v hup1 hup1) hup1
  have hm10 := hmul_v (hsc_v 3 hu2) hup1_3
  have hm11 := hmul_v (hmul_v (hsc_v 8 hu3) homu) hu2pu1
  have hp12 := hadd_v (hsub_v (hsub_v (hsub_v hu6 (hsc_v 9 hu4)) (hsc_v 8 hu3)) (hsc_v 9 hu2)) hone_v
  have hm12 := hmul_v (hmul_v hum1 hu2pu1) hp12
  have hp20 := hadd_v (hadd_v (hadd_v (hadd_v (hsc_v 3 hu4) (hsc_v 8 hu3)) (hsc_v 8 hu2)) (hsc_v 8 hu)) hc3_v
  have hm20 := hmul_v (hsc_v 2 hu5) hp20
  have hm21 := hmul_v (hmul_v (hmul_v (hsc_v 15 hu6) hup1) hu2p1) homu
  have hp22 := hadd_v (hsub_v (hsub_v (hsub_v hu6 hu5) (hsc_v 15 hu3)) hu) hone_v
  have hm22 := hmul_v (hmul_v (hmul_v (hmul_v (hmul_v hu2 hup1) hu2p1) hu2pu1) hp22) hum1
  have hc00 := hsub_v (hmul_v hm11 hm22) (hmul_v hm12 hm21)
  have hc01 := hneg_v (hsub_v (hmul_v hm01 hm22) (hmul_v hm02 hm21))
  have hc02 := hsub_v (hmul_v hm01 hm12) (hmul_v hm02 hm11)
  have hc10 := hneg_v (hsub_v (hmul_v hm10 hm22) (hmul_v hm12 hm20))
  have hc11 := hsub_v (hmul_v hm00 hm22) (hmul_v hm02 hm20)
  have hc12 := hneg_v (hsub_v (hmul_v hm00 hm12) (hmul_v hm02 hm10))
  have hc20 := hsub_v (hmul_v hm10 hm21) (hmul_v hm11 hm20)
  have hc21 := hneg_v (hsub_v (hmul_v hm00 hm21) (hmul_v hm01 hm20))
  have hc22 := hsub_v (hmul_v hm00 hm11) (hmul_v hm01 hm10)
  set eu := evalElem fLift u
  set eui := evalElem fLift uInv
  set M := chartJac eu eui
  have eu2 : evalElem fLift u2 = eu ^ 2 := by rw [hmul_e hu hu]; ring
  have eu3 : evalElem fLift u3 = eu ^ 3 := by rw [hmul_e hu2 hu, eu2]; ring
  have eu4 : evalElem fLift u4 = eu ^ 4 := by rw [hmul_e hu2 hu2, eu2]; ring
  have eu5 : evalElem fLift u5 = eu ^ 5 := by rw [hmul_e hu4 hu, eu4]; ring
  have eu6 : evalElem fLift u6 = eu ^ 6 := by rw [hmul_e hu4 hu2, eu4, eu2]; ring
  have eup1 : evalElem fLift up1 = eu + 1 := by rw [hadd_e hu hone_v, hone_e]
  have eum1 : evalElem fLift um1 = eu - 1 := by rw [hsub_e hu hone_v, hone_e]
  have eomu : evalElem fLift omu = 1 - eu := by rw [hsub_e hone_v hu, hone_e]
  have eu2p1 : evalElem fLift u2p1 = eu ^ 2 + 1 := by rw [hadd_e hu2 hone_v, eu2, hone_e]
  have eu2pu1 : evalElem fLift u2pu1 = eu ^ 2 + eu + 1 := by rw [hadd_e hu2 hup1, eu2, eup1]; ring
  have em00 : evalElem fLift m00 = M 0 0 := by
    rw [hadd_e (hadd_v hu2 (hsc_v 4 hu)) hone_v, hadd_e hu2 (hsc_v 4 hu), hsc_e, eu2, hone_e]
    change eu ^ 2 + (4 : ℕ) * eu + 1 = eu ^ 2 + 4 * eu + 1; norm_num
  have em01 : evalElem fLift m01 = M 0 1 := by
    rw [hmul_e (hmul_v (hsc_v 3 hu) hup1) homu, hmul_e (hsc_v 3 hu) hup1, hsc_e, eup1, eomu]
    change (3 : ℕ) * eu * (eu + 1) * (1 - eu) = 3 * eu * (eu + 1) * (1 - eu); norm_num
  have em02 : evalElem fLift m02 = M 0 2 := by
    rw [hmul_e (hmul_v (hmul_v (hmul_v hup1 (hadd_v (hsub_v hu2 (hsc_v 5 hu)) hone_v)) hu2pu1) hum1) hui,
      hmul_e (hmul_v (hmul_v hup1 (hadd_v (hsub_v hu2 (hsc_v 5 hu)) hone_v)) hu2pu1) hum1,
      hmul_e (hmul_v hup1 (hadd_v (hsub_v hu2 (hsc_v 5 hu)) hone_v)) hu2pu1,
      hmul_e hup1 (hadd_v (hsub_v hu2 (hsc_v 5 hu)) hone_v),
      hadd_e (hsub_v hu2 (hsc_v 5 hu)) hone_v, hsub_e hu2 (hsc_v 5 hu), hsc_e,
      eup1, eu2, hone_e, eu2pu1, eum1]
    change (eu + 1) * (eu ^ 2 - (5 : ℕ) * eu + 1) * (eu ^ 2 + eu + 1) * (eu - 1) * eui =
      (eu + 1) * (eu ^ 2 - 5 * eu + 1) * (eu ^ 2 + eu + 1) * (eu - 1) * eui; norm_num
  have em10 : evalElem fLift m10 = M 1 0 := by
    rw [hmul_e (hsc_v 3 hu2) hup1_3, hmul_e (hmul_v hup1 hup1) hup1, hmul_e hup1 hup1, hsc_e, eu2, eup1]
    change (3 : ℕ) * eu ^ 2 * ((eu + 1) * (eu + 1) * (eu + 1)) = 3 * eu ^ 2 * (eu + 1) ^ 3; norm_num; ring
  have em11 : evalElem fLift m11 = M 1 1 := by
    rw [hmul_e (hmul_v (hsc_v 8 hu3) homu) hu2pu1, hmul_e (hsc_v 8 hu3) homu, hsc_e, eu3, eomu, eu2pu1]
    change (8 : ℕ) * eu ^ 3 * (1 - eu) * (eu ^ 2 + eu + 1) = 8 * eu ^ 3 * (1 - eu) * (eu ^ 2 + eu + 1); norm_num
  have em12 : evalElem fLift m12 = M 1 2 := by
    rw [hmul_e (hmul_v hum1 hu2pu1) hp12, hmul_e hum1 hu2pu1,
      hadd_e (hsub_v (hsub_v (hsub_v hu6 (hsc_v 9 hu4)) (hsc_v 8 hu3)) (hsc_v 9 hu2)) hone_v,
      hsub_e (hsub_v (hsub_v hu6 (hsc_v 9 hu4)) (hsc_v 8 hu3)) (hsc_v 9 hu2),
      hsub_e (hsub_v hu6 (hsc_v 9 hu4)) (hsc_v 8 hu3), hsub_e hu6 (hsc_v 9 hu4),
      hsc_e, hsc_e, hsc_e, eum1, eu2pu1, eu6, eu4, eu3, eu2, hone_e]
    change (eu - 1) * (eu ^ 2 + eu + 1) * (eu ^ 6 - (9 : ℕ) * eu ^ 4 - (8 : ℕ) * eu ^ 3 - (9 : ℕ) * eu ^ 2 + 1) =
      (eu - 1) * (eu ^ 2 + eu + 1) * (eu ^ 6 - 9 * eu ^ 4 - 8 * eu ^ 3 - 9 * eu ^ 2 + 1); norm_num
  have em20 : evalElem fLift m20 = M 2 0 := by
    rw [hmul_e (hsc_v 2 hu5) hp20,
      hadd_e (hadd_v (hadd_v (hadd_v (hsc_v 3 hu4) (hsc_v 8 hu3)) (hsc_v 8 hu2)) (hsc_v 8 hu)) hc3_v,
      hadd_e (hadd_v (hadd_v (hsc_v 3 hu4) (hsc_v 8 hu3)) (hsc_v 8 hu2)) (hsc_v 8 hu),
      hadd_e (hadd_v (hsc_v 3 hu4) (hsc_v 8 hu3)) (hsc_v 8 hu2), hadd_e (hsc_v 3 hu4) (hsc_v 8 hu3),
      hsc_e, hsc_e, hsc_e, hsc_e, hsc_e, eu5, eu4, eu3, eu2, hc3_e]
    change (2 : ℕ) * eu ^ 5 * ((3 : ℕ) * eu ^ 4 + (8 : ℕ) * eu ^ 3 + (8 : ℕ) * eu ^ 2 + (8 : ℕ) * eu + 3) =
      2 * eu ^ 5 * (3 * eu ^ 4 + 8 * eu ^ 3 + 8 * eu ^ 2 + 8 * eu + 3); norm_num
  have em21 : evalElem fLift m21 = M 2 1 := by
    rw [hmul_e (hmul_v (hmul_v (hsc_v 15 hu6) hup1) hu2p1) homu,
      hmul_e (hmul_v (hsc_v 15 hu6) hup1) hu2p1, hmul_e (hsc_v 15 hu6) hup1,
      hsc_e, eu6, eup1, eu2p1, eomu]
    change (15 : ℕ) * eu ^ 6 * (eu + 1) * (eu ^ 2 + 1) * (1 - eu) =
      15 * eu ^ 6 * (eu + 1) * (eu ^ 2 + 1) * (1 - eu); norm_num
  have em22 : evalElem fLift m22 = M 2 2 := by
    rw [hmul_e (hmul_v (hmul_v (hmul_v (hmul_v hu2 hup1) hu2p1) hu2pu1) hp22) hum1,
      hmul_e (hmul_v (hmul_v (hmul_v hu2 hup1) hu2p1) hu2pu1) hp22,
      hmul_e (hmul_v (hmul_v hu2 hup1) hu2p1) hu2pu1, hmul_e (hmul_v hu2 hup1) hu2p1, hmul_e hu2 hup1,
      hadd_e (hsub_v (hsub_v (hsub_v hu6 hu5) (hsc_v 15 hu3)) hu) hone_v,
      hsub_e (hsub_v (hsub_v hu6 hu5) (hsc_v 15 hu3)) hu,
      hsub_e (hsub_v hu6 hu5) (hsc_v 15 hu3), hsub_e hu6 hu5, hsc_e,
      eu2, eup1, eu2p1, eu2pu1, eu6, eu5, eu3, hone_e, eum1]
    change eu ^ 2 * (eu + 1) * (eu ^ 2 + 1) * (eu ^ 2 + eu + 1) * (eu ^ 6 - eu ^ 5 - (15 : ℕ) * eu ^ 3 - eu + 1) * (eu - 1) =
      eu ^ 2 * (eu + 1) * (eu ^ 2 + 1) * (eu ^ 2 + eu + 1) * (eu ^ 6 - eu ^ 5 - 15 * eu ^ 3 - eu + 1) * (eu - 1); norm_num
  have ec00 : evalElem fLift c00 = M 1 1 * M 2 2 - M 1 2 * M 2 1 := by
    rw [hsub_e (hmul_v hm11 hm22) (hmul_v hm12 hm21), hmul_e hm11 hm22, hmul_e hm12 hm21, em11, em22, em12, em21]
  have ec01 : evalElem fLift c01 = -(M 0 1 * M 2 2 - M 0 2 * M 2 1) := by
    rw [hneg_e, hsub_e (hmul_v hm01 hm22) (hmul_v hm02 hm21), hmul_e hm01 hm22, hmul_e hm02 hm21, em01, em22, em02, em21]
  have ec02 : evalElem fLift c02 = M 0 1 * M 1 2 - M 0 2 * M 1 1 := by
    rw [hsub_e (hmul_v hm01 hm12) (hmul_v hm02 hm11), hmul_e hm01 hm12, hmul_e hm02 hm11, em01, em12, em02, em11]
  have ec10 : evalElem fLift c10 = -(M 1 0 * M 2 2 - M 1 2 * M 2 0) := by
    rw [hneg_e, hsub_e (hmul_v hm10 hm22) (hmul_v hm12 hm20), hmul_e hm10 hm22, hmul_e hm12 hm20, em10, em22, em12, em20]
  have ec11 : evalElem fLift c11 = M 0 0 * M 2 2 - M 0 2 * M 2 0 := by
    rw [hsub_e (hmul_v hm00 hm22) (hmul_v hm02 hm20), hmul_e hm00 hm22, hmul_e hm02 hm20, em00, em22, em02, em20]
  have ec12 : evalElem fLift c12 = -(M 0 0 * M 1 2 - M 0 2 * M 1 0) := by
    rw [hneg_e, hsub_e (hmul_v hm00 hm12) (hmul_v hm02 hm10), hmul_e hm00 hm12, hmul_e hm02 hm10, em00, em12, em02, em10]
  have ec20 : evalElem fLift c20 = M 1 0 * M 2 1 - M 1 1 * M 2 0 := by
    rw [hsub_e (hmul_v hm10 hm21) (hmul_v hm11 hm20), hmul_e hm10 hm21, hmul_e hm11 hm20, em10, em21, em11, em20]
  have ec21 : evalElem fLift c21 = -(M 0 0 * M 2 1 - M 0 1 * M 2 0) := by
    rw [hneg_e, hsub_e (hmul_v hm00 hm21) (hmul_v hm01 hm20), hmul_e hm00 hm21, hmul_e hm01 hm20, em00, em21, em01, em20]
  have ec22 : evalElem fLift c22 = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
    rw [hsub_e (hmul_v hm00 hm11) (hmul_v hm01 hm10), hmul_e hm00 hm11, hmul_e hm01 hm10, em00, em11, em01, em10]
  have enr0 : evalElem fLift nr0 = -evalElem fLift (getSReg c 3) := hneg_e _
  have enr1 : evalElem fLift nr1 = -evalElem fLift (getSReg c 7) := hneg_e _
  have enr2 : evalElem fLift nr2 = -evalElem fLift (getSReg c 2) := hneg_e _
  have ed0 : evalElem fLift d0 =
      chartJacSolve eu eui (evalElem fLift detInv) (evalElem fLift (getSReg c 3))
        (evalElem fLift (getSReg c 7)) (evalElem fLift (getSReg c 2)) 0 := by
    rw [hmul_e hdi (hadd_v (hadd_v (hmul_v hc00 hnr0) (hmul_v hc01 hnr1)) (hmul_v hc02 hnr2)),
      hadd_e (hadd_v (hmul_v hc00 hnr0) (hmul_v hc01 hnr1)) (hmul_v hc02 hnr2),
      hadd_e (hmul_v hc00 hnr0) (hmul_v hc01 hnr1),
      hmul_e hc00 hnr0, hmul_e hc01 hnr1, hmul_e hc02 hnr2, ec00, ec01, ec02, enr0, enr1, enr2]; rfl
  have ed1 : evalElem fLift d1 =
      chartJacSolve eu eui (evalElem fLift detInv) (evalElem fLift (getSReg c 3))
        (evalElem fLift (getSReg c 7)) (evalElem fLift (getSReg c 2)) 1 := by
    rw [hmul_e hdi (hadd_v (hadd_v (hmul_v hc10 hnr0) (hmul_v hc11 hnr1)) (hmul_v hc12 hnr2)),
      hadd_e (hadd_v (hmul_v hc10 hnr0) (hmul_v hc11 hnr1)) (hmul_v hc12 hnr2),
      hadd_e (hmul_v hc10 hnr0) (hmul_v hc11 hnr1),
      hmul_e hc10 hnr0, hmul_e hc11 hnr1, hmul_e hc12 hnr2, ec10, ec11, ec12, enr0, enr1, enr2]; rfl
  have ed2 : evalElem fLift d2 =
      chartJacSolve eu eui (evalElem fLift detInv) (evalElem fLift (getSReg c 3))
        (evalElem fLift (getSReg c 7)) (evalElem fLift (getSReg c 2)) 2 := by
    rw [hmul_e hdi (hadd_v (hadd_v (hmul_v hc20 hnr0) (hmul_v hc21 hnr1)) (hmul_v hc22 hnr2)),
      hadd_e (hadd_v (hmul_v hc20 hnr0) (hmul_v hc21 hnr1)) (hmul_v hc22 hnr2),
      hadd_e (hmul_v hc20 hnr0) (hmul_v hc21 hnr1),
      hmul_e hc20 hnr0, hmul_e hc21 hnr1, hmul_e hc22 hnr2, ec20, ec21, ec22, enr0, enr1, enr2]; rfl
  have hc_eq : chartJacSolveCtrlFn c = setSReg (setSReg (setSReg c 3 d0) 7 d1) 2 d2 := by
    unfold chartJacSolveCtrlFn; dsimp only; rw [hMs, hc.1]
  dsimp only
  rw [hc_eq]
  refine ⟨fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [getSReg_setSReg_ne (by simp [hlen_set, hlen]; unfold numSRegs; omega) (by decide),
      getSReg_setSReg_ne (by simp [hlen_set, hlen]; unfold numSRegs; omega) (by decide),
      getSReg_setSReg_ne (by rw [hlen]; unfold numSRegs; omega) (by decide)]
  · rw [getSReg_setSReg_ne (by simp [hlen_set, hlen]; unfold numSRegs; omega) (by decide),
      getSReg_setSReg_ne (by simp [hlen_set, hlen]; unfold numSRegs; omega) (by decide),
      getSReg_setSReg_ne (by rw [hlen]; unfold numSRegs; omega) (by decide)]
  · rw [getSReg_setSReg_ne (by simp [hlen_set, hlen]; unfold numSRegs; omega) (by decide),
      getSReg_setSReg_ne (by simp [hlen_set, hlen]; unfold numSRegs; omega) (by decide),
      getSReg_setSReg_ne (by rw [hlen]; unfold numSRegs; omega) (by decide)]
  · rw [getSReg_setSReg_ne (by simp [hlen_set, hlen]; unfold numSRegs; omega) (by decide),
      getSReg_setSReg_ne (by simp [hlen_set, hlen]; unfold numSRegs; omega) (by decide),
      getSReg_setSReg_same (by rw [hlen]; unfold numSRegs; omega), ed0]
  · rw [getSReg_setSReg_ne (by simp [hlen_set, hlen]; unfold numSRegs; omega) (by decide),
      getSReg_setSReg_same (by simp [hlen_set, hlen]; unfold numSRegs; omega), ed1]
  · rw [getSReg_setSReg_same (by simp [hlen_set, hlen]; unfold numSRegs; omega), ed2]

/-- Sub-phase 0 of `chartStepFn`: compute `Uinv` (slot `6`) and `Θ₁` (slot `7`). -/
def chartStepInitFn : Ctrl × List Row → Ctrl × List Row :=
  (thetaTruncFn 7 5 3 6) ∘ (seriesInvFn 6 3 23 5)

/-- Sub-phase 1 of `chartStepFn`: compute `U²` (8), `Uinv²` (9), `Θ₂` (10), `Θ₁⁴` (12),
and `e0[m]` into `sreg 3`. -/
def chartStepE0Fn : Ctrl × List Row → Ctrl × List Row :=
  (runScanFn 10 22 3 3) ∘
  (runScanFn 4 22 22 13) ∘
  (seriesMulFn 13 0 12 23) ∘
  (seriesMulFn 12 11 11 23) ∘
  (seriesMulFn 11 7 7 23) ∘
  (seriesMulFn 22 13 10 23) ∘
  (seriesMulFn 13 12 3 23) ∘
  (seriesMulFn 12 11 4 23) ∘
  (seriesMulFn 11 4 4 23) ∘
  (thetaTruncFn 10 5 8 9) ∘
  (seriesMulFn 9 6 6 23) ∘
  (seriesMulFn 8 3 3 23)

/-- Sub-phase 2 of `chartStepFn`: compute `U³` (8), `Uinv³` (9), `Θ₃` (10), save `Θ₁⁸` in (22),
and `e1[m]` into `sreg 7`. -/
def chartStepE1Fn : Ctrl × List Row → Ctrl × List Row :=
  (runScanFn 10 13 3 7) ∘
  (runScanFn 4 13 11 13) ∘
  (seriesMulFn 11 12 10 23) ∘
  (seriesMulFn 12 11 8 23) ∘
  (seriesMulFn 11 12 12 23) ∘
  (seriesMulFn 12 11 11 23) ∘
  (seriesMulFn 11 4 4 23) ∘
  (runScanFn 1 22 11 0) ∘
  (seriesMulFn 13 1 12 23) ∘
  (seriesMulFn 12 11 7 23) ∘
  (seriesMulFn 11 12 12 23) ∘
  (thetaTruncFn 10 5 8 9) ∘
  (runScanFn 1 9 13 0) ∘ (seriesMulFn 13 9 6 23) ∘
  (runScanFn 1 8 13 0) ∘ (seriesMulFn 13 8 3 23)

/-- Sub-phase 3 of `chartStepFn`: save `U⁶` (11), compute `U⁴` (8), `Uinv⁴` (9), `Θ₄` (10),
`e2[m]` into `sreg 2`, solve 3×3 Jacobian into `(sreg 3, sreg 7, sreg 2)`, and update `(U, g, t)`. -/
def chartStepE2UpdateFn : Ctrl × List Row → Ctrl × List Row :=
  (runScanFn 12 5 3 2) ∘
  (runScanFn 12 4 3 7) ∘
  (runScanFn 12 3 3 3) ∘
  (fun st => (chartJacSolveCtrlFn st.1, st.2)) ∘
  (runScanFn 10 13 3 2) ∘
  (runScanFn 4 13 13 22) ∘
  (seriesMulFn 13 12 10 23) ∘
  (seriesMulFn 12 8 11 23) ∘
  (seriesMulFn 8 12 13 23) ∘
  (seriesMulFn 12 9 8 23) ∘
  (seriesMulFn 9 8 8 23) ∘
  (seriesMulFn 8 12 12 23) ∘
  (seriesMulFn 13 12 4 23) ∘
  (seriesMulFn 12 4 4 23) ∘
  (seriesMulFn 22 2 12 23) ∘
  (seriesMulFn 12 22 22 23) ∘
  (thetaTruncFn 10 5 8 9) ∘
  (runScanFn 1 9 13 0) ∘ (seriesMulFn 13 9 6 23) ∘
  (runScanFn 1 8 13 0) ∘ (seriesMulFn 13 8 3 23) ∘
  (seriesMulFn 11 8 8 23)

/-- One degree-`m` (`m = ireg 3`) step of `chartLiftFn`. -/
def chartStepFn : Ctrl × List Row → Ctrl × List Row :=
  chartStepE2UpdateFn ∘ chartStepE1Fn ∘ chartStepE0Fn ∘ chartStepInitFn

/-- Full space-bounded AoS `chartLiftFn` (`Realizes ... 4`):
given `b0, b1, b2` in slots `0, 1, 2` and `(u, uInv, detInv)` in `(sreg 4, sreg 5, sreg 6)`,
computes `(U, g, t) = chartLift b0 b1 b2 u uInv detInv` into slots `(3, 4, 5)`. -/
def chartLiftFn : Ctrl × List Row → Ctrl × List Row :=
  (forReg1UpFn 3 chartStepFn) ∘
  (runScanFn 0 5 0 0) ∘
  (runScanFn 18 4 1 0) ∘
  (runScanFn 2 3 4 0)

theorem validPres_chartStepInit : ValidPres chartStepInitFn :=
  (validPres_thetaTrunc 7 5 3 6).compR (validPres_seriesInv 6 3 23 5)

theorem validPres_chartStepE0 : ValidPres chartStepE0Fn :=
  (ValidPres.runScan 10 22 3 3).compR
    ((ValidPres.runScan 4 22 22 13).compR
      ((validPres_seriesMul 13 0 12 23).compR
        ((validPres_seriesMul 12 11 11 23).compR
          ((validPres_seriesMul 11 7 7 23).compR
            ((validPres_seriesMul 22 13 10 23).compR
              ((validPres_seriesMul 13 12 3 23).compR
                ((validPres_seriesMul 12 11 4 23).compR
                  ((validPres_seriesMul 11 4 4 23).compR
                    ((validPres_thetaTrunc 10 5 8 9).compR
                      ((validPres_seriesMul 9 6 6 23).compR
                        (validPres_seriesMul 8 3 3 23)))))))))))

theorem validPres_chartStepE1 : ValidPres chartStepE1Fn :=
  (ValidPres.runScan 10 13 3 7).compR
    ((ValidPres.runScan 4 13 11 13).compR
      ((validPres_seriesMul 11 12 10 23).compR
        ((validPres_seriesMul 12 11 8 23).compR
          ((validPres_seriesMul 11 12 12 23).compR
            ((validPres_seriesMul 12 11 11 23).compR
              ((validPres_seriesMul 11 4 4 23).compR
                ((ValidPres.runScan 1 22 11 0).compR
                  ((validPres_seriesMul 13 1 12 23).compR
                    ((validPres_seriesMul 12 11 7 23).compR
                      ((validPres_seriesMul 11 12 12 23).compR
                        ((validPres_thetaTrunc 10 5 8 9).compR
                          ((ValidPres.runScan 1 9 13 0).compR
                            ((validPres_seriesMul 13 9 6 23).compR
                              ((ValidPres.runScan 1 8 13 0).compR
                                (validPres_seriesMul 13 8 3 23)))))))))))))))

theorem validPres_chartStepE2Update : ValidPres chartStepE2UpdateFn :=
  (ValidPres.runScan 12 5 3 2).compR
    ((ValidPres.runScan 12 4 3 7).compR
      ((ValidPres.runScan 12 3 3 3).compR
        (validPres_chartJacSolveCtrl.compR
          ((ValidPres.runScan 10 13 3 2).compR
            ((ValidPres.runScan 4 13 13 22).compR
              ((validPres_seriesMul 13 12 10 23).compR
                ((validPres_seriesMul 12 8 11 23).compR
                  ((validPres_seriesMul 8 12 13 23).compR
                    ((validPres_seriesMul 12 9 8 23).compR
                      ((validPres_seriesMul 9 8 8 23).compR
                        ((validPres_seriesMul 8 12 12 23).compR
                          ((validPres_seriesMul 13 12 4 23).compR
                            ((validPres_seriesMul 12 4 4 23).compR
                              ((validPres_seriesMul 22 2 12 23).compR
                                ((validPres_seriesMul 12 22 22 23).compR
                                  ((validPres_thetaTrunc 10 5 8 9).compR
                                    ((ValidPres.runScan 1 9 13 0).compR
                                      ((validPres_seriesMul 13 9 6 23).compR
                                        ((ValidPres.runScan 1 8 13 0).compR
                                          ((validPres_seriesMul 13 8 3 23).compR
                                            (validPres_seriesMul 11 8 8 23)))))))))))))))))))))

theorem validPres_chartStep : ValidPres chartStepFn :=
  validPres_chartStepE2Update.compR (validPres_chartStepE1.compR (validPres_chartStepE0.compR validPres_chartStepInit))

theorem validPres_chartLift : ValidPres chartLiftFn :=
  (ValidPres.forReg1Up (by decide) validPres_chartStep).compR
    ((ValidPres.runScan 0 5 0 0).compR
      ((ValidPres.runScan 18 4 1 0).compR (ValidPres.runScan 2 3 4 0)))

theorem realizes_chartStepInit : Realizes chartStepInitFn 3 :=
  rSeq (d := 3) (realizes_thetaTrunc 7 5 3 6) (realizes_seriesInv 6 3 23 5) (validPres_seriesInv 6 3 23 5)

theorem realizes_chartStepE0 : Realizes chartStepE0Fn 3 := by
  unfold chartStepE0Fn
  have h1 := rSeq (d := 3) (realizes_seriesMul 9 6 6 23) (realizes_seriesMul 8 3 3 23) (validPres_seriesMul 8 3 3 23)
  have p1 := (validPres_seriesMul 9 6 6 23).compR (validPres_seriesMul 8 3 3 23)
  have h2 := rSeq (d := 3) (realizes_thetaTrunc 10 5 8 9) h1 p1
  have p2 := (validPres_thetaTrunc 10 5 8 9).compR p1
  have h3 := rSeq (d := 3) (realizes_seriesMul 11 4 4 23) h2 p2
  have p3 := (validPres_seriesMul 11 4 4 23).compR p2
  have h4 := rSeq (d := 3) (realizes_seriesMul 12 11 4 23) h3 p3
  have p4 := (validPres_seriesMul 12 11 4 23).compR p3
  have h5 := rSeq (d := 3) (realizes_seriesMul 13 12 3 23) h4 p4
  have p5 := (validPres_seriesMul 13 12 3 23).compR p4
  have h6 := rSeq (d := 3) (realizes_seriesMul 22 13 10 23) h5 p5
  have p6 := (validPres_seriesMul 22 13 10 23).compR p5
  have h7 := rSeq (d := 3) (realizes_seriesMul 11 7 7 23) h6 p6
  have p7 := (validPres_seriesMul 11 7 7 23).compR p6
  have h8 := rSeq (d := 3) (realizes_seriesMul 12 11 11 23) h7 p7
  have p8 := (validPres_seriesMul 12 11 11 23).compR p7
  have h9 := rSeq (d := 3) (realizes_seriesMul 13 0 12 23) h8 p8
  have p9 := (validPres_seriesMul 13 0 12 23).compR p8
  have h10 := rSeq (d := 3) (Realizes.runScan 4 22 22 13) h9 p9
  have p10 := (ValidPres.runScan 4 22 22 13).compR p9
  simpa only [Function.comp_assoc] using rSeq (d := 3) (Realizes.runScan 10 22 3 3) h10 p10

theorem realizes_chartStepE1 : Realizes chartStepE1Fn 3 := by
  unfold chartStepE1Fn
  have h1 := rSeq (d := 3) (Realizes.runScan 1 8 13 0) (realizes_seriesMul 13 8 3 23) (validPres_seriesMul 13 8 3 23)
  have p1 := (ValidPres.runScan 1 8 13 0).compR (validPres_seriesMul 13 8 3 23)
  have h2 := rSeq (d := 3) (realizes_seriesMul 13 9 6 23) h1 p1
  have p2 := (validPres_seriesMul 13 9 6 23).compR p1
  have h3 := rSeq (d := 3) (Realizes.runScan 1 9 13 0) h2 p2
  have p3 := (ValidPres.runScan 1 9 13 0).compR p2
  have h4 := rSeq (d := 3) (realizes_thetaTrunc 10 5 8 9) h3 p3
  have p4 := (validPres_thetaTrunc 10 5 8 9).compR p3
  have h5 := rSeq (d := 3) (realizes_seriesMul 11 12 12 23) h4 p4
  have p5 := (validPres_seriesMul 11 12 12 23).compR p4
  have h6 := rSeq (d := 3) (realizes_seriesMul 12 11 7 23) h5 p5
  have p6 := (validPres_seriesMul 12 11 7 23).compR p5
  have h7 := rSeq (d := 3) (realizes_seriesMul 13 1 12 23) h6 p6
  have p7 := (validPres_seriesMul 13 1 12 23).compR p6
  have h8 := rSeq (d := 3) (Realizes.runScan 1 22 11 0) h7 p7
  have p8 := (ValidPres.runScan 1 22 11 0).compR p7
  have h9 := rSeq (d := 3) (realizes_seriesMul 11 4 4 23) h8 p8
  have p9 := (validPres_seriesMul 11 4 4 23).compR p8
  have h10 := rSeq (d := 3) (realizes_seriesMul 12 11 11 23) h9 p9
  have p10 := (validPres_seriesMul 12 11 11 23).compR p9
  have h11 := rSeq (d := 3) (realizes_seriesMul 11 12 12 23) h10 p10
  have p11 := (validPres_seriesMul 11 12 12 23).compR p10
  have h12 := rSeq (d := 3) (realizes_seriesMul 12 11 8 23) h11 p11
  have p12 := (validPres_seriesMul 12 11 8 23).compR p11
  have h13 := rSeq (d := 3) (realizes_seriesMul 11 12 10 23) h12 p12
  have p13 := (validPres_seriesMul 11 12 10 23).compR p12
  have h14 := rSeq (d := 3) (Realizes.runScan 4 13 11 13) h13 p13
  have p14 := (ValidPres.runScan 4 13 11 13).compR p13
  simpa only [Function.comp_assoc] using rSeq (d := 3) (Realizes.runScan 10 13 3 7) h14 p14

theorem realizes_chartStepE2Update : Realizes chartStepE2UpdateFn 3 := by
  unfold chartStepE2UpdateFn
  have h1 := rSeq (d := 3) (realizes_seriesMul 13 8 3 23) (realizes_seriesMul 11 8 8 23) (validPres_seriesMul 11 8 8 23)
  have p1 := (validPres_seriesMul 13 8 3 23).compR (validPres_seriesMul 11 8 8 23)
  have h2 := rSeq (d := 3) (Realizes.runScan 1 8 13 0) h1 p1
  have p2 := (ValidPres.runScan 1 8 13 0).compR p1
  have h3 := rSeq (d := 3) (realizes_seriesMul 13 9 6 23) h2 p2
  have p3 := (validPres_seriesMul 13 9 6 23).compR p2
  have h4 := rSeq (d := 3) (Realizes.runScan 1 9 13 0) h3 p3
  have p4 := (ValidPres.runScan 1 9 13 0).compR p3
  have h5 := rSeq (d := 3) (realizes_thetaTrunc 10 5 8 9) h4 p4
  have p5 := (validPres_thetaTrunc 10 5 8 9).compR p4
  have h6 := rSeq (d := 3) (realizes_seriesMul 12 22 22 23) h5 p5
  have p6 := (validPres_seriesMul 12 22 22 23).compR p5
  have h7 := rSeq (d := 3) (realizes_seriesMul 22 2 12 23) h6 p6
  have p7 := (validPres_seriesMul 22 2 12 23).compR p6
  have h8 := rSeq (d := 3) (realizes_seriesMul 12 4 4 23) h7 p7
  have p8 := (validPres_seriesMul 12 4 4 23).compR p7
  have h9 := rSeq (d := 3) (realizes_seriesMul 13 12 4 23) h8 p8
  have p9 := (validPres_seriesMul 13 12 4 23).compR p8
  have h10 := rSeq (d := 3) (realizes_seriesMul 8 12 12 23) h9 p9
  have p10 := (validPres_seriesMul 8 12 12 23).compR p9
  have h11 := rSeq (d := 3) (realizes_seriesMul 9 8 8 23) h10 p10
  have p11 := (validPres_seriesMul 9 8 8 23).compR p10
  have h12 := rSeq (d := 3) (realizes_seriesMul 12 9 8 23) h11 p11
  have p12 := (validPres_seriesMul 12 9 8 23).compR p11
  have h13 := rSeq (d := 3) (realizes_seriesMul 8 12 13 23) h12 p12
  have p13 := (validPres_seriesMul 8 12 13 23).compR p12
  have h14 := rSeq (d := 3) (realizes_seriesMul 12 8 11 23) h13 p13
  have p14 := (validPres_seriesMul 12 8 11 23).compR p13
  have h15 := rSeq (d := 3) (realizes_seriesMul 13 12 10 23) h14 p14
  have p15 := (validPres_seriesMul 13 12 10 23).compR p14
  have h16 := rSeq (d := 3) (Realizes.runScan 4 13 13 22) h15 p15
  have p16 := (ValidPres.runScan 4 13 13 22).compR p15
  have h17 := rSeq (d := 3) (Realizes.runScan 10 13 3 2) h16 p16
  have p17 := (ValidPres.runScan 10 13 3 2).compR p16
  have h18 := rSeq (d := 3) realizes_chartJacSolveCtrl h17 p17
  have p18 := validPres_chartJacSolveCtrl.compR p17
  have h19 := rSeq (d := 3) (Realizes.runScan 12 3 3 3) h18 p18
  have p19 := (ValidPres.runScan 12 3 3 3).compR p18
  have h20 := rSeq (d := 3) (Realizes.runScan 12 4 3 7) h19 p19
  have p20 := (ValidPres.runScan 12 4 3 7).compR p19
  simpa only [Function.comp_assoc] using rSeq (d := 3) (Realizes.runScan 12 5 3 2) h20 p20

private lemma thetaTruncFn_keep_ireg3 (dst tSlot uSlot uInvSlot : ℕ) :
    ∀ ctx L B c rs, ValidState ctx L B c rs →
      getIReg (thetaTruncFn dst tSlot uSlot uInvSlot (c, rs)).1 3 = getIReg c 3 := by
  intro ctx L B c rs hv
  unfold thetaTruncFn forReg1UpFn
  dsimp only [Function.comp_apply]
  set s0 := runScanFn 18 18 1 0 (c, rs)
  set s1 := runScanFn 4 dst 18 uSlot s0
  set s2 := runScanFn 18 14 1 0 s1
  set s3 := runScanFn 18 15 1 0 s2
  set s4 := runScanFn 1 16 uSlot 0 s3
  set s5 := runScanFn 18 17 1 0 s4
  set s6 : Ctrl × List Row := (oneSRegFn 2 s5.1, s5.2)
  have hv0 := ValidPres.runScan 18 18 1 0 ctx L B c rs hv
  have hv1 := ValidPres.runScan 4 dst 18 uSlot ctx L B s0.1 s0.2 hv0
  have hv2 := ValidPres.runScan 18 14 1 0 ctx L B s1.1 s1.2 hv1
  have hv3 := ValidPres.runScan 18 15 1 0 ctx L B s2.1 s2.2 hv2
  have hv4 := ValidPres.runScan 1 16 uSlot 0 ctx L B s3.1 s3.2 hv3
  have hv5 := ValidPres.runScan 18 17 1 0 ctx L B s4.1 s4.2 hv4
  have hv6 : ValidState ctx L B s6.1 s6.2 := validPres_oneSReg 2 ctx L B s5.1 s5.2 hv5
  have hstep3 : ∀ c0 rs0, ValidState ctx L B c0 rs0 →
      getIReg (thetaTruncStepFn dst tSlot uSlot uInvSlot (c0, rs0)).1 3 = getIReg c0 3 := by
    have hsc : ∀ op a b d, ∀ c0 rs0, ValidState ctx L B c0 rs0 →
        getIReg (runScanFn op a b d (c0, rs0)).1 3 = getIReg c0 3 :=
      fun op a b d _ _ h0 => runScanFn_getIReg_ne op a b d h0 (by unfold numIRegs; omega) (by decide)
    have hmul : ∀ d a b s, ∀ c0 rs0, ValidState ctx L B c0 rs0 →
        getIReg (seriesMulFn d a b s (c0, rs0)).1 3 = getIReg c0 3 :=
      fun _ _ _ _ _ _ h0 => seriesMulFn_getIReg_ne h0 (by unfold numIRegs; omega) (by decide) (by decide)
    unfold thetaTruncStepFn
    have p1 := validPres_seriesMul 20 14 tSlot 21
    have p2 := (ValidPres.runScan 1 14 20 0).compR p1
    have p3 := (validPres_seriesMul 20 15 14 21).compR p2
    have p4 := (ValidPres.runScan 1 15 20 0).compR p3
    have p5 := (validPres_seriesMul 20 16 uSlot 21).compR p4
    have p6 := (ValidPres.runScan 1 16 20 0).compR p5
    have p7 := (validPres_seriesMul 20 17 uInvSlot 21).compR p6
    have p8 := (ValidPres.runScan 1 17 20 0).compR p7
    have p9 := (ValidPres.runScan 4 18 17 16).compR p8
    have p10 := (validPres_seriesMul 19 15 18 21).compR p9
    have p11 := (validPres_negSReg 2).compR p10
    exact keep_ireg_comp p11 (hsc _ _ _ _)
      (keep_ireg_comp p10 (fun _ _ _ => rfl)
        (keep_ireg_comp p9 (hmul _ _ _ _)
          (keep_ireg_comp p8 (hsc _ _ _ _)
            (keep_ireg_comp p7 (hsc _ _ _ _)
              (keep_ireg_comp p6 (hmul _ _ _ _)
                (keep_ireg_comp p5 (hsc _ _ _ _)
                  (keep_ireg_comp p4 (hmul _ _ _ _)
                    (keep_ireg_comp p3 (hsc _ _ _ _)
                      (keep_ireg_comp p2 (hmul _ _ _ _)
                        (keep_ireg_comp p1 (hsc _ _ _ _) (hmul _ _ _ _)))))))))))
  set step : Ctrl × List Row → Ctrl × List Row := fun s =>
    let s' := thetaTruncStepFn dst tSlot uSlot uInvSlot s; (incIRegFn 2 s'.1, s'.2)
  set initSt : Ctrl × List Row := (oneIRegFn 2 s6.1, s6.2)
  have haux : ∀ n, ValidState ctx L B (step^[n] initSt).1 (step^[n] initSt).2 ∧
      getIReg (step^[n] initSt).1 3 = getIReg c 3 := by
    intro n
    induction n with
    | zero =>
      have h3l : 3 < s6.1.2.1.length := by rw [hv6.1.2.2.2.1]; unfold numIRegs; omega
      refine ⟨⟨validCtrl_oneIRegFn hv6.1 (by decide), hv6.2⟩, ?_⟩
      dsimp only [Function.iterate_zero_apply, initSt]
      rw [oneIRegFn, getIReg_setIReg_ne h3l (by decide)]
      change getIReg s5.1 3 = getIReg c 3
      rw [runScanFn_getIReg_ne 18 17 1 0 hv4 (by unfold numIRegs; omega) (by decide),
        runScanFn_getIReg_ne 1 16 uSlot 0 hv3 (by unfold numIRegs; omega) (by decide),
        runScanFn_getIReg_ne 18 15 1 0 hv2 (by unfold numIRegs; omega) (by decide),
        runScanFn_getIReg_ne 18 14 1 0 hv1 (by unfold numIRegs; omega) (by decide),
        runScanFn_getIReg_ne 4 dst 18 uSlot hv0 (by unfold numIRegs; omega) (by decide),
        runScanFn_getIReg_ne 18 18 1 0 hv (by unfold numIRegs; omega) (by decide)]
    | succ n ih =>
      obtain ⟨hvn, hr3n⟩ := ih
      rw [Function.iterate_succ_apply']
      set sn := step^[n] initSt
      dsimp only [step]
      have hvs := validPres_thetaTruncStep dst tSlot uSlot uInvSlot ctx L B sn.1 sn.2 hvn
      have h3l : 3 < (thetaTruncStepFn dst tSlot uSlot uInvSlot sn).1.2.1.length := by
        rw [hvs.1.2.2.2.1]; unfold numIRegs; omega
      refine ⟨⟨validCtrl_incIRegFn hvs.1 (by decide), hvs.2⟩, ?_⟩
      rw [incIRegFn, getIReg_setIReg_ne h3l (by decide), hstep3 sn.1 sn.2 hvn, hr3n]
  exact (haux (getIReg s6.1 4 - 1)).2

private lemma chartStepFn_keep_ireg3 :
    ∀ ctx L B c rs, ValidState ctx L B c rs →
      getIReg (chartStepFn (c, rs)).1 3 = getIReg c 3 := by
  intro ctx L B
  have hsc : ∀ op a b d, ∀ c0 rs0, ValidState ctx L B c0 rs0 →
      getIReg (runScanFn op a b d (c0, rs0)).1 3 = getIReg c0 3 :=
    fun op a b d _ _ h0 => runScanFn_getIReg_ne op a b d h0 (by unfold numIRegs; omega) (by decide)
  have hmul : ∀ d a b s, ∀ c0 rs0, ValidState ctx L B c0 rs0 →
      getIReg (seriesMulFn d a b s (c0, rs0)).1 3 = getIReg c0 3 :=
    fun _ _ _ _ _ _ h0 => seriesMulFn_getIReg_ne h0 (by unfold numIRegs; omega) (by decide) (by decide)
  have hinv : ∀ c0 rs0, ValidState ctx L B c0 rs0 →
      getIReg (seriesInvFn 6 3 23 5 (c0, rs0)).1 3 = getIReg c0 3 :=
    fun c0 rs0 h0 => by
      cases L with
      | zero =>
        unfold seriesInvFn forReg1UpFn
        dsimp only [Function.comp_apply]
        set q0 := runScanFn 2 6 5 0 (c0, rs0)
        set q1 := runScanFn 2 23 5 0 q0
        set q2 : Ctrl × List Row := (zeroSRegFn 1 q1.1, q1.2)
        set q3 := runScanFn 9 23 1 0 q2
        have hv0 := ValidPres.runScan 2 6 5 0 ctx 0 B c0 rs0 h0
        have hv1 := ValidPres.runScan 2 23 5 0 ctx 0 B q0.1 q0.2 hv0
        have hv2 : ValidState ctx 0 B q2.1 q2.2 :=
          ⟨validCtrl_setSReg hv1.1 (by rw [hv1.1.1]; exact rZero_valid hv1.1.2.1.1), hv1.2⟩
        have hv3 := ValidPres.runScan 9 23 1 0 ctx 0 B q2.1 q2.2 hv2
        have h4' : getIReg q3.1 4 = 0 := hv3.1.2.2.2.2.2.1
        rw [h4', Nat.zero_sub, Function.iterate_zero_apply]
        have h3l : 3 < q3.1.2.1.length := by rw [hv3.1.2.2.2.1]; unfold numIRegs; omega
        rw [oneIRegFn, getIReg_setIReg_ne h3l (by decide),
          runScanFn_getIReg_ne 9 23 1 0 hv2 (by unfold numIRegs; omega) (by decide)]
        change getIReg q1.1 3 = getIReg c0 3
        rw [runScanFn_getIReg_ne 2 23 5 0 hv0 (by unfold numIRegs; omega) (by decide),
          runScanFn_getIReg_ne 2 6 5 0 h0 (by unfold numIRegs; omega) (by decide)]
      | succ K =>
        exact (seriesInvFn_agrees h0 (by unfold numSlots; omega) (by unfold numSlots; omega)
          (by unfold numSlots; omega) (by decide) (by decide) (by decide)
          (by unfold numSRegs; omega) (by decide) (by decide)).2.2.1 3
          (by unfold numIRegs; omega) (by decide) (by decide) (by decide)
  have hth : ∀ d t u ui, ∀ c0 rs0, ValidState ctx L B c0 rs0 →
      getIReg (thetaTruncFn d t u ui (c0, rs0)).1 3 = getIReg c0 3 :=
    fun d t u ui c0 rs0 h0 => thetaTruncFn_keep_ireg3 d t u ui ctx L B c0 rs0 h0
  have hInit : ∀ c0 rs0, ValidState ctx L B c0 rs0 → getIReg (chartStepInitFn (c0, rs0)).1 3 = getIReg c0 3 := by
    unfold chartStepInitFn
    exact keep_ireg_comp (validPres_seriesInv 6 3 23 5) (hth _ _ _ _) hinv
  have hE0 : ∀ c0 rs0, ValidState ctx L B c0 rs0 → getIReg (chartStepE0Fn (c0, rs0)).1 3 = getIReg c0 3 := by
    unfold chartStepE0Fn
    have p1 := validPres_seriesMul 8 3 3 23
    have p2 := (validPres_seriesMul 9 6 6 23).compR p1
    have p3 := (validPres_thetaTrunc 10 5 8 9).compR p2
    have p4 := (validPres_seriesMul 11 4 4 23).compR p3
    have p5 := (validPres_seriesMul 12 11 4 23).compR p4
    have p6 := (validPres_seriesMul 13 12 3 23).compR p5
    have p7 := (validPres_seriesMul 22 13 10 23).compR p6
    have p8 := (validPres_seriesMul 11 7 7 23).compR p7
    have p9 := (validPres_seriesMul 12 11 11 23).compR p8
    have p10 := (validPres_seriesMul 13 0 12 23).compR p9
    have p11 := (ValidPres.runScan 4 22 22 13).compR p10
    exact keep_ireg_comp p11 (hsc _ _ _ _) (keep_ireg_comp p10 (hsc _ _ _ _)
      (keep_ireg_comp p9 (hmul _ _ _ _) (keep_ireg_comp p8 (hmul _ _ _ _)
        (keep_ireg_comp p7 (hmul _ _ _ _) (keep_ireg_comp p6 (hmul _ _ _ _)
          (keep_ireg_comp p5 (hmul _ _ _ _) (keep_ireg_comp p4 (hmul _ _ _ _)
            (keep_ireg_comp p3 (hmul _ _ _ _) (keep_ireg_comp p2 (hth _ _ _ _)
              (keep_ireg_comp p1 (hmul _ _ _ _) (hmul _ _ _ _)))))))))))
  have hE1 : ∀ c0 rs0, ValidState ctx L B c0 rs0 → getIReg (chartStepE1Fn (c0, rs0)).1 3 = getIReg c0 3 := by
    unfold chartStepE1Fn
    have p1 := validPres_seriesMul 13 8 3 23
    have p2 := (ValidPres.runScan 1 8 13 0).compR p1
    have p3 := (validPres_seriesMul 13 9 6 23).compR p2
    have p4 := (ValidPres.runScan 1 9 13 0).compR p3
    have p5 := (validPres_thetaTrunc 10 5 8 9).compR p4
    have p6 := (validPres_seriesMul 11 12 12 23).compR p5
    have p7 := (validPres_seriesMul 12 11 7 23).compR p6
    have p8 := (validPres_seriesMul 13 1 12 23).compR p7
    have p9 := (ValidPres.runScan 1 22 11 0).compR p8
    have p10 := (validPres_seriesMul 11 4 4 23).compR p9
    have p11 := (validPres_seriesMul 12 11 11 23).compR p10
    have p12 := (validPres_seriesMul 11 12 12 23).compR p11
    have p13 := (validPres_seriesMul 12 11 8 23).compR p12
    have p14 := (validPres_seriesMul 11 12 10 23).compR p13
    have p15 := (ValidPres.runScan 4 13 11 13).compR p14
    exact keep_ireg_comp p15 (hsc _ _ _ _) (keep_ireg_comp p14 (hsc _ _ _ _)
      (keep_ireg_comp p13 (hmul _ _ _ _) (keep_ireg_comp p12 (hmul _ _ _ _)
        (keep_ireg_comp p11 (hmul _ _ _ _) (keep_ireg_comp p10 (hmul _ _ _ _)
          (keep_ireg_comp p9 (hmul _ _ _ _) (keep_ireg_comp p8 (hsc _ _ _ _)
            (keep_ireg_comp p7 (hmul _ _ _ _) (keep_ireg_comp p6 (hmul _ _ _ _)
              (keep_ireg_comp p5 (hmul _ _ _ _) (keep_ireg_comp p4 (hth _ _ _ _)
                (keep_ireg_comp p3 (hsc _ _ _ _) (keep_ireg_comp p2 (hmul _ _ _ _)
                  (keep_ireg_comp p1 (hsc _ _ _ _) (hmul _ _ _ _)))))))))))))))
  have hE2 : ∀ c0 rs0, ValidState ctx L B c0 rs0 → getIReg (chartStepE2UpdateFn (c0, rs0)).1 3 = getIReg c0 3 := by
    unfold chartStepE2UpdateFn
    have p1 := validPres_seriesMul 11 8 8 23
    have p2 := (validPres_seriesMul 13 8 3 23).compR p1
    have p3 := (ValidPres.runScan 1 8 13 0).compR p2
    have p4 := (validPres_seriesMul 13 9 6 23).compR p3
    have p5 := (ValidPres.runScan 1 9 13 0).compR p4
    have p6 := (validPres_thetaTrunc 10 5 8 9).compR p5
    have p7 := (validPres_seriesMul 12 22 22 23).compR p6
    have p8 := (validPres_seriesMul 22 2 12 23).compR p7
    have p9 := (validPres_seriesMul 12 4 4 23).compR p8
    have p10 := (validPres_seriesMul 13 12 4 23).compR p9
    have p11 := (validPres_seriesMul 8 12 12 23).compR p10
    have p12 := (validPres_seriesMul 9 8 8 23).compR p11
    have p13 := (validPres_seriesMul 12 9 8 23).compR p12
    have p14 := (validPres_seriesMul 8 12 13 23).compR p13
    have p15 := (validPres_seriesMul 12 8 11 23).compR p14
    have p16 := (validPres_seriesMul 13 12 10 23).compR p15
    have p17 := (ValidPres.runScan 4 13 13 22).compR p16
    have p18 := (ValidPres.runScan 10 13 3 2).compR p17
    have p19 := validPres_chartJacSolveCtrl.compR p18
    have p20 := (ValidPres.runScan 12 3 3 3).compR p19
    have p21 := (ValidPres.runScan 12 4 3 7).compR p20
    exact keep_ireg_comp p21 (hsc _ _ _ _) (keep_ireg_comp p20 (hsc _ _ _ _)
      (keep_ireg_comp p19 (hsc _ _ _ _) (keep_ireg_comp p18 (fun _ _ _ => rfl)
        (keep_ireg_comp p17 (hsc _ _ _ _) (keep_ireg_comp p16 (hsc _ _ _ _)
          (keep_ireg_comp p15 (hmul _ _ _ _) (keep_ireg_comp p14 (hmul _ _ _ _)
            (keep_ireg_comp p13 (hmul _ _ _ _) (keep_ireg_comp p12 (hmul _ _ _ _)
              (keep_ireg_comp p11 (hmul _ _ _ _) (keep_ireg_comp p10 (hmul _ _ _ _)
                (keep_ireg_comp p9 (hmul _ _ _ _) (keep_ireg_comp p8 (hmul _ _ _ _)
                  (keep_ireg_comp p7 (hmul _ _ _ _) (keep_ireg_comp p6 (hmul _ _ _ _)
                    (keep_ireg_comp p5 (hth _ _ _ _) (keep_ireg_comp p4 (hsc _ _ _ _)
                      (keep_ireg_comp p3 (hmul _ _ _ _) (keep_ireg_comp p2 (hsc _ _ _ _)
                        (keep_ireg_comp p1 (hmul _ _ _ _) (hmul _ _ _ _)))))))))))))))))))))
  unfold chartStepFn
  exact keep_ireg_comp (validPres_chartStepE1.compR (validPres_chartStepE0.compR validPres_chartStepInit)) hE2
    (keep_ireg_comp (validPres_chartStepE0.compR validPres_chartStepInit) hE1
      (keep_ireg_comp validPres_chartStepInit hE0 hInit))

theorem realizes_chartLift : Realizes chartLiftFn 4 := by
  have hstep : Realizes chartStepFn 3 := by
    unfold chartStepFn
    have h1 := rSeq (d := 3) realizes_chartStepE0 realizes_chartStepInit validPres_chartStepInit
    have p1 := validPres_chartStepE0.compR validPres_chartStepInit
    have h2 := rSeq (d := 3) realizes_chartStepE1 h1 p1
    have p2 := validPres_chartStepE1.compR p1
    simpa only [Function.comp_assoc] using rSeq (d := 3) realizes_chartStepE2Update h2 p2
  unfold chartLiftFn
  have h0 := rSeq (d := 1) (Realizes.runScan 18 4 1 0) (Realizes.runScan 2 3 4 0) (ValidPres.runScan 2 3 4 0)
  have p0 := (ValidPres.runScan 18 4 1 0).compR (ValidPres.runScan 2 3 4 0)
  have h1 := rSeq (d := 1) (Realizes.runScan 0 5 0 0) h0 p0
  have p1 := (ValidPres.runScan 0 5 0 0).compR p0
  simpa only [Function.comp_assoc] using
    rSeq (d := 4)
      (Realizes.forReg1Up (by unfold numIRegs; omega) (by decide) hstep validPres_chartStep chartStepFn_keep_ireg3)
      h1 p1

/-! ### Agreement of the 4 sub-phases of `chartStepFn` -/

private lemma chartStepInitFn_agrees {ctx : RingCtx} {K B : ℕ} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs) (hm : 0 < ctx.2.length) :
    let st := chartStepInitFn (c, rs)
    let fLift := ctxPoly ctx.1 ctx.2
    let U := evalColSeries fLift ctx 3 K rs
    let t := evalColSeries fLift ctx 5 K rs
    let Uinv := seriesInv U (evalElem fLift (getSReg c 5))
    ValidState ctx (K + 1) B st.1 st.2 ∧
    getIReg st.1 3 = getIReg c 3 ∧
    (∀ sr < numSRegs, 3 ≤ sr → getSReg st.1 sr = getSReg c sr) ∧
    (∀ s < 6, evalColSeries fLift ctx s K st.2 = evalColSeries fLift ctx s K rs) ∧
    evalColSeries fLift ctx 6 K st.2 = Uinv ∧
    evalColSeries fLift ctx 7 K st.2 = thetaTruncFast t U Uinv := by
  dsimp only [chartStepInitFn, Function.comp_apply]
  set fLift := ctxPoly ctx.1 ctx.2
  rcases h1 : seriesInvFn 6 3 23 5 (c, rs) with ⟨c1, rs1⟩
  obtain ⟨hv1, hr1, hsr1, hval1, hne1⟩ := step_seriesInv hv h1
  have h2 := thetaTruncFn_agrees hv1 hm (dst := 7) (tSlot := 5) (uSlot := 3) (uInvSlot := 6)
    (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
  refine ⟨h2.1,
    by rw [h2.2.1, hr1 3 (by unfold numIRegs; omega) (by decide) (by decide) (by decide)],
    fun sr hsr h3 => by rw [h2.2.2.1 sr hsr h3, hsr1 sr hsr (by omega) (by omega)],
    fun s hs => by
      rw [h2.2.2.2.1 s (by unfold numSlots; omega) (by omega) (Or.inl (by omega)),
        hne1 s (by unfold numSlots; omega) (by omega) (by omega)],
    by rw [h2.2.2.2.1 6 (by unfold numSlots; omega) (by decide) (Or.inl (by omega)), hval1],
    by rw [h2.2.2.2.2, hne1 5 (by unfold numSlots; omega) (by decide) (by decide),
           hne1 3 (by unfold numSlots; omega) (by decide) (by decide), hval1]⟩

set_option maxHeartbeats 400000 in
private lemma chartStepE0Fn_agrees {ctx : RingCtx} {K B : ℕ} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs) (hm : 0 < ctx.2.length) (hidx : getIReg c 3 < K + 1) :
    let st := chartStepE0Fn (c, rs)
    let fLift := ctxPoly ctx.1 ctx.2
    let b0 := evalColSeries fLift ctx 0 K rs
    let U := evalColSeries fLift ctx 3 K rs
    let g := evalColSeries fLift ctx 4 K rs
    let t := evalColSeries fLift ctx 5 K rs
    let Uinv := evalColSeries fLift ctx 6 K rs
    let th1 := evalColSeries fLift ctx 7 K rs
    let U2 := seriesMul U U
    let Uinv2 := seriesMul Uinv Uinv
    let th2 := thetaTruncFast t U2 Uinv2
    let g3 := seriesMul (seriesMul g g) g
    let th1_4 := seriesMul (seriesMul th1 th1) (seriesMul th1 th1)
    let e0 := seriesSub (seriesMul (seriesMul g3 U) th2) (seriesMul b0 th1_4)
    ValidState ctx (K + 1) B st.1 st.2 ∧
    getIReg st.1 3 = getIReg c 3 ∧
    (∀ sr < numSRegs, 4 ≤ sr → getSReg st.1 sr = getSReg c sr) ∧
    (∀ s < 8, evalColSeries fLift ctx s K st.2 = evalColSeries fLift ctx s K rs) ∧
    evalColSeries fLift ctx 8 K st.2 = U2 ∧
    evalColSeries fLift ctx 9 K st.2 = Uinv2 ∧
    evalColSeries fLift ctx 12 K st.2 = th1_4 ∧
    evalElem fLift (getSReg st.1 3) = coeffOrZero e0 (getIReg c 3) := by
  dsimp only [chartStepE0Fn, Function.comp_apply]
  set fLift := ctxPoly ctx.1 ctx.2
  rcases h1 : seriesMulFn 8 3 3 23 (c, rs) with ⟨c1, rs1⟩
  rcases h2 : seriesMulFn 9 6 6 23 (c1, rs1) with ⟨c2, rs2⟩
  rcases h3 : thetaTruncFn 10 5 8 9 (c2, rs2) with ⟨c3, rs3⟩
  rcases h4 : seriesMulFn 11 4 4 23 (c3, rs3) with ⟨c4, rs4⟩
  rcases h5 : seriesMulFn 12 11 4 23 (c4, rs4) with ⟨c5, rs5⟩
  rcases h6 : seriesMulFn 13 12 3 23 (c5, rs5) with ⟨c6, rs6⟩
  rcases h7 : seriesMulFn 22 13 10 23 (c6, rs6) with ⟨c7, rs7⟩
  rcases h8 : seriesMulFn 11 7 7 23 (c7, rs7) with ⟨c8, rs8⟩
  rcases h9 : seriesMulFn 12 11 11 23 (c8, rs8) with ⟨c9, rs9⟩
  rcases h10 : seriesMulFn 13 0 12 23 (c9, rs9) with ⟨c10, rs10⟩
  rcases h11 : runScanFn 4 22 22 13 (c10, rs10) with ⟨c11, rs11⟩
  rcases h12 : runScanFn 10 22 3 3 (c11, rs11) with ⟨c12, rs12⟩
  obtain ⟨hv1, hr1, hsr1, hval1, hne1⟩ := step_seriesMul hv h1
  obtain ⟨hv2, hr2, hsr2, hval2, hne2⟩ := step_seriesMul hv1 h2
  have h3a := thetaTruncFn_agrees hv2 hm (dst := 10) (tSlot := 5) (uSlot := 8) (uInvSlot := 9)
    (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
  dsimp only at h3a; rw [h3] at h3a
  obtain ⟨hv3, hr3, hsr3, hne3, hval3⟩ := h3a
  obtain ⟨hv4, hr4, hsr4, hval4, hne4⟩ := step_seriesMul hv3 h4
  obtain ⟨hv5, hr5, hsr5, hval5, hne5⟩ := step_seriesMul hv4 h5
  obtain ⟨hv6, hr6, hsr6, hval6, hne6⟩ := step_seriesMul hv5 h6
  obtain ⟨hv7, hr7, hsr7, hval7, hne7⟩ := step_seriesMul hv6 h7
  obtain ⟨hv8, hr8, hsr8, hval8, hne8⟩ := step_seriesMul hv7 h8
  obtain ⟨hv9, hr9, hsr9, hval9, hne9⟩ := step_seriesMul hv8 h9
  obtain ⟨hv10, hr10, hsr10, hval10, hne10⟩ := step_seriesMul hv9 h10
  obtain ⟨hv11, hr11, hsr11, hne11⟩ := step_runScan_pure hv10 h11 (by omega) (by omega)
  have hr3_c11 : getIReg c11 3 = getIReg c 3 := by
    rw [hr11 3 (by unfold numIRegs; omega) (by decide),
      hr10 3 (by unfold numIRegs; omega) (by decide) (by decide),
      hr9 3 (by unfold numIRegs; omega) (by decide) (by decide),
      hr8 3 (by unfold numIRegs; omega) (by decide) (by decide),
      hr7 3 (by unfold numIRegs; omega) (by decide) (by decide),
      hr6 3 (by unfold numIRegs; omega) (by decide) (by decide),
      hr5 3 (by unfold numIRegs; omega) (by decide) (by decide),
      hr4 3 (by unfold numIRegs; omega) (by decide) (by decide),
      hr3,
      hr2 3 (by unfold numIRegs; omega) (by decide) (by decide),
      hr1 3 (by unfold numIRegs; omega) (by decide) (by decide)]
  obtain ⟨hv12, hrs12, hr12, hsr12, hread12⟩ := step_runScan_readAt hv11 h12 (hidx := by rw [hr3_c11]; exact hidx)
  -- Frame helpers:
  have hfr_lo : ∀ s < 8, evalColSeries fLift ctx s K rs11 = evalColSeries fLift ctx s K rs := fun s hs => by
    have hlt : s < numSlots := by unfold numSlots; omega
    rw [hne11 s hlt (by omega), hne10 s hlt (by omega) (by omega), hne9 s hlt (by omega) (by omega),
      hne8 s hlt (by omega) (by omega), hne7 s hlt (by omega) (by omega), hne6 s hlt (by omega) (by omega),
      hne5 s hlt (by omega) (by omega), hne4 s hlt (by omega) (by omega),
      hne3 s hlt (by omega) (Or.inl (by omega)), hne2 s hlt (by omega) (by omega),
      hne1 s hlt (by omega) (by omega)]
  have hfr_8_10 : ∀ s, (s = 8 ∨ s = 9) → evalColSeries fLift ctx s K rs11 = evalColSeries fLift ctx s K rs2 := by
    intro s hs
    have hlt : s < numSlots := by unfold numSlots; omega
    rw [hne11 s hlt (by omega), hne10 s hlt (by omega) (by omega), hne9 s hlt (by omega) (by omega),
      hne8 s hlt (by omega) (by omega), hne7 s hlt (by omega) (by omega), hne6 s hlt (by omega) (by omega),
      hne5 s hlt (by omega) (by omega), hne4 s hlt (by omega) (by omega),
      hne3 s hlt (by omega) (Or.inl (by omega))]
  have h8_2 : evalColSeries fLift ctx 8 K rs2 =
      seriesMul (evalColSeries fLift ctx 3 K rs) (evalColSeries fLift ctx 3 K rs) := by
    rw [hne2 8 (by unfold numSlots; omega) (by decide) (by decide), hval1]
  have h9_2 : evalColSeries fLift ctx 9 K rs2 =
      seriesMul (evalColSeries fLift ctx 6 K rs) (evalColSeries fLift ctx 6 K rs) := by
    rw [hval2, hne1 6 (by unfold numSlots; omega) (by decide) (by decide)]
  have h10_3 : evalColSeries fLift ctx 10 K rs3 =
      thetaTruncFast (evalColSeries fLift ctx 5 K rs)
        (seriesMul (evalColSeries fLift ctx 3 K rs) (evalColSeries fLift ctx 3 K rs))
        (seriesMul (evalColSeries fLift ctx 6 K rs) (evalColSeries fLift ctx 6 K rs)) := by
    rw [hval3, hne2 5 (by unfold numSlots; omega) (by decide) (by decide),
      hne1 5 (by unfold numSlots; omega) (by decide) (by decide), h8_2, h9_2]
  have hlo3 : ∀ s < 8, evalColSeries fLift ctx s K rs3 = evalColSeries fLift ctx s K rs := fun s hs => by
    have hlt : s < numSlots := by unfold numSlots; omega
    rw [hne3 s hlt (by omega) (Or.inl (by omega)), hne2 s hlt (by omega) (by omega),
      hne1 s hlt (by omega) (by omega)]
  have h22_7 : evalColSeries fLift ctx 22 K rs7 =
      seriesMul (seriesMul (seriesMul (seriesMul (evalColSeries fLift ctx 4 K rs) (evalColSeries fLift ctx 4 K rs))
        (evalColSeries fLift ctx 4 K rs)) (evalColSeries fLift ctx 3 K rs))
        (evalColSeries fLift ctx 10 K rs3) := by
    rw [hval7, hval6, hval5, hval4,
      hne5 3 (by unfold numSlots; omega) (by decide) (by decide),
      hne4 3 (by unfold numSlots; omega) (by decide) (by decide),
      hne4 4 (by unfold numSlots; omega) (by decide) (by decide),
      hne6 10 (by unfold numSlots; omega) (by decide) (by decide),
      hne5 10 (by unfold numSlots; omega) (by decide) (by decide),
      hne4 10 (by unfold numSlots; omega) (by decide) (by decide),
      hlo3 3 (by omega), hlo3 4 (by omega)]
  have h12_9 : evalColSeries fLift ctx 12 K rs9 =
      seriesMul (seriesMul (evalColSeries fLift ctx 7 K rs) (evalColSeries fLift ctx 7 K rs))
        (seriesMul (evalColSeries fLift ctx 7 K rs) (evalColSeries fLift ctx 7 K rs)) := by
    rw [hval9, hval8,
      hne7 7 (by unfold numSlots; omega) (by decide) (by decide),
      hne6 7 (by unfold numSlots; omega) (by decide) (by decide),
      hne5 7 (by unfold numSlots; omega) (by decide) (by decide),
      hne4 7 (by unfold numSlots; omega) (by decide) (by decide), hlo3 7 (by omega)]
  have h13_10 : evalColSeries fLift ctx 13 K rs10 =
      seriesMul (evalColSeries fLift ctx 0 K rs) (evalColSeries fLift ctx 12 K rs9) := by
    rw [hval10,
      hne9 0 (by unfold numSlots; omega) (by decide) (by decide),
      hne8 0 (by unfold numSlots; omega) (by decide) (by decide),
      hne7 0 (by unfold numSlots; omega) (by decide) (by decide),
      hne6 0 (by unfold numSlots; omega) (by decide) (by decide),
      hne5 0 (by unfold numSlots; omega) (by decide) (by decide),
      hne4 0 (by unfold numSlots; omega) (by decide) (by decide), hlo3 0 (by omega)]
  have h22_11 : evalColSeries fLift ctx 22 K rs11 =
      seriesSub (evalColSeries fLift ctx 22 K rs7) (evalColSeries fLift ctx 13 K rs10) := by
    have h := evalColSeries_runScan_sub hv10 (a := 22) (b := 22) (c := 13) (by unfold numSlots; omega)
    rw [h11] at h
    rw [h, hne10 22 (by unfold numSlots; omega) (by decide) (by decide),
      hne9 22 (by unfold numSlots; omega) (by decide) (by decide),
      hne8 22 (by unfold numSlots; omega) (by decide) (by decide)]
  refine ⟨hv12,
    by rw [hr12 3 (by unfold numIRegs; omega) (by decide), hr3_c11],
    fun sr hsr h4 => by
      rw [hsr12 sr hsr (by omega), hsr11,
        hsr10 sr hsr (by omega) (by omega), hsr9 sr hsr (by omega) (by omega),
        hsr8 sr hsr (by omega) (by omega), hsr7 sr hsr (by omega) (by omega),
        hsr6 sr hsr (by omega) (by omega), hsr5 sr hsr (by omega) (by omega),
        hsr4 sr hsr (by omega) (by omega), hsr3 sr hsr (by omega),
        hsr2 sr hsr (by omega) (by omega), hsr1 sr hsr (by omega) (by omega)],
    fun s hs => by rw [hrs12, hfr_lo s hs],
    by rw [hrs12, hfr_8_10 8 (Or.inl rfl), h8_2],
    by rw [hrs12, hfr_8_10 9 (Or.inr rfl), h9_2],
    by rw [hrs12, hne11 12 (by unfold numSlots; omega) (by decide),
           hne10 12 (by unfold numSlots; omega) (by decide) (by decide), h12_9],
    ?_⟩
  rw [hread12, hr3_c11, coeffOrZero_of_lt _ hidx]
  have h22j := congrFun h22_11 ⟨getIReg c 3, hidx⟩
  simp only [evalColSeries] at h22j
  rw [h22j, h22_7, h10_3, h13_10, h12_9]

set_option maxHeartbeats 500000 in
private lemma chartStepE1Fn_agrees {ctx : RingCtx} {K B : ℕ} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs) (hm : 0 < ctx.2.length) (hidx : getIReg c 3 < K + 1) :
    let st := chartStepE1Fn (c, rs)
    let fLift := ctxPoly ctx.1 ctx.2
    let b1 := evalColSeries fLift ctx 1 K rs
    let U := evalColSeries fLift ctx 3 K rs
    let g := evalColSeries fLift ctx 4 K rs
    let t := evalColSeries fLift ctx 5 K rs
    let Uinv := evalColSeries fLift ctx 6 K rs
    let th1 := evalColSeries fLift ctx 7 K rs
    let U2 := evalColSeries fLift ctx 8 K rs
    let Uinv2 := evalColSeries fLift ctx 9 K rs
    let th1_4 := evalColSeries fLift ctx 12 K rs
    let U3 := seriesMul U2 U
    let Uinv3 := seriesMul Uinv2 Uinv
    let th3 := thetaTruncFast t U3 Uinv3
    let th1_8 := seriesMul th1_4 th1_4
    let th1_9 := seriesMul th1_8 th1
    let g2 := seriesMul g g
    let g4 := seriesMul g2 g2
    let g8 := seriesMul g4 g4
    let e1 := seriesSub (seriesMul (seriesMul g8 U3) th3) (seriesMul b1 th1_9)
    ValidState ctx (K + 1) B st.1 st.2 ∧
    getIReg st.1 3 = getIReg c 3 ∧
    (∀ sr < numSRegs, 3 ≤ sr → sr ≠ 7 → getSReg st.1 sr = getSReg c sr) ∧
    (∀ s < 8, evalColSeries fLift ctx s K st.2 = evalColSeries fLift ctx s K rs) ∧
    evalColSeries fLift ctx 8 K st.2 = U3 ∧
    evalColSeries fLift ctx 9 K st.2 = Uinv3 ∧
    evalColSeries fLift ctx 22 K st.2 = th1_8 ∧
    evalElem fLift (getSReg st.1 7) = coeffOrZero e1 (getIReg c 3) := by
  dsimp only [chartStepE1Fn, Function.comp_apply]
  set fLift := ctxPoly ctx.1 ctx.2
  rcases h1 : seriesMulFn 13 8 3 23 (c, rs) with ⟨c1, rs1⟩
  rcases h2 : runScanFn 1 8 13 0 (c1, rs1) with ⟨c2, rs2⟩
  rcases h3 : seriesMulFn 13 9 6 23 (c2, rs2) with ⟨c3, rs3⟩
  rcases h4 : runScanFn 1 9 13 0 (c3, rs3) with ⟨c4, rs4⟩
  rcases h5 : thetaTruncFn 10 5 8 9 (c4, rs4) with ⟨c5, rs5⟩
  rcases h6 : seriesMulFn 11 12 12 23 (c5, rs5) with ⟨c6, rs6⟩
  rcases h7 : seriesMulFn 12 11 7 23 (c6, rs6) with ⟨c7, rs7⟩
  rcases h8 : seriesMulFn 13 1 12 23 (c7, rs7) with ⟨c8, rs8⟩
  rcases h9 : runScanFn 1 22 11 0 (c8, rs8) with ⟨c9, rs9⟩
  rcases h10 : seriesMulFn 11 4 4 23 (c9, rs9) with ⟨c10, rs10⟩
  rcases h11 : seriesMulFn 12 11 11 23 (c10, rs10) with ⟨c11, rs11⟩
  rcases h12 : seriesMulFn 11 12 12 23 (c11, rs11) with ⟨c12, rs12⟩
  rcases h13 : seriesMulFn 12 11 8 23 (c12, rs12) with ⟨c13, rs13⟩
  rcases h14 : seriesMulFn 11 12 10 23 (c13, rs13) with ⟨c14, rs14⟩
  rcases h15 : runScanFn 4 13 11 13 (c14, rs14) with ⟨c15, rs15⟩
  rcases h16 : runScanFn 10 13 3 7 (c15, rs15) with ⟨c16, rs16⟩
  obtain ⟨hv1, hr1, hsr1, hval1, hne1⟩ := step_seriesMul hv h1
  obtain ⟨hv2, hr2, hsr2, hne2⟩ := step_runScan_pure hv1 h2 (by omega) (by omega)
  obtain ⟨hv3, hr3, hsr3, hval3, hne3⟩ := step_seriesMul hv2 h3
  obtain ⟨hv4, hr4, hsr4, hne4⟩ := step_runScan_pure hv3 h4 (by omega) (by omega)
  have h5a := thetaTruncFn_agrees hv4 hm (dst := 10) (tSlot := 5) (uSlot := 8) (uInvSlot := 9)
    (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
  dsimp only at h5a; rw [h5] at h5a
  obtain ⟨hv5, hr5, hsr5, hne5, hval5⟩ := h5a
  obtain ⟨hv6, hr6, hsr6, hval6, hne6⟩ := step_seriesMul hv5 h6
  obtain ⟨hv7, hr7, hsr7, hval7, hne7⟩ := step_seriesMul hv6 h7
  obtain ⟨hv8, hr8, hsr8, hval8, hne8⟩ := step_seriesMul hv7 h8
  obtain ⟨hv9, hr9, hsr9, hne9⟩ := step_runScan_pure hv8 h9 (by omega) (by omega)
  obtain ⟨hv10, hr10, hsr10, hval10, hne10⟩ := step_seriesMul hv9 h10
  obtain ⟨hv11, hr11, hsr11, hval11, hne11⟩ := step_seriesMul hv10 h11
  obtain ⟨hv12, hr12, hsr12, hval12, hne12⟩ := step_seriesMul hv11 h12
  obtain ⟨hv13, hr13, hsr13, hval13, hne13⟩ := step_seriesMul hv12 h13
  obtain ⟨hv14, hr14, hsr14, hval14, hne14⟩ := step_seriesMul hv13 h14
  obtain ⟨hv15, hr15, hsr15, hne15⟩ := step_runScan_pure hv14 h15 (by omega) (by omega)
  have hr3_c15 : getIReg c15 3 = getIReg c 3 := by
    rw [hr15 3 (by unfold numIRegs; omega) (by decide),
      hr14 3 (by unfold numIRegs; omega) (by decide) (by decide),
      hr13 3 (by unfold numIRegs; omega) (by decide) (by decide),
      hr12 3 (by unfold numIRegs; omega) (by decide) (by decide),
      hr11 3 (by unfold numIRegs; omega) (by decide) (by decide),
      hr10 3 (by unfold numIRegs; omega) (by decide) (by decide),
      hr9 3 (by unfold numIRegs; omega) (by decide),
      hr8 3 (by unfold numIRegs; omega) (by decide) (by decide),
      hr7 3 (by unfold numIRegs; omega) (by decide) (by decide),
      hr6 3 (by unfold numIRegs; omega) (by decide) (by decide),
      hr5,
      hr4 3 (by unfold numIRegs; omega) (by decide),
      hr3 3 (by unfold numIRegs; omega) (by decide) (by decide),
      hr2 3 (by unfold numIRegs; omega) (by decide),
      hr1 3 (by unfold numIRegs; omega) (by decide) (by decide)]
  obtain ⟨hv16, hrs16, hr16, hsr16, hread16⟩ := step_runScan_readAt hv15 h16 (hidx := by rw [hr3_c15]; exact hidx)
  have hlo4 : ∀ s < 8, evalColSeries fLift ctx s K rs4 = evalColSeries fLift ctx s K rs := fun s hs => by
    have hlt : s < numSlots := by unfold numSlots; omega
    rw [hne4 s hlt (by omega), hne3 s hlt (by omega) (by omega), hne2 s hlt (by omega),
      hne1 s hlt (by omega) (by omega)]
  have hlo15 : ∀ s < 8, evalColSeries fLift ctx s K rs15 = evalColSeries fLift ctx s K rs := fun s hs => by
    have hlt : s < numSlots := by unfold numSlots; omega
    rw [hne15 s hlt (by omega), hne14 s hlt (by omega) (by omega), hne13 s hlt (by omega) (by omega),
      hne12 s hlt (by omega) (by omega), hne11 s hlt (by omega) (by omega),
      hne10 s hlt (by omega) (by omega), hne9 s hlt (by omega),
      hne8 s hlt (by omega) (by omega), hne7 s hlt (by omega) (by omega),
      hne6 s hlt (by omega) (by omega), hne5 s hlt (by omega) (Or.inl (by omega)), hlo4 s hs]
  have h8_2 : evalColSeries fLift ctx 8 K rs2 =
      seriesMul (evalColSeries fLift ctx 8 K rs) (evalColSeries fLift ctx 3 K rs) := by
    have h := evalColSeries_runScan_copy hv1 (a := 8) (b := 13) (c := 0) (by unfold numSlots; omega)
    rw [h2] at h; rw [h, hval1]
  have h8_4 : evalColSeries fLift ctx 8 K rs4 = evalColSeries fLift ctx 8 K rs2 := by
    rw [hne4 8 (by unfold numSlots; omega) (by decide), hne3 8 (by unfold numSlots; omega) (by decide) (by decide)]
  have h9_4 : evalColSeries fLift ctx 9 K rs4 =
      seriesMul (evalColSeries fLift ctx 9 K rs) (evalColSeries fLift ctx 6 K rs) := by
    have h := evalColSeries_runScan_copy hv3 (a := 9) (b := 13) (c := 0) (by unfold numSlots; omega)
    rw [h4] at h
    rw [h, hval3, hne2 9 (by unfold numSlots; omega) (by decide),
      hne1 9 (by unfold numSlots; omega) (by decide) (by decide),
      hne2 6 (by unfold numSlots; omega) (by decide),
      hne1 6 (by unfold numSlots; omega) (by decide) (by decide)]
  have h89_keep : ∀ s, (s = 8 ∨ s = 9) → evalColSeries fLift ctx s K rs15 = evalColSeries fLift ctx s K rs4 := by
    intro s hs; have hlt : s < numSlots := by unfold numSlots; omega
    rw [hne15 s hlt (by omega), hne14 s hlt (by omega) (by omega), hne13 s hlt (by omega) (by omega),
      hne12 s hlt (by omega) (by omega), hne11 s hlt (by omega) (by omega),
      hne10 s hlt (by omega) (by omega), hne9 s hlt (by omega),
      hne8 s hlt (by omega) (by omega), hne7 s hlt (by omega) (by omega),
      hne6 s hlt (by omega) (by omega), hne5 s hlt (by omega) (Or.inl (by omega))]
  have h10_5 : evalColSeries fLift ctx 10 K rs5 =
      thetaTruncFast (evalColSeries fLift ctx 5 K rs) (evalColSeries fLift ctx 8 K rs2)
        (evalColSeries fLift ctx 9 K rs4) := by
    rw [hval5, hlo4 5 (by omega), h8_4]
  have h11_6 : evalColSeries fLift ctx 11 K rs6 =
      seriesMul (evalColSeries fLift ctx 12 K rs) (evalColSeries fLift ctx 12 K rs) := by
    rw [hval6, hne5 12 (by unfold numSlots; omega) (by decide) (Or.inl (by omega)),
      hne4 12 (by unfold numSlots; omega) (by decide),
      hne3 12 (by unfold numSlots; omega) (by decide) (by decide),
      hne2 12 (by unfold numSlots; omega) (by decide),
      hne1 12 (by unfold numSlots; omega) (by decide) (by decide)]
  have h13_8 : evalColSeries fLift ctx 13 K rs8 =
      seriesMul (evalColSeries fLift ctx 1 K rs)
        (seriesMul (evalColSeries fLift ctx 11 K rs6) (evalColSeries fLift ctx 7 K rs)) := by
    rw [hval8, hval7,
      hne7 1 (by unfold numSlots; omega) (by decide) (by decide),
      hne6 1 (by unfold numSlots; omega) (by decide) (by decide),
      hne5 1 (by unfold numSlots; omega) (by decide) (Or.inl (by omega)), hlo4 1 (by omega),
      hne6 7 (by unfold numSlots; omega) (by decide) (by decide),
      hne5 7 (by unfold numSlots; omega) (by decide) (Or.inl (by omega)), hlo4 7 (by omega)]
  have h22_9 : evalColSeries fLift ctx 22 K rs9 = evalColSeries fLift ctx 11 K rs6 := by
    have h := evalColSeries_runScan_copy hv8 (a := 22) (b := 11) (c := 0) (by unfold numSlots; omega)
    rw [h9] at h
    rw [h, hne8 11 (by unfold numSlots; omega) (by decide) (by decide),
      hne7 11 (by unfold numSlots; omega) (by decide) (by decide)]
  have h11_14 : evalColSeries fLift ctx 11 K rs14 =
      seriesMul (seriesMul
          (seriesMul (seriesMul (seriesMul (evalColSeries fLift ctx 4 K rs) (evalColSeries fLift ctx 4 K rs))
            (seriesMul (evalColSeries fLift ctx 4 K rs) (evalColSeries fLift ctx 4 K rs)))
            (seriesMul (seriesMul (evalColSeries fLift ctx 4 K rs) (evalColSeries fLift ctx 4 K rs))
              (seriesMul (evalColSeries fLift ctx 4 K rs) (evalColSeries fLift ctx 4 K rs))))
          (evalColSeries fLift ctx 8 K rs2))
        (evalColSeries fLift ctx 10 K rs5) := by
    have h4_9 : evalColSeries fLift ctx 4 K rs9 = evalColSeries fLift ctx 4 K rs := by
      rw [hne9 4 (by unfold numSlots; omega) (by decide), hne8 4 (by unfold numSlots; omega) (by decide) (by decide),
        hne7 4 (by unfold numSlots; omega) (by decide) (by decide), hne6 4 (by unfold numSlots; omega) (by decide) (by decide),
        hne5 4 (by unfold numSlots; omega) (by decide) (Or.inl (by omega)), hlo4 4 (by omega)]
    have h8_12 : evalColSeries fLift ctx 8 K rs12 = evalColSeries fLift ctx 8 K rs2 := by
      rw [hne12 8 (by unfold numSlots; omega) (by decide) (by decide),
        hne11 8 (by unfold numSlots; omega) (by decide) (by decide),
        hne10 8 (by unfold numSlots; omega) (by decide) (by decide),
        hne9 8 (by unfold numSlots; omega) (by decide),
        hne8 8 (by unfold numSlots; omega) (by decide) (by decide),
        hne7 8 (by unfold numSlots; omega) (by decide) (by decide),
        hne6 8 (by unfold numSlots; omega) (by decide) (by decide),
        hne5 8 (by unfold numSlots; omega) (by decide) (Or.inl (by omega)), h8_4]
    have h10_13 : evalColSeries fLift ctx 10 K rs13 = evalColSeries fLift ctx 10 K rs5 := by
      rw [hne13 10 (by unfold numSlots; omega) (by decide) (by decide),
        hne12 10 (by unfold numSlots; omega) (by decide) (by decide),
        hne11 10 (by unfold numSlots; omega) (by decide) (by decide),
        hne10 10 (by unfold numSlots; omega) (by decide) (by decide),
        hne9 10 (by unfold numSlots; omega) (by decide),
        hne8 10 (by unfold numSlots; omega) (by decide) (by decide),
        hne7 10 (by unfold numSlots; omega) (by decide) (by decide),
        hne6 10 (by unfold numSlots; omega) (by decide) (by decide)]
    rw [hval14, hval13, hval12, hval11, hval10, h4_9, h8_12, h10_13]
  have h13_15 : evalColSeries fLift ctx 13 K rs15 =
      seriesSub (evalColSeries fLift ctx 11 K rs14) (evalColSeries fLift ctx 13 K rs8) := by
    have h := evalColSeries_runScan_sub hv14 (a := 13) (b := 11) (c := 13) (by unfold numSlots; omega)
    rw [h15] at h
    rw [h, hne14 13 (by unfold numSlots; omega) (by decide) (by decide),
      hne13 13 (by unfold numSlots; omega) (by decide) (by decide),
      hne12 13 (by unfold numSlots; omega) (by decide) (by decide),
      hne11 13 (by unfold numSlots; omega) (by decide) (by decide),
      hne10 13 (by unfold numSlots; omega) (by decide) (by decide),
      hne9 13 (by unfold numSlots; omega) (by decide)]
  refine ⟨hv16,
    by rw [hr16 3 (by unfold numIRegs; omega) (by decide), hr3_c15],
    fun sr hsr h3 h7 => by
      rw [hsr16 sr hsr h7, hsr15,
        hsr14 sr hsr (by omega) (by omega), hsr13 sr hsr (by omega) (by omega),
        hsr12 sr hsr (by omega) (by omega), hsr11 sr hsr (by omega) (by omega),
        hsr10 sr hsr (by omega) (by omega), hsr9,
        hsr8 sr hsr (by omega) (by omega), hsr7 sr hsr (by omega) (by omega),
        hsr6 sr hsr (by omega) (by omega), hsr5 sr hsr h3, hsr4,
        hsr3 sr hsr (by omega) (by omega), hsr2, hsr1 sr hsr (by omega) (by omega)],
    fun s hs => by rw [hrs16, hlo15 s hs],
    by rw [hrs16, h89_keep 8 (Or.inl rfl), h8_4, h8_2],
    by rw [hrs16, h89_keep 9 (Or.inr rfl), h9_4],
    by rw [hrs16, hne15 22 (by unfold numSlots; omega) (by decide),
           hne14 22 (by unfold numSlots; omega) (by decide) (by decide),
           hne13 22 (by unfold numSlots; omega) (by decide) (by decide),
           hne12 22 (by unfold numSlots; omega) (by decide) (by decide),
           hne11 22 (by unfold numSlots; omega) (by decide) (by decide),
           hne10 22 (by unfold numSlots; omega) (by decide) (by decide), h22_9, h11_6],
    ?_⟩
  rw [hread16, hr3_c15, coeffOrZero_of_lt _ hidx]
  have h13j := congrFun h13_15 ⟨getIReg c 3, hidx⟩
  simp only [evalColSeries] at h13j
  rw [h13j, h11_14, h10_5, h8_2, h9_4, h13_8, h11_6]

set_option maxHeartbeats 600000 in
private lemma chartStepE2UpdateFn_agrees {ctx : RingCtx} {K B : ℕ} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs) (hm : 0 < ctx.2.length) (hidx : getIReg c 3 < K + 1) :
    let st := chartStepE2UpdateFn (c, rs)
    let fLift := ctxPoly ctx.1 ctx.2
    let b2 := evalColSeries fLift ctx 2 K rs
    let U := evalColSeries fLift ctx 3 K rs
    let g := evalColSeries fLift ctx 4 K rs
    let t := evalColSeries fLift ctx 5 K rs
    let Uinv := evalColSeries fLift ctx 6 K rs
    let U3 := evalColSeries fLift ctx 8 K rs
    let Uinv3 := evalColSeries fLift ctx 9 K rs
    let th1_8 := evalColSeries fLift ctx 22 K rs
    let U6 := seriesMul U3 U3
    let U4 := seriesMul U3 U
    let Uinv4 := seriesMul Uinv3 Uinv
    let th4 := thetaTruncFast t U4 Uinv4
    let th1_16 := seriesMul th1_8 th1_8
    let g2 := seriesMul g g
    let g3 := seriesMul g2 g
    let g4 := seriesMul g2 g2
    let g8 := seriesMul g4 g4
    let g12 := seriesMul g8 g4
    let g15 := seriesMul g12 g3
    let e2 := seriesSub (seriesMul (seriesMul g15 U6) th4) (seriesMul b2 th1_16)
    let d := chartJacSolve (evalElem fLift (getSReg c 4)) (evalElem fLift (getSReg c 5))
      (evalElem fLift (getSReg c 6)) (evalElem fLift (getSReg c 3))
      (evalElem fLift (getSReg c 7)) (coeffOrZero e2 (getIReg c 3))
    ValidState ctx (K + 1) B st.1 st.2 ∧
    getIReg st.1 3 = getIReg c 3 ∧
    getSReg st.1 4 = getSReg c 4 ∧
    getSReg st.1 5 = getSReg c 5 ∧
    getSReg st.1 6 = getSReg c 6 ∧
    (∀ s < 3, evalColSeries fLift ctx s K st.2 = evalColSeries fLift ctx s K rs) ∧
    evalColSeries fLift ctx 3 K st.2 = seriesUpdateAdd U (getIReg c 3) (d 0) ∧
    evalColSeries fLift ctx 4 K st.2 = seriesUpdateAdd g (getIReg c 3) (d 1) ∧
    evalColSeries fLift ctx 5 K st.2 = seriesUpdateAdd t (getIReg c 3) (d 2) := by
  dsimp only [chartStepE2UpdateFn, Function.comp_apply]
  set fLift := ctxPoly ctx.1 ctx.2
  rcases h1 : seriesMulFn 11 8 8 23 (c, rs) with ⟨c1, rs1⟩
  rcases h2 : seriesMulFn 13 8 3 23 (c1, rs1) with ⟨c2, rs2⟩
  rcases h3 : runScanFn 1 8 13 0 (c2, rs2) with ⟨c3, rs3⟩
  rcases h4 : seriesMulFn 13 9 6 23 (c3, rs3) with ⟨c4, rs4⟩
  rcases h5 : runScanFn 1 9 13 0 (c4, rs4) with ⟨c5, rs5⟩
  rcases h6 : thetaTruncFn 10 5 8 9 (c5, rs5) with ⟨c6, rs6⟩
  rcases h7 : seriesMulFn 12 22 22 23 (c6, rs6) with ⟨c7, rs7⟩
  rcases h8 : seriesMulFn 22 2 12 23 (c7, rs7) with ⟨c8, rs8⟩
  rcases h9 : seriesMulFn 12 4 4 23 (c8, rs8) with ⟨c9, rs9⟩
  rcases h10 : seriesMulFn 13 12 4 23 (c9, rs9) with ⟨c10, rs10⟩
  rcases h11 : seriesMulFn 8 12 12 23 (c10, rs10) with ⟨c11, rs11⟩
  rcases h12 : seriesMulFn 9 8 8 23 (c11, rs11) with ⟨c12, rs12⟩
  rcases h13 : seriesMulFn 12 9 8 23 (c12, rs12) with ⟨c13, rs13⟩
  rcases h14 : seriesMulFn 8 12 13 23 (c13, rs13) with ⟨c14, rs14⟩
  rcases h15 : seriesMulFn 12 8 11 23 (c14, rs14) with ⟨c15, rs15⟩
  rcases h16 : seriesMulFn 13 12 10 23 (c15, rs15) with ⟨c16, rs16⟩
  rcases h17 : runScanFn 4 13 13 22 (c16, rs16) with ⟨c17, rs17⟩
  rcases h18 : runScanFn 10 13 3 2 (c17, rs17) with ⟨c18, rs18⟩
  set c19 := chartJacSolveCtrlFn c18
  rcases h20 : runScanFn 12 3 3 3 (c19, rs18) with ⟨c20, rs20⟩
  rcases h21 : runScanFn 12 4 3 7 (c20, rs20) with ⟨c21, rs21⟩
  rcases h22 : runScanFn 12 5 3 2 (c21, rs21) with ⟨c22, rs22⟩
  obtain ⟨hv1, hr1, hsr1, hval1, hne1⟩ := step_seriesMul hv h1
  obtain ⟨hv2, hr2, hsr2, hval2, hne2⟩ := step_seriesMul hv1 h2
  obtain ⟨hv3, hr3, hsr3, hne3⟩ := step_runScan_pure hv2 h3 (by omega) (by omega)
  obtain ⟨hv4, hr4, hsr4, hval4, hne4⟩ := step_seriesMul hv3 h4
  obtain ⟨hv5, hr5, hsr5, hne5⟩ := step_runScan_pure hv4 h5 (by omega) (by omega)
  have h6a := thetaTruncFn_agrees hv5 hm (dst := 10) (tSlot := 5) (uSlot := 8) (uInvSlot := 9)
    (by omega) (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
  dsimp only at h6a; rw [h6] at h6a
  obtain ⟨hv6, hr6, hsr6, hne6, hval6⟩ := h6a
  obtain ⟨hv7, hr7, hsr7, hval7, hne7⟩ := step_seriesMul hv6 h7
  obtain ⟨hv8, hr8, hsr8, hval8, hne8⟩ := step_seriesMul hv7 h8
  obtain ⟨hv9, hr9, hsr9, hval9, hne9⟩ := step_seriesMul hv8 h9
  obtain ⟨hv10, hr10, hsr10, hval10, hne10⟩ := step_seriesMul hv9 h10
  obtain ⟨hv11, hr11, hsr11, hval11, hne11⟩ := step_seriesMul hv10 h11
  obtain ⟨hv12, hr12, hsr12, hval12, hne12⟩ := step_seriesMul hv11 h12
  obtain ⟨hv13, hr13, hsr13, hval13, hne13⟩ := step_seriesMul hv12 h13
  obtain ⟨hv14, hr14, hsr14, hval14, hne14⟩ := step_seriesMul hv13 h14
  obtain ⟨hv15, hr15, hsr15, hval15, hne15⟩ := step_seriesMul hv14 h15
  obtain ⟨hv16, hr16, hsr16, hval16, hne16⟩ := step_seriesMul hv15 h16
  obtain ⟨hv17, hr17, hsr17, hne17⟩ := step_runScan_pure hv16 h17 (by omega) (by omega)
  have hr3_c17 : getIReg c17 3 = getIReg c 3 := by
    rw [hr17 3 (by unfold numIRegs; omega) (by decide),
      hr16 3 (by unfold numIRegs; omega) (by decide) (by decide),
      hr15 3 (by unfold numIRegs; omega) (by decide) (by decide),
      hr14 3 (by unfold numIRegs; omega) (by decide) (by decide),
      hr13 3 (by unfold numIRegs; omega) (by decide) (by decide),
      hr12 3 (by unfold numIRegs; omega) (by decide) (by decide),
      hr11 3 (by unfold numIRegs; omega) (by decide) (by decide),
      hr10 3 (by unfold numIRegs; omega) (by decide) (by decide),
      hr9 3 (by unfold numIRegs; omega) (by decide) (by decide),
      hr8 3 (by unfold numIRegs; omega) (by decide) (by decide),
      hr7 3 (by unfold numIRegs; omega) (by decide) (by decide),
      hr6, hr5 3 (by unfold numIRegs; omega) (by decide),
      hr4 3 (by unfold numIRegs; omega) (by decide) (by decide),
      hr3 3 (by unfold numIRegs; omega) (by decide),
      hr2 3 (by unfold numIRegs; omega) (by decide) (by decide),
      hr1 3 (by unfold numIRegs; omega) (by decide) (by decide)]
  obtain ⟨hv18, hrs18, hr18, hsr18, hread18⟩ := step_runScan_readAt hv17 h18 (hidx := by rw [hr3_c17]; exact hidx)
  have hv19 : ValidState ctx (K + 1) B c19 rs18 := validPres_chartJacSolveCtrl ctx (K + 1) B c18 rs18 hv18
  obtain ⟨hv20, hr20, hsr20, hne20⟩ := step_runScan_pure hv19 h20 (by omega) (by omega)
  obtain ⟨hv21, hr21, hsr21, hne21⟩ := step_runScan_pure hv20 h21 (by omega) (by omega)
  obtain ⟨hv22, hr22, hsr22, hne22⟩ := step_runScan_pure hv21 h22 (by omega) (by omega)
  -- Frame for slots `< 8` through `h1..h17`:
  have hlo5 : ∀ s < 8, evalColSeries fLift ctx s K rs5 = evalColSeries fLift ctx s K rs := fun s hs => by
    have hlt : s < numSlots := by unfold numSlots; omega
    rw [hne5 s hlt (by omega), hne4 s hlt (by omega) (by omega), hne3 s hlt (by omega),
      hne2 s hlt (by omega) (by omega), hne1 s hlt (by omega) (by omega)]
  have hlo17 : ∀ s < 8, evalColSeries fLift ctx s K rs17 = evalColSeries fLift ctx s K rs := fun s hs => by
    have hlt : s < numSlots := by unfold numSlots; omega
    rw [hne17 s hlt (by omega), hne16 s hlt (by omega) (by omega), hne15 s hlt (by omega) (by omega),
      hne14 s hlt (by omega) (by omega), hne13 s hlt (by omega) (by omega),
      hne12 s hlt (by omega) (by omega), hne11 s hlt (by omega) (by omega),
      hne10 s hlt (by omega) (by omega), hne9 s hlt (by omega) (by omega),
      hne8 s hlt (by omega) (by omega), hne7 s hlt (by omega) (by omega),
      hne6 s hlt (by omega) (Or.inl (by omega)), hlo5 s hs]
  have hsr17 : ∀ sr < numSRegs, 3 ≤ sr → getSReg c17 sr = getSReg c sr := fun sr hsr h3 => by
    rw [hsr17, hsr16 sr hsr (by omega) (by omega), hsr15 sr hsr (by omega) (by omega),
      hsr14 sr hsr (by omega) (by omega), hsr13 sr hsr (by omega) (by omega),
      hsr12 sr hsr (by omega) (by omega), hsr11 sr hsr (by omega) (by omega),
      hsr10 sr hsr (by omega) (by omega), hsr9 sr hsr (by omega) (by omega),
      hsr8 sr hsr (by omega) (by omega), hsr7 sr hsr (by omega) (by omega),
      hsr6 sr hsr h3, hsr5, hsr4 sr hsr (by omega) (by omega), hsr3,
      hsr2 sr hsr (by omega) (by omega), hsr1 sr hsr (by omega) (by omega)]
  have hsr18 : ∀ sr < numSRegs, 3 ≤ sr → getSReg c18 sr = getSReg c sr := fun sr hsr h3 => by
    rw [hsr18 sr hsr (by omega), hsr17 sr hsr h3]
  -- Track `e2` in slot `13` at `rs17`:
  have h11_1 : evalColSeries fLift ctx 11 K rs1 =
      seriesMul (evalColSeries fLift ctx 8 K rs) (evalColSeries fLift ctx 8 K rs) := hval1
  have h8_3 : evalColSeries fLift ctx 8 K rs3 =
      seriesMul (evalColSeries fLift ctx 8 K rs) (evalColSeries fLift ctx 3 K rs) := by
    have h := evalColSeries_runScan_copy hv2 (a := 8) (b := 13) (c := 0) (by unfold numSlots; omega)
    rw [h3] at h
    rw [h, hval2, hne1 8 (by unfold numSlots; omega) (by decide) (by decide),
      hne1 3 (by unfold numSlots; omega) (by decide) (by decide)]
  have h9_5 : evalColSeries fLift ctx 9 K rs5 =
      seriesMul (evalColSeries fLift ctx 9 K rs) (evalColSeries fLift ctx 6 K rs) := by
    have h := evalColSeries_runScan_copy hv4 (a := 9) (b := 13) (c := 0) (by unfold numSlots; omega)
    rw [h5] at h
    rw [h, hval4, hne3 9 (by unfold numSlots; omega) (by decide),
      hne2 9 (by unfold numSlots; omega) (by decide) (by decide),
      hne1 9 (by unfold numSlots; omega) (by decide) (by decide),
      hne3 6 (by unfold numSlots; omega) (by decide),
      hne2 6 (by unfold numSlots; omega) (by decide) (by decide),
      hne1 6 (by unfold numSlots; omega) (by decide) (by decide)]
  have h10_6 : evalColSeries fLift ctx 10 K rs6 =
      thetaTruncFast (evalColSeries fLift ctx 5 K rs) (evalColSeries fLift ctx 8 K rs3)
        (evalColSeries fLift ctx 9 K rs5) := by
    rw [hval6, hlo5 5 (by omega),
      hne5 8 (by unfold numSlots; omega) (by decide),
      hne4 8 (by unfold numSlots; omega) (by decide) (by decide)]
  have h22_8 : evalColSeries fLift ctx 22 K rs8 =
      seriesMul (evalColSeries fLift ctx 2 K rs)
        (seriesMul (evalColSeries fLift ctx 22 K rs) (evalColSeries fLift ctx 22 K rs)) := by
    have h22_6 : evalColSeries fLift ctx 22 K rs6 = evalColSeries fLift ctx 22 K rs := by
      rw [hne6 22 (by unfold numSlots; omega) (by decide) (Or.inr le_rfl),
        hne5 22 (by unfold numSlots; omega) (by decide),
        hne4 22 (by unfold numSlots; omega) (by decide) (by decide),
        hne3 22 (by unfold numSlots; omega) (by decide),
        hne2 22 (by unfold numSlots; omega) (by decide) (by decide),
        hne1 22 (by unfold numSlots; omega) (by decide) (by decide)]
    rw [hval8, hval7, h22_6,
      hne7 2 (by unfold numSlots; omega) (by decide) (by decide),
      hne6 2 (by unfold numSlots; omega) (by decide) (Or.inl (by omega)), hlo5 2 (by omega)]
  have h4_8 : evalColSeries fLift ctx 4 K rs8 = evalColSeries fLift ctx 4 K rs := by
    rw [hne8 4 (by unfold numSlots; omega) (by decide) (by decide),
      hne7 4 (by unfold numSlots; omega) (by decide) (by decide),
      hne6 4 (by unfold numSlots; omega) (by decide) (Or.inl (by omega)), hlo5 4 (by omega)]
  have h12_9 : evalColSeries fLift ctx 12 K rs9 =
      seriesMul (evalColSeries fLift ctx 4 K rs) (evalColSeries fLift ctx 4 K rs) := by
    rw [hval9, h4_8]
  have h13_10 : evalColSeries fLift ctx 13 K rs10 =
      seriesMul (evalColSeries fLift ctx 12 K rs9) (evalColSeries fLift ctx 4 K rs) := by
    rw [hval10, hne9 4 (by unfold numSlots; omega) (by decide) (by decide), h4_8]
  have h8_11 : evalColSeries fLift ctx 8 K rs11 =
      seriesMul (evalColSeries fLift ctx 12 K rs9) (evalColSeries fLift ctx 12 K rs9) := by
    rw [hval11, hne10 12 (by unfold numSlots; omega) (by decide) (by decide)]
  have h9_12 : evalColSeries fLift ctx 9 K rs12 =
      seriesMul (evalColSeries fLift ctx 8 K rs11) (evalColSeries fLift ctx 8 K rs11) := by
    rw [hval12]
  have h12_13 : evalColSeries fLift ctx 12 K rs13 =
      seriesMul (evalColSeries fLift ctx 9 K rs12) (evalColSeries fLift ctx 8 K rs11) := by
    rw [hval13, hne12 8 (by unfold numSlots; omega) (by decide) (by decide)]
  have h8_14 : evalColSeries fLift ctx 8 K rs14 =
      seriesMul (evalColSeries fLift ctx 12 K rs13) (evalColSeries fLift ctx 13 K rs10) := by
    rw [hval14,
      hne13 13 (by unfold numSlots; omega) (by decide) (by decide),
      hne12 13 (by unfold numSlots; omega) (by decide) (by decide),
      hne11 13 (by unfold numSlots; omega) (by decide) (by decide)]
  have h11_14 : evalColSeries fLift ctx 11 K rs14 = evalColSeries fLift ctx 11 K rs1 := by
    rw [hne14 11 (by unfold numSlots; omega) (by decide) (by decide),
      hne13 11 (by unfold numSlots; omega) (by decide) (by decide),
      hne12 11 (by unfold numSlots; omega) (by decide) (by decide),
      hne11 11 (by unfold numSlots; omega) (by decide) (by decide),
      hne10 11 (by unfold numSlots; omega) (by decide) (by decide),
      hne9 11 (by unfold numSlots; omega) (by decide) (by decide),
      hne8 11 (by unfold numSlots; omega) (by decide) (by decide),
      hne7 11 (by unfold numSlots; omega) (by decide) (by decide),
      hne6 11 (by unfold numSlots; omega) (by decide) (Or.inl (by omega)),
      hne5 11 (by unfold numSlots; omega) (by decide),
      hne4 11 (by unfold numSlots; omega) (by decide) (by decide),
      hne3 11 (by unfold numSlots; omega) (by decide),
      hne2 11 (by unfold numSlots; omega) (by decide) (by decide)]
  have h10_15 : evalColSeries fLift ctx 10 K rs15 = evalColSeries fLift ctx 10 K rs6 := by
    rw [hne15 10 (by unfold numSlots; omega) (by decide) (by decide),
      hne14 10 (by unfold numSlots; omega) (by decide) (by decide),
      hne13 10 (by unfold numSlots; omega) (by decide) (by decide),
      hne12 10 (by unfold numSlots; omega) (by decide) (by decide),
      hne11 10 (by unfold numSlots; omega) (by decide) (by decide),
      hne10 10 (by unfold numSlots; omega) (by decide) (by decide),
      hne9 10 (by unfold numSlots; omega) (by decide) (by decide),
      hne8 10 (by unfold numSlots; omega) (by decide) (by decide),
      hne7 10 (by unfold numSlots; omega) (by decide) (by decide)]
  have h13_16 : evalColSeries fLift ctx 13 K rs16 =
      seriesMul (seriesMul (evalColSeries fLift ctx 8 K rs14) (evalColSeries fLift ctx 11 K rs1))
        (evalColSeries fLift ctx 10 K rs6) := by
    rw [hval16, hval15, h11_14, h10_15]
  have h13_17 : evalColSeries fLift ctx 13 K rs17 =
      seriesSub (evalColSeries fLift ctx 13 K rs16) (evalColSeries fLift ctx 22 K rs8) := by
    have h := evalColSeries_runScan_sub hv16 (a := 13) (b := 13) (c := 22) (by unfold numSlots; omega)
    rw [h17] at h
    rw [h,
      hne16 22 (by unfold numSlots; omega) (by decide) (by decide),
      hne15 22 (by unfold numSlots; omega) (by decide) (by decide),
      hne14 22 (by unfold numSlots; omega) (by decide) (by decide),
      hne13 22 (by unfold numSlots; omega) (by decide) (by decide),
      hne12 22 (by unfold numSlots; omega) (by decide) (by decide),
      hne11 22 (by unfold numSlots; omega) (by decide) (by decide),
      hne10 22 (by unfold numSlots; omega) (by decide) (by decide),
      hne9 22 (by unfold numSlots; omega) (by decide) (by decide)]
  -- Evaluate `chartJacSolveCtrlFn c18`:
  have hjac := chartJacSolveCtrlFn_eval hv18.1 hm
  dsimp only at hjac
  change (∀ k, getIReg c19 k = getIReg c18 k) ∧
    getSReg c19 4 = getSReg c18 4 ∧ getSReg c19 5 = getSReg c18 5 ∧ getSReg c19 6 = getSReg c18 6 ∧
    evalElem fLift (getSReg c19 3) = _ ∧ evalElem fLift (getSReg c19 7) = _ ∧
    evalElem fLift (getSReg c19 2) = _ at hjac
  have hr3_c18 : getIReg c18 3 = getIReg c 3 := by
    rw [hr18 3 (by unfold numIRegs; omega) (by decide), hr3_c17]
  have hr3_c19 : getIReg c19 3 = getIReg c 3 := by rw [hjac.1 3, hr3_c18]
  have hr3_c20 : getIReg c20 3 = getIReg c 3 := by
    rw [hr20 3 (by unfold numIRegs; omega) (by decide), hr3_c19]
  have hr3_c21 : getIReg c21 3 = getIReg c 3 := by
    rw [hr21 3 (by unfold numIRegs; omega) (by decide), hr3_c20]
  have he2_read : evalElem fLift (getSReg c18 2) =
      coeffOrZero (evalColSeries fLift ctx 13 K rs17) (getIReg c 3) := by
    rw [hread18, hr3_c17, coeffOrZero_of_lt _ hidx]; rfl
  have hsol_eq : chartJacSolve (evalElem fLift (getSReg c18 4)) (evalElem fLift (getSReg c18 5))
      (evalElem fLift (getSReg c18 6)) (evalElem fLift (getSReg c18 3))
      (evalElem fLift (getSReg c18 7)) (evalElem fLift (getSReg c18 2)) =
      chartJacSolve (evalElem fLift (getSReg c 4)) (evalElem fLift (getSReg c 5))
      (evalElem fLift (getSReg c 6)) (evalElem fLift (getSReg c 3))
      (evalElem fLift (getSReg c 7)) (coeffOrZero (evalColSeries fLift ctx 13 K rs17) (getIReg c 3)) := by
    rw [hsr18 4 (by unfold numSRegs; omega) (by decide),
      hsr18 5 (by unfold numSRegs; omega) (by decide),
      hsr18 6 (by unfold numSRegs; omega) (by decide),
      hsr18 3 (by unfold numSRegs; omega) (by decide),
      hsr18 7 (by unfold numSRegs; omega) (by decide), he2_read]
  have hadd3 := evalColSeries_runScan_writeAddAt hv19 (a := 3) (b := 3) (c := 3)
    (by unfold numSlots; omega) (by unfold numIRegs; omega) (by decide)
  rw [h20] at hadd3
  have hadd4 := evalColSeries_runScan_writeAddAt hv20 (a := 4) (b := 3) (c := 7)
    (by unfold numSlots; omega) (by unfold numIRegs; omega) (by decide)
  rw [h21] at hadd4
  have hadd5 := evalColSeries_runScan_writeAddAt hv21 (a := 5) (b := 3) (c := 2)
    (by unfold numSlots; omega) (by unfold numIRegs; omega) (by decide)
  rw [h22] at hadd5
  have h13_exp : evalColSeries fLift ctx 13 K rs17 =
      seriesSub
        (seriesMul
          (seriesMul
            (seriesMul
              (seriesMul
                (seriesMul (seriesMul (seriesMul (evalColSeries fLift ctx 4 K rs) (evalColSeries fLift ctx 4 K rs))
                  (seriesMul (evalColSeries fLift ctx 4 K rs) (evalColSeries fLift ctx 4 K rs)))
                  (seriesMul (seriesMul (evalColSeries fLift ctx 4 K rs) (evalColSeries fLift ctx 4 K rs))
                    (seriesMul (evalColSeries fLift ctx 4 K rs) (evalColSeries fLift ctx 4 K rs))))
                (seriesMul (seriesMul (evalColSeries fLift ctx 4 K rs) (evalColSeries fLift ctx 4 K rs))
                  (seriesMul (evalColSeries fLift ctx 4 K rs) (evalColSeries fLift ctx 4 K rs))))
              (seriesMul (seriesMul (evalColSeries fLift ctx 4 K rs) (evalColSeries fLift ctx 4 K rs))
                (evalColSeries fLift ctx 4 K rs)))
            (seriesMul (evalColSeries fLift ctx 8 K rs) (evalColSeries fLift ctx 8 K rs)))
          (thetaTruncFast (evalColSeries fLift ctx 5 K rs)
            (seriesMul (evalColSeries fLift ctx 8 K rs) (evalColSeries fLift ctx 3 K rs))
            (seriesMul (evalColSeries fLift ctx 9 K rs) (evalColSeries fLift ctx 6 K rs))))
        (seriesMul (evalColSeries fLift ctx 2 K rs)
          (seriesMul (evalColSeries fLift ctx 22 K rs) (evalColSeries fLift ctx 22 K rs))) := by
    rw [h13_17, h13_16, h8_14, h12_13, h9_12, h8_11, h13_10, h12_9, h11_1, h10_6, h8_3, h9_5, h22_8]
  refine ⟨hv22,
    by rw [hr22 3 (by unfold numIRegs; omega) (by decide), hr3_c21],
    by rw [hsr22, hsr21, hsr20, hjac.2.1, hsr18 4 (by unfold numSRegs; omega) (by decide)],
    by rw [hsr22, hsr21, hsr20, hjac.2.2.1, hsr18 5 (by unfold numSRegs; omega) (by decide)],
    by rw [hsr22, hsr21, hsr20, hjac.2.2.2.1, hsr18 6 (by unfold numSRegs; omega) (by decide)],
    fun s hs => by
      have hlt : s < numSlots := by unfold numSlots; omega
      rw [hne22 s hlt (by omega), hne21 s hlt (by omega), hne20 s hlt (by omega), hrs18, hlo17 s (by omega)],
    ?_, ?_, ?_⟩
  · rw [hne22 3 (by unfold numSlots; omega) (by decide), hne21 3 (by unfold numSlots; omega) (by decide),
      hadd3, hrs18, hlo17 3 (by omega), hr3_c19, hjac.2.2.2.2.1, hsol_eq, h13_exp]
  · rw [hne22 4 (by unfold numSlots; omega) (by decide), hadd4,
      hne20 4 (by unfold numSlots; omega) (by decide), hrs18, hlo17 4 (by omega),
      hr3_c20, hsr20, hjac.2.2.2.2.2.1, hsol_eq, h13_exp]
  · rw [hadd5, hne21 5 (by unfold numSlots; omega) (by decide),
      hne20 5 (by unfold numSlots; omega) (by decide), hrs18, hlo17 5 (by omega),
      hr3_c21, hsr21, hsr20, hjac.2.2.2.2.2.2, hsol_eq, h13_exp]

/-- **Exact Agreement of `chartLiftFn` with `chartLift`**! -/
theorem chartLiftFn_agrees {ctx : RingCtx} {K B : ℕ} {c : Ctrl} {rs : List Row}
    (hv : ValidState ctx (K + 1) B c rs) (hm : 0 < ctx.2.length) :
    let st := chartLiftFn (c, rs)
    let fLift := ctxPoly ctx.1 ctx.2
    let alg := chartLift (evalColSeries fLift ctx 0 K rs) (evalColSeries fLift ctx 1 K rs)
      (evalColSeries fLift ctx 2 K rs)
      (evalElem fLift (getSReg c 4)) (evalElem fLift (getSReg c 5)) (evalElem fLift (getSReg c 6))
    ValidState ctx (K + 1) B st.1 st.2 ∧
    (∀ s < 3, evalColSeries fLift ctx s K st.2 = evalColSeries fLift ctx s K rs) ∧
    evalColSeries fLift ctx 3 K st.2 = alg.1 ∧
    evalColSeries fLift ctx 4 K st.2 = alg.2.1 ∧
    evalColSeries fLift ctx 5 K st.2 = alg.2.2 := by
  unfold chartLiftFn forReg1UpFn
  dsimp only [Function.comp_apply]
  set fLift := ctxPoly ctx.1 ctx.2
  set b0 := evalColSeries fLift ctx 0 K rs
  set b1 := evalColSeries fLift ctx 1 K rs
  set b2 := evalColSeries fLift ctx 2 K rs
  set u := evalElem fLift (getSReg c 4)
  set uInv := evalElem fLift (getSReg c 5)
  set detInv := evalElem fLift (getSReg c 6)
  rcases hs0 : runScanFn 2 3 4 0 (c, rs) with ⟨c0, rs0⟩
  rcases hs1 : runScanFn 18 4 1 0 (c0, rs0) with ⟨c1, rs1⟩
  rcases hs2 : runScanFn 0 5 0 0 (c1, rs1) with ⟨c2, rs2⟩
  obtain ⟨hv0, _, hsr0, hne0⟩ := step_runScan_pure hv hs0 (by omega) (by omega)
  obtain ⟨hv1, _, hsr1, hne1⟩ := step_runScan_pure hv0 hs1 (by omega) (by omega)
  obtain ⟨hv2, _, hsr2, hne2⟩ := step_runScan_pure hv1 hs2 (by omega) (by omega)
  have hL4 : getIReg c2 4 = K + 1 := hv2.1.2.2.2.2.2.1
  have h3_init : evalColSeries fLift ctx 3 K rs2 = seriesConst u := by
    have h := evalColSeries_runScan_constSReg hv (a := 3) (b := 4) (c := 0) (by unfold numSlots; omega)
    rw [hs0] at h
    rw [hne2 3 (by unfold numSlots; omega) (by decide), hne1 3 (by unfold numSlots; omega) (by decide), h]
  have h4_init : evalColSeries fLift ctx 4 K rs2 = seriesOne := by
    have h := evalColSeries_runScan_constNat hv0 (a := 4) (b := 1) (c := 0) (by unfold numSlots; omega) hm
    rw [hs1] at h
    rw [hne2 4 (by unfold numSlots; omega) (by decide), h]; simp [seriesOne]
  have h5_init : evalColSeries fLift ctx 5 K rs2 = seriesZero := by
    have h := evalColSeries_runScan_zero hv1 (a := 5) (b := 0) (c := 0) (by unfold numSlots; omega)
    rwa [hs2] at h
  set step : Ctrl × List Row → Ctrl × List Row := fun s =>
    let s' := chartStepFn s; (incIRegFn 3 s'.1, s'.2)
  set initSt : Ctrl × List Row := (oneIRegFn 3 c2, rs2)
  have hinv : ∀ n ≤ K,
      let st := step^[n] initSt
      let alg := chartLiftAux b0 b1 b2 u uInv detInv n
      ValidState ctx (K + 1) B st.1 st.2 ∧
      getIReg st.1 3 = n + 1 ∧
      evalElem fLift (getSReg st.1 4) = u ∧
      evalElem fLift (getSReg st.1 5) = uInv ∧
      evalElem fLift (getSReg st.1 6) = detInv ∧
      (∀ s < 3, evalColSeries fLift ctx s K st.2 = evalColSeries fLift ctx s K rs) ∧
      evalColSeries fLift ctx 3 K st.2 = alg.1 ∧
      evalColSeries fLift ctx 4 K st.2 = alg.2.1 ∧
      evalColSeries fLift ctx 5 K st.2 = alg.2.2 := by
    intro n hn
    induction n with
    | zero =>
      dsimp only [Function.iterate_zero_apply, initSt, chartLiftAux]
      have h3l : 3 < c2.2.1.length := by rw [hv2.1.2.2.2.1]; unfold numIRegs; omega
      refine ⟨⟨validCtrl_oneIRegFn hv2.1 (by decide), hv2.2⟩,
        by rw [oneIRegFn, getIReg_setIReg_same h3l, hL4, if_pos (Nat.succ_pos K)],
        by change evalElem fLift (getSReg c2 4) = u; rw [hsr2, hsr1, hsr0],
        by change evalElem fLift (getSReg c2 5) = uInv; rw [hsr2, hsr1, hsr0],
        by change evalElem fLift (getSReg c2 6) = detInv; rw [hsr2, hsr1, hsr0],
        fun s hs => by
          have hlt : s < numSlots := by unfold numSlots; omega
          rw [hne2 s hlt (by omega), hne1 s hlt (by omega), hne0 s hlt (by omega)],
        h3_init, h4_init, h5_init⟩
    | succ n ih =>
      obtain ⟨hvn, hr3n, hun, huinvn, hdin, hbn, hUn, hgn, htn⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      rcases hst_eq : step^[n] initSt with ⟨cn, rsn⟩
      rw [hst_eq] at hvn hr3n hun huinvn hdin hbn hUn hgn htn
      dsimp only [step, chartStepFn, Function.comp_apply]
      rcases ha : chartStepInitFn (cn, rsn) with ⟨ca, rsa⟩
      rcases hb : chartStepE0Fn (ca, rsa) with ⟨cb, rsb⟩
      rcases hc : chartStepE1Fn (cb, rsb) with ⟨cc, rsc⟩
      rcases hd : chartStepE2UpdateFn (cc, rsc) with ⟨cd, rsd⟩
      have ha_ok := chartStepInitFn_agrees hvn hm
      dsimp only at ha_ok; rw [ha] at ha_ok
      obtain ⟨hva, hr3a, hsra, hloa, h6a, h7a⟩ := ha_ok
      have hb_ok := chartStepE0Fn_agrees hva hm (by rw [hr3a, hr3n]; omega)
      dsimp only at hb_ok; rw [hb] at hb_ok
      obtain ⟨hvb, hr3b, hsrb, hlob, h8b, h9b, h12b, he0b⟩ := hb_ok
      have hc_ok := chartStepE1Fn_agrees hvb hm (by rw [hr3b, hr3a, hr3n]; omega)
      dsimp only at hc_ok; rw [hc] at hc_ok
      obtain ⟨hvc, hr3c, hsrc, hloc, h8c, h9c, h22c, he1c⟩ := hc_ok
      have hd_ok := chartStepE2UpdateFn_agrees hvc hm (by rw [hr3c, hr3b, hr3a, hr3n]; omega)
      dsimp only at hd_ok; rw [hd] at hd_ok
      obtain ⟨hvd, hr3d, hs4d, hs5d, hs6d, hbd, hUd, hgd, htd⟩ := hd_ok
      have h3ld : 3 < cd.2.1.length := by rw [hvd.1.2.2.2.1]; unfold numIRegs; omega
      have h4ld : getIReg cd 4 = K + 1 := hvd.1.2.2.2.2.2.1
      have hsr_c : ∀ sr, (sr = 4 ∨ sr = 5 ∨ sr = 6) → getSReg cc sr = getSReg cn sr := by
        intro sr hsr
        rw [hsrc sr (by unfold numSRegs; omega) (by omega) (by omega),
          hsrb sr (by unfold numSRegs; omega) (by omega),
          hsra sr (by unfold numSRegs; omega) (by omega)]
      have hlo_c : ∀ s < 6, evalColSeries fLift ctx s K rsc = evalColSeries fLift ctx s K rsn :=
        fun s hs => by rw [hloc s (by omega), hlob s (by omega), hloa s hs]
      have h6_c : evalColSeries fLift ctx 6 K rsc = seriesInv (evalColSeries fLift ctx 3 K rsn) uInv := by
        rw [hloc 6 (by omega), hlob 6 (by omega), h6a, huinvn]
      have h7_b : evalColSeries fLift ctx 7 K rsb =
          thetaTruncFast (evalColSeries fLift ctx 5 K rsn) (evalColSeries fLift ctx 3 K rsn)
            (seriesInv (evalColSeries fLift ctx 3 K rsn) uInv) := by
        rw [hlob 7 (by omega), h7a, huinvn]
      have hsr3_c : evalElem fLift (getSReg cc 3) =
          evalElem fLift (getSReg cb 3) := by
        rw [hsrc 3 (by unfold numSRegs; omega) le_rfl (by decide)]
      refine ⟨⟨validCtrl_incIRegFn hvd.1 (by decide), hvd.2⟩,
        by rw [incIRegFn, getIReg_setIReg_same h3ld, h4ld, hr3d, hr3c, hr3b, hr3a, hr3n,
               if_pos (by omega)],
        by change evalElem fLift (getSReg cd 4) = u; rw [hs4d, hsr_c 4 (Or.inl rfl), hun],
        by change evalElem fLift (getSReg cd 5) = uInv; rw [hs5d, hsr_c 5 (Or.inr (Or.inl rfl)), huinvn],
        by change evalElem fLift (getSReg cd 6) = detInv; rw [hs6d, hsr_c 6 (Or.inr (Or.inr rfl)), hdin],
        fun s hs => by rw [hbd s hs, hlo_c s (by omega), hbn s hs],
        ?_, ?_, ?_⟩
      all_goals
        first | rw [hUd] | rw [hgd] | rw [htd]
        rw [hr3c, hr3b, hr3a, hr3n, hsr_c 4 (Or.inl rfl), hsr_c 5 (Or.inr (Or.inl rfl)),
          hsr_c 6 (Or.inr (Or.inr rfl)), hun, huinvn, hdin,
          hsr3_c, he0b, hr3a, hr3n, he1c, hr3b, hr3a, hr3n,
          hlo_c 2 (by omega), hlo_c 3 (by omega), hlo_c 4 (by omega), hlo_c 5 (by omega),
          h6_c, h8c, h9c, h22c, h8b, h9b, h12b, h7_b,
          hloa 0 (by omega), hloa 3 (by omega), hloa 4 (by omega), hloa 5 (by omega), h6a, h7a,
          hlob 1 (by omega), hlob 3 (by omega), hlob 4 (by omega), hlob 5 (by omega), hlob 6 (by omega),
          hloa 1 (by omega), hloa 3 (by omega), hloa 4 (by omega), hloa 5 (by omega), h6a,
          huinvn, hbn 0 (by omega), hbn 1 (by omega), hbn 2 (by omega), hUn, hgn, htn]
        rfl
  have hfin := hinv K le_rfl
  rw [hL4, Nat.add_sub_cancel]
  exact ⟨hfin.1, hfin.2.2.2.2.2.1, hfin.2.2.2.2.2.2.1, hfin.2.2.2.2.2.2.2.1, hfin.2.2.2.2.2.2.2.2⟩

end ChartLiftVM

end Sqrt12.ChartLiftVM

#print axioms Sqrt12.ChartLiftVM.thetaTruncFast_eq
#print axioms Sqrt12.ChartLiftVM.chartLift_agrees_parameters
#print axioms Sqrt12.ChartLiftVM.realizes_thetaTrunc
#print axioms Sqrt12.ChartLiftVM.thetaTruncFn_agrees
#print axioms Sqrt12.ChartLiftVM.realizes_seriesRev
#print axioms Sqrt12.ChartLiftVM.seriesRevFn_agrees
#print axioms Sqrt12.ChartLiftVM.realizes_quadHensel
#print axioms Sqrt12.ChartLiftVM.quadHenselFn_agrees
#print axioms Sqrt12.ChartLiftVM.realizes_chartLift
#print axioms Sqrt12.ChartLiftVM.chartLiftFn_agrees
